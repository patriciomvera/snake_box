import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s24993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864777994169057310) (lf 57349) (lf 57349)) (node (lf 7852154917) (lf 129756532932668) (lf 7852154917) (lf 7852154917)) (node (lf 2089183) (lf 936845484885508144) (lf 2089183) (lf 2089183)) (lf 3440993)) (node (node (lf 10134659219) (lf 900819985864507436) (lf 10134659219) (lf 10134659219)) (node (lf 35738356260913) (lf 8707800026287440527368) (lf 35738356260913) (lf 35738356260913)) (lf 132506789159081) (lf 107212987269150)) (node (node (lf 106113677910169) (lf 7822347334334842257472) (lf 106113677910169) (lf 106113677910169)) (node (lf 8560262142083443753096) (lf 855780696961564720) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 141303419347121) (lf 711652306021711888)) (node (node (lf 8560081976655523119240) (lf 122607358967856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1098997070630109332) (lf 1098979475154960420) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3178761) (lf 1080977167783411728))) (node (node (node (lf 2617368583) (lf 9371810767442782191646) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651925158) (lf 140753462091886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 8781713125362212110384) (lf 1925349) (lf 1925349)) (lf 3252619)) (node (node (lf 10268893331) (lf 1008916274136809516) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231119024) (lf 828759097989267470) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1941739) (lf 107213658980392)) (node (node (lf 3020201989) (lf 8855365006862502707272) (lf 3020201989) (lf 3020201989)) (node (lf 61028331806791) (lf 114359947362364) (lf 61028331806791) (lf 61028331806791)) (lf 16443547861) (lf 900806791724777488)) (node (node (lf 11068316686594672508964) (lf 950356289404665892) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 2023635) (lf 8707800041680603316260) (lf 2023635) (lf 2023635)) (lf 3473695) (lf 756688303235072024))) (node (node (node (lf 79791760605869319544422404) (lf 927833887449907240) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1556658) (lf 7231862342004387381256) (lf 1556658) (lf 1556658)) (node (lf 6778560549) (lf 1062963873617641552) (lf 6778560549) (lf 6778560549)) (lf 3539327)) (node (node (lf 101715094462613) (lf 131949449314348) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630279) (lf 8707655917696434176020) (lf 1630279) (lf 1630279)) (lf 140203907735759) (lf 900819991971561526)) (node (node (lf 26940786663461) (lf 8855446074954330406990) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523123217) (lf 6494001601647080685604) (lf 44535523123217) (lf 44535523123217)) (lf 1693419988130267224) (lf 1144006672784883728)) (node (node (lf 16040583335) (lf 140752454991910) (lf 16040583335) (lf 16040583335)) (node (lf 6510288921) (lf 1062940778772791334) (lf 6510288921) (lf 6510288921)) (lf 3424567) (lf 7600878297068635340824))) (node (node (node (lf 9961593089371192508422) (lf 8265042157312772997160) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 106115691372703) (lf 8560081958509419560968) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040927463) (lf 1071984262045827132) (lf 16040927463) (lf 16040927463)) (lf 13087211536)) (node (node (lf 1319061) (lf 8855364996966898057270) (lf 1319061) (lf 1319061)) (node (lf 99135754527527676485877828) (lf 1062939682751217700) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856716849) (lf 1144024267454660680)) (node (node (lf 97318121824393) (lf 1004399483054063624) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948553) (lf 792723698397610020) (lf 16174948553) (lf 16174948553)) (lf 1153061708850118878) (lf 1144014369366392848)) (node (node (lf 62126769446929) (lf 1044957720908464176) (lf 62126769446929) (lf 62126769446929)) (node (lf 680011) (lf 7674728333653995716650) (lf 680011) (lf 680011)) (lf 3375433) (lf 954846691940007960)))) (node (node (node (node (lf 1335431) (lf 1008893184392396830) (lf 1335431) (lf 1335431)) (node (lf 7852236821) (lf 17181696060) (lf 7852236821) (lf 7852236821)) (node (lf 12986944728738600517712) (lf 1098975073886765104) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539297)) (node (node (lf 5704425491) (lf 1080963973643681836) (lf 5704425491) (lf 5704425491)) (node (lf 1441187619047702576) (lf 1153051256106614792) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1080992019110232232) (lf 900827138461597726)) (node (node (lf 15101075617) (lf 9371873836529263165504) (lf 15101075617) (lf 15101075617)) (node (lf 15772278987) (lf 1062946279820984368) (lf 15772278987) (lf 15772278987)) (lf 141303419117745) (lf 864774695634010128)) (node (node (lf 1342130965958639626) (lf 116011228725310) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 729111) (lf 1044925280483246116) (lf 729111) (lf 729111)) (lf 3375377) (lf 1080980466318344208))) (node (node (node (lf 11208302727) (lf 8855337962174994251806) (lf 11208302727) (lf 11208302727)) (node (lf 9076653868811560468630) (lf 738678308946083848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 1098976173398392882) (lf 1892547) (lf 1892547)) (lf 3449251)) (node (node (lf 10671546515) (lf 954876376337989676) (lf 10671546515) (lf 10671546515)) (node (lf 581699) (lf 882783596854083598) (lf 581699) (lf 581699)) (lf 1941733) (lf 107215269134380)) (node (node (lf 125355601207458) (lf 8855392028460266979400) (lf 125355601207458) (lf 125355601207458)) (node (lf 100948774286038799349235726) (lf 17181179964) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8121147447) (lf 1080950779503951888)) (node (node (lf 16040468651) (lf 122606552842276) (lf 16040468651) (lf 16040468651)) (node (lf 1826967) (lf 8781713118765142343716) (lf 1826967) (lf 1826967)) (lf 3162407) (lf 756688308335345688))) (node (node (node (lf 110512261243017) (lf 92367030157352) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362575917) (lf 1153011673687425032) (lf 4362575917) (lf 4362575917)) (node (lf 15638241445) (lf 936853181466918972) (lf 15638241445) (lf 15638241445)) (lf 10939105296)) (node (node (lf 101715094446217) (lf 7600923349557583544374) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503794375) (lf 855785094202769428) (lf 15503794375) (lf 15503794375)) (lf 17114718443) (lf 1080963977066709046)) (node (node (lf 57727649128487) (lf 1144027563506466894) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192777) (lf 8560036937906308562980) (lf 62128917192777) (lf 62128917192777)) (lf 2097396) (lf 113254932512784)) (node (node (lf 1071961176731336846) (lf 1062965521945559082) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15101272277) (lf 1153051258119880742) (lf 15101272277) (lf 15101272277)) (lf 3350935) (lf 9371765728147973521432))) (node (node (node (lf 113810124955783) (lf 8855364989270316662824) (lf 113810124955783) (lf 113810124955783)) (node (lf 140200686117023) (lf 101164197052424) (lf 140200686117023) (lf 140200686117023)) (node (lf 9076870068535266164902) (lf 140753326932028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89620398571544)) (node (node (lf 10551960982613777399830) (lf 9371900852629469298742) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485861384) (lf 792724804620124198) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 62129454063665) (lf 113262784872526)) (node (node (lf 101716705222821) (lf 140752454746120) (lf 101716705222821) (lf 101716705222821)) (node (lf 696403) (lf 8560081973902582349860) (lf 696403) (lf 696403)) (lf 1148553160883421374) (lf 1008911876090232848)) (node (node (lf 16174686377) (lf 140751649767472) (lf 16174686377) (lf 16174686377)) (node (lf 614427) (lf 8707908131370195288106) (lf 614427) (lf 614427)) (lf 3440975) (lf 9372026936926361485336)))) (node (node (node (node (lf 1409359877) (lf 7379517371482252951582) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 1044957723055947856) (lf 1499191) (lf 1499191)) (node (lf 141302345441441) (lf 8560172052492199690288) (lf 141302345441441) (lf 141302345441441)) (lf 3309929)) (node (node (lf 14295408787) (lf 927847081589604396) (lf 14295408787) (lf 14295408787)) (node (lf 141300197744825) (lf 6272631653468280750094) (lf 141300197744825) (lf 141300197744825)) (lf 15906726091) (lf 1008913529518686238)) (node (node (lf 319523) (lf 8855446067257749012544) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 12349341756) (lf 1663173) (lf 1663173)) (lf 16577896691) (lf 1008889885857349648)) (node (node (lf 59926672416811) (lf 130856850292846) (lf 59926672416811) (lf 59926672416811)) (node (lf 974871) (lf 140748494700580) (lf 974871) (lf 974871)) (lf 3375385) (lf 123153356161040))) (node (node (node (lf 7305658333200028598407) (lf 8855364983772758523934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106115288604825) (lf 855771899257929736) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990851) (lf 127555697705020) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 12282159239) (lf 1144027563506122796) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 7674701296663068655630) (lf 1613893) (lf 1613893)) (lf 69826438291535) (lf 123158389325868)) (node (node (lf 12282306727) (lf 1008916275747618888) (lf 12282306727) (lf 12282306727)) (node (lf 8781650092566125297862) (lf 140750643003460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114783975) (lf 819747494782369808)) (node (node (lf 12819243151) (lf 1044957720103157796) (lf 12819243151) (lf 12819243151)) (node (lf 9076798002143725928598) (lf 792724797909237798) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3457321) (lf 900803493190008856))) (node (node (node (lf 109962438312073) (lf 8855256902879259574312) (lf 109962438312073) (lf 109962438312073)) (node (lf 69823350956087) (lf 828755799051681800) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547845) (lf 1044942872669356092) (lf 16443547845) (lf 16443547845)) (lf 109962102112272)) (node (node (lf 119309428072601) (lf 864791192066850870) (lf 119309428072601) (lf 119309428072601)) (node (lf 15503777927) (lf 765702107344224292) (lf 15503777927) (lf 15503777927)) (lf 17114718415) (lf 927848738507571264)) (node (node (lf 57727112224777) (lf 9372026969911710318676) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716465226540187664) (lf 828755800930730020) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2089087) (lf 8053424144)) (node (node (lf 26941055115281) (lf 122607895969840) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101272217) (lf 101166478753834) (lf 15101272217) (lf 15101272217)) (lf 3506497) (lf 7600959361861928157208))) (node (node (node (lf 26939175854089) (lf 8855392010868080934952) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564831) (lf 1062950676256882696) (lf 1564831) (lf 1564831)) (node (lf 62129453998121) (lf 8781587032269226901566) (lf 62129453998121) (lf 62129453998121)) (lf 1080953530968047640)) (node (node (lf 999887088878010510) (lf 9372026953419035902006) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 128106595131529) (lf 1062940782262845478) (lf 128106595131529) (lf 128106595131529)) (lf 132507192107241) (lf 1144030866671910996)) (node (node (lf 128105521160357) (lf 950373880114577422) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728659) (lf 801730897652367396) (lf 1728659) (lf 1728659)) (lf 17248952545) (lf 927851479636181008)) (node (node (lf 12282388627) (lf 122608298688574) (lf 12282388627) (lf 12282388627)) (node (lf 14899888330) (lf 855785096081817648) (lf 14899888330) (lf 14899888330)) (lf 3391829) (lf 7379454321087469649950)))) (node (node (node (node (lf 4630814725) (lf 7822284265248361283614) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 1099000918584492112) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564909216) (lf 8781587024572645507120) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3441009)) (node (node (lf 2080579607) (lf 105561169854508) (lf 2080579607) (lf 2080579607)) (node (lf 141300197695665) (lf 1153011674090078222) (lf 141300197695665) (lf 141300197695665)) (lf 15772246187) (lf 92369915838504)) (node (node (lf 1400995) (lf 9372026958916594040896) (lf 1400995) (lf 1400995)) (node (lf 1941713) (lf 134152767930484) (lf 1941713) (lf 1941713)) (lf 7852679253) (lf 756691601501437968)) (node (node (lf 33538393350181) (lf 17181696160) (lf 33538393350181) (lf 33538393350181)) (node (lf 1777863) (lf 8560172045895129923620) (lf 1777863) (lf 1777863)) (lf 3490073) (lf 139646433427472))) (node (node (node (lf 40134926016521) (lf 9372026940224896368670) (lf 40134926016521) (lf 40134926016521)) (node (lf 864792845495894168) (lf 6125057697579801018376) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 7852597349) (lf 1062953978012991550) (lf 7852597349) (lf 7852597349)) (lf 3383707)) (node (node (lf 1261056275853262868) (lf 1144030862041055276) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15369576645) (lf 828752501322055700) (lf 15369576645) (lf 15369576645)) (lf 16175194347) (lf 139648916504620)) (node (node (lf 12282290311) (lf 1144024264971583560) (lf 12282290311) (lf 12282290311)) (node (lf 8781650092016033906830) (lf 1062977066146562152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1693419988264583272) (lf 954855485616750608)) (node (node (lf 16040419495) (lf 140752454975524) (lf 16040419495) (lf 16040419495)) (node (lf 8120901717) (lf 1044936279760633894) (lf 8120901717) (lf 8120901717)) (lf 3211569) (lf 1080947480969183256))) (node (node (node (lf 43431850270731) (lf 8265006128515753967656) (lf 43431850270731) (lf 43431850270731)) (node (lf 1581247) (lf 828759097586614280) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 1062963868517138492) (lf 7449944167) (lf 7449944167)) (lf 123158389325840)) (node (node (lf 7969822190145161576596) (lf 8855337975369133785142) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 57729796874309) (lf 90170691387428) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946257) (lf 107215269593152)) (node (node (lf 101716168335525) (lf 1144037459111116896) (lf 101716168335525) (lf 101716168335525)) (node (lf 123709085573321) (lf 8707628904894762926116) (lf 123709085573321) (lf 123709085573321)) (lf 14093884494345342271550) (lf 954863182198259728)) (node (node (lf 62125695672337) (lf 1004410480854859824) (lf 62125695672337) (lf 62125695672337)) (node (lf 761931) (lf 1062942977796046890) (lf 761931) (lf 761931)) (lf 3227973) (lf 9371846792941266337816))) (node (node (node (lf 1225023080250851336) (lf 1008898683561574440) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 17114325175) (lf 1062924286098374664) (lf 17114325175) (lf 17114325175)) (node (lf 132506789404841) (lf 8781695128555888640080) (lf 132506789404841) (lf 132506789404841)) (lf 1144003925751349272)) (node (node (lf 999903581552427150) (lf 8265042170506912530496) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7969930299079227113608) (lf 93469226270762) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 141303419363537) (lf 1144037463741677664)) (node (node (lf 128104984289417) (lf 116008409333780) (lf 128104984289417) (lf 128104984289417)) (node (lf 102762089264516544363790356) (lf 936849888569327652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3195139) (lf 109959216431120)) (node (node (lf 4094058533) (lf 130856850489454) (lf 4094058533) (lf 4094058533)) (node (lf 1040479) (lf 1071957878195994672) (lf 1040479) (lf 1040479)) (lf 3539287) (lf 8855193846986918133790))))) (node (node (node (node (node (lf 90119) (lf 900806791724892190) (lf 90119) (lf 90119)) (node (lf 7852154901) (lf 129757338239036) (lf 7852154901) (lf 7852154901)) (node (lf 1826975) (lf 1044931877553012784) (lf 1826975) (lf 1826975)) (lf 3473761)) (node (node (lf 12013707411) (lf 927841584031383596) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047702576) (lf 9002947931467330224136) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1080992019110461640) (lf 819744752982736926)) (node (node (lf 123705863954585) (lf 8265069192104676802624) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 882802294725836848) (lf 1663051) (lf 1663051)) (lf 132507057660081) (lf 756688302966505488)) (node (node (lf 8560118009301034123400) (lf 14161477792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1098995421161226388) (lf 140749837729828) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449) (lf 113257751363600))) (node (node (node (lf 4764852231) (lf 7600959365160463040542) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925142) (lf 6493893499862860808200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 1153051258790969392) (lf 1990885) (lf 1990885)) (lf 3375481)) (node (node (lf 10671562903) (lf 1080973869248479276) (lf 10671562903) (lf 10671562903)) (node (lf 1153027620231119008) (lf 792711603769704462) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16175177957) (lf 105557411594275)) (node (node (lf 88255274378863047984037892) (lf 927851482454802504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535523106831) (lf 127554087092284) (lf 44535523106831) (lf 44535523106831)) (lf 134706416615636) (lf 927828389891653648)) (node (node (lf 11879669927) (lf 1004399484933111844) (lf 11879669927) (lf 11879669927)) (node (lf 1728663) (lf 1153035864822644772) (lf 1728663) (lf 1728663)) (lf 3490079) (lf 7084306412609045069848))) (node (node (node (lf 92919001325703) (lf 954855485616783400) (lf 92919001325703) (lf 92919001325703)) (node (lf 1556650) (lf 7674584199774221926408) (lf 1556650) (lf 1556650)) (node (lf 15906709733) (lf 1062977067757174888) (lf 15906709733) (lf 15906709733)) (lf 89620398407696)) (node (node (lf 88520954929289) (lf 1144046255204073516) (lf 88520954929289) (lf 88520954929289)) (node (lf 5302198343) (lf 801722101559345172) (lf 5302198343) (lf 5302198343)) (lf 17114734831) (lf 927841584031383587)) (node (node (lf 22542605918217) (lf 9371954909019137376334) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 828753601907441700) (lf 62128917192783) (lf 62128917192783)) (lf 8523833451) (lf 100059182366736)) (node (node (lf 16040386703) (lf 1004399485335765034) (lf 16040386703) (lf 16040386703)) (node (lf 8120901705) (lf 140748628918310) (lf 8120901705) (lf 8120901705)) (lf 3506487) (lf 7822239225953552613400))) (node (node (node (lf 9961593097067841052682) (lf 8855337967672552390696) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 140200686117047) (lf 8707655911099364409352) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577798375) (lf 140753058463804) (lf 16577798375) (lf 16577798375)) (lf 139648916504592)) (node (node (lf 1310868) (lf 927841586850152502) (lf 1310868) (lf 1310868)) (node (lf 99135164195684672269221896) (lf 1071946882005975076) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129722695761) (lf 1144024269602144328)) (node (node (lf 128104984289447) (lf 116007604027400) (lf 128104984289447) (lf 128104984289447)) (node (lf 16175079633) (lf 7010555471708161441828) (lf 16175079633) (lf 16175079633)) (lf 1153061708849987774) (lf 900825483422728208)) (node (node (lf 11216124835161333661736) (lf 1062965522348212272) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1007699) (lf 8560226092389193351210) (lf 1007699) (lf 1007699)) (lf 3424585) (lf 9371900836136794882072)))) (node (node (node (node (lf 1597575) (lf 1080950779504066590) (lf 1597575) (lf 1597575)) (node (lf 7852040213) (lf 950373883335802942) (lf 7852040213) (lf 7852040213)) (node (lf 1585320401457348696) (lf 140749300006960) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309923)) (node (node (lf 5704458261) (lf 100063611633708) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028272) (lf 738678309348737038) (lf 175926223028272) (lf 175926223028272)) (lf 1080992018976014504) (lf 927848736225869854)) (node (node (lf 123708011454617) (lf 8855392024062220468288) (lf 123708011454617) (lf 123708011454617)) (node (lf 15906513099) (lf 101167016443954) (lf 15906513099) (lf 15906513099)) (lf 9445818464107210014928) (lf 900803493189845008)) (node (node (lf 1925291) (lf 116012436684880) (lf 1925291) (lf 1925291)) (node (lf 778263) (lf 1062939679261163556) (lf 778263) (lf 778263)) (lf 3440913) (lf 116556286296080))) (node (node (node (lf 13355786375) (lf 900806794946347038) (lf 13355786375) (lf 13355786375)) (node (lf 106115288719529) (lf 765699906710355976) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892515) (lf 104465953177660) (lf 1892515) (lf 1892515)) (lf 3473785)) (node (node (lf 12282159251) (lf 1008919572671741996) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 936826793187835918) (lf 1614019) (lf 1614019)) (lf 1957999) (lf 116559171977260)) (node (node (lf 125355601207458) (lf 954873080219074632) (lf 125355601207458) (lf 125355601207458)) (node (lf 100949364644900102929465358) (lf 936853186835775550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523800631) (lf 86869471903760)) (node (node (lf 12819243175) (lf 950367284521107492) (lf 12819243175) (lf 12819243175)) (node (lf 2023623) (lf 9003074047650059616292) (lf 2023623) (lf 2023623)) (lf 3211559) (lf 9371702677753190219800))) (node (node (node (lf 92369178402950) (lf 1144006672784916520) (lf 92369178402950) (lf 92369178402950)) (node (lf 173727132655660) (lf 6494001586253917896712) (lf 173727132655660) (lf 173727132655660)) (node (lf 16443613413) (lf 1062953972912341052) (lf 16443613413) (lf 16443613413)) (lf 13086588944)) (node (node (lf 119309428007061) (lf 7822284278442500816950) (lf 119309428007061) (lf 119309428007061)) (node (lf 13490512007) (lf 1098979474081218580) (lf 13490512007) (lf 13490512007)) (lf 140203773452495) (lf 1080971125167358006)) (node (node (lf 57727112241161) (lf 8855446078252865290324) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750363153) (lf 8707610890496253411364) (lf 53331750363153) (lf 53331750363153)) (lf 2097388) (lf 116553870049296)) (node (node (lf 1071961176328683662) (lf 140752455024682) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 14564368585) (lf 828759099868315690) (lf 14564368585) (lf 14564368585)) (lf 3375425) (lf 7379562404179991855128))) (node (node (node (lf 13892706439) (lf 927833890268758056) (lf 13892706439) (lf 13892706439)) (node (lf 1564855) (lf 882806691161735176) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 7674728344649111994430) (lf 1908841) (lf 1908841)) (lf 107212584615960)) (node (node (lf 10551960982613777399822) (lf 8855446061760190873654) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147973) (lf 101166211137574) (lf 128106595147973) (lf 128106595147973)) (lf 13577312605488510795824) (lf 1144027568137027662)) (node (node (lf 97318121808009) (lf 122606285078542) (lf 97318121808009) (lf 97318121808009)) (node (lf 1745107) (lf 8707655926492527198244) (lf 1745107) (lf 1745107)) (lf 17249067249) (lf 1080969471201902608)) (node (node (lf 16174817457) (lf 140752455073840) (lf 16174817457) (lf 16174817457)) (node (lf 1007643) (lf 8781713122063677227050) (lf 1007643) (lf 1007643)) (lf 3457359) (lf 1143997876692516888)))) (node (node (node (node (lf 2483101701) (lf 8855256897381701435422) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578646) (lf 1062965524495695952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345375905) (lf 8707746005082144538672) (lf 141302345375905) (lf 141302345375905)) (lf 3342697)) (node (node (lf 14295441557) (lf 954868679756480556) (lf 14295441557) (lf 14295441557)) (node (lf 106115691323553) (lf 828752500919402510) (lf 106115691323553) (lf 106115691323553)) (lf 15906726059) (lf 1080971123556745246)) (node (node (lf 352291) (lf 1008911877701107776) (lf 352291) (lf 352291)) (node (lf 1941707) (lf 104465953980478) (lf 1941707) (lf 1941707)) (lf 16443662515) (lf 1080947480969019408)) (node (node (lf 33538124898341) (lf 17181179987) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038938879508502) (lf 7674701308757696561188) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3408153) (lf 1144037459110920208))) (node (node (node (lf 1122313) (lf 8855392005370522796062) (lf 1122313) (lf 1122313)) (node (lf 105565532897448) (lf 936836692550746120) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990819) (lf 129754720993340) (lf 1990819) (lf 1990819)) (lf 3219847)) (node (node (lf 1253401) (lf 1008922871206674476) (lf 1253401) (lf 1253401)) (node (lf 46734143692805) (lf 1153051256509267982) (lf 46734143692805) (lf 46734143692805)) (lf 13503521126143666995278) (lf 8053424163)) (node (node (lf 11342766215) (lf 9371954905720602493000) (lf 11342766215) (lf 11342766215)) (node (lf 8191291231262545068174) (lf 1044949473497514064) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114783927) (lf 864783491727163408)) (node (node (lf 16040583345) (lf 1062965521542905892) (lf 16040583345) (lf 16040583345)) (node (lf 1777753) (lf 8560081975002093977638) (lf 1777753) (lf 1777753)) (lf 3195179) (lf 927825091356885016))) (node (node (node (lf 2885804043) (lf 7379562412976084877352) (lf 2885804043) (lf 2885804043)) (node (lf 69823350956063) (lf 765686707470549000) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443547813) (lf 1062957271447273532) (lf 16443547813) (lf 16443547813)) (lf 109964249595920)) (node (node (lf 119309428007049) (lf 9371810780636921724982) (lf 119309428007049) (lf 119309428007049)) (node (lf 1646665) (lf 792723705108496420) (lf 1646665) (lf 1646665)) (lf 9372026984762366017742) (lf 954868685058244672)) (node (node (lf 57727649128457) (lf 1144030862041350228) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448521) (lf 765702100633337892) (lf 14027448521) (lf 14027448521)) (lf 14093884496544902529118) (lf 139646432804880)) (node (node (lf 62125695672361) (lf 116010288382000) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564270233) (lf 1062950678538584106) (lf 14564270233) (lf 14564270233)) (lf 3522881) (lf 8265042148516679974936))) (node (node (node (lf 44531361898505) (lf 954855488033030184) (lf 44531361898505) (lf 44531361898505)) (node (lf 2089151) (lf 882780298319200264) (lf 2089151) (lf 2089151)) (node (lf 66527500509225) (lf 8707800059272789360708) (lf 66527500509225) (lf 66527500509225)) (lf 1080971123154092056)) (node (node (lf 999903581619609750) (lf 1144014369366933558) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 128107132035209) (lf 140748629737510) (lf 128107132035209) (lf 128107132035209)) (lf 132507192107217) (lf 1080987066810892384)) (node (node (lf 128104447385737) (lf 1071979316391034894) (lf 128104447385737) (lf 128104447385737)) (node (lf 1744981) (lf 9002812838871671652388) (lf 1744981) (lf 1744981)) (lf 17248952513) (lf 954873077803057168)) (node (node (lf 16308953267) (lf 116012436881488) (lf 16308953267) (lf 16308953267)) (node (lf 6510321749) (lf 936849889374634032) (lf 6510321749) (lf 6510321749)) (lf 3359063) (lf 7600815249972386922526)))) (node (node (node (node (lf 1105927) (lf 8265006123018195828766) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 140751650029648) (lf 135802102669491) (lf 135802102669491)) (node (lf 1153045214564843680) (lf 8707908134668730171440) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457393)) (node (node (lf 3691192343) (lf 1144019866924613676) (lf 3691192343) (lf 3691192343)) (node (lf 141300197695649) (lf 747675607495917582) (lf 141300197695649) (lf 141300197695649)) (lf 1941613) (lf 107213658357800)) (node (node (lf 1466531) (lf 1144019866925072448) (lf 1466531) (lf 1466531)) (node (lf 1941701) (lf 17181376672) (lf 1941701) (lf 1941701)) (lf 8121131093) (lf 86864371630096)) (node (node (lf 59926672416805) (lf 1004393987374891044) (lf 59926672416805) (lf 59926672416805)) (node (lf 2023641) (lf 8707745998485074772004) (lf 2023641) (lf 2023641)) (lf 3522841) (lf 711652306961285144))) (node (node (node (lf 40134926082057) (lf 819747494782402600) (lf 40134926082057) (lf 40134926082057)) (node (lf 105565532782744) (lf 6272631650169745866760) (lf 105565532782744) (lf 105565532782744)) (node (lf 7047258181) (lf 1098982775032021054) (lf 7047258181) (lf 7047258181)) (lf 3441023)) (node (node (lf 10330573011789929414664) (lf 1080987063388209196) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377215173) (lf 738671706776043540) (lf 125908377215173) (lf 125908377215173)) (lf 140203907735783) (lf 139651063988268)) (node (node (lf 15503646887) (lf 8855392031758801862734) (lf 15503646887) (lf 15503646887)) (node (lf 1712209) (lf 140753058922600) (lf 1712209) (lf 1712209)) (lf 1693419988264583256) (lf 1008898681950502928)) (node (node (lf 12819193999) (lf 1004399485067329574) (lf 12819193999) (lf 12819193999)) (node (lf 5973385241) (lf 140749837746214) (lf 5973385241) (lf 5973385241)) (lf 3309873) (lf 83570937135128))) (node (node (node (lf 17043571204103) (lf 8855301938875533361192) (lf 17043571204103) (lf 17043571204103)) (node (lf 12953575583) (lf 792708305234821128) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 1071971067906097212) (lf 7047274567) (lf 7047274567)) (lf 131952334995472)) (node (node (lf 7969822186296669536392) (lf 900819989085880374) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 44535120437257) (lf 855774099891798052) (lf 44535120437257) (lf 44535120437257)) (lf 62129856946225) (lf 927851485340483656)) (node (node (lf 92919941079177) (lf 1144046255204139120) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178595529) (lf 8781415881189735350308) (lf 132505178595529) (lf 132505178595529)) (lf 115457101795695841518534718) (lf 1008906378532012048)) (node (node (lf 35737416572945) (lf 950373882396278832) (lf 35737416572945) (lf 35737416572945)) (node (lf 1007709) (lf 1071950177185005610) (lf 1007709) (lf 1007709)) (lf 3293509) (lf 8855364980474223640600))) (node (node (node (lf 1225023082331250702) (lf 9371954888128416448552) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 140200551833759) (lf 140746615652360) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108608430249) (lf 8781713142954398154832) (lf 128108608430249) (lf 128108608430249)) (lf 1144021517937393688)) (node (node (lf 10805829785) (lf 8855337980866691924032) (lf 10805829785) (lf 10805829785)) (node (lf 8560226109437932765320) (lf 1062942981286101034) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 141303419363505) (lf 131954482544752)) (node (node (lf 128105521160329) (lf 116009483894820) (lf 128105521160329) (lf 128105521160329)) (node (lf 102762974726248130400632852) (lf 1044936279626416164) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3219847) (lf 1144024264971190288)) (node (node (lf 4094058517) (lf 116011630624828) (lf 4094058517) (lf 4094058517)) (node (lf 778271) (lf 140749837828144) (lf 778271) (lf 778271)) (lf 3318163) (lf 756691606870229022))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927828389891768350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4093943829) (lf 134154579509308) (lf 4093943829) (lf 4093943829)) (node (lf 1843297) (lf 1062946276330930224) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 945853788350218387) (lf 954863182198259756) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1441187619047702576) (lf 1153035862943596552) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1080992019110461608) (lf 878301993499017246)) (node (node (lf 12953329817) (lf 8855365002464456196160) (lf 12953329817) (lf 12953329817)) (node (lf 1695947) (lf 936845490254381104) (lf 1695947) (lf 1695947)) (lf 141303419314385) (lf 83565836697616)) (node (node (lf 8560118009301034107016) (lf 14161281084) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 729159) (lf 855774093315112996) (lf 729159) (lf 729159)) (lf 3326217) (lf 1144027563506122768))) (node (node (node (lf 9597689991) (lf 7822320294045380313118) (lf 9597689991) (lf 9597689991)) (node (lf 9076626847213796245654) (lf 639585917903945736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876163) (lf 101167015624754) (lf 1876163) (lf 1876163)) (lf 3408249)) (node (node (lf 10268893319) (lf 109959216431148) (lf 10268893319) (lf 10268893319)) (node (lf 1153027620231053472) (lf 7010555459613533536270) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 16175177957) (lf 105564055535660)) (node (node (lf 11275640994) (lf 9371873840927309676616) (lf 11275640994) (lf 11275640994)) (node (lf 61028331806735) (lf 129753110380604) (lf 61028331806735) (lf 61028331806735)) (lf 2023543) (lf 954849988058529808)) (node (node (lf 12819243179) (lf 122607895871524) (lf 12819243179) (lf 12819243179)) (node (lf 1827015) (lf 8707908128071660404772) (lf 1827015) (lf 1827015)) (lf 3522847) (lf 7379454317788934766616))) (node (node (node (lf 110511187370119) (lf 1008898681950535720) (lf 110511187370119) (lf 110511187370119)) (node (lf 1458346) (lf 8560027915313891016712) (lf 1458346) (lf 1458346)) (node (lf 16443580645) (lf 140753059119208) (lf 16443580645) (lf 16443580645)) (lf 107212584452112)) (node (node (lf 101715094462601) (lf 139646433427500) (lf 101715094462601) (lf 101715094462601)) (node (lf 98531217785703672605851654) (lf 9002812830075578630164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194319) (lf 927841584031490102)) (node (node (lf 57727112241189) (lf 1080977168320561230) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 747687702123823140) (lf 53331750412305) (lf 53331750412305)) (lf 17248985325) (lf 105557411594256)) (node (node (lf 16040583311) (lf 116010826154026) (lf 16040583311) (lf 16040583311)) (node (lf 5973286937) (lf 7674701309857208188966) (lf 5973286937) (lf 5973286937)) (lf 3195197) (lf 8855256894083166552088))) (node (node (node (lf 9961593097067841052678) (lf 900812292504485928) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12953575583) (lf 1153018270757289992) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 1071986461069115452) (lf 15638257863) (lf 15638257863)) (lf 139651063988240)) (node (node (lf 1302559) (lf 8855392018564662329398) (lf 1302559) (lf 1302559)) (node (lf 99135754527523827993837576) (lf 1098968479770247204) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 62129722695729) (lf 954876383787122766)) (node (node (lf 101716168335497) (lf 122604673794056) (lf 101716168335497) (lf 101716168335497)) (node (lf 132506252353737) (lf 7231916400593078714404) (lf 132506252353737) (lf 132506252353737)) (lf 1153061708313116862) (lf 927847081589604368)) (node (node (lf 11216124826914660876304) (lf 1062972119417978928) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 679963) (lf 8707800044979138199594) (lf 679963) (lf 679963)) (lf 3457353) (lf 8855446045267516456984)))) (node (node (node (node (lf 1597587) (lf 86869472018462) (lf 1597587) (lf 1597587)) (node (lf 1387172460931465252) (lf 1004417078864248894) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1585320401457348688) (lf 8707718983484380266544) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178857)) (node (node (lf 10268876947) (lf 1144014369366392876) (lf 10268876947) (lf 10268876947)) (node (lf 175926223011888) (lf 87970460172302) (lf 175926223011888) (lf 175926223011888)) (lf 7449960491) (lf 954852741804097566)) (node (node (lf 1008911880453079192) (lf 954868682172563520) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1712331) (lf 97867272781874) (lf 1712331) (lf 1712331)) (lf 8892402629997261095088) (lf 927825091356721168)) (node (node (lf 26941055131685) (lf 122609506451536) (lf 26941055131685) (lf 26941055131685)) (node (lf 974919) (lf 1071946878650122276) (lf 974919) (lf 974919)) (lf 3457297) (lf 1144030862041055248))) (node (node (node (lf 10134610055) (lf 9371846796239801221150) (lf 10134610055) (lf 10134610055)) (node (lf 106115288719513) (lf 792721504474628104) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990891) (lf 107764488110140) (lf 1990891) (lf 1990891)) (lf 3506553)) (node (node (lf 10671546503) (lf 1080977167783411756) (lf 10671546503) (lf 10671546503)) (node (lf 1630403) (lf 1062927584633257998) (lf 1630403) (lf 1630403)) (lf 69826572574799) (lf 116561319460908)) (node (node (lf 15302172834) (lf 9371900862525073948744) (lf 15302172834) (lf 15302172834)) (node (lf 100949364644900102929432590) (lf 140750240350270) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114783987) (lf 1144001175226662928)) (node (node (lf 11879637135) (lf 950373881590972452) (lf 11879637135) (lf 11879637135)) (node (lf 1630359) (lf 1153051257985663012) (lf 1630359) (lf 1630359)) (lf 3309863) (lf 819738698689380376))) (node (node (node (lf 109961364447366) (lf 7600878305864728363048) (lf 109961364447366) (lf 109961364447366)) (node (lf 1564735) (lf 747672308961034248) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 140750239547452) (lf 15906676933) (lf 15906676933)) (lf 105564055535632)) (node (node (lf 101715631349897) (lf 8265006136212335362102) (lf 101715631349897) (lf 101715631349897)) (node (lf 15503843527) (lf 1062930883168141332) (lf 15503843527) (lf 15503843527)) (lf 17114718439) (lf 107214598504502)) (node (node (lf 26940786647049) (lf 9371954912317672259668) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843385361) (lf 1153012775078117412) (lf 62127843385361) (lf 62127843385361)) (lf 1999084) (lf 123151745122320)) (node (node (lf 1450033) (lf 950357389721616432) (lf 1450033) (lf 1450033)) (node (lf 14564368537) (lf 792726996932493354) (lf 14564368537) (lf 14564368537)) (lf 3408193) (lf 8855301930079440338968))) (node (node (node (lf 13892837519) (lf 9371873823335123632168) (lf 13892837519) (lf 13892837519)) (node (lf 12819292319) (lf 936849886690279432) (lf 12819292319) (lf 12819292319)) (node (lf 66528037642313) (lf 8560226103384309628990) (lf 66528037642313) (lf 66528037642313)) (lf 900827138058944536)) (node (node (lf 10551960982613777367054) (lf 9371954895824997842998) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 110514274869385) (lf 91270203015206) (lf 110514274869385) (lf 110514274869385)) (lf 13577312605488242360368) (lf 1080980471888609364)) (node (node (lf 128104984289445) (lf 950356287928270862) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728707) (lf 1153018272636338212) (lf 1728707) (lf 1728707)) (lf 17249067233) (lf 105561169854480)) (node (node (lf 131954281685160) (lf 14161477692) (lf 131954281685160) (lf 131954281685160)) (node (lf 1827019) (lf 1153051258388316202) (lf 1827019) (lf 1827019)) (lf 3539279) (lf 756691601769955358)))) (node (node (node (node (lf 4630585349) (lf 7379562407478526738462) (lf 4630585349) (lf 4630585349)) (node (lf 11437512780695877238806) (lf 1071979320820219984) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1153045214564909264) (lf 8560226095687728234544) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211631)) (node (node (lf 116558434312338) (lf 1008911876090232876) (lf 116558434312338) (lf 116558434312338)) (node (lf 141300197744801) (lf 738668408241160206) (lf 141300197744801) (lf 141300197744801)) (lf 16040943819) (lf 107212987891742)) (node (node (lf 1351843) (lf 9371954901322555981888) (lf 1351843) (lf 1351843)) (node (lf 15906513093) (lf 127555698163816) (lf 15906513093) (lf 15906513093)) (lf 1108019665060905138) (lf 83570936971280)) (node (node (lf 59926403964965) (lf 17181597856) (lf 59926403964965) (lf 59926403964965)) (node (lf 1777875) (lf 8707718976887310499876) (lf 1777875) (lf 1777875)) (lf 3424537) (lf 131949449314320))) (node (node (node (lf 22541666230281) (lf 8855446048566051340318) (lf 22541666230281) (lf 22541666230281)) (node (lf 105565532897432) (lf 1062937482117349384) (lf 105565532897432) (lf 105565532897432)) (node (lf 8929278100447367282850) (lf 134152767569980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3416479)) (node (node (lf 1261021641035644936) (lf 1080980466318344236) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11953940559313576148996) (lf 101165808386068) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 140203907735787) (lf 10939727916)) (node (node (lf 15503532199) (lf 1080973869785677896) (lf 15503532199) (lf 15503532199)) (node (lf 8781650092566125297806) (lf 1062963872007028816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577781943) (lf 900812289282998288)) (node (node (lf 16040468623) (lf 1062972118612672548) (lf 16040468623) (lf 16040468623)) (node (lf 6510288981) (lf 8707655927592038826022) (lf 6510288981) (lf 6510288981)) (lf 3391789) (lf 954846689523761176))) (node (node (node (lf 1171471) (lf 7600923341861002149928) (lf 1171471) (lf 1171471)) (node (lf 69823216672799) (lf 7674611221371986198536) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369543845) (lf 140750642249788) (lf 15369543845) (lf 15369543845)) (lf 116559171977232)) (node (node (lf 6789122479188201341064) (lf 7600959378354602573878) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 57729796874311) (lf 801730904363253796) (lf 57729796874311) (lf 57729796874311)) (lf 1974385) (lf 1008913531800387648)) (node (node (lf 10920940892388331913224) (lf 1080987063925211232) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 15101206735) (lf 7674611236765148987428) (lf 15101206735) (lf 15101206735)) (lf 14093884496544902398014) (lf 864791188308672528)) (node (node (lf 35737416605713) (lf 122607358148656) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008925627771322520) (lf 936842186350624810) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3547567) (lf 8855337958876459368472))) (node (node (node (lf 44533509398543) (lf 9371900844932887904296) (lf 44533509398543) (lf 44533509398543)) (node (lf 17114325151) (lf 936823494652952584) (lf 17114325151) (lf 17114325151)) (node (lf 108807456308923179341512744) (lf 1153051260133146692) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 89620399194136)) (node (node (lf 999903581619609742) (lf 7600959383852160712768) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128107668906121) (lf 792727003643379754) (lf 128107668906121) (lf 128107668906121)) (lf 132507192107185) (lf 1080987068958376032)) (node (node (lf 101716705222793) (lf 950349691261059092) (lf 101716705222793) (lf 101716705222793)) (node (lf 64327135043605) (lf 101166076100644) (lf 64327135043605) (lf 64327135043605)) (lf 17248821441) (lf 1008916274136809488)) (node (node (lf 16308920467) (lf 127558315606120) (lf 16308920467) (lf 16308920467)) (node (lf 794719) (lf 1044936280431722544) (lf 794719) (lf 794719)) (lf 3424599) (lf 7822176178857304195102)))) (node (node (node (node (lf 1006706695) (lf 8855301933377975222302) (lf 1006706695) (lf 1006706695)) (node (lf 105015777091735) (lf 140752455336016) (lf 105015777091735) (lf 105015777091735)) (node (lf 106994141370981130044981282) (lf 8781695110963702595632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3482023)) (node (node (lf 2080563219) (lf 927851479636181036) (lf 2080563219) (lf 2080563219)) (node (lf 141300197630113) (lf 765690006005432334) (lf 141300197630113) (lf 141300197630113)) (lf 16175177963) (lf 900812289282998307)) (node (node (lf 1351717) (lf 7822347338732888768584) (lf 1351717) (lf 1351717)) (node (lf 129756332376260) (lf 104464342564924) (lf 129756332376260) (lf 129756332376260)) (lf 7852564565) (lf 819741997224149008)) (node (node (lf 59927477755949) (lf 950352990869733412) (lf 59927477755949) (lf 59927477755949)) (node (lf 1777815) (lf 1153029267752779812) (lf 1777815) (lf 1777815)) (lf 3359007) (lf 7379409281792660979736))) (node (node (node (lf 79790579942186610048679940) (lf 864783491727196200) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819259563) (lf 6493992579054663139336) (lf 12819259563) (lf 12819259563)) (node (lf 7047258149) (lf 140750240546878) (lf 7047258149) (lf 7047258149)) (lf 3473791)) (node (node (lf 1261056275853262856) (lf 123153356161068) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15369674949) (lf 9002749779680795328532) (lf 15369674949) (lf 15369674949)) (lf 132507192058063) (lf 864791194952532022)) (node (node (lf 127005875298439) (lf 954876378753957966) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750412361) (lf 140753327358060) (lf 53331750412361) (lf 53331750412361)) (lf 13872496543863466164312) (lf 1080956277062172688)) (node (node (lf 16040583339) (lf 122607895887910) (lf 16040583339) (lf 16040583339)) (node (lf 6510288969) (lf 936839987327369254) (lf 6510288969) (lf 6510288969)) (lf 3391797) (lf 1143997876691894296))) (node (node (node (lf 43431850270727) (lf 864783495485456424) (lf 43431850270727) (lf 43431850270727)) (node (lf 17114341567) (lf 7231916385199915925512) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 140751447654460) (lf 7047274535) (lf 7047274535)) (lf 131954482479120)) (node (node (lf 7969822190145161576584) (lf 9371846809433940754486) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 57729259970569) (lf 882795697656070180) (lf 57729259970569) (lf 57729259970569)) (lf 62129856913489) (lf 1008916278633300040)) (node (node (lf 128104447402149) (lf 1004392885984198664) (lf 128104447402149) (lf 128104447402149)) (node (lf 132506252353743) (lf 1153014974101405732) (lf 132506252353743) (lf 132506252353743)) (lf 141304358953199) (lf 1080963973643681808)) (node (node (lf 62126769446953) (lf 1004417077924724784) (lf 62126769446953) (lf 62126769446953)) (node (lf 761883) (lf 140748897353770) (lf 761883) (lf 761883)) (lf 3342661) (lf 927825094175735832))) (node (node (node (lf 10035389090457605750792) (lf 1144006672785539112) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 17114325151) (lf 7674701293364533772296) (lf 17114325151) (lf 17114325151)) (node (lf 132506789388489) (lf 8781713156148537688168) (lf 132506789388489) (lf 132506789388489)) (lf 878294296917508126)) (node (node (lf 12953329823) (lf 900825486644019264) (lf 12953329823) (lf 12953329823)) (node (lf 8560262138234951729288) (lf 101166882226224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057856689) (lf 1144046257687216240)) (node (node (lf 6789194545579406164104) (lf 122606553661476) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1098997070630109380) (lf 1062950678135930916) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293443) (lf 954876376337989648)) (node (node (lf 7852236851) (lf 116012436029500) (lf 7852236851) (lf 7852236851)) (node (lf 1843423) (lf 855780690384879664) (lf 1843423) (lf 1843423)) (lf 3375457) (lf 9371702681051725103134))))) (node (node (node (node (node (lf 1204359) (lf 954849988058644510) (lf 1204359) (lf 1204359)) (node (lf 7852236837) (lf 17181597756) (lf 7852236837) (lf 7852236837)) (node (lf 12986944728738600517712) (lf 1071953475719888944) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795)) (node (node (lf 1220629) (lf 1008906378532012076) (lf 1220629) (lf 1220629)) (node (lf 175926223028284) (lf 1153049057083326472) (lf 175926223028284) (lf 175926223028284)) (lf 1049465172316979368) (lf 900809546275553310)) (node (node (lf 15100813465) (lf 927847084408291392) (lf 15100813465) (lf 15100813465)) (node (lf 1925323) (lf 1044931881311469616) (lf 1925323) (lf 1925323)) (lf 141303419314353) (lf 819738698689216528)) (node (node (lf 1400875) (lf 14966587452) (lf 1400875) (lf 1400875)) (node (lf 974937) (lf 936838887815741476) (lf 974937) (lf 974937)) (lf 3293455) (lf 1008922871206674448))) (node (node (node (lf 10134560903) (lf 8265042151815214858270) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651826838) (lf 7674512142180183867400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 1098979476094484530) (lf 1990887) (lf 1990887)) (lf 3424633)) (node (node (lf 12282175639) (lf 1144024264971190316) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 8707655914397899292686) (lf 565315) (lf 565315)) (lf 1974509) (lf 105557613084716)) (node (node (lf 125355601207458) (lf 8265096218100487585864) (lf 125355601207458) (lf 125355601207458)) (node (lf 100949364644900102929465414) (lf 134151156957244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523817079) (lf 1008893184392282128)) (node (node (lf 11879669903) (lf 116009483075620) (lf 11879669903) (lf 11879669903)) (node (lf 2023647) (lf 1153049058962374692) (lf 2023647) (lf 2023647)) (lf 3195173) (lf 8855193843688383250456))) (node (node (node (lf 110512261111943) (lf 1080956277062205480) (lf 110512261111943) (lf 110512261111943)) (node (lf 12752142506) (lf 8707601867903835865096) (lf 12752142506) (lf 12752142506)) (node (lf 15638241477) (lf 1099008063799459948) (lf 15638241477) (lf 15638241477)) (lf 107212987154448)) (node (node (lf 101715631349909) (lf 7379562420672666271798) (lf 101715631349909) (lf 101715631349909)) (node (lf 13893181639) (lf 101165002358804) (lf 13893181639) (lf 13893181639)) (lf 140203773485263) (lf 927848737836482614)) (node (node (lf 26940786663433) (lf 9372026966613175435342) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434513) (lf 7674593222366639472676) (lf 62127843434513) (lf 62127843434513)) (lf 17181868268) (lf 109955994976272)) (node (node (lf 1071953479747289230) (lf 122606955495466) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8120901657) (lf 8560226090190170095654) (lf 8120901657) (lf 8120901657)) (lf 3326269) (lf 819738703118647320))) (node (node (node (lf 10671480967) (lf 9371846801737359360040) (lf 10671480967) (lf 10671480967)) (node (lf 17114341567) (lf 7674647250169005228040) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 1099008059235991612) (lf 15638257831) (lf 15638257831)) (lf 878288798956634136)) (node (node (lf 10551960965571011592206) (lf 954863184614424630) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485877768) (lf 140748495519780) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129722499121) (lf 1008919579315667022)) (node (node (lf 128105521160359) (lf 1044957718224109576) (lf 128105521160359) (lf 128105521160359)) (node (lf 1080987069898670280) (lf 7674638258362913259556) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 9445881518900173848766) (lf 954868679756480528)) (node (node (lf 12953460905) (lf 1098994319367241776) (lf 12953460905) (lf 12953460905)) (node (lf 1007691) (lf 1153035865225297962) (lf 1007691) (lf 1007691)) (lf 3359055) (lf 1080947481506611224)))) (node (node (node (node (lf 106663500726406) (lf 1144001175226777630) (lf 106663500726406) (lf 106663500726406)) (node (lf 1387172460931465236) (lf 950373883738456132) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1585320401457315920) (lf 7674728336952530599984) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211625)) (node (node (lf 117108257235091) (lf 900825483422728236) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691389089) (lf 1062937482520002574) (lf 106115691389089) (lf 106115691389089)) (lf 16040960235) (lf 954870333990141982)) (node (node (lf 303139) (lf 9371900858127027437632) (lf 303139) (lf 303139)) (node (lf 15906463941) (lf 1098976176351641650) (lf 15906463941) (lf 15906463941)) (lf 9445818464107209818288) (lf 954846689523597328)) (node (node (lf 33538393350187) (lf 129757338665068) (lf 33538393350187) (lf 33538393350187)) (node (lf 581655) (lf 1098968476816998436) (lf 581655) (lf 581655)) (lf 3522833) (lf 1080987063388209168))) (node (node (node (lf 13355835527) (lf 7822347315643144585246) (lf 13355835527) (lf 13355835527)) (node (lf 101717107875993) (lf 87970057519112) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925315) (lf 114361557975100) (lf 1925315) (lf 1925315)) (lf 3539321)) (node (node (lf 12282224791) (lf 113257751363628) (lf 12282224791) (lf 12282224791)) (node (lf 1663171) (lf 1071934784022216718) (lf 1663171) (lf 1663171)) (lf 69826438324303) (lf 123156241842220)) (node (node (lf 10847144904496058220550) (lf 8855446071655795523656) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100949364644899552838074382) (lf 1062957274937262148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577880247) (lf 92361929850896)) (node (node (lf 16040468647) (lf 1004417077119418404) (lf 16040468647) (lf 16040468647)) (node (lf 2023575) (lf 828759099599880230) (lf 2023575) (lf 2023575)) (lf 3326247) (lf 864774695634173976))) (node (node (node (lf 109962438189190) (lf 8264961092519480180776) (lf 109962438189190) (lf 109962438189190)) (node (lf 35738356211743) (lf 8560036922513145774088) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676901) (lf 936856480001851452) (lf 15906676901) (lf 15906676901)) (lf 107215269134352)) (node (node (lf 119307817394313) (lf 8855301946572114755638) (lf 119307817394313) (lf 119307817394313)) (node (lf 13893165191) (lf 1098959680723976212) (lf 13893165191) (lf 13893165191)) (lf 16040911055) (lf 900825489529700416)) (node (node (lf 57727649128485) (lf 1080980466855444564) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192721) (lf 6494019616045590200356) (lf 62128917192721) (lf 62128917192721)) (lf 17181868268) (lf 131948911886352)) (node (node (lf 35737416605737) (lf 116010826203184) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272265) (lf 8707655929791062081578) (lf 15101272265) (lf 15101272265)) (lf 3440961) (lf 864774699392434200))) (node (node (node (lf 113260302033030) (lf 8265096200508301541416) (lf 113260302033030) (lf 113260302033030)) (node (lf 17114325175) (lf 1044936277747367944) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642281) (lf 8707800055974254477374) (lf 66528037642281) (lf 66528037642281)) (lf 927848735823216664)) (node (node (lf 86441664369572064459407374) (lf 1080963974181027894) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107668906181) (lf 855775199403425830) (lf 128107668906181) (lf 128107668906181)) (lf 13577312604388730732592) (lf 116561319755860)) (node (node (lf 101716168319113) (lf 116010825924622) (lf 101716168319113) (lf 101716168319113)) (node (lf 1990867) (lf 828760198977306660) (lf 1990867) (lf 1990867)) (lf 17249067201) (lf 1144019866924613648)) (node (node (lf 1466419) (lf 14966784060) (lf 1466419) (lf 1466419)) (node (lf 1728715) (lf 101166881407024) (lf 1728715) (lf 1728715)) (lf 3244369) (lf 7084306415907579953182)))) (node (node (node (node (lf 4630683653) (lf 7600923336363444011038) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091763) (lf 1098994321514725456) (lf 105015777091763) (lf 105015777091763)) (node (lf 1013431976446263456) (lf 8707800048277673082928) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375473)) (node (node (lf 1237015) (lf 1080969471201902636) (lf 1237015) (lf 1237015)) (node (lf 106115288670369) (lf 8707601871202370748430) (lf 106115288670369) (lf 106115288670369)) (lf 16040943787) (lf 1144021518340046878)) (node (node (lf 1368227) (lf 1080969471739166784) (lf 1368227) (lf 1368227)) (node (lf 1712325) (lf 129754721419372) (lf 1712325) (lf 1712325)) (lf 2007157) (lf 1143997876691730448)) (node (node (lf 59927477723179) (lf 17181179999) (lf 59927477723179) (lf 59927477723179)) (node (lf 1827033) (lf 7674728330355460833316) (lf 1827033) (lf 1827033)) (lf 3473689) (lf 1144046255204073488))) (node (node (node (lf 40133852274697) (lf 1080950780041494558) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717040758936) (lf 140748226887688) (lf 101717040758936) (lf 101717040758936)) (node (lf 1876069) (lf 17181376572) (lf 1876069) (lf 1876069)) (lf 3359103)) (node (node (lf 10330573011789929414664) (lf 116556286296108) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14295834821) (lf 6567779561946705330196) (lf 14295834821) (lf 14295834821)) (lf 132507192090831) (lf 13087211564)) (node (node (lf 100616656707719) (lf 9372026963314640552008) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125265038) (lf 140751448309840) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13872496543863466164312) (lf 927833887449874448)) (node (node (lf 11476983951) (lf 140751649669156) (lf 11476983951) (lf 11476983951)) (node (lf 5973385289) (lf 101166210318374) (lf 5973385289) (lf 5973385289)) (lf 3178801) (lf 1008889885857513496))) (node (node (node (lf 17043571204107) (lf 7822284270745919422504) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953575607) (lf 8707628889501600137224) (lf 12953575607) (lf 12953575607)) (node (lf 9003074085041038983332) (lf 1044949469739221052) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 116561319460880)) (node (node (lf 7969714099905612644488) (lf 8265042165009354391606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 57729259986953) (lf 101166076919844) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946281) (lf 1080969474624847936)) (node (node (lf 97318121824421) (lf 9372026976508780085344) (lf 97318121824421) (lf 97318121824421)) (node (lf 16174948559) (lf 8560054952304818077732) (lf 16174948559) (lf 16174948559)) (lf 14093884496544365527102) (lf 900819985864507408)) (node (node (lf 62126769446957) (lf 950367285326413872) (lf 62126769446957) (lf 62126769446957)) (node (lf 761939) (lf 1044928579018129450) (lf 761939) (lf 761939)) (lf 3195205) (lf 900803496411463704))) (node (node (node (lf 44533509398537) (lf 8855446054063609479208) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819292319) (lf 1044909887320457224) (lf 12819292319) (lf 12819292319)) (node (lf 132506789404873) (lf 8707908152260916215888) (lf 132506789404873) (lf 132506789404873)) (lf 107212585238552)) (node (node (lf 8191210140627843072142) (lf 7822320312737077985344) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769540) (lf 101166479573034) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 141303419363561) (lf 123158389522528)) (node (node (lf 128105521225897) (lf 950356288330924052) (lf 128105521225897) (lf 128105521225897)) (node (lf 102762974726248130400632900) (lf 855785095276511268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1157564758318907584) (lf 1080973869248479248)) (node (node (lf 1089971177395601554) (lf 129756533555308) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778319) (lf 1062950678941237296) (lf 778319) (lf 778319)) (lf 3490135) (lf 8264898036627138740254)))) (node (node (node (node (lf 2617319431) (lf 864777997927317534) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 140753327874156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 1153049059767681072) (lf 1892581) (lf 1892581)) (lf 3506545)) (node (node (lf 3691241495) (lf 954873077803057196) (lf 3691241495) (lf 3691241495)) (node (lf 869299194036617376) (lf 8707628892800135020558) (lf 869299194036617376) (lf 869299194036617376)) (lf 16175177963) (lf 900812295390167080)) (node (node (lf 3020234789) (lf 8265069196502723313736) (lf 3020234789) (lf 3020234789)) (node (lf 1695823) (lf 107762877497404) (lf 1695823) (lf 1695823)) (lf 16443662549) (lf 864777994168942608)) (node (node (lf 59927477723173) (lf 1004396186398179364) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728711) (lf 8560226089090658467876) (lf 1728711) (lf 1728711)) (lf 3440927) (lf 8855148807692109463576))) (node (node (node (lf 79791760605864921497911300) (lf 900812289283031080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12752142506) (lf 738665109706276872) (lf 12752142506) (lf 12752142506)) (node (lf 7315693637) (lf 1044949475108126800) (lf 7315693637) (lf 7315693637)) (lf 3506559)) (node (node (lf 1261056275853246472) (lf 1144037459110920236) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1026937276696404162) (lf 6494001592850987663380) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16175194343) (lf 878307492667850806)) (node (node (lf 1384489) (lf 9371900865823608832078) (lf 1384489) (lf 1384489)) (node (lf 62127843434569) (lf 6272640672762163413028) (lf 62127843434569) (lf 62127843434569)) (lf 1693419988264484952) (lf 92367030124560)) (node (node (lf 16040419471) (lf 1044957720237375526) (lf 16040419471) (lf 16040419471)) (node (lf 8120967257) (lf 1044926379994873894) (lf 8120967257) (lf 8120967257)) (lf 3359031) (lf 7379517368183718068248))) (node (node (node (lf 43432789811215) (lf 7600959370658021179432) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953575607) (lf 7674638242969750470664) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 1062977062656868412) (lf 7449927719) (lf 7449927719)) (lf 10939727888)) (node (node (lf 7969822190145161560200) (lf 7822347328837284118582) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57729796874249) (lf 936838893184614436) (lf 57729796874249) (lf 57729796874249)) (lf 62129856913457) (lf 1080973874818842696)) (node (node (lf 101716705222823) (lf 1004393985495842824) (lf 101716705222823) (lf 101716705222823)) (node (lf 15101206729) (lf 828759099465662500) (lf 15101206729) (lf 15101206729)) (lf 141304358887615) (lf 100063611633680)) (node (node (lf 62125695639569) (lf 1044951123838697520) (lf 62125695639569) (lf 62125695639569)) (node (lf 1007711) (lf 7674701312056231444522) (lf 1007711) (lf 1007711)) (lf 3342663) (lf 8855392002071987912728))) (node (node (node (lf 1225023082331250696) (lf 864791188308672556) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1581121) (lf 8560226073697495678984) (lf 1581121) (lf 1581121)) (node (lf 128108474212521) (lf 1153051262549065832) (lf 128108474212521) (lf 128108474212521)) (lf 89620801224734)) (node (node (lf 15100813471) (lf 9371846814931498893376) (lf 15100813471) (lf 15100813471)) (node (lf 8560262142083443769480) (lf 96767761154096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 141303419347153) (lf 139651063988344)) (node (node (lf 8560118009301034123428) (lf 116010289201200) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 972894631594852500) (lf 1071957877390688292) (lf 972894631594852500) (lf 972894631594852500)) (lf 3547567) (lf 1008919572671741968)) (node (node (lf 3422855189) (lf 122609505796156) (lf 3422855189) (lf 3422855189)) (node (lf 1827023) (lf 882802288551755824) (lf 1827023) (lf 1827023)) (lf 3408225) (lf 819741997224263710))))))
set_option maxRecDepth 524288 in
private def p24993 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc41e883b01f61fb4127884907ea0efc04f8d35051607844238b0b0ad6212c6ae8d698c72167431b8c851acf0fac67e4d5d90920efc41d85290c4617f429d8c870a2e210c1c0c36b01260f341c04d2d8a2e14ea585c1250e5e20f441d80fb0fda093c42483f5077e027c69a828b03c2341c42345a787fa0d941e78414824b049411c8b1b0b4e15c46ae45a7908a20ec41e85a70fda212409287a1078e093c1fd809f01c634b40438639017216742ca8c850c520f74300840a94bf09cc120412590921a640718cff108604941198ad70a362c440fc8b1914be2c2a6b2c6230bfa14fc274840e9ac7212467f80e3108635860438d5f87e6146c5ef4d5d8e5e20f442381ed03c22bf22d3c83d1a5608e46ae85a71095357641d825104e22c4a2e9c5d50ba518f631e85eb8c3a17aa6adc0370179356641e872f080609c461e82511096159468c84c317f707b45fd45a7907a100c13a8d530b4e03d41d782391a5206d43978d1915f9025e42485291a7e096c04b8d57848207bc1094d558aea10626a9c40304ea03ca6a8c56d0831353e1e18d4d88da14fa6a5c3fd01fe33e26a4c257053d101e1de8349080d351e1b783f099f709ac120824303e633ea6a2c38d05cd350e1b184149a7f100c69f4d41877a0d2c2044d3f84b603ca68ac5cb0ba218e4303859d0c0a34540744cf599ea026430480e90b4b17542d245c18c52170269ec0b91a77180469cc6290b2918c631880e89a6f084c13881ef048134d62e585d10c72181c2ce860501d234ce1ee840a9a6307f4697c6390b7e084a678c25119e234122d4c5a90c6d34b62c88d030171323620180a304e23232695c40304e2169a28ac36f0a2934a620082750ad1349e1b583809a4b0adc1be4d238702021c05c4d2186d60df268fc6070c0912ee20084ba9a3b326405c4d1b880209f42b14d1983c2130c4234d17895613b268ac3890815344e200805f108209cc26885689a23132426684349a1f0da467bc08b06f512ee2618560896b12d425d843484c3100c1308cf69a1b041c0714ab187760da45584d0b990e0a1c2f8c6050c0e17422c9c3690776026404580b90b22164c31c86350b3a17c407483dd06f5342631c86369a0f129c2a54d0587f214ac12885549a07021c0714d018bfa321a67fc09301c533f61fc852b04aa155267dc18b086933e61368cf7815e03ca67ac3c1081533ce2aa8cf18c6e18e42e58286960309ac0f08b0099df02340074cd187fa10625e2c36907e62f12635ccad06f52f160458bc497bf0da41da8bc586f632b46434ab186f602e42f886350b2529f623085608b47181c2d1469f8a761a7630286070c5918c614385b98b3a16a631c85ca8b4f028c07941c387fa3342095c3cb06fd04a615b837e82470f1c05e410f887a13540878a7d0252004c09185a70c6616e4307847508ba11645e28c71038607940388ab0825329f4235812b05a60bec66b8b93021e004c0c68bdf023204a2095c12b18d6335c5c9819b063631ba095c01505ba1a7434f812982562f7c0948b9303323122094c1cd08d604a4227850d037206fc5e28ab1003e33140388581807e16a43188580825706340c88b93025631ba676c5330ac5331e31684878c0e1662223c44509090bae22382eb090d28ce0968a33198d33ae08d851303ed176e2fd85da99ab0c4c1f84cd386220fc2541c463086929b6165800e94cf0f2c1d84a5f8a2632022bcc5790009166e18783f08aff15fc2cd4a27889e1712017c02f0761171608a81268af718c42d4412b889e04aa096c12d19b1108e08a8453025504b62118a67022a04b42298a8303fa29d2211ccd314be04540968449089e29fc54084e5084615ec0ce8a748af704fc0f185b90af617141258a74884733545138115025a108c6408cd314be29d41408a6d042e29f2248c49107e116de2d486310b6d04f621a800f027a10d4007853519d302c41134cd599ce33522d9c6330b65339e2298ce5822a04b2671c2ab08aa0afa670c1150892049a519c0e11465334e08a8cd299bf0e741134cdd800e0b2c04a83d305fd18861e583808bb318842ec4cdb82d2336608a812499af045422a812899ab2a0c1048a7499a704940b48a6c99a30f2420b4ccf8c721672226c44d0a8d33361c9859f0c5217d2665c5130a45332610b8234998f290c53a8205144d331600f845d025d11c642484711149330e0c1817d0892120a660c5270a7e32fe1458cbd8c4e18a42e74cbb87fa10442b047f98ff21fc4415846f105132e6315861d0bc932de0058451057d1fe665b87fb08da1fe265bc47108e620da245c5050913122c20f8488996b05240a08a44994f0ff41aa830506650bbe1ff8ca685d70bbc17583b0988732d427484e7188532d65fa84e317ed0c0624a84d285f70c041cc82fa9967045422a812c892b12541f84cb187a6036a657c3d301b932b62ff8cab8c6a17c21c5c39107161552654c3ff058e0c141a98332994f0b1c19b4ca587fa0d7c20a4ca3860a0c72650c4010a6615a464fc1bf048532761fd83c7013203b464dc0bd1933167431c8590992f15542d180df8c0e18fa06ac0df073a035264ac0a901f1324e2228482992312842548434991f0f1c29d4c8d81f603ca645c24f1909322626e84d918bd321e1fa83b507e6102a642c09f01d1320e1fa834f0782103a640c08303ed) (q (ReplayFast.packedGroup 6 0x1fb2692c035017932161fd8255190934662008d7c99e7149429483b1014e21fa64bc0d501ae029c11946318a7e12b42eac6310c55163e2ea858e817f025c02880bf14c9179e31c85e6972707740ed874e817f00d401c87b0816b02fc1c480b48b4f15c42d347ed88021fb2580c0b9109734e42e7484986d63492094c36b0251211e23983c300720b0c1a082e6908b182441fc5d3051920f612882868fdb15ac26185648c6313b430dc61d0c350aee15d837c8b7f16fc31c86218b960a2a087c3fb0c61025e04b810f109618843d0c3fd04de15b4676472f84de3284699410f8c422c04084810e8b3b0fe464b4365878e3612087c849107a149c1fc86211602025c07f81070fda1cbc3d08253078e02642ce86390b96188c2c8828b0a7e048c0f0846b006600dc03b8847107e09ac1b282fb021e335c5c9484397e214ea34cc3f919e5188634c80970c42212c131c2631af51886424852716021a6439781050f4203f43f68099108a361c4218621108e15cc68c462186d6211442483bf1906181430086070c5218b42ca853f0a7602e42368517010e188441f4d198d322c0408287a110921cbc29388451a0e34644238627190618a43004d33880602bc07c4d19908a21241df8d139ae614ea506c57303d60a824f8c30507e125b6047800e9083015403c4699812e1a646998533080215a412188451602210411d81b9044e02bc0864841812e1004676856b108e14cc2b484ab109220f41df83f5160203ec39781ed0fda0d3c68c8d13081e17f42688ca10c7221044b685e706561a6e18183f08d33212442585271a66211441e83bf07ea2c0404b86990d3627c412987ed080603ec05780f90e5e01b44208345081e1814303862d0a76145c2a4854d0482090c2bb84a3093a07cc0db8435047614d411349f19092149c1df83f5012e1a6434d824103e2361c4218a0d0f4208ec61589f11b161fb404c859d0c7235ae31185911ad5362e05780f91b13019c0074a0d86d61cbc04983cd06fe04a418b8311107e0fc41a58a0c9b0f0efc643851b0d3d34ce13580968b3b167431b80e907d61552580cb011b0634ca6c2c0b9198e14ea6c1c3fd044335542ba83951ac9087e10f83af044135166a28536992f325c0744d7b8a6633e26b1c0931ac534ce580809704ae09843f6884510920efc1fa86990d36038c120808703e2003c69987a1013202e42c885950c7218a42ce8601081e102c19d83dd01ce0154397805f069e210442383ff098a0b3c19b4d3381c634cc4224d63814e0f3406c4cf9880215bc2b14b019ac62c041e48843072a33e43f68d7b0f42026441e8849078e0fec1fe80e307e2021c05c85910c7216746c183dd01d2094c186884b0ada106a6c1cab11b03145c6bfccd50a9935f61378cec9af7358c1e88b019ac60ff420c8cf90fda20f404b8d510ae2212c397884703da094c5804cf99ac60ff467c80969ac721146bd87ed1ac61e8404c883d10920efc1fa809701c6021c05c85910b2a18e4314859d0c02102c1ee80e901ce094c425872f0a66344a6bdc0971af3100c67c4d6981d216e62dc828a97e332ac312483b8a3614ea092c36b0c41037e31c85be812f0494424883b0a521a6434d8097021203f408288450fda1cbc3d083bf013e037c42584010ade15242a585170896323c6b4824d0ac6159414ac4c90471037e41d8849024a025c08287a101fa1fb404f8109108a0efc1fa872f0a5209546b4853f1af20a6c2b98295053a211c5f88c8309be181406f85589af3212441d8529024a025c08287a10212211407e87ed0e5e0efc04f82551aef35a46bacc8f1ae7145c2a44d6987ea188c313862d0c7218a4303859d0c021664076840f00e602f204bc125012e21141fe8d550aea0f4411b8b1a812f049404b884b080215bc4cac9951acb33542a5409790920efc1fa883b012e1fb404f825501c6021c6b187a1017235a42c84d33810e21241df8cff108631ae1b483f3190e146c635409790920efc092883b0d321a6c2018d3301c61e84043809b017216442ca86390c5216fc3008097190e093442180f301223566056800e9a6704940518d3e9617342431145f38c7217cc1c942398a5a14c421a4125907620f40928b0b01fe1fb41278849020e1e841e382390e5e0ff46998411082615c42b6884703da212c0f08bf31982273c1a384e3069a11ac4208bf7107e0b1c2cd82f69a6720ec41e8125161603fc3f6824f020e08e461e8273107620f40928b0b01fe1fb41278849020e0fec3d085291096152428b8c8f1aea188a585c83b108a2c2c3d0809b10920efc1fa883d0a5234cc6ac87ed049e34d41458d730ad6211c6b286390b7e084c0f78a5e9acb0efc1fa8d649ae720f4127884507ea212c2bb8d731aeb18e42ce8637190a0fac6824d73909214a43118c8f1ae3145c6b7c4a70a993566699883b16161e8404d823910920efc41e85290e5e3564128884b0ad6211c0f681e119062fbc6b6c6050c02181c314862d0b2a35ae64782090171356641d8b0b0f421cbc6ac86390b7e026c42485291a6d357613882409ab3026c42483bf0a52188c2c885fd191e048c05c8c870a2e00dc04388431a4e0f2c41f4d3390762c2c3d08849077e0fd441e85291ab21fb412785490a2e323c31186270c7218a42ce86011a6632126acc83b161608e46ac4b0b824a) (ReplayFast.packedGroup 6 0x37326e7c09b0179373607081289b9711b46a24dc9860e0fc2055c0b10155371631f85a301d9370e2628334993332640734dbf995617fc6d84d5187e635426dec0a9001d36de1e081889b530c141984d9b87d20ca26aac05501cd18d644c863507e61ebc1e08d51881217fc6558bde995b1024656837a9a8304c41134ce9826e33a2652c5c9194a33141588d358a2e0e0a68ac1310305332e05e8d39197514f634e818885c314f41c682e0998b11b42a04cbb8c02062265ac5fd031132962f185c908da0b841c6853e994312d42b04bdf8a360dea185c30b07e12e4e158808b06f118d604587ae8c670b1c17b462980560ec2055c0ab001d16561fb85948b170d042c5462787ea34d230ec3f51a29184e1f98bde8b270fec2c9460b84d63282303c2091b7917ee0e78b928bf30fd46a04555828e32d2207c14b198903ae1fd80ea83130fd4207412f822204ba089c11303110ad615382b486530fdc194437b86d20dea1bbc36906ed10361fa840c87f30fe42aa40ef87f603ba073c3fb01cd03b61fd80ec8aaf0fe42ab455387f2154a2adc3f90ab50cbe1fb832e865b0fdc196432787ee0c9a195c3f70655177e30385de8af318cc2bc45d78c66175a2c6c61d0b1916c630e85b08beb18a42fa45c98c52189a2dec6350b7916d631a85b4858b172416245f78b92184a2eec5c90bb9161e2fd85868b0717ec2c1441d8c1610721c9c5f9072517d62fa83928bbf17dc1c942c58bbe0b12203c3f5080d03a61fd80e8992b0f04204c3f5081121261e58848991703ec05180f28ab30fe42ac4c818a52323a60fc3fb191529f62008a7c82570dac0954a8588023542532c3fd1aa9290e2298cca857f0aac15f408586e2021220dc3fd0835105e1fe8416882b0ff420a438386d60e0a1bfc36b06fd0cce1ff8332866b0ffc19a433187fe0cc219bc3ff066d0ce61ff83388ad310042b44561880215822b2c4010ac904b60968a4283ef046c0fb46198236320207bc40301ed03c620180f081e7100c07940f5880603d22b1c4010ac5159e20085668b330f3c6db426181fa0982179c3cf1949049e2018c94817f02fc09341df87fa0c146d440bf8f5e025c44c80bf0e8a00d42d380510ae228dc2b88745006a169c44783fd01fe200404c83631b5e105454285250a4e0d0444d8cbb112102fe44c83fd0f5e025c44b846f0b321d140f6803503be02fc5328c1f079e0bcc20a45999132025c44b846f0f5e1d140f6803503be1664028848914c116661e383fd079e3704313862d0c52181c30c859917f6105c19d84ed1b3636fa5fdc0ff17f602f26e0c53f0a4e36fe2b6889a9a4702bc67bc27701f3100c07c4bfb813220025ddc0990c0b022c05c45e585920ec22cac0e707d20ca2279c007012913061e083f5016a17942ca43d586d20fcc67b41278476049a172cb0b0a75049e44a8127072e0e6c17283d50f5e025c447889908e62eec6df84c10c0a226a260c6a50d52158426084b51122151c19e84f109e630fa5ddc7af012e223c01d889908e6181444d856b09120144537460588e60f041fa85270a7e189c2f2c6290c02103c205c34b0e890b9644c889505ca0f2c44983f30bca1eba172c3cb1126225404b87af11320f0464386050c0e18b46dc889b0ad6225c2378dc2824f1ebc44a82e5012e226409388930816225c237836b07822eec30286010c0e18a431685951a452eee641874488170f041fa8129010e102c207833b094e0adc18e830511220d143a2440b8c0218a42ca80b5006a1d12093c7af112a0b9409388991776226404b889708de0fcc1e083f51b8a102a5ddc56b1136149c6c38894824f025c44c86a51b82224c15d81271a0e225c2378c45170612142338bbb02822fea15dc36b0a420aea53ec53114f9371e2a484b58a42147c25a4ced8a4e14a444d8ced10fd371630286070c5a370e28d85409b830fcc2f2c5e5113636e62938d868bcb022c28d8ab11b72026443f8ced10010b9604b87af1132225444784730bca0b9444945e5911e22643d780970bca321a24ec49d047136fe44c8097111e11cc2448c449b7b082c5ba4dbb82962d126dcc09b1561279e1ba89e69b6f0ff41af84169b370ff4256889106b2105a6a1c1df09d918ae1fe8d428bcb181430086070c5218b42ca8d9a86fb2fc42a042e586d600ec1e3862b07220e3405e85970b32187430385e50c5a0b942a082b10a2e0df26dac61d071a17941734d9b878e00ec2398d9a9b670bec17c844508ca12126d8c3f5081518ae1b583c708e636bc29f838f0c5618b430e86070bca166417280b50562021c1bf4daf878e00ec2398dad817a331c29f4dab860a0d5418e4da9898a0cc2691c53f0a820e4428b8d229b4f0fec04c80e89b4b32f41424da39a7202f22d4c5a9051536860438d269b3f11cc29f4d9d8b960a222f1c6290bc5366e6c880bc897715ac25d4d9984fa1fb220cc3fd0ae2106231cc53f0c4618de31c83f90c6e15526cbc69d0a7d32ee2608cba9b2b14cc20084ab04f215a22c5c0390b15364e294853e99db100c13d8cec86f30da41bc410388060f44081841896032c041464d6987f635a26c8c3910a7d363e24782388b17211c03e85e30c52162a6c6c46f08e6228a6c5c2c311213616019874503be01f22becca91121001600285fb0af933d61fd8cf49afb026405c4d7b84e6))) (q (ReplayFast.packedGroup 6 0x1d141b0857d06fa0d146d1437d87e60ed420486090b1e01e2175c6a90d4a0164175848111260df41b08cdc86fb01641e9837d01ae0eb41b082fe86fb01641e983f3076a03ec400874506c215f417f83a5058e22441a284090d3617ac30142eb91260fcc1da82eb1126016435286a906c2325c0438cdd08d6226428d837d06f5337666e8cee992f0f4c64b47af9b9a2262175c89300b21d1407d88010afa0d841e982eb068a2244163830505fe0cc427b8d0685d722641b084a700b20f4c1f983b5081217f42ff85e71956362c02c83d3075a0eac160839f074a0b1c164889106520c0c18e82eb0d3518d644b889511261d141a787af113218d407147af9126016407d8801112a225c3a2834f076a0fcc20486090b1e17f42f38ccf00b215f46ca87af1b0936561a9889119ee226c2008d95071e039c07683e9049a0cac25585691b8f0c346e0c3a107e1365667b889b065a16546ca809f10fd361644a87450afa225c1a78899076a0fcc20486010b9217fc65585fd0bce333c6c2889b0aee33dc50e8a1b1b2327c44484d859b0a2244163830509a20cc26c2c4010afa01641e9869b08d636146c5c2f90562362a6c2c2c11b22165234dc2ff05820e7c34d832899ef12b4196832b071e2e4e1f480e68f5f01246c280968c6b0ed40438d5085d30eac19c41df8ad6346205fc27b01e5016602c82e903be02fc260c571096b0d8c20d40bf912a1d1431a80bf0796223c1a587af006e0ba40c486011a722fec3a287af112a18d405f83cb111e0d2c17488990d521a940ef839b006e12d444d81890c0234e42f185c90a4e33da25ac56b1b8e158205fc635112a0ba40ef84b50e8a02fc19d834b068a223c4488481056e18ca25ac7af113218d43a2889505d22e4c4478037096a226c29381890982180404385c90bc634e467b44b58c6a0dac17481df0d4a1aa4200856b07e2129c25a4b938f5e18d444a82e900b204a40c480870c0234e405c809b0132376c43f4635912a224c17481df0c6a0cec5c94ced8a362262174c7af078e22620efc89705d2077c02c81c307920164668889919da1d143d7859906aa223c448803708da0b0c6e08cb905cd077e449889705d2375c44787af0e8a00dc02c889908da37ec1ce8ddf10fe1e8444d8deb03be20026fdc7af00b222646eb888f08da1d1401b8ddf10fe2a1444d8deb1bb735e44004dd780b21662421c84306f50ba644b8ced0e8a1ebc44a8dd71132062430085c90bc634e46ed888f006e0ba26fcc0870b75376e3d78895112e33b46eb88990312180469c85c9079637ea6ebcdd71125368e44882c7060a13141984ced867601643a2834f069a22540f1888e8bc334e46ed406980d203c20f1c3cf082d077e13b80f280bb02bc07840598f5e017444783c50e8a00dc2f081df0676016444a835d01fe224440082c300be02646d18dda80b31ebc02e888f078a077c19d818900b22264202810d19da078c44987af00ba223c1e28745006e077c19d86010b92178c69c80b5010e33de2dd853a83c717840ef81e306c622520f1c1e311312fee04380b48b770f1428b8383056233dc17141e38f5e37e40ef405d8bc20d840ef40598bc222642b5889b0a4e077c209833b0f5e22541e081890c02172427f853b0a2e1532002c07900fe017402c81e3000a16ea2f0c1df17f6225c19d87450f5e0d7c1aa888f112200dc1e282c3113211b42f04dff804a01322f0c2e70bc2333c2f38dff01fe20026ffc0991bfb017c2ca4ded8bd616825fdc1df0e8a1ebc6f6888f06ce00dc5fd4ded8f5e22540ef833b1bda1ebc44a81df1bfa22625fdc89503be0cec3d783c10312180469c810d00da2fea6fec33b078206243008d390b9237e44498dfb825221240438517108137e619d8dd49bef0dc40074ded879622644498dd5878237526e6ccab1b17146c1bb4bfb9b9e348c43f484181720e661c8853a83bf210407f88411b9a15c46f2889306d210541cc87af0e8a169c447803711320f1c40083fb0132362c44d852703be2fea6c5c7af1082373444c85a7111e1d1401b85711bca224c1b48415073220046c5887f073637b26fac3271be70f9c2a94df187d60fe26aacd55006137be6678d091acf359c6424dcd908203fc40088970f5e22641e387451b9a223c01b846d1bbe21fc3d0889b1bd6224c6f28dc1198e2fea6f6c2790ac5373642080ff10020f3c6f68dcd112537b644c82f30ada226c6f5c5270f5e37a604c8de68afb015402f857c9bcf146c04583649bcb0f2420a4de3861212dc1984d8b878e02641fd85291b9e077e2c885f303be362a6f0c5270aa5377e6e78cc71b25377615882f69bb7167c2f485949b8b373c6638c8099fb09546e28cfc99ef0e3c05e4841912a1d1467b888f069604343d783c11082062225ac547060e148425a8dd984721582420c745111e0d2c3d78037078218043048d390b1e373c43f88411a450ba623682e905ce0ac41c7838d016e14dc0438d349ba7149c1fc4cf79bb2043444a8dd1112633dc5c9c3f3094e1ebc1e08745068a2244182831d1b6217fc6558b9299ef0fcc05f84810f5e0f0420485ff0c0232ac69c8dd30066373c43f80af1bb6015467b4ddb87e61ebc1e084090c12163c03c87449b43145c6d04dd99bae37444494dd7912a1d1444b834f0c6937560458d509ba72e4c17d4dd18796) (q (ReplayFast.packedGroup 6 0xeb407c4e27879604a2650c2e71941389607980a91ab10a562b182950ac9388e1e08db0885b10b42914e218a4e2c9a70fc1bf01f135b66b68db085670fcc1594e1d8a56084a70dc0fd01c502a605480f2846308c414780e28c2311d401f85830c21386628b83649a6334c42c84dbd815a36f270bc2590549177e2ef853e9c2b01b407a4e138b46170a708c3190a95383e0c6819b03322f62706c193032a3012705c4270a45347604c8d1d1b4d38261ed8db09c0f119423183b0838b07141994bf187e60dea0e2c1c506612c36229852295cb2fc41bd4ad595ca2c340fe8ad49bd7149c2948760964f0fcc4214b0f813602e2572cb2715ca2c3a118c2311bd50b9617283f89c0b149c29488e89c0714ec34e84088f93149c29487c89c030f1c2e48d390a7e0e4405c4dfb8a261862572c1f915c92b561038ad4961b37ec586435d86ba106a6fdc20115b137d61ee83db0b3937ae04a80830865376e04d83649aef0d3c206489b849e027c3138286912f012411780a7195d21fe2538ca28d47129c18e43d584561a8a1dbc2f30f61099e002810907aa001413383b710fe1ee21dbc3b710fe22d21dbc0fd076e21fe2b98257112d0ede131880b118632144604267876e099c43f88bb0f6e22cc44388bf01fa20242b9889a90ff03f443f87b50f361eb46e187bc90ff03f443f874b100e221445c88b5013214ac12a85731aee22da6e6c099111f1814643487f81fa3734447887f101615cc64385490c02145c2e48c809b9b37346ebc5731a0d373646188891b87321c6dfcdef0bf9368e10980df0b2136561ab8334913300a4025443384b20902133c8990ade152c2258523086610c4133425d913215bc2a5844b080209742b2824319f2123c08c83a104720abc1f84c8581323212150c259054136461f9840887ab001408483d49b1f0ebc07c4d67806e11b46ef4ab1826233a410f81f1001d18163008d390c09226e558854887ab001444d83d50f6e22cc45f80fd1012026445e8c858a4e379a558c5170132022c05c8ab10b220f746678c848b83170c2e085a30c76359a1eac00511360a3c1db83d50f7a1ed45e2cdb90f75131e2278ce487ab131c5e28c830c0217241ea88b9116e362e293853a87ab2f1464185ff19560f526c2c13102fd34560c18cf3808e003a5e2cbc50e95131e00284c701fa145c6798c830c02172469c8d851172201c45b85270132152414e80bd0a7e00cc01a846b1a2a025a6c2c0051906180469c851b1776223a687c47b08fe10d2679c74b19db146c3a844c781fa131c64185fd0bfe333c6848cab19e60fcc6768d0e99e722e44428d67100d33b62638c8319da146c4454ced8bfa146c6848ccf118a359c44744c78e96131c680489b876e226c35886af04cd226e44d86690cd6099a44dc89b178a1ab4355826784ce22642b7854b089633e45c9cd8f0ac9226e28b88998ade1522147c28f0536225e2a482410a96144c2258522898f342466784c70e86359c3a945db8372089a20ec41d0bb60ad244ac035081618b424380bc9127079c04b489180be2e4c195488f81fa203243fc0fd0ffd1d160c582428d47079c15044c781fa1c6a1dbc3b70f6a0f0445943b787760ed43db40598996131c21a400580b20edc0498059000a1a8c1db83d103860c5c1bf43b791261a8c02c800507a2166420b888f06760d8c1aa83b7112e22441618a851132226c2368527095a1d142f4863b1be91d162e4853e8bbf177c31646a3800a041c02c457d859e01ac653449d9a3e36c21d4c0a5009d001602c8005079a0dac44a809306fe349c3a288990a2e0efc3518097093a223c1a581890c0217242f1857d0752223c1588059000a024c1e680db00660b8c161889107fe21fa24ec00500b2024c24e46a3912a001402c809311320efc1e68d270a2e0dfc1588745093a223c1a584730d4532ee2e4853a90ff22541de8059000a0f341b5837f05620b8c1618d9087530ea41d68cf30a7515f602c822f0afa14ea3d7c46519251a9e05380dc8d4b0b1c19846a385d632ea24ec00500b20f34094440b88de1502170cd2706fe145c15882e085d717242f182e085cf128c24e42bf88a20afa002c2eb111e225444983f3076a0014043889905ce0dec65585ff08161022173c51b11250ace6df837a8113362407c400585d6223c44a840b0d4a129c3d784d505d6223c44a889307e60ed402c84090bfe180465585c90bc633b41bb837b05620acc65188910586226443f80d500660b9c239874511220ed41f984090c12163c35386a301120012676cced112535161ab83051b8520061618dfc8f5f1a9426a82eb111e225444983f3076a1a9c3518c870bfa17fc3008609199e179c65585c90bc6163c3a2834b11321ebc15882b3094e328c44888470586146c1bd8d451002017c0448595072214dc16e80049a8b03ec02c47af912622541da83f3190e1ebc2ff4ca386ae328a66ec26f0ad1325e01c84731a8921fe02c85410a7611cc2948097045e21fa352c89511260bac44788970d4a2262354c13300611a961f984070c0217241da851b19891a6e1d085688a2b07cc28a463580aa01c468b83388afb14a443f437d860a0ce2175c635112a224c02c86a50d520bac0198049008a15f467786a50d5201641e9800f0142021406c8233042e322c1be457d80b200cc07d837d9002) (ReplayFast.packedGroup 6 0x3ade675824085970b2c5334eb583322eb2759cc3317ee06645be4eb183f22e02754c1851a1e3aa2757c11b03e204f2756c2ab13ca0e5c1bf4eab9a12374a22acce50a4211541c14ea9830a05f42338c929d2311bc29f8e910c593a9e04182409d4b08c40f3829e85fb0b2c02382fc9d4702641b24ea18266060274fc05f06513a76012804a9d0714a47414e9b8272089a74cc39707e13a5e1dc83c3124d3a5669d8e2e9d27180469c8d7c9d23121c6be4e8f859e0ce2746c3ff058e299a743c06b001d39ee2948e8688130efc2048e7b0c013a2e2e48d8a9d1318042e48e87877e14ea66fc39b19bd0b9e173854a9d0b15cc2a445d586b61752741c52711e1020604080f29d030efc6d886010b9234e44204e7f8a5214ea73ec029009d39ee2e4863083070f1c05e853f006611ac0c14d158232079c098818b1a1e345273cc4530a9939de69d8e229ceb0e6c1ce89c0989311b42378734963b2c742098c489ce7094c31b8389198139c62fd81d5012d39be0ee81d7012d35ae04c852704a635ac735cccf1a1239aa34cc24903aa0a32087c253021e0fac34c4d6b8b9635ac1434e6d8122003a6b5c3c71ad518de2938253051635a42e583eb0c6d0d6668783cf06b20b1c67982fe9cd7094c734cdd307d6369a733cc6908263162732cccf1a1203ac1f58dd29cc7075c66049bb878e26ea730c80f1162017c3a94e5f8ada158a5e7c09501c52a7e5b58d51179d234e294852711a52a5e5568a9703262a7a0d5c1af035615a272ec1a50346089a5fccbf315420c945fc4c13814202125b2cbff16ca067c6094e5b814a00c2354c2cb0d51289e51385c508a6151a710c2cb00613836012804e9a830f4c06b80d9009208ca318c3b91075150629386308a7314e41c385408bab1314352440b8a360ee40ee846f0baa102a342c2790a66029c1178d408d071a0c342800e9a37029402280d6988709c407a442d99a20e6c68d4421884210b2056c5330a5a07da040c0ad0102003a3d2c46f08da1e924aec95d12c130366218c0c9bbf0efc7104d25878e34926e2c3c71b89373e1e38dde99fb027c67e4cc5877a3312656c3f3195935460c68e0c9a7f0f1c6c942c5878e373a154c2a9058933d60b08898817f02bc05f41018146040263cc3c906fd16de08385b682170f4408542bb87960aea623c0fb01c504060808d3e94cf0dac5334afd96260a0457e4b49988e30cc1038b7c949f0f246904a3987fe279226dcc77182a136c63c49cb877e3542336c67708da19b22aaca39139615545a4814d149d2ece1fc8b41872203a24e1c5331385287e1ab86a385560abc35149f5879a2d024f5c40113cb0abc1b683f0939728e45308b6902862eca4e3c16d19c1270e05383b08c670d6c31949c1826209ac11349bf87a22a124dac3ff07fa26d44df88ab068222824dfc345069622724dac3ff07fa1d343a4833d0e8d26a61ed83eb19e9268e0828266933f268c4d489c70332267a4d4c18f1351268e4ea89a30326270a4d8c9f5136206640cf89e49363268c0ce89b4933726e4504819913d5263e72d89ae897312fc25c84349303272c0c98a0892fb12b44024973895a017c4b94969943a0c6450f4967943e28240cf89b892bf261c4c7819f12f9250e08d811904891e161ff840107fa1e144a1834b1249103e4c08987033225f20f2c02103c90446088840e92bb257428389c11372050c4b4495d92be266c4d8814b12b9257e4df895f028a259a4dfc14302a226fa72dc9dd033227fa72cc627051526a60c689a89caf04344cc49f5940627540cd89a8937b10041fe85010aed26964de89f5028a269272ac1670a19394e4228c869ca306ec1224173889205cc2e24e4f89fa07b24b5c05f12d536b64e889bd028226924ddc0991b59258672789bb12c2050c4d14e4f9c9e05040a3895c9c9f257c0a6899a9c9b3934727899b029e26fa727c149028226c2726c9a313c205144dd4e4b803e3922278c0211c91123e23083ff0802123c27884d29c93117c0974869868a0d3c4344e45881a06241ec8e449c8f17f46c84e45870a0ca26c8c3b51b2117de09785af88ea17dc2d74e43804a01ba2dbc3d119a107960f285b7025d00fe01f85dd0b0938ce0368d22897b12f416683309b1b0c141ab84a5057a0c7261fc3bd03110bae1e1846d05d530366208bf309ca30fa585c52716152d06049837e94970efc0c48e330c0528e6525814f0292054c51c4a4b968205440a28a4a96832d0451e4b958952152a238c0971b1a11c446040098012002c11c4b6396c62e166068b95033a2e12606c1990336312a5b1cb63181a067c5fe4cad876a32b2720c07f1c7f163c304410b8216299267cc56f0a9633e41d0840119a908de1188236889b14842268d209683052c5a04e3d877e11bc6cb8db09c7705ac66c4e398792334271bc2f702f60be271ac32b1beb0f642044ddb87820d2c01b81891a76373a6dfc09f0a520efc12a8df51b4336fc6d84ca18a9632842a44d4d8b9234e46d0453d877e0d2429e8d4c82530f2c42481290a2e021c6ed4e338c3613aa718c5a10bd6167c1fd805f058617d41f083289c5f0f1c05c4d67878e359a6d0c3c71b4232021f3c3e7064d38b62e48d4e9b43368405c4ddb8a52376a6accd5901e538ae24082fe826b04d42344b0b8a762c2c2a94e29824e356407c4337866e)))) (q (q (ReplayFast.packedGroup 6 0x62c67d870519ca29b40558ca50a6a0a5c14d81879336299a0c1c7170a4e361c3874125813209741df8183090e198c1a78c830bfa17fc30085b50b92178c69c86531afa021c37185271b7e39a429d824d0a2e082c10481251102090c0ec818703411b8e64186011a720efc6be808701320d3c2e485e30ca617241b58e2711ba353464083971b01198e04c8deb0de2273c7b244878306097408283bf046e121c64186010b9234e47408d7d1c0a14ec28b86070ca3131c2a644879d023d8a0c1c09904ba0efc2438651069e320c30085c90bc634e469286531afa021c71381830a4e14ec28b820b04120e0c15e831719ca2e1a0c1c25710ce1b8c370822b1562079c09885250305194e01b8dcb1bf202da328c25d090e198c29386f104ae026408289cf048609043288297053608ac10c8a271ea919460c58099139e1d1c32886531aaa0e6c1ce8e751cba1cd462484891e9935560f881f313a233a6290813c93a307cc4e84ca5857604f24e8cd21057a3aba331c257048207c4378877b0cca198c04c89d1139e1d04292822b19d2003a4e8c3bf1c4e212404385171afa331c76f49cf9c4e21240438e188de30efc2368f3b069218047008ca4890f097408283bf090e0d3c64186010b9234e41478e810de2149c43ac9cf0a751bc612b824103e207cc12180991a4a1bc443a80bd006e345449649cf820a0a3c13f85170a92153414e89cf04cd121e12b809904ba0efc4a1824103e2274474086570f1a149c29e853b0ee6188c3168ccf1a3e121c6d880bd0156003c53683dd006604e46aa49d1820a0974740878d0a4e14f43b986570a2e153412b824103e207cc121828f095234542e287390c0e3a423e1c7c31b7e1f8a4e7c1d9139e2fcc4e8830a9ecb1d5c6df877a9ec71d646df878c9ec31c5c6df87069ebf0c341f84f5d875600c201fc03f05693d4609d81c891233d444484f5b88ea0ad47acc5d70c1d22461a288909eaf017c7a94f5580a212242aa87349b9700dc6e54f5391223d461c7832c86a70c141a986a49beb09cc14a43d584be0f526f1c5a1199e17ac2fe8df5065132b61ff84bd1a8d0b1e0458cac85730d5c18284bd07fe0b1c6f18d47094a0ae46514d479a8e10d2709ce1301d9325615e8f5081cf039c44883dd0bce17f464a4e358b42333c2f585fd1c693d4618382389e9f11dc17d4e91877e3a427a6c1d317e93d2e0f88084978f146c6c8869d1e2929fe53f8b9f02862f1a7a4c1391cb53d1e052800e9e8b0b341d84ae5877e0fcc28d8ae51dbd364e2378d929e87145c6c54f218a2e3c82740c3f30116146c7404f418a2e3a8a763c19515f1324e28b8e7e94fb04c4763454794fa110c64985469e033c047684f3f84923cd41434f3d8a36164a79dc349031139de29d8e6f8c4639bc3164e6b8492221268ecd1d1afa0f7473b4afd95fa2c4224ec49d0ba118e6293863885af02641e183fb0a4e39ac129859d0c4616446d383e30a7e048c16b859e9e7332442a64eab8c460f6c7554f35877e3cd279bc09f049e03b2577c14315dd3cd62e585d11cdf342468f8e6e9e67046c08b82289e63092445341dd83ba11bc7394f0784e62a141cd8e5e9c9712042bb489b8a3e14520a3c1471c95170e1df824f11363c1c0fe85c296572cdc2af8b2a826f04dc7104f2f80aa32a2796c46f03ba13b2795c11b023208fa794c51f1e353c9e2f685a501cd177e1e385290bbd3c96236847310b53c8e7918349067a24ea791c92906862472790c5c90a6d326e04c8c9b01cd39c6012800e9cdf38246e94d69849e027c6b44e01810e38022fdc5fb1ce239bc39e4f1f83aa0a22425c84b05193c760f68e6f160d3c6e6888cdc9e3334442b44f17877e094c29380991cd626a4781c5fd1e06167278ac4730a713c4e15b89f49e2313cc0264f0f84d608d2786c39f07e10da61e1846d05860da42ef4f0b8596389a782c355082d0b2e1658e6c8b8714a404f82130b86347c2d18f049e1332f41434ed9850e173c76c86269e0f39fc311862d199e347c782cc1f1e070f746d84e03877e380a780c5cf0b9214e277fc51b0a713bf676f81dd107f20fc3174efb9df60d1c1a687d09df71c2c19f870c9df31f543ed83410e250e661c483989def134466e4ed987123b6277ac1db05153bb61298eec9de715c42db4ef18ada16da777c8d70d0a21824f9c58f00f525be4f989cf00ea25ba776c5270c6e0e2476e45e58a6a1792775c427086233ea774c0a7045e036a65dc2530a4e043c14383891976173a658c0a7009208bc658473b839e1cea773c5171db93b962368e72997f18c40f08cbe9dc7145c29c4ee18262060276fc46f0a713b7665f853a9db707841464ed98b920e6276bc05f00f53b562368d3e9a4f0f246934ed38b7a083a536c2ad14d93b460eb824905193b3e1248b1085af0b5c2fa45898b1201ea766c6231a9d36d62e7828a99bb14cc66e49bb937636d42cb448389021432221c443090523b6129824f11d93b2e0e7828c9a5f188c0f78d2e9d9309241424ec784d60722734cccf1a1239a2762c52109461532761c529078e172c2e780df0b9234e41098c81040602e2173c56b05ce12ea760c51f1a210b2e05582ca970330d41028b809d7f333c0744ebd9c0e120a421c3b910853aee6848558851f0a3c07182371d4f095c7538bce9d730aac4f283971a41) (q (ReplayFast.packedGroup 6 0x1d9c36982b9068a2402235c34b067a1d921bbc46b00ae19ec30085c9024a0ddc137824103e610044f281df0a6612f434284a91e4a3b8c2a6437788d6049420283770aee1a7c2a586c589360c4c18c896914360fc21bbc4a70a9a145c4a1846b05a619ec304858f0c02172402b812501c21b0c00286bf0862003c65b8ca30d7a14e423988550e660ddc1a2805f05ba01e2218c4250862148a35ec22f0d86250c05389c11cea0e9c35e89e5001d1afe3618d07094e250c7568ec50cc6003c67283a7074a26c427d850719f604e423446bd80863ba234fc34b06921daa336c22f13810dde30085c90bfe32ac1df83770d7d11ae02b867b024a19b423545db818e176a336ccdd04de090c12081f103e610044f285331286029c0dc800f097a06a40df8685044e12a466c80cd0a9a3884222855510a511ae4a1812500ae18242c7867b0d3e18042e485ff19561014070846b0aee15245ca866c88d71b0c4a183bf094e153428b86bd07a60d8453685390d7e11ac6ee83768d8707c460946bf9b16243a35ec5171b1623fa34fc9f5056e1d8c4fa82b707021144331831b000a33941ff89b111ea073404e467b824a1014072810c8ce715245ca89430cdb3bac29142e18bc617241e682e089670c1419a40578966170c02b8125077e19b464381891e760d3c3b18dd10ecd19b60728405024a043402b84b30a5214f41df86010b9219b46c986730cf3146c73f46738a52215c47b8e7f009214fc28b846b0a9a0c6c18c82fa80af12cc6df852900ae049407289190802361c485836b07e20c1448283bf080a04343b58381068a175628b85d48c6b0fcc5ef4615813238ba2bcc3bf18d62392259c4b301ca1014092810d00ae0efc2bc875d0e863b442e88d1f190e3cec3ac8f130ead15e625980e5080a0494086805701c20efc2bc834f031218242c78601093e01ec02a805f0c2a0efc1a781890c12174c30085c90d3222144418ca90a363314440461593ea0e0471382b10a2e0bac33183ff11a915e624f83bf1112092414685d11a3e321c0c488e50696389c46c44b3824a015c0728405021a1d54467800503b20efc1a781890c12163c35e86bf00f6017c46483ff060a198c1f884b31bed0dde1f983768a870c147868338897b250c78c44b3919e1d5400288cb069e076464386090c06163c30d807f00f6015402f88c9060a0b3c654863508da231a24fc1e103aa2222074c34f068a238202dc1331cb5015e33985c301ca1014092810d0ce60efc6bd80570ec2038444686990ba2347c643818911d20d1471387850cc5015e33984a70a9a145c02b8cbb04921d0a02bc67304a603942028125021a129c2a68517077e03840748057190e39ac65d40578bfa015c02d8e6481d3094c79a8527094e153428b83bf1c4e198c29d86990c5a26d425e409d868a3b5a02bc52709aa17f42ff8601199e34247328cab0b92374c2ac805500be015c29b83eb07b6150c2558459096603a430a809d093e237c36186c506ee0dec00b85788ce704943398dbf0a52129c1df8d7b0a9a1dbc28b8e7f1b0e18b44878d1f06fa06241a289088ce704943aa84a70a9a145c6bd88d3077e14ec6c3862d1196347c1be8189068a2322336cc930701076e0ea81db012d198e1b58cd313e904966eb81248bab1a7c0c444bd9a3e062224fc3051b290df61b581a187fe27c20c3c3050ba9060e1ff830506ae12f465184a5093e351a092c10504ba04940c187e90a4e36fc3e28257048207c40f98243020a19c43398713077e062c3dc81a1030e1f541a581890c0217246cf87a7045633a433141a19b0e1f7a0c1c12504ba0efc04c81831d0606846df875d1d0204f447282c1939e23620d0c79711e2376c49b81291d0225420c1c105024a060c3368679077e026409e852707f6273c36f81a110c600d469285911a7234243008db103120f741ed83d7068a326c2a985f31242015425582c106f9068612b8241128606841214679813219e429383bf027a3a0443889291a4a164469c8d090c0236c40c483db068a154c49d84ab06a519e612b824103e207cc121828f01320efc740813d0dda3454494466d8132149c32e865b04ae09041218e810f12273c3bb8daf0e7a0686115818b1cea35520c1c099024a09741df87971d02254409e8dd1126d04f61a58037199504961df8183069e06242fe85e7199e049412e81050342149c6df8653027a1f041ff8d870f8616d61b589f0827b060c1a783bf0312068429381250c02172409e85b48ca7017c67b413d820a194c09e87a50a7d04f612b8243031609040f881f3128608ac33185170a4214dc336813c8cc739d4121818b04823ae44e846539a5a21222dac1a10a4e060c1df834f031218042e48874834309740928183077e0d3c0c486010b9204140d087c91b0e14f429d87c30fb2121e28b8848834309740928105077e060c1a781890c06186c0d084870fb211b412b824103e6090c082867b03161ef40ec84ef093615342a5852105363aba243c257048207c40f98243020a19e433d818b030e1ef20d0c257048207c40f98243020a19ec1df834f031218042e487e3051e146c76f87ab1a2a33143ec41878576329453680ab19ca0a5c14d821b030d060e082825d024a1c5c29381830a7a1c2a0c1c10504ba04940c18f610576095c12081f103e6090c08286430c8a) (ReplayFast.packedGroup 6 0x35ec48b834f057218242c78273000a076404e89070342134434d42b380fe04141ab82b3080a11cc1ff81a113ca0dac0c182e486af0acc35e807f020a015c4a1840511221fac1ff81a113ca0dbc0c185770a96133c6484183860a250c0c142b380fe041402b87cf1286101448d86d905660c140d0836b05ca060e25383570f86060c2a6845119591f3e03f810500ae1f3a3f1c09f0fc51f3e48d88d1056637bc0d085fd06d6321c48647a5868a189c72346bd8d7a01fc0828057080a1f3c23981a10f4a0dac172447380fe015c2398c870bf223cc12988e891e7254c789893888e7015c30484730ba623ca480cd6f0aed23ce34c88ae88e718242c785fd0c4e094c23988c48f9f22443f583ff03421f3c2a147eb8fd617f464385f911d316544918f131279165602f83450b2a06241ee83d9070a03ac6f68e9e8fd7189c3f54891849e094c47947eb929237bc47146bd80fe041402b86bc8f9f234c728824087130e243e746bd880a246c15981a10f4a0e7c2bb8e111b510ace483805f068a0ae42fe82b3199e179c67b89168573321c61f890d1e2623f2159c4a70a9a145c483890111a218242c780050d7e24341da82b3010e1af415c885c8d7f024c35f47e187ba10323eec3f30ce91f3e02f8f2706551f1e26885568ceb017c1a28595081a09342fe8569199e179c25588908ca737bc4744627868a1f021c5c0eb01da0fac1c545f9869630fa2cac345081a1f042fe4559868a017c1de85f9058617f46f185e70b29155e139856880ff01fc20280e504ba0432098cccf1a12155c2ac83eb168101fe03f80e5080a09fc08640b984a6172c2e886271a12347c704838a80ff015c05c87cf0172375c02b871501c21f9c1a786750cee1fac3dd81d9121e1f841da83f3190e36842fe86090f8e333c2f3858f04ae194c03d807f0fba01540198ca90fae00e43d4822b03ce2ac409885351985243e3f3834f0fd60dac71387d7077a3cec2fe8ccf0bce194c0d087dc9203095402f834519fa1f041ed88e98bfa1032328cd3d190502e607080b88c0b339c32840b98172240404c805711d20f044a98605121d23a671383c1118a1e6449c895b069600dc79d81d91c8102e6480805711d2099c1e08099121e17f43008609199e179c69c858f0172022c4a7878b027a0d3c0ec892b0ca601ec797893c921f321c0c4894f069e1e2a474c0e5080a043422a8e270132015c48789a9138227445138297053623a46054a27986e2dd414e819b17dd2746102819d13a20a5c14d8b6c93a32e0c14e8b5e93830f043a8813d114926a64d489c107060c6c5a4829b18d127061b589c1053631a45048cd4938330dc2a28c329353082410289a907060c6c5d549a986d626a414d8bad137233524d4cb7d0a8a2e0a487c36b06e60f046be8d390c02062446f81a1121d25a60f98eae927f1d4401b88a4921f25141a78782920303942028dd7021923a60cd8b9091bf0d1419e878b1c4e1de2432c73f006e2192469c37106de07da465c5170c25218e2c88d39199e18044314875860a3a3a431ce2307ba369a2cec3c1013209542958da113520f742ce47e38a5616723e4c9d707e11f0e25b87a48f83179c667805f01da03ac1c78d9a8f4f026407647a587fe0c141ab8f0d1b5118d61df86348f0b17c476846ed8be20622371c3bf1cdd1b4e1358f5119f519ee1248c2e8ce726a404c83bf0a4e39a478145db875a089a23bc47d08ed14e61df8d7c88ef11dc21a42e3849e0a2a15cc1d10139015e02b82b101ca1014092810d0572321c1df8189014e14cc13c8cdd0486176c66e84d1014e14cc13c8f3303be10044f2860b0d86090c33181b9001e3c8c0228e2085730384158805701ca1014092810d0572337426680a70a6609e4799868503be18242e986010b9210044f2860b03da1b0c1218cfb19b206e4254800f044e15340668517088a14e42aa8e2108e23b4434c873c8563015c092840505620b9417182b10cf60ae402b84a7077e153428b86730f1a0fcc64385ff0c1232ac2e9837b010e1d4c35e82491d961d02339c4a70a9a145c1df86730da60fcc64385ff0c1232ac2e9837b010e1af40ed828a8da70efc76c8249117119ce253854d0a2e0efc126824103e6148c2288ca30ce60fcc64385ff0c1232ac2e9858f06f6021c35e81db013a1a644584673877e24fc1a288b9031217c434c4473868a017c0ea807a85c70ac402b8125080a0b8c172c5770ce50b8e15c82e1894e094c29383bf0a9a145c17284a70a9a145c36942b18cf60ae41df8f1305c21b8c23982b103123cec1a5879685633c4c1c085170dc611cc4fa82b10c02182417185d30f2e1a644614473877e24dc3bd86ed05d70d3c0c442e386920baa170c67b0572015c1df86e305c20624239833d05c511ce3718f130ef60d1417142e180ae0ae433d86e313ea0ac41c085171e26024c2fe8601199e179c37682e105c7024c35f866307fe22c2170c5e30b920f341df833d05860b84171847300663ba43a083991bf91bb630485d30ef61a6445346e38702145c36fc3bf0a4e094c73b46d38a4e3a22172cdb107b60b9234fc253050d0dde1a288f485730efc1bb8189190e015c092840501ca038408682b908d6389c3b3834f121511ae34f8763069e23ea15cc2b9069611ac1be87668d470dac1f842b986761a8c00286bf11ee))) (q (ReplayFast.packedGroup 6 0x11b43be84ad0cae13b22b2c24d04a61592362c537064e0ac42bb878d0e961e243b3878b0f0e152428b83bf0a4e075c76e46579d76185a20ec24908391956387874b05621e2429b876703ae0c9c3c687870782195439282530132396232ac5370ece1c3c3c383c105621e243a5826d1a46090c0df8ed10ba2347c79d81890ee60d0c1a9877c8a6f0ac43c483270f1a1bb40858787020a195c32a80e30c0a023467786c50f16149c1df890d0a9a145c5088a150ee611b447389c10a6e0f6c126862304860a7c68481a90aa61e94256877c942b02940228cae942308b4675843293830efc293846d11ce3aac29b490d8cae19542a2831b06260c64486877308da0d244e089ad142e081c4fe49c183420fc43be8a11091e12b450a46c58dda0414071808d05621e2408587870cae19542a5831b0d8a0c641a4890d0ee51bb638786ed049a0c9c3c686570caa11dc120872504aa1d640f88bcf021201643c346ed864e1e3432b86550f1611dc39286730f0e08861fe8109044111de07e838e8563129c2a586ed094e0c9c3c686570caa15cc2b887670f161e1c29383bf05621c9407d870f138218ec3008db103120f6c19d854d0306374c68285530efa09343ac84ab067a090c1208d230ee6062c28981a708ee1432376c4a70dda153239ccc69172206545ee46ed8a2e26346eb878b0ece1e1c1df83270f1a149c07180870e96092429d86250b7a083c0f78241049a1b8a2eac3c10dda0a1a2b2cc8b0e490c9e193825d0ecd0c9e3c5856509a21df42618789064e1c9413e8c8b0e1e0f1c1f287870686062430485d31da21d2a1f2c0ff08590c9e2b284c30f1213443be83f7064e1e1c2b682f30b6e1e843b9870f0eb20b0c236809b049e34fc2ef862307ca3afa193c56509861e24268877d09560efc1a1805703120c9c2e186011e5a1d6469c87390d0a1c3c6818d7c8acb195c32a8ab10ece33743ac85650ada1e1c3c585d50b861c922eac6550cae33743ac85650ada1e1c3c58529077e15ac3c4827d0ad22a94296853100da32443be854d068617522b2c2730ac92ac62b78ab10942152a558c56f172a3762552cd8f0ad1289e4e085c9078e1544293853b0a2e289c07f8a438aee1522513c7671ad61c924e0c5c9078e27043c689d18a4e35c429d49c1816626346cc810c935315c42a5498d8ae2341a20ec25302623672153c2a70839262e18d838292a72c4455a82091631252616d82b486a313641928350840723e41a0890283ff080c0ff8949040e07e4562420392a6262c5c7820316e1262e0fd820916e5254e55b8abb03fa2af24a4c1ff1586080456741ff841608140ff8c28927b3a740128c8b00dd0bd606480cd01c5034e06982f500a1243e1e28d5a921b0f4c536800f008a0be22c4c2651c2909a61348cf886bb15c41ae43a980be1afc2c440d581b20ea406a490784ee322a479c093020a038a474c4ad0be901ee71f807a8ac709d42b18565075e387a473c3bf08da101c34e853691c7038404048df81fa23460408e1a912b10ec0888891856a175c2d54873819a012a420cc9f1a5120060f08cc08fd7309c7588c348fc3262c4c683f080ff0d1403f463d8806279230fc3bf031117d62f38d090659168e082822d1ac5156e5af8b7b02922d0a1f4c2591e1d0f8e2b68548864f185c30f85e71a3e10340c483d9070a0c9a1c7c25b1c490e362998568865b0cb4195838d1be503be1c483f90c7618fc2fa85a307ca03ba1c4c3eb07c63334077432f868a1afc2fe87e1071103ae07680eb071e0e441f483eb065e18f42ad47dd82123342079c0ff01e51f3e16e82b48f8711ac47c834d12211ebe5638acb040e2ae21c5c25307151e96035887487173424667838a8d7f179c6678f568d7b168471a85eb070a0cb21c4c40d03120f641c4456780be333c2f387c1049a159c2558f528d53094c2cac3450f8217f42ca4237846e08d234dc0470d5110b62b6842c8c170ed45f845158a5e14522aec3bf1d2d15661e98d1a89970f046b644c9878e2252239c3c3192d0d5e1e3884085cb0d0471842b987722c9a04ec341100101fe1a7834b1241016603f809d0802198c02c80570f16321c30485d31af61e54082876d1da21d4204ec05700fe041402c809c8567094c2568130813b1014330809d0f060ffc0d081830cc60dbc2bb8549172a148a04ec7990eda094c04e85fd0c1237bc09885d30ebe12b43ca84a704d6153412087510d7e09245218b8505110276643878b01263c4c46f8c3f0ef10166159805919ba134403f82b300b209bc12081f103e6090c66e80a70a66100433189e51af6250c08280570372089c066822f03da12f4305800f19b212a47a48e210a9a1ebc2aa886b0fba21ca02cc09d056610044f2894300fe015c15c81a106e20dbc17284cb00b232445ca854d0abe3ada172c05700fe0acc04e82b903420e842ab42b98802198c4f28d7b12860b940f082730572090c26481bf03520d5c239824f17fa2a9402f8249115d11ce47187dd11cd0d5e2ae8b9504710b96477894f128a093c3d242b9880227946bd894301ca09cc12182410ad2062c1cd83a1075614b4298823907e232442a6844508a207dc003830d00de0bdc15c834f05ca093c6388c6f09ae31b2172c8e31116092402f8aaa857323bc4a78935128a027c1f98558813b0acc03f810500ae) (q (ReplayFast.packedGroup 6 0x2302542c107014e0f441fe822f01b20374046804313ca29964a1800e942f15c446049bb9bde3b32111c52f03e6088a478c1eb0d890ae628d852905711a9e11686a691df04c468048eb8b22243a472c84101f1175604d83c1031217542fe860101be34e410981fb161d18861288def0c4122761a380ea885b078431b40f18b3203c2075c25301d50cb60518a1681e310b4078810b000903c621683d101e2106445140f1885a0e1c19d8ef1114e2294196880301461134078889f06aa015444e877d095a17d4311432d885a0e1c19d8ef1114e094c3a38355113a03ae256832d00be03aa216c599085a130445148e18b420a2a216c5990f62360c002874703c210b44018f07114e04f4452442d885a360c00285990e8e229c0f08d791886220402a806d04a222741458347095a17d42e548d9879e29922f0c05f06820b0c04c85e1121d2346405880d08da200a2d3c80b0b4e200a172c5291e6e027c17247cf802a1f3a467cbb9029e2eba44ac37106d62f3a447c1eb1c2d1f163d6809f0f351d7616183928cab19543ae849b0d951d763e2875d032e32cc58f461988b211d430c860c91130f3469045dd9c1a06d41a985dc8f8b1d740c881970caa126c3658aff0f8a05ac0b68157145e2c8c576881385ba005444a47c58936195466c86ca8ebb19545688af715f2067466d8af48bef112467240c5804e031402545dd836224f22c2c14508ba00842fb40418bba161402046cb95a22b840cb8ad88d930ff420085768cdb06cc2b046418c8219560cf8ec68c832bec0c98b248c3315ec08845eb8776026c44745bb81320f1c236834d006e26ec48745a5963a31322d0c09b1d85164e053866c8263094c0984387820e0e1a196c5a50c8216842f5805f095a0cb22bcc253026218822b2c037068201e206dc093079a036a193c3271b21113607d8cfe881b147c30c824084cb2fec2dd423180f61032074c05509a2159204ec09d11de03a477888eb0462204c55b857911c908c604e853701d30274118839b04ca204c07480ff150903a611883a1013a0e9c1f887c50eba23bc1e385250d921b2c4758e8111ca113428b8521191e08e431683091a3e03a40c4444d91d61f14118809d11de3a0447283a1074e0fc41cd86c90d963254690426584620e9c132888911d5099604e86c90d961954118809d073615b41d383a10d921b2c12688d911ca113411c84910a9502764788265102623bc04e88cf0b2615e478b88e5156e1f122c9c8eb0b26041c3e2809d11c2233a2c9c8eb04620e9c1d0839b1ebe105a132c26511a223aa132c8ef080a02742bb8265077e08c4292861f0c021724689426584ca03a43ae426584620e840d042318eba099447585930f8a027446788ef1d0223941b581a101d2187c30485d304612ae60518a170362322a2c9c59310261b243658ab1988e028c50b808d1b11164e13288eb0b262ac44728ab7013a23bc11a805716352ade04988ef00ae038a558c26511d615e4477459384ca23ac2c988f1080222264778057013a233c2bc88e50cc6222411a8ece8af3015c0718373010e15e22c9c265013a15442bb4265813a233c13287c511a2204c2c988f111c335ac47748d984ca1f1479e88ee8b2709943e288d11026397c2b6824d11b223946b9859291b315b42b086c90d960f242a4844d1d81234607f86c90d96038c040c2710101099636486cb020e099440980a3142e019c428ccef01c5099604e88cf1de223c408383870676094c3ae835511c21f042e582318d32222209ec0990c6d02de69c8db4813b1d7412c809d19f223c204ec2651026027408488eb00ae23ba04ec55104ca204c55887c5013204f447588ef1d060f1c2cc80e311b2021c01b8daf016e21442c88ccf0bce027447081e706aa0a7c0e18230827b0994409813d11dd099613280fd0d921b2c4684ab1820a038c08588eb156223ba160cce70a9904f602b83bf01c609740438e830eba2ac42bc87c5013204f41604ab1810e024c2bc4a7f87560be252ac11b022e087a3e7c43b0f9d289e13a8242823b04745a3814b14fd047608e815114fd285e07d80f094232f8416e8a5493870b745cb454387fe150a486c5271219270646983f080d30294034490d8a36210a473c46f1a851ebe42483668f1b0d1c2a045f39972211a1f0c3f70a52027c73f86230bce17cc1f08e9e8f1717ec002878b10b60764399478b83a2074c3b547898802270a3c3c51b01e5071e08b8119038d02860508f468efb149c31847739e6a0a223b3c7671912315c26b8c588ecf316c63084e318c91d663ac8e0f1aa22f323accb61171606445a946078f5e181c5c0474b840e2dba392c1fd0fd508065ba820118491a9612b8618896f12dc352470f819205d474e46ed9d4e038a362c22d020a352232bc1a3053d19561f1856d0a96112c5c98e5e8c3b372421a456586aa12ca29bc27d19150e1e1e88416864f17d42fe40b98b9602e430e8d0905630e1c6f840f3864e1e343a582b10f1214dc3b381d70f16149c2b2870f078e03cc32a85770eb215241288ee681e714dc3b383270f1a195c126825304a21c943ac80af01e5195e3c585370ece159438783c70e960ac43c481d7064e1e34660828b08da173c3b98a270b311596193878d0f16149c3a582b10f1214dc3b381d70aca1b1408383d10b32105c3b9833b06aa) (ReplayFast.packedGroup 6 0x3a407786910d260d0c0568429084a199c1e289eb0d2e15dc25689e50522095c1208dd513f21a3c14c821904563ae4242867d08463932148c9e513f20a6c148828f01c6103475c43c5885e10a44f584d2876f134c34b83b3895a0d7651089e4826330fc09885fc81cf12b42958552815b03bc056863d0d2902b605680e90016039403786610cee1bdc07384ab01ca0d74086836392d62792073c09900be0d1435e80e686bb198419786610cee097437f805f095a1bec0f586b706ba29f42ce86cc86bb19dc330800b0d42012c01a81d1144502b633080e90556003431e869501de1bdc1a289f50dde36442fe86bf0c4e12ac126835d0d9a095437f8557015a09021aec4ab19ba1bfc25682530df623c436c4359868a191a198c343077e0aac1b6800d055a002c4fa868f1b22180430185c90bc6186c6c986830c8e239c42384ad0d120b1434b42f3855627d4347800d0016225c33c868285af078414542c587a61e22085c5090a02042a152c7eb0e9608020aac34506861dda085c2ab055e0c72074c9eb0dd6042c33780e90da218f43458d6b0dd1042e08580ef0dcd042e37482ab13ea1b9431e868b00ae03c664385ff01c632ac043863481d303c433781010d160974375810b0dce1ba46df86c7045a029c12b89e501d20e9c1218657044d03c6374825d0dd6149c155800d016603bc37389e501d218f40718397179e1a2c0438f411a4103be1fe89e481d7190436540e9824a03f43454081868612b4193407d80fa03fc1fe89e501c6250c04040b78a5614a4462407d81d6042407780eb00fa041c05b80e9131a1d3a074c107016e03c4074898d0f7103a6002824f02aa35ac0748571076612ec1cd862a81d3230c2b682f3114600dc2f08c9d01d222b20aaca170a96129c46040f1931a027205bc00509aa02dc0aa87430f5a127c2dd813d110203c4446415589aa00140aa856d054a0bcc2a3874708da08d462242a5849e0b140f082e30b420eda0aac24f013e05540f082e30c6e16843de41558e0a35ac3a940b78ea20784445809f049e1eec05b828b0b9637bc46280f1114902de01b83c5016e02f2077c0eb00fa1ffc38d80ef020e1e6c0aa880b1ace20320aac1070f3600dc2b8880d1ae63712077c80d01d603bc083879a81df03ac03e81090ffe169c401871b000a0784077880f01e315b417940ef84a22382075c07d054a0f4420c89bf01e203ac3a8871b0e861d4c6f589bb0e9d03ae1e88417067610640858005137e03bc3ff809d111a03ac1aa888281df0f4420c810b000a26fc07882d301de2034407880b11a20f0c128880081df0f4420b833b0832042c00289bf01e2055407788c1118a03ac1aa88ae81df027c1fd83c30a520b144618355115a0b0c02f80ee858b14a40f08d4f197a0b8a152c07d05ae0a943dd879b0f8a0b142ba85710ada00143dc842d0f790b161fe8994854b0b5c07882d3078a00dc152880d0ffe026c1628dcf0a5215fc468857106ba265c4c9875d10090a9626082d701e20cc478382a486630cc407842d781e21d4438d87050e860f0c1ac841b0aea15c42b680050e9e0a9416b815508da0faa1acc09907f61d4429480f106c60d543a7874908da353c16186230bbe37bc4c9856d0ea50cc6198809d0b76222a198c0991bde23aa152c8c5111a1d4c3de8d67118505561278253111901f615287a11a96231419880050f420ff440783b30ae2230c03e80f10ea607842dd87bd070e0d544588e610b16025c6e3859280fb1e84198880f076615c446180050d721aec083841108261ef43a985bb114e09ac1218241031607cc0f8807d006600d4542407d901e1d4c2dd88a703c202641e386b90d7602f42cb8d390b1a173c1468155012e0d644588e61068e01f20aac3c7017a165c2d8846f0992081c0aa43b38b6e0bcc3de88a70ea616ec68388c286631e842ba810b02121ef407884c111b20f542388097091200ec0288a8686170b0c19f84ad07ce3782177c06d1a890a9624582ef061600142ba81090fba097c20d84b501e21eec15283b306aa1ee423681cd0e0a1e343d9430b89160bbc3dd848b06160bbc38282530a4e0cc41b583c903421ecc44e87b90ae218aa198c7b5131a0ee428d87b903c23b72177c30b0bf6001412982ef098203c41e283310ea21d3c23682d707d70fac31c43318bf60014245830b05de03c44be81c31ad60d5419845fb85de122c2ba8e390dd90bbe4c682ee8663178445742ef821200141858331021200141858d6b0616042400288c1113a22bc1aa82ee866335ac3a842ef84a602646b588c1113a07844578579051612ac2e585cf199e34e4076890f00aa0bbc452430b891617ec08480ff000a1e6c33f86810e36263440581e104d6090412181f103e6062c185841108260cc40198037006a200c542c0971a1e0fbe53682fe866309ac12081f1048620341e38a85100a06841cf83ef066606fc1984a85901a202c340867f068e1e3451988d108de33cc04b430b87fa15242a5844b0a460dac1858de48bf7122c2fd83c912fb09ac5e781f1048117ee24583fd082e22547af448b87a20e1c0838d7901e21064245880d10160f0c0718cff010e201c486851b07b62c2c1aa897c89172a1408380f105a60f4420c847102160014129848b078617ec660448b820e03c41698471070e16dc24580051e3a))))) (q (q (q (ReplayFast.packedGroup 6 0xbda373ca2f019f2bb458f8813164501be1a9806e805f00bc0678a5a8c530ebc7ae40cf819e3002069c0270c51031606980c51c0d1b9643a83668db32f44619819516e91b5607080ea8d971b2c61846d3971a06545ed46d18da2314416f8a728da30b6416d8a768d8f1b1c62f46cd947e29e40ca8a528d971b2c5db46bd8d7a3162365c14516e9122e1cd8a7e8287050c24546c7971206545eb4143828605140a58a3e8d7f2a540ca8a9c82872e2453b8143177d1af65ea8195170d1a8616e8584819f01cc55140c3819e030c1d84697818e04322f4cad9151a2c8c2c28aec80bb03fc02e402f8bd229d403a8a24805b01bc017802d00dd183e50289fb06ea25e2206c19b18bd0ad656c819b164900662208019056a3d64206460d819a2c922f4c07700e22aaa2ebc4410032050c00f82db112239222bdca071412359223ac2df0bd1000622e84750c1a183c2bd85d7025e000415a469582de33620aec15d19c11a4e09f8cd887130e2467e41db83b61cec3a6469187762eea087c09f0a56043a347c8ed122a0954466468b8e121f2c01c87a28d13346411a8c36821714d4085468384aa1f8a33ec67d0e6600ec3b1467d806e00d4429467985320a5c59445f38be63c522f7c5270bdd19de1d183a111c919be0558e8c8ccf14847944665823e21ea2fac4ad0be919860ea81d70f2d197620982f887df343c1af8cf307dd19662948657907e14ea327c2510b4220f230cc03700721eaa1adc41f1c150cde036833686130054184413786b604da08bc1171d5117a60a5861887bf03f42f4438987be0e222c2c43d0b09191e13f8235162119066de8640823b04745194645811e1b0a19cc3ff0a6a3d12157c56b19410ab615682af06710bb6176804e824b093c092463b8c76155a320c2711e56022231fc0df1a6d05f61aa8da8822f045c08a817c83ef212c58740f7824e07da056c27d015a02a40058d58815b09f4056806d075e03da31ecd2904ea363a31dc4d10016344231cc685013918ae04388ca8c4f0e540d040dd8132043a052c0a501b9185e619819b16e917ee1df85fa8c2308246c543398672002a174c30509a20ba42ab448386c2120a2fac3430be9158e605829b15fd127612883c1050e127467844398ac6289a05ec3c11a0a10e404d863b0c7e34e468f80bd00ee062224ec3db093917ee17585f18be20b5a2f7ce2d052116be0f088448b5315dc62644398b523412088c11108ba10e42d745e9871e096c79545df9b7628fa19bc271098a0cda2ecc4c719ce153a2ddc01f08ba18422d8c7590b6216ec0c7819d16b116ee5b58197169d16c63ac8e0f033e2a7a25cc4c5001612e22d3c3cd1966339c690459796722cbc16c8b348b1b133429885568b171a7430f457195d62c540a28ad680f70d3c03d8c8289df0d3c277455b8a2215a22a3c61709d514be5888ad7040a2ad2264cb111632081c56b44c1841239fa25dc0af04ee022225bc275048112d63bd892500be20b224fc343166d004600f811105be00442c0448b949a2efc0a88b44890b28e40054471909a21b412a87f2887f0fcc701443182fe03bc04b442f82de21ca216c08b01e510961b78371048609140fb82171389106e0b88ce0881b10f40a2845d08e90256064809486a30dbc1b5835086db0db41b88e70881310244d98197133910260cf819313910fee1ca8e98861301cc184406189e216b42c38060854b23e447e80571029080615282010fd50a9639282a486a31114291430986120b6c2ec85ef06a10fae2978a8287cf0b7454043d5823e21da05cc25301710f1613a8840877b0f1c58743b78ae6223a02dc04300b50c2621f894880d303ec0344137861212da069c17b01a502c60588136838f071c3694183943e060a1d9c3c11a390d8e77d8ef886bb0ee433c4359877a3cea198c3c11af90c2e297889a826f011c09b42f382fe03340c042ab820a08b414f412583c235a414583dd0ba2347c6bb410b8276089a077c10b01de156a085c8cf168503be0a0814517e903a66a983af1a5102b62688d28801b09f4268806d1549002e077810b024a003407280ad01d2002c0378dd70daa193c02b8362821703bc09282f30216049400680e5015a03a4155800b13ca015c03784a712d6153433284311e2e27d4322410b884a2794683810b094e1ac467289b085e735ec092c9eb05e6049400680e501d2002c03783630cb90bce217842909a6049400680e501d2002c4f28991095a01bc4b58664824b27ac179812501de1bd2092c42f0852134c179812501d20c2c25680ef0df10c2e1ae86c913c90bce00680570159049600680ad024a0bcc217842904ba134c198830b02121be2198c1090de90c2e1d980e885e710bc214825d09a6003407280ad01d2002c2ba89e5024a1be437a806f12e61962006c63d00190a462f4863b0615003607480ad01de0a44006800b05e61a0c34883bf055627d41ac868f1b2218042e4867885e70a440778691015a03a419886970a4e0aac4fa83590d1e0fcc204429181de03a405682f305210cc60ef829085e71a441ac86670d22341c2b586970a4e187c30085c9191e145c75c8dd50d1d0a4614880e90d2610bc21489eb076d0a4607480ef015a0a444f586930d220d0c15589f50d1e364430085c90bfa34242f383bf0d2e15dc1858331020a1a24179867c8523) (q (ReplayFast.packedGroup 6 0x3a9404b807d1116149c19c417d80fa0fcc0be84070bfe32ac1da80e3010e0dec03e85170a9a0c641a481fd86261f820eec5271b0e01f20becdd71182038c043807d13960d2c3a7407d80fa077207ac4cf02f902a605487a901e907763a681fd0f6e077410c888704b2040440488f3017a027c12e88bd016e22fc120835d04aa34ba10cc1fd0f6e077408286c504ae08b405382230216079c04b81eb11761abc3588f39117a111c3ee41dd917a00140fe87b703ba22fc2008219110e14cc66e84ab0d0a077c3e38663012e22ec45580bd068e102a10cc1dd117e10041338809000a07f43db824f0a5209cc3f68663117632fc05e41dd8a4e0014133880904a60774443809f0b8218dc10981cd03c2076c0f788bb048a09040c184a7037a22ac24182e51141077600282671012094c0fe87b70d5e1ac4053826b04821d1410c80e1084e08bc04b81db03ba3bb46b888ba884f07cc1358c2b021625a45648f3908a608145bb42198482038c5898605045e032410c8adb012e2bbc518426783fa32343db41fd8166099c002842703fa22f2133c26704ba22fa133c0b3117a099c002842703fb07f44044267917a149c059827f085203f413388090132273c45085e106fa22aa214c8bd01661ac444a83df01c6202404380991c5e375c0d08591117622ac02f86fe83fb10a44438529013602cc3a686b107be001413882351bce02f40fe8d67025222820fec3c7110e14a445d8d7b117e094432781fd18760d941028ce716ed10a6057827701f2019c3588241048607c43c344278852221c12787b7084e35ec45d88bd0b420b5c3a64429884e337413780e504fe1abc35882430482125c0f981f1099a3ce421a8521021a2f3a213c7b7117e35ac45e43b19cd2164430a4339877e38f429d809d0a2e3a12178ca6d14cd097e335866908ed096e0e1831718f102f605e807d116502f612f8807017a221412d872f1171096e12f8807017a2214691805505e203ec3da83c101e638cc4548345031217f430086ff0b9222d44e888b6817b097c40382f101f61ed41e080f304b6001404d8339117214ac12880bd07b636c431f85fc8673096c002825f100e0bc407d87b5078203cc6bd88b7116a0bac30086090b9234e42e98b0f09823b6a178c25f100e0bc445c80e984ea03a2178c25f100e0bc469587b485e3097c4038d79110a096c00282510a561754079834f068a22d40c188a884b7097c403825b0d5a1aac46f42d18b9617442f38d1f1c89097e45b825f05a20bc4002824f01e6221466e84ab09a20cbc45442d185a20bc612e825e85a3097c00280f31af617ec45a425f917203cc6df888504be19cc2ca8f350f6a22a416880051dea025c02b8897113e17e41a585fd02620e2c25580550a850b46079825f0b2a22a445c8dbf110a015c12b89890341097e45c80f31b7e22142938253000a015c1db86ed116a1b143d58892844f073426f84da844b06740c88bd083fb026c10481fd1b462c3a09dc73902762eb40cb8b5c8277064c0cf8bec81ab0d1c1a088fa811f3c4c2158427083e023c06a822503da12e409d85350852191453282d108d2141c727854a81ab08940478535084e029c1e6822d044e0a4c06a88210d4d089e11680a70215035614986a501a9089629a8592811f14d405383cd06d6169c047813b044e089412f8e07076210c4168823d085610a41e684d90b61097e29a80a706d60f3409d8225044e0ce41fe84011b5a0bc404b843108f211ec4da8367143a097c2bb42f1847a267a047c13b045e08b42d383cd011e211c40d884b12c2393406482f106fd212e2d3822d045e023c423840107fa025c4cd84a70aed206e2d3884b012e266c18d881a909739342538488908f10041fe89b10a96025c2bb82f512b9023e1b583cd014e14d41d882d1085610a4007808f06fe0c4415644d9863625b41bf44d789ae305460d84d91839135e26b84e309ba308226bc4d7182d136e26d84e109ce31f226fc4df09d231ea420c197152120fe1df83430bea32d215ac29905360ad4315c62b0332067c584462b95a6067457045418a5e18ac26443f78686150215ac2b507ed185e30b8bee904339f411246f78dee1d0240dc54511111a0e1ed8682814b0f440528cee90030d1441840a5808602923f5c1bf194d1f8e1028b5e8fbb11bc58a47c581323264198469d8d3a0baa3e0cd3b05d51eae1df846f1b2e0baa22bc31708ad0d9604d83bd1a620d9233cc88b1b422312027c007009d19de1a2890489af135c60c456384ea19da1fbc6790ac503a607483f7144d11d626e8474817b094405e42ad86e20fc20adc15b1131071e15681c68b77052c2dd4011829600423d4c06d00163622144c253051107de1e081f68173094c05c47a39042015c48d478d83aa1e3a144c2890173172c05c8ccf1a120f741ed8bb28f0f0464007475d84f634ca07bcd2301ed0b961e1805f05c91d661298f090ef902ee04d83c70176331c73f474b87fa3c2a09ac4cf02691d2634287548e8f1e1c3b643f7837e03d21b4c3f706d118f60d481a70c791cee02a82e88e4b0d1c3e0424784e6091a087c10f01391bfe1a388e88df7021c48640398df600d401c87d68df71de401d87148df321943d446f78c32219a1bac37511ed1bd624884348dd71b4437546ef8d1e206a375cc5714ea0b7462746e98056) (ReplayFast.packedGroup 6 0x186c1c684ab0d0a239c04b40b58cfe1a04785880280f3008c407802300161ef403c85ff19561ae435d807d016e02f416380b5114e04dc0438635118904de2ac8850816b008c00587bd00f201f405b80bd058e18042e4834b118a272c1ae851b178e021c44680b5012e339c11789528257153418c81fc816f008c00587bd0702024c78984550a2e229c46280b580fa0d2c011800b0f7a01e430085e30b92015c73d84730a5e2234117809680f3008c03e8c870bf202f478988a6801701e43008d3900f205f4095800b0166008c03e8405101e0434681833080f305f405b807d0782008c0c48c83068a230c0c188b08017002c6918055016e05f409b80bd004601f430086090b1e02d40438e27114e00dc1a58078816b172400580af080602dc0be8137017a0dac01186b90d7602d401b88a70796179446283570a2e0c2c79c4137804601f474088c4825705f400580b7026e008c071808704c2203c04c807d078204ac1db8e2f0f82230a09bc02302fa002c1308137101d05f60058263001609bc12081f10e5e02cc03e8405021a2f3c00580b3016e01f420282470e5e043444a800504de090c66e85330802121407181a90596077c3e38f5f00fe2cac5828281164102de3a8800b004601f432586490ea609bc12081f31d0202f4333858d1e71002e0be824700fa101405b80b300160434139858d0482092c29680e31bf6097e2428f38849705f4139824300fa101405b80b3001604340028569035208d457e400b82fa02dc059800d04fa002c795824b078a38a2125c27d1e561d142c68a27001a002c1d7852d047203e479c81a7036e339c22282350861091e08d8119048d05f6011888d118a01f40be8e81017905f60118753004601f46ed8129114d02de12e80b700461aec1ef880e8257008c12e88c4816f04dc071808704ba008c44680b7118a04ac3028ad71622081c751413784ba008c03e8057118904ae011825d111a0264059807d01c6225411b88c50866021c7178dfb1a723a1409481a10c021d4c03f861e8047092c002812b02fa02f409b809300461eec3a8808700fa0cc469c86011bae320c460424b82fa02f409b809300461eec043812b00fa094c1d9402382fa02f409b80930256097c03e83bf1b7e008c00282531e2e099437187ad1b16081c302826b15b5008e133813704fe05f405e8093010e04ac12f807d056e145c1038023067215cc2ec8ae68047149c1df83f5013214e42658d390afe092c1ee83d70c0218bc1c985c70f8a187c29f845b00460c8c16a82a8867301f4293817d017a1ee429e88490f610ade293807d077e05f405e8093010e04ac12f8ea31b161c143168d1f05d60edc3dc42678a4e01f41df817d017a04dc04980870256097c594857304ce3a8c6c587050d3a1ee2133c51704be261c0be80bd06d635fa132c0b90d3d04de12f80e28257097c095817d017a04dc67f879a826f04ac38d817d017a01f409b880304ca203209bc12b101a05f405e807d078204dc30f86010b92121c6c5413782fa02f41e5812b0e3619fc340807d069e0d14405880502520adc6c68633026e1ffc1f5866e84bf04ac0be80bd00fa0b1c38d825f0f360f0440682651006099c28b8d8b0c5a347c641861f10160d1415b887f1009099e0be80bd058e04ac03e871b04be1e6c40682651092200a132c3c1006e0d2c2fc86010b92178c69c82651b15097e09582c702fa02f41c0851713ea1c6c1b5807d19a620341ff83bf100a362c1a2858a8257099c12f8005025605f405e807d04e2322c33586690f5a09443dd8235077e1b8c615861103ba2b22133c12b080605f405e836b00fa02bc4838e3304ee19ac33487050f6603e41a280671cda1eec1df861f0c0217246c58cd31a69097e095817d017a113412f412b85ca04aa0e3c0fd0b12002c23b412b928612140e38527000a100c0be80bd06d601f4138824103ba334c1c1812b0a2e323c31686e31a3e094432081f10e8617e444041c78d6e1ad43a8807d078205f405e81c706fa22bc1a281890c1209c42c781dd0256229471480550ac907760488640838f100c1b58cd282fb01f40be81dd06e6038c04386130a2e15342638bcf01062b520bec17d03ba01f41f981c701c6021c486880c838f0774695417d80fa0ed41f98db10bfe32ac0ee817d0a2e340c305417d82fa001403e83b507e636c42fe838b00aa18042e488ef09561544202854d0a9215dc2518501038e0c9c33c41dd858e099c07d81dc864f149c41d410b84d6042c67d42c780b201f2153c3b507e617c46d8426780fa0ed41f98db10c02172413382a70f5a0d743dd42a784ce01f42f58db91115099e1338e3300fa0ed41f98db10c021724153833900fa0ed41f98db10c0234e40458db9127e02d2153c07d06f60a9c6dc88ae854f0b4c691805500fa0a9c1a28db90ea10a9e03e8327096212bc1da83f31b62180469c85ff1956022c6dc82c706f202d435985190a3a0054153437b978a01f219cc77d0f75099e03e81dd00ae1eec03e83b51b99086669c869082fb0dcc13f89a3043205f403e83b507e636c430085c90efa229210cc21904ce08b444b8cd90a8201f2133c21906e61bb20eec1dd1019086610c807d076a0fcc6d082e504ce18042e4821906ba2032172c48507bd099e643807c843301f4643807d07e60dcc30085c904b2))) (q (ReplayFast.packedGroup 6 0x3d7a1eac5770b6e15ec07680050492246448b85490a2e323440e805901c633fc0438ddf12150856124857a8207040c40e412582461dac3cb8795024a196c07182150e520af6138838a8207019c081421581da0494071808707fa094c2cc8777000a0f0c10a838704b6181418c8f5f01e609244d38a01064e066c6d2421584a60ec4389412581da03fc08387291ad61c4a091c22101db03b412c80ed04ba255c17288350246027412a809f0a561e3c12081ef11a606844a0805f0426095404f8e12824703b43c782e5106a001412b82430246079c0d381a919b20f542a1894100be2a6414c8a92824703b412b878f04ba255c17288350556048c3f2895506fa026429389410bc2273c4974123929603b412b825d12ae0b9441a82ab0fca32144aa40ed800a24441248123106a03b43798125014e0fe41178215129627d415e810a87f324443c781d5049207b41ea8cd916c1085634289570eb22552092c911024620d43c781d504921f94086828d0b9e34e44aa8d030c29048e07682770e5e24443c781d5015e03e412181a7049215dc60540ed9222092407641118b7e094470e40ed922203b441a827119161f943c781d5013a026c14685cb01be049425b81ef12aa026c14685cf1a72243c2e485cb01be14a41e386591a7e3494091811104290496488895704a214ac6ab40ed813a2444076894107f204942e58ccf1bde3cdc39d895687f31e3448840ed813a027c488824f0f1e075402f80ed199e172c76441259222093c76440db876e028e1358e9a80cf036c483806701b6040448b809d0a52322c126844d121618c428d86231a12028c778817d1232021c1fc83db1085028e06d80670202245c04e8529089a242c318862d1a3e028c07d8911057236440438d4108d5036e033881d01b615d441a40db80ce2074082856f107220dc06d809d024a145c28d848481b704142d1883301c6021c28d8dde80cf019c29b872900ce008c41980671de220d406d8c86890b0e04419406780ce20e419686fd0907311c04687a880cf09fc2a880670aed11de1ab8c4680cf11dc196817d00ce250c1ab447788ee096c4198483049a038c043883704821df428d800503de18941248ed284b7024c12d448388ee20dc3be86231a12374c1ed86fb01c511de2a8827f020e15da239c7d5126e23ec49a813d105106362128473031e06344d3447393a6064c4d0445b9ebe0bea229c8690e7900e601c86f8886b2fdc5e5819717dd10c662c8b8703363002215c62b164a2b640cd8afe83bb12140ee410b890a042a052c485014910a62428640884f1214743440d890a1d2a205c48510a1101e2428e2887eb121433343ef890a18721f5c48507dd0f7e24284ba811312140444295890a0a52157c485055d0f5e2428dbc8143121405043cb890a37d21dbc48514c90ece2428f0a875f121478d4393890a12f21c7c4851a8d0b9e24282e6871b12144b44117890a045a1c5c48511c50dee2428e6c815712140554379890a343a1abc48519dd08e62428238867312146484323890a10d2007c485001d0c2e0c78bd285d30ba45d2819317d10ba60cf819716ad0b5616a8b89081a300a16ac2d50332067c60d42d5974a06745b442cb890a0dac18586f4824f049c6918cea858f11ac3e18768856f0e841d38cd48563275c4f38976855326b44d783f084cf02e4131ced10009092e2d782ea848f0924002423187f6105a0fec5b10009077e07f80ac82fb03fc07141378b9e34e42e58d09199e369c1588d7c824b038c04983bf1cfe189465580870c1604041df8e7f0c46342429481251c0604dc6eb8832826f0d3c0794125890a1a341ed85531bae2144255883301ce1e9441740db8c12174c34c8004817b0d541c340b784a602e414540b59c66043204bc19f16d901f60838f0480f30c1c248831c801716bc641400580160014382807d000a01e467f80bd01c6021c676861280f301f407d871b00ae1d42011c9f506d610046694005812e001403c800b00fa008c4f585370cd202d405e82af0f761ee41df81e105d6180c30d80b70a9a126c277884908da1ec205bc07d001601e40118537016a02f43dd83bf0cd227ac15787b905d618042e485171cfe1cbc3d640b580f2008c29b8097000a002c6bd87b903c202d403e8079004614dc64386010b920ed41f9800b069e08c402a87bb1cfe1d743d640b580fa01e40118537012e0fcc002800b0a2e15242a6856b09361eec3dc834f03c208c45258055095617ec1268aa4804701e400580230d761ae455887bc812f01e401180fd04d21aec35c838e80f301e412e8005026e01e40928cdd095614cc200800b00fa077c05b879b016a202c0538603069e078430d84ed09d6239c468849b012e01242a68cb1045e036c28b80870c2602f205bc12500f2077c09b8cdd095614cc005807d065e1f1c3d980b7115904de03c812519ba12ac299807d101a0cbc3e388ae824b01e403e813702fa222c12e80051af60494460417d826e01e4005817d04ba00120bec07d00ae250c6bd80e3010e05f43d6809d19fe0d3c4e580bc82fb01f402b80e3090a35ec12781250b2a1ee4456808d1d0e0ba209bc00b0f3604dc3ff40b580fa321c2fc80b5017904de03e880d077e1a0433f80790a52361c05e8381055e145c405869d1cf502de03e83bf069e0bac2fd8603049a) (q (ReplayFast.packedGroup 6 0x9f6673842a845700140e98709031e1c5c0f3856b021e075c38a856d0e220efc321800d0e1a0d0c0c486010b9208ac28b8e7f0e5e1c1a115c27d0a9a126c52584ab0ad214b4298825e83cf074c384818f0e2e0014124868883a7063c12e8716831f0b94380827f031e015c38a418f831e1c246eb818f0e120014087871503ce1c0c0e9846f04b208ac147c2a305320a7a115c27f0e2a0efc0c78709051e0df41fb870c83cf09fc0c7870901c6043c202800504b2079c752829f04820dac1be822b1bf6181438687af1afe0d0c4c7427f831e1c241108710831f09fc17287010aa21c540c7840500ae0b8417ec57704ad063e0028711131a063c17e810e85cb09c412082e50e12190c38a858b04a2168c383458b85ca1c242c580051e6a169438382491079169613882410c86168e0f883de8b2309243b9458f8c2603ca17ec7110c860bf410d871685fb075c386858b095a1074380418f8e220ff41828355000a0fc41cf8da9194e163c0df81b50e1606340c782fc8b1f1c44002858b0e0215444c6812503ae3b9438a458b8e22190c15e45899abe03ca2c0c895034115fe12080af03e20222212ce3b000a04542bf8581032e10940d181a7006116062638cdb13ed15fe66d89ec89cb15fc27284e9142515fe4ed84e313c5063e18d818e889332cc17ec11506e20e5466c8ce508920bf4007457384b2090a2b7c9b713720fc22b2c9b7033227a22a9c5350bb611a2134c4c704d1136e11f829e8977250c205429d85f205e417b4041897629a200ac2dd0f9e0054020429983ce33640028299053a14740f3829d0532336426d4541896206a45bf42cf859e01ac19940d381a6012a29ccb9f033e31da297cadf166a067c590403187460e7c1b880308a3b2b5c58b819f162114666178c41033e2de2277ca150815137e54b86bf033e137a276c6bd09da065c0cf8b5489db2f940c98ba089d728ec0cb8a4689bf210454b44db8a8a132226ccbeb18ca064c5d444d7871605f2174c2e90d8d10561fd8414805b109c016430986122b82268ca2b032628a2267c9c104810a2e128828b0b9617446848d1f1c123412266cb29167a067c573422d89ba08b209cc01502710fae1358f2b04821d140f983228237046c289832284b70f3c1f540c582f603120c8c10704b5063e2128191031e065c4f1419193a6064450044cb954229640398bf2898307c411a444f889e297225ec3cf04d602ac28a87451e960faa178c37b1c4d0116022800e806300c4007423f81c2181a051c26b14aa028c178823e896f092425b44bb94e2065c52844b78cfa1a2a258c6d909622d440cf8bd28963064c0cb8b7c895f10244d084a3936606744d34409881206640cf89e2881328040cd89d2832b10242128a01032a269a24bc2fb05ee012c1d580d2830b3b8411a81848923124460b448d892e128c2468a3c8947066c0ce8a3e892f298c523819914f112460cf8b66891b067c52d4487980e067c610448583322e62227c19914810b2e0cc8b96828f113c1654113891a014c089401f803e16040a3445993b21f2221dc9df13c20fc2030c02100c10fe6119823501920602114c53304510f5616383d506a60f8619786770ed50f560768353065d0d7e1af834f069620a21afc72106921ca2197c32f12060d1c3b4432f869e0d0c3b2430995c62b745458a2906122b7a18ec1d503ae1ca2042c085001d0bc60f8800e844f135c11384e509b50b4673c85c48597112428642c388d20c8a134ccb3063908b621d82d908b23d6a09cc43b05ba16ea087c00502721e7c08787e907ca03b408787e902721e7c13487cd045a003438987db0fce07541a283bf108a0622116c00502721e7c08787e904d209243e64139821e1fa409c825d0f9904e608787e90ce204e4076821b8ada0f8c2a5844b079504e609c809d0b861f9a09cc10f0fd233743d084d1095603b43ed832f0e25043e11687cd048e04e43cf822d0f9a086c08741398ce204e407682bd857a05f2130c6271e0904e6002822d0f9a04e4057809d04a21c4c124822d0f9a07543b987e6827309c438980f900aa01b43ed834505a2098409c8c870c0217241da83270fcd0986389809d000a08b43e68251044508b6172879f045a086c04e422d85ca1e7c0918dbf0fcd086e3f381390a361544116826104fe1f9c2bb8405000a086c09242618fce04e41b987cd0246015c376422d8fce08b43e6812300ae095e4cc8994845b1c4c3f38549000a145c10dc1d51dd904e62a8807d0fbe086c2a8807d02721c4a10dc0ed1a96154409180ed00fa1f3433883fd06d61e7c129800504d6092412085a5034230ac1b1821b076504e62a8807d045a04e43cf422d8aa201f4202826104da09040f880af080619c43f38577077e15242a585170a420b2c6c585350c5a0bc468f85f90fa9088e1248f1e827315441b5807d0fce01640d083bf0fb60d1430f812b0c02145c7454101848e0a1a03ec07d0246250c08288f30202038c302808701420b0c04e822d04ae088c20585410992148c2228ea5027215c443842c3858620dc15c883285870b0c4ad8dc3129d0b0e15c8dbf12a1040e291836f19a901f61ea83f9080a04941c3810306be23ec1e8807d120a0b0c48b86d7020e096c48583b90676038c28d85f307c2216c04e822f01490fe61ea83fd070e041c0028249130a) (ReplayFast.packedGroup 6 0x72e302842a830f1dbc3b68527031e061c6f4871e830f1db40c780ff1d021da20a1c0bd0eaa050c38f864d0239050e3b6818f01361dbc295859d0ed226342cc876b0ec60da41308764817b1db405e80e781f6041c38f80570ed102f63b6876f0eaa14ac1b980e3010e1d1c15c835d10861da431183db017a3bcc684876501ce1daa08ec271015102fe32682e70eda021c3b4876b017e33fc0c380f315ca1cca05fc76b0eda1da41df8087017e1d540a1811d065e0fcc1be80f2817f1db40c7876b0ed20efc04380bf0e3e072c74981888397160419741878ed233fc07982b913961d5444b82c682871da41df818f031234ec1de411d831e026c04387691d2a36c201dc56d0a9500d637b803b0ef600d43ec404583d2336402240d984e6090a057c4d905c2065c0cf8b5a808b03642808045000a07ac0f480af046612c2057c0d90a02001402285090a0e02bc4c681eb039a2ae408e81b104f2137c075824d02860334258414385d2065427684eb05be01cc0a182a50eea1de42c8877a82870f4c17d82ff074a334a08ec0450485036625380d88217085c12140d98a5a011606c810b01b201140d181a70352001426a811d0a160c5c2d3411d931a0b440578ab901b201140d181a5000a07a4284854d0396114417d8187023a09240a1820f0da21fc402c8860841f09fc519411d830e01142848005131a02bc16880d90a9a06940f481eb1572072c22882fb034e083c08e83f6841f07ac1528d45040616ec2aa4187808a1424002898d015e0b4406c854d034a07ac0e5845105f63b140d380e3010e35141078249030e16fc08e418783d607a40c3420f808a02bc16881a3131a07a40f581a501b21534071808703963b1412081ef0a2e07340a1820f0b7a17341468187830e217206cc1a905a213f402281a3034e046425283eb006214d423483a519a901160d181a5035202bc02284fd094a0b441f582f50aa5011605780051572069c0f481a50346351408c898d03d60b4405382f5043e39741d083a70512036412483f703e23d7c08f804506110366172828905a202bc0538005034a068c13b89f505ea39741d383a119be069c6a28119131a07ac06c84ef010e09247af8187023e0c2628c85410b162a4a0c3c1eb03d2061a172c2d1015e029c0f481a305ea3974299810b1572069c6a2898d03d60c242b882e50ff50c2614480af000a2ae44c681eb04920dda172c87d10ba1cfc43c86a910d50a2616880af014e07a40d182f51cba14cc0858ab9131a07ac0e686cb05ca21f442e87fb051221e2172c0af05a2029c13b89f502162ae40d381e9034a068c6a2898d03d6337c72e86cb075614cc2a58d6f0a12145c17b82e5061201641fb887b0eb221ba184c51d0009061e42b818713962162172c7fd0fe21fd43f987190fee0d04172427785a206940578d6f08a2072e12083eb0a26023c291410b8a0e152a057c98d000a07ac13b80af021a133416881cb0216068c27e827703d62634057810d06362cc459d8a3710262bca085c11903d607a402584a5004e08ec08541cb89ea0b440f4830919ea177413581ca86130c6c28184fd04ee07ac4c680af021a2ca400284d105f600140f581e9096d02be16880af08e209dc00284a7027509de0f58277061207ac002898d0a02171c0198119034a069c0d18031080e04344af8cd28613171c01985070a02142427d898d000a07ac0f484d50a5e04640d281a703463514203810d061114be0f58277800a263428080eb021a0b4413b824286130bec29783090b0a16c454645858b0a067c2cb45c783d2001428085d503d626342e382d10a0e1424691810d0a5e03ac0c381a30ae207a40f5823a8bab069c2ea45c785a2140400281e90b8e02bc69184710bab177427545c78a0e14044c6800503d607a426a810d01d6069c0d185c700a20b4c12385e88b0b067c5478af10b0a2ce22e3ca29145e067c51a44eb8d9a13ac0cf819314ad00ee37b86190076063a2e0cdfb048116fe10185550ec616ee19e87688b63050c36881d28b4f169c2d7819f15122acc5e48c7f0d4231d22d7cc6318aa2f0c4098a7a8b4f2e9c5ce8b4d10262922168c1eb03d208cc16845a584820694122458b864a155610187648a5b04ec002411d89da068c08e4471834a069c07c418783d607a442c8733068a0d2c42a818710a50b8636984d885a3250c170800503d607a44c68d7b094e341c27d85090a0e0b442588519034a069c0d184b30a5a2ae4298847104921b2a238c4710aaa1cc41a2884e8aab094412787fc8a6330ac61c819f16ed0b8600281eb03d20b844c684a705a212c40d281a70a5b101c21fc10d0a390b8625382e7157207a40028ef303d6341c2a6850705a212c40d281a3048237ec07183f7134a198c1bb811f05c21bbc5bb43f790b201643f743779226016440f42e185c2015c2938d8710310b96293843e8407080c0a8c34b06ed052e2aa800509ea06a4174811f05ca05440a584eb147d054659f81970bbe05440a28a4c85cb2d2c5d2814b148d0b863d189148547317c4098c5284ff2ef4627881318ad07e60fd81f912e908ae5ff8a5b1806204c5d841e7831e026404d871c83a71cd43f8805f10bd063e00281d30e12063c38b81e70ad6043c0eb87150ada1c441158701021a170c3838cdd1dee12ac38683431496126c32a854d0352)))) (q (q (ReplayFast.packedGroup 6 0x1a5412c829e81df131c00bc11701c203bc14c8016822f0a6400280ef0213151421540ef81de020c071829b0c0d03be08480ef179e0a6c11f40ef81de0dac18d8d21072e3352084c0ef0532001412c810919aa0414207410985320aac469410381c6020c5e740ef800a0ad407740fd8412082c5c540ef853207f411e84da81af23dc04587ca81970e7c1b782c281630f0432840ab87c20cbc0764089814e0dac04989f51ac60f343c4822f01ae00ac176404f82ea029201cc65307ba1a0a01ac50702ee07b2010c1a106cd005e2898545000a339c07189430a2e07f44d884af0316334c0d08f5f028600d41f78437088a0b5401c802d16ca0b6402780890536005c0108b6104921dac48283450ada03b2010c2d90032047c090822d090e06e455f82051761005e16c822709c606fc0dc8ac1154e2dac5da8017028a008422e8891025d022628b851301c600146738545136212bc0fe818b19a63d7c0a1803512860fbc22282d5007200b45b282d9009e068411e8545011215a4113839b075614941bf82f7125224d42b68d8701d902262a28ce7037205fc077856d181a114c076404f9ebe068405584d3009e022407e81230162016440040898aee0054208817d08e6043c17d84970066390c6c2809d17f237144a2404f92860a6c2bb801502fa130411d825b08e500e6289800519ce15144a189b1095e038c0fe803507de111416a8f5f0286334c11e898d0a1a130c0df81b901ee00e414d810d019a0bcc246845b02960fdc16f824910ce1fc41328860807326340bf80ef141a0fdc1248616806b144c002854519ce12bc4d881fd01c63d7c0a18cd3047a250c20f858d0a46198c63c8e2706fe0e7401a84b91bae14340868479011208ec0278617096e123201ac513095e07f40d0823d0316145c016857706c603f414d838d19d6001c026848d022e122401a803905aa149c3fc8ea30fc62fba055c22709ca0684180402d839a040c4d8802d021203f405580ed016201641f8830d060a20040a140b183021e52055c1cd020626c401689f1039a040c4d880ab1ebe050a055c1cd020626c4274813305aa118412e8300805b073408189b1005a3d7c0d08143015603b40eb832e81570734081802d136202ac7af8143034209cc5b18a5f043e01641f0831d050203ec1eb80890982185a055c02d0aee152a016c1cd020607f44d880e1043e10140be8d0d0f1600ec144810f02ce04940ea881d122e02641e38527005a027412a8b63037606f42a18f5f019624140a1832506420e22016c81d031602ac7a5800f0afa24142f088fb079e02c425e825b0a2200b20c0c10901fa03b402b872882cf198448c80fd024620e402b895a8197032c0cd819d171904ce27384e10195041e1eb80888207102425140cb98ca06645d440c982b23362060c3fd1cad025604a80c102d2001406482351a3233742a281a90da9032604a80c102d2250c063822f012637ec21080c9030e069412040c98896151414a82390cd9030604a823b046603042998cdd04f206ac0d4810b0451025604a8423047608cc0638d190a8a10ac00240958206151404a8ce703f902560838095037606fc66e855b046a024c2918b0d088a0fe204ac9430206041c2b58401012a11141a8817b019208d406080cb06ae388475e40c984f20ebc0558513045102564a18107019208d41fa827919ce060404a80ab010608a2064c1070192339c0c041079286059c0b2810702660d5c0c241039a3208d4200854b0126112c081408f8a42147c0478322820f056421140a5808a07b200ac38704fe005418c821e802b001413f80a5070e041c05983fd0322343404680950c0a0c642a6848d1ebe0c5c20583510812006c16a89a11356054c00a427f820e0f4420c81ed04fe06c40d3824284ff09fc1cf838707fa3d7a13fc0a51286057c0ba81071cb6102a052c3d1020e250c13f841903da250c6868107014909fe686827f0b6e15141e8810708320e1c1fe80051ebe102467380a50f162682144c1d903ae02f213fc1070a9a131c264421f822a04640fe418781d600120a1c431092206740cc8ba081cf1d5446483470139035606a8905069a23d205fc0bd0eda050c0c380e7017e038a0c3c0bd1af6083a0a1c21f017b02f4079876d0286039c67f40bd8286061c3b48c870bfe32ac05e89070e3e1db413bc0571a0618d20f5c0e70ed9061e4c68276828707ac0798187028507ae13b876d03d626343b4818f078e1dbc2938d6f0a2e14ec2e4876d0ede0a24371876304fe389a144c6010c3e0cf4177876484ff1934126838a828709dc0a18d7903d509de3b5876f0eda149c13b80e7030e063c10780f301fe1c7c04c89cf04fe1d8a13bc76b0eda1dbc326829104ee0ae4205855905121d8a148c76b031e083c2cc876308da0f1c3b7852704c21d9419f82911e4204aa15cc76f0eda1dac13b8769010e024c3a38ddf01e509de073827685131dbc293853d0ed109fe3b7846d0786149c29f85c905220df43b2427787a23c142cc87650bde1d8a10fc56d07c600ec225864d0795083e3b58769041e1d542948d8701e61da40c785290a7a04a43b1420f841e1dbc20087690ed614cc0c7864d1d0203cc37883b30ec5083e2a885770aa219342a5820f080609c4054818719aa0dac079420f821a095a0f5c98d021a07a60228005094e) (q (ReplayFast.packedGroup 6 0x19c0ba810b03fd019e00a823480a7001401f8545040215cc0c089bd19aa0e8c1d080a311a500fe00281fd0ae600fc1748035096100fe0fe8045000a00ac27680d9007e01f400285730486091466484b0807f07f426e80af0366090a01ec0d5017900ae002803d0056104c18c80ea807b129c28481fc805715cc06c857680530b3409a402587e2090c1cf81c4803f0c641898414803b26042b7401b855a041a00bc2bf1b55004e2b28a06802310046e08568800709d42034001802226340008c65002606cc6028011080a000c01d812518d215d414480048027004401d8011080a000c0008c65024a005c121800503520a246024011802e2c94001800118ca004400980bd0e3e130c07d820f0ed9004e0128c05000a0004632801309861534673802c80270044001800118ca004c39382710a9a090412181bf024d004e0028025180a075c0e7801118d2000c0008c651402280c009818f00ce13e427b84c518b203ec38c8723067a1c840248cd305f5004e0008c651402280c24a8025043e31a42bb80030002319425f854d0a2e045c00e858e802300046328c6901ca043400d8c4b0abe00140128c05051201f40008c650036312c0018c6903822f0407280e1159a043427c84f718b2317c0088012803703940868025180a0014634800300023194014801f003607ac1298c3309861a5c06680d10e823ba43b040298006093c05f401f8f16007c0eb82530c721e5a012c00118ca06cc0d48242803f1d2405e401b8002319427d84f7180a317c0a98149029e006c53c8bc102b62e2a00ec1170859006e0a98013802629e2001c03f000231940018c0518b201d4556807714f22c940128c33085e06fc0fe4003832630cc00181770149000e01e8a7900062f040008c65036a2ab41518073062e3162001c001035e3192000c0030002006c00e802a80370004001801b003b055c0d5401b803a006c602401d8002007c00184ab02ba143200dc01f18b21384000801b0006056439e4001803e31640018bc1003a30142708001005600a453c8c3302e204e2014cbc1000200a4001402b980a001400f8c59000612ac03a807703aa2ab453c8b25004a05cc029850d07aa0e1c07f806f1bfd000600e8c05003e3164270801b0006335c629802b00ea01dc5568a790b8a3834670843705a6000462f402b8006007c62c801d180a138400d84ab0e7a051c2e2401f8006007c0c8802b14f2000c18b85f7054501860ea8004802f31a400b8c3280a704540298353038e390a029ce0d1bfe0414091402b8006007c014c16f1865007e66c8002803b000c0d581691865006e3498002802703346194003807e004c53c8c330006064c02740038006004c53c8c33003a05940018c59002629e4619801b180a138400f8b8b18be10f45008a030c1a37fc16980010051007e0bd801d8c1a3a7200dcb8b003630140fe81410319006e09f8b8b003a317c0a2801a803b1c3c5668a01140603146348507088e03f4633401b835a2f02009c013180a006c61981770355006e0098c051716316462f843d0326029423a81bc8027000c0e681fd031a2e2c0a68c5900ee004c5008a03003d000e5c5801d180a000c53c8013029a00fc6028c59155a01c45008a031866006c5e0801f803e0b6c014ccd318a5006e6028c5909c22ab41928071095612cc3c08e550e6d000e01f8053003a301410f8aad095631642868075064a12cc4c6877f000601843c1840b065a015c3914003955a00746028c5900ea12ac5c581fd00a612cc192898d0efe143c26a801b005200ac5e081411c92117c39b85ad03ca016c2c38783004e015c0014061809a12040254053803a301455684ab007e316403a832509c212cc3c0403f9402280c7af401d803a29e40c9803d809e30ca00ec033155a29e40c9801d00e6029401e815f17b204fc5568bc109e216ac2d98112807b316418b81a3178230cc0bb82a2803b2e2c0098aad18d206e4052813f00a600fc00e81a3178213c42d685830b0e00f400180b301ca0434592403f8026007401f4053827e2e2c0098aad003a2f64029803f863e0c9462c8509062e0d9c62982d3088200fa029c053027e01840decbc102bf057c61941b9814a2c940708e67159a30cc0bb815f18be00445e041ab814a064e14c8c688237111408d416582ca2f020c8cbc102b30564619413998be04e46598c52831b06dc5e041878232086a0c2c831027a251a031cce7062603840314181933e063466a417581c208c20b3c3a5055a29b20b0cba318ba064c5f3414b888a046c12040178536005a099c045085504be10181ea825b088400a4065938604b2013c0e3002e01940528175004e26f44c18cd4804f046400b8065034a02a4052817502d610fc2cc804d004e019400b81a5014a05e40ba816b02c206a4097859907fa3d7c0e18f10825f062c08c83950742105c72e80cb0b82115a032c1cb0626131c031c40f07e225ec4bf81991309000e031800300c9048e02184ba822f147c290832281df067c5af40c9886a08941858c32802f0a6412c829f01de090400b80c9083632cc34a8ae9160e2c0c4098a2c821312641f840ef853200140778ce7021103be08b8299024603bc2638ad48247096414f8005085632cc66c85f702b204840ce86e682432ce45978a3510262bc208bc117023f005c21941178532) (ReplayFast.packedGroup 6 0x35ac29388291af202a404e8647049a0d9203dc79d0012019c087801704c2063c44e806080cf00244c680d8807f036400440178056002400b8067002a26342a880ff000a0314239807b0af200fc2568060807f00ac004801700ce26342a8801501fe0014062847304a639cc2bc84dd007d005e0158005001201fc4c680ff002a24d43bc882b0fae094c00b8ed1026e021c0458d27125501fe004807d0012001403f893501a203ec3bc87d70f0a320a03fc0090aa202e203dc02b07fa00244c680ff002a1c843ce882903c200141248ed11056173c29383c70b92195c1938517104a153402cca4f061e1a8a00bc00903c2094c44e8061007e0cec182837d082a151400b403f83420c141aa839f141600fc4ed405380aa01ea00dcf5f03850026015805301a2002400d88ff00b223dc22687cb0ec60f0403f88fb05d618042e480ad0a2e362c47e40ad8056014c03f801b148501fe015805911ee23f400d88ff00a60344004844d0f960f04201876300fe36dc30085c913a101fe01585b502a1016601588fd00a6034464385ff195618d401583730012021c62380d6803700ac00d80090d9e02b200dc02b11fa00ac02c800900a601fc1b3806101a211ac07d87cb1b6e17f42f384030d9e02dc463827b0eba337402a84ab06560c0c00d40b78056014c068800901f61f2c6db86011a7217242018c81077a145c043854d063633544c58375141d01fe006800880b33664004c07f1af600ac02980d108d601fc20088150d9e016409580e30a2e021c30988f706d60dec290851f1b92002431d407f8056205402980d100fe016417e407f8056014c15281e880a7014c182835507fa0fc4012839f0fd636a2029c02b00fe20543b1898d11f61b3c03080d500a623fc00281d9007615b424d84a9094208e42b085670956151a029c02b00fe20544c688fb0ec6018406a84ad00a6001203fc02b0d9e0af203ec0d900ce02dc4154067805601fc2a8806709aa15dc068807d00ae030601582fc80fb0efc39082eb0c0217247a1854880cf03042a8806700f901fe060807f005603ec196855109aa15dc03684d501a201841b3849e818300ac2a880f5021a019c2bb80c1005615440338577132903d6015855101a201fc26a857701ea348c02a8e33107e018207ac3bf01ea063c3df81e1051503d61df80f501fb0a2c0eb800481eb149c3ab8c830c0217246ba407f81ca00ac2a880670aee20a403380d1077e152428b87771b1618b43718d1f04a2187c04e8e3300fd02de01585510aee152428b80d1016e1b7c49a40b78056154406885770a92145c36f80b703c21de206cc0671af602e2047c26d048207c44a183de80cf03446bd8067011e001434c85d11a3e187c19d8345066e0182047c77b1286357404782510b461d5a047cf3f000901a6034847680cf00ac03380b901a203640f4810d1ade1a1c1df85171b1618b43718d1f049a094464387451022023c41240d98172034402b81e880cf0344416877b0306001403080670b2902e6068893901b220ac3bc82530172088c00240d981a2091c06c87d707821de400286990ba2347c0c48183068a018206cc0d1089a322c495824d1a15034601588f901b2209c07a88d7049e03443e989310eea00142d081d505c503d601588f901b2209c07a840101a209bc299824103e207cc0868bcf112a0e4c2908d7e81b303f4397802b01fa23e40688d7b000a0034030836701b2041611a867a81fb03f446b826d0dba15fa07ec933005623e406887d3000a35740f7877503aa03f2068c02b126223e4068882701ea10046bd80ed0eea198c0f089270aba001428d82490cb23bf477740fd84a2026c08840d18dba034207ac931126600143ba81d5027a1f4c1248eed0eb2145c1c0892681e3094c1d840eb84a6093c49b8d19013903660aa80ed068e1dd2062c1d503ae1dda057c31118f10186491802b00c2247c00a87d1015e208c04c88f50ee21b6c4c6892103c218dc10d8924815f00ac030891f002a1f4447a87710db626340be84d71242021c12682d70b9e34e41de8d4b11a90186015892311ea0efc36d8771018a247403082af015e2482030c02b080a2494030851712021522030c02b11ea248c1df80610a4e091c32b406180561dc403088f4818b03143e88e811245031649180c5104611346238d6112390346241832c818b00ac47a80c50fa203444928f171245034606287d1013235ec490892300ae1dc4071808701610316491805719fe03c448e40bf874612bc0d3869a815f0bac051c609012f174c1314075859a03d2038c1a915fd01be037802b00e2015c00282fd0c0a129c099406f84a601bc3cc407184a61e4c037c00500cf00ac0ea824d0486062c12081ef1286094c072824900ce016408689590d1e1a642e685bd00de2534047838080df09241dc851b0cae14942c986650419019e01582fd008a2bfa01fc1b1066500ae302811f0056095c302803e8057152c302801d04b20a3c15080e102320c6c18982930a9209041fd851300560dfc1ad403f800a0a5c009c01313363354000c067007e00045c8403f807e3ad2033cc0b007e308a029c1d9075100060cd8000807f067404b402b8672152a00ec57312860014015854b1a0e0c641898161003a1054156800f059e0854055402b80a600fc2a284a7005615cc06c83130aee))) (q (q (ReplayFast.packedGroup 6 0x15601c898d0f2a01fc00281d7025a063c02a805d0e5601a404c80f3077601ae0458249160101a603f8039131a1e5400281d700d20924096818f050a021c09b872a80ab197c02a80690122109a034c36b00720ff46698c7880ab015401c812d031e03cc034817d0e561e9c10c859e80d300e4182835502e900e6002807f00d21d7c01c82490cbe1e5417387990f220994047872a80d3197c01c879500fe0b9c3cc879100d2063c124849c80d3197c01c879505ce1e643c88c8d0e5637bc2fe8c8701e600544fa403980fe001412480690072063c03f875f000a075c3c881f7051a394c04385d101e6347c7138359001100e603f800503ae01a426a80390e5e09bc66e8089048609240384069800a1e4403486090ba63b4403f406986b2321c03540398f321e443ca865f00fe00e40c7806d0f0601a4133872a80db01b4395832d089a015404080f280db12b41a1807f11de04c4035c0f31e26002201cc79900c21e443ca807f0166036401c8783068603746db80550bfa348c159872a8073018405980d90f3201fc01c806b04a601b4395406b8166018401c80d90f220f0432f8e33016a01ac3958b2d1636218c6be8217043a021c042406d80aa1e443ca8d190f3201b406ec3430bea0372036c06d0f0503663af80d901ce01fc07284390f310396128802318790366138808900462c6a01cc7950f220364072875f01d209c4395803904e61e62074c18f00fe1e441e080e7001a03f43cc40e780fe0224395824f1659039603f826b1a6602243958b2d04a634643cc40d986860d2406c878281bb17f46db40d99952002206bc3cf05ed00ae015812e809f00ac027403d805600f206ac02b1c95034601581ea806b00ac01a40c58056035205ec02b017902e601580e6816f00ac10740b5805602d2058c02b07ed02be01584c0815700ac05540ad80560f52054c02b0f15029601586c8814700ac119409d80561b5a04ac02b01490226015810c80ff00ac3b6407d8056241203dc02b1211019e015881680c300ac2bb40538056207201fc02b122d00ee015890a804700ac11a401580560c6c188831707f600541cf837106d6005c257819502321534052800f057e011c715401786d61124671401586360c441f88cb3008a26c2005c3e3007615b422582948013005401f800b126a00ac0058009002e24dc00a80d1000a008c030805300ce20a4074872f02aa008407d810480cf00ac029802300c2002c00b893708020054068800500ae055401080e30256335467380950a31014e0118061002e002c49b801501a20e841b58563125220a41f986750eed008e0d0800b002e008c49b40158016005c4c68937002a01840d0802387421f1a00ac009131a002c00b89371de2043c00283e510521ddc062805f002a16e43d34015931a002c0048017126e0f94414856d01d5002e4a18005002a002402980670e420924033800b1de2034400a8023104a0ed4125800880cf14dc0054053802a002c029879d043601ec04d801500ce1c82029c02b0012075c005805309aa047407f80d1144e158c010800d00c20d0c11a863d17e501ee03d80d10012014c03e875680f7014c00a88110d82077c005401580a601ec3ab807b001200542e18778802b0054068407b801600240f0807b049e0b8c2e58ccf0e4a3cdc39d806080f701ec004800b00a61efc77880d100fb0d3c46d80a30c3d01ee072809900ce005600589430435002e002801700a62374004800b105a005406885c31271005600480171e62005c004800b105a014c46e824f03ae0a0c2e58ccf1e6e015425a8ca7073e0682005c02b002e00240eb805311ba002c068801502fa1f64043893901360f1c58080171e620022005c01700123cc4004801703ae014c46e86e1001602a4071824d010e07dc3ec807b0ef5002e00b800901f61dec00587d880cf01fc068405380560024033801712721dec029882d09aa09ac0028f310d32173c69c807d07fa00543ec86150d22021c49680af0d4501f6015806f0b51014e004801700ce1dec0f08d4b120e348c06880530fb101ee0048017089a0a9c49640678f420344397806700f61de4415809900fd01ee03380090f420344044805701c6021c1988d390b9e098a033c7a10e5e019c03d807c8113337425587a101a20efc397800909aa1c841af81e105d6292c300849b0b92153428b839900fe019c03d879c80ff00ac05980b1021a340a03dc72f00fe20ac03d877880ff1cbc00480d109aa0efc03f872106be078417586030c3613543428cdd0ff2345a03fc72f01a2135402b86851dee12240e9806106ce11bc1a18b3280fb1e74385807b80be01ea033c72f00ce1c2c068877900fa1c846438057011203ca03ec77901a217fc655872100ae022413b80f280cf03441a780670bda18241758d77070a0f64194807b9dee0182033c0d1069e00240f089f2802f002400b807f00f9005e4a18017023a00ac0048067002e0054071808700f602744158253026e098a04ec02b013a002400b80e3010e005403d80f110220f1c293806704d6001412081d70492195c08185170792070c69083150a990276015801500fe01ec04e80170012094429580e3010e08441b28646813b00ac00a807f00f614ac004882b048e037203fc01712860472033c02b002e002400a80e3010e019c4a1810f126a) (ReplayFast.packedGroup 6 0x464156800f07e21a8c05f82be80330064006804f185d006602b804f0a31005604a8015003a05b40b5806b098e002400e800b003232cc017800c802b0c6418b801d084a00542008f5e802b0114012809502d6055c0b6806108260052012c54f19ce04ea00ccbe318ee065c62b40158caa0482005c01907fa0cec0058305004a06a40d38334801700540048003069a00644c6812d021e00dc4a18341039a251403e8033034a002c26b81848067025400a8009003a05b40b4816b008229bc16c831b14d5006600a800900060d341a5804501d9005619d809500d600740d4801500de01c400c80d705ee0e5c1cd8cd5008a152c2ab806080330cec035801d0232025400a807105f6011c178804919ea013c019806f03520d4c00182d3075a0eac1d28cd5008a06940d38e5d0a9a155c07c85170a62006412480b9007e0d1c01d403f80ce095403d403b821e00fc01d808b017500663b38c2d18622dd400c8bb680e30254037806b003a06a408c817908fe11ec24581a50ad201c417c816714da0c1c12081f5064501c61cb83cf01aa3592037c395073e0a7200ac33b00d6007408c8095063600541b880bf001d005600a831b0a960c4405283f080d732cc04a816b02da0bea034c2dd05b60b54282814280cb0224215406381de3aca02ec143091a0b6c00482fb08f636ca02ccb65033a2d940cc8b9a805f28440cb802e80af0bec0048539005e067c032402f87ce31ca010c2d90011005e60782dd182900462b48060801b00bc0108017001a271c66d809502ae0042017c017001a336c5344011986230b44098bb6801b005c00681a900390036006801703460072006c02f003a016400b8021001a015c0d2857b00ba0184186801080bb0084006857b0826008406740578042015c2d74059804200bc006896512c63d7a017c017012a05dc5348017003a008404a817702c6069c01789ed13de3d7a017c003185e01cc54a8aaf1552175c54d40218636005c0228311062e32cc0108009005e250c1fe80590346069c01883f080b3000c27584ed006e0d3402e4021862232cc0108017008a00be2bd801d035206940088060804332cc1888017012a0c6c1fe83f106e2065405f8119001d005e0108003002e016401789d513a6335202cc01712c6259466a402f80ee27fc4fe8cd480430c6400bc02f00d60164031801700d20574010845b001101ae6598058802f016400189d3002e01aa031c059000627542fb8cb300c500be02c802f00060c5c035c5f700c501a602c802f00060c5c2fb80630455016602c802f800600bc0358069095e26c424681fd00ee06fc5b08c07036e2ec42eb8cd317fd01b61f6826880d7050c034ccb30bee0032031c06300ae15ea031c00d03aa07642bd80a9061a0c6404e80a50a9a0ab40078ce71d410176096810e80af015c27f85090c0a001402cc30d136212bc1f8402194b600846014057801a0054002405588221972011c413082215346698447091236cc2328463004500e61cf831b05ed008e06180d280430b745ff401b9802300c16c8bfe801b0bec37580088007001400180e3001a008401185a5010637ec1358243076e06a466e80c107fa04b427988950035008e006800301c6018c13e4021800600346738d070a8a04ca006c54d094e15342a48943014a33541d0836f001a0184254863a801b000c2a68549014a33541b58371025a2f3a001c039000a000c096818f1286086c07f800d0012008442480f3004637ac0f38de68047000c202898d1286086c00680090042152420983cf024a02f40eb83fd0a2a097c164884901e61534124851b140a302461a859b1c6e0252010c5170006250c10d8405131a049405e81d7025a063c1e380210492195a010c00d0012250c001821b080a263409280bd03ae04b40c783c70a4a0e446f5840d00d603ca006c9430006086c202898d024a02f4236800d0a2e3c02006c00307fa153402c80f30a9a250c001821b017a0ff4070831b1afe092430740039286015c20180fb031e000c05e808f004637ac00680f306d600141248c3700c23b1402281dd19a6339402a8382801b3a046f3809b0eb5000e0c7840304ea289c006872f099e126400180f31d020082001c943057608e41e2800280431d6c294809b1bce04a4079400d9af602dc0c78009001a03b4010872f0eb500860348ed4801b00246bd80b7031e3a04079836b0de200840478023001a00143c08249067a30ba02bc0570e4e0224068805d00120f0c036879300de01c46b785171b1618bc2e9810080e30f0c076846d1cc60012036c4011af6198c07680f308da3bfc034c0970c5d017604480d100ae1c9c78980f30a3601743ad8529013e093c1ae86230c5e333c06f85d3183e084c14383dd03f6210a02ec08900ae3c4c07980d10e4e029c02e8087011a031c034851b07721e4c037890d1d56362a034c53301b5017678980f3128600143618cb10492076c04a8a6d13a61d64162879280af015c04480d100ba021c049858880bb001402e80f313ea198c22a831b002a02944b3405d8492250c6c38e530a4e0c74173872c80ab151430b4039807201543cc865f0435015601c898d0f2a197c03f800503ae01543af8621057a1caa02ac0391a9600e44c6879500ba01543c184ad00fe00140eb841d0e55017601c865f00fe093412984d70e55)) (q (ReplayFast.packedGroup 5 0x26c2000c0110002002c006821f0c0a12bc00181a11b9210a46ae8271191a001c05781f501ee24f402681b706f205fa001c00d0016181425780010a9a087c001842b01c23d7c66981a11b92050c0078015014204b4331804300920d6c04280090056046c0ea8249003500560088001001a002c257854d0856068472180e100ca26a40c38c79005a0d6c2698a7d046e0052007c001001a002c30284af001e10ac7af8cd3002e019402580511352104401186e8802f00340058001025a033400a800303aa0744058401580c6185a009c00d05810046006800b03fa000434a800d00160322007c54b001b0004005800f0232124c25384a9062600340b9801100260e3c1f8846708c20db44e981c9047a25fc4e680e103f1004e18c83fd07fe27544ee824901550046000800d02e6003c1898319094e0464001800b03aa00441fe848f015a263a008c001015205ec001800b07e20db44b7400d8002003c15b831307f60c6c18c84a9094e124c08c8003001600340ea81d9015200441c783f1055a00a401c836d0852031403e805300be25c2008c3a507fe01b417b80c5131d003618983fb06360c6400584590876003426383f1074a263c17b8020801b00e40068008801f131c00e400d93ae276c16c843a8003000400a8545002615b41fe860500220034001800b06320c6c189800f149e005c004844300ea0fc40ba8019069a00f41a081d5056224ea00cc9db033226b200bc01506360c64000801307fa078c02a839f19a900560008605001615340098011001a18ac1fe81fd095e04b40068003082200b42098cd300f2016402e800f029606ec1f484ca800318140058001003e004e302800b0026004400a84a1128612a41898061080216341c740158c0a002c25781fd13620424302800b136212bc2a68011002a0fc4669830d001d0056030858d04e6052a008c4a70a96004425382c08023129c00584af1362334c00584a70a9a07f40c5848d001a01640348009136212bc001836108b6050c7a7848108fa01cc03b814b07d606ec0518aa0801f0bec004800d0022003c00a82db14c206645224015890a3042008c2fb00120034008801505be0b2c00b4015889e0032008c2d905ba28ca007cb9f03323052005c015023206a404a800b061a0c642a58509034606940d380a5055a0064007839f0062004402d8413004d00667af800a80231b9402386290021002e00580190a96286c50e8cd4803300540d381a3012a06a408c800b0032124c25483130a8a0adc26382a9004a335406581790061009650c820713fd00662a68ce70016006401a85188033005402280a50a9a025400580190622) (ReplayFast.packedGroup 0 0xa0004006800b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24993 : (runProg 6 (evenMask 217) (s24993,get4 s24993 0) p24993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h70 h78 h87 h90 h93 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5212 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z1316 26),(R Z6586 u94 94),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7654 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3760⟩,⟨⟨(R u65 Z434 65),(R Z5445 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1627,Z6870,Z1627,Z1627⟩,Z2673,(R Z4196 u86 86)⟩,⟨⟨Z809,Z5768,Z809,Z809⟩,⟨Z1889,(R Z7335 u16 16),Z1889,Z1889⟩,Z2881,(R Z4734 u72 72)⟩,⟨⟨Z1038,(R Z6248 u16 16),Z1038,Z1038⟩,⟨(R Z2204 u110 110),(R Z7451 u28 28),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3351,(R Z4885 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5276,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1408,(R Z6708 u64 64),Z1408,Z1408⟩,⟨(R u113 Z2507 113),Z7682,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3854⟩,⟨⟨(R u107 Z542 107),(R Z5476 u86 86),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1673 u94 94),(R Z7108 u28 28),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u126 (R u102 Z2768 102) 126),(R Z4304 u124 124)⟩,⟨⟨(R u26 Z900 26),Z5798,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z2002,(R (R Z7364 u16 16) u94 94),Z2002,Z2002⟩,(R u126 Z2989 126),(R Z4775 u72 72)⟩,⟨⟨(R Z1116 u6 6),Z6302,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u107 Z2233 107),Z7475,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3464,(R Z4937 u86 86)⟩⟩,⟨⟨⟨Z165,(R Z5320 u86 86),Z165,Z165⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),Z6786,(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,⟨(R u49 Z2532 49),(R Z7755 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3886⟩,⟨⟨Z594,(R (R Z5503 u86 86) u124 124),Z594,Z594⟩,⟨Z1784,Z7234,Z1784,Z1784⟩,Z2821,Z4478⟩,⟨⟨Z990,Z5843,Z990,Z990⟩,⟨Z2056,Z7399,Z2056,Z2056⟩,(R (R Z3078 u28 28) u64 64),(R Z4798 u72 72)⟩,⟨⟨(R u87 Z1192 87),(R Z6400 u64 64),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2249 43),(R Z7535 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3575,Z4995⟩⟩,⟨⟨⟨(R Z323 u23 23),Z5385,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1604,Z6824,Z1604,Z1604⟩,⟨(R u113 Z2602 113),(R Z7788 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4040 u72 72) u124 124)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5689,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1858,(R Z7303 u16 16),Z1858,Z1858⟩,Z2850,Z4618⟩,⟨⟨Z1021,Z5984,Z1021,Z1021⟩,⟨(R u102 Z2087 102),(R Z7425 u94 94),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R Z3258 u125 125),(R Z4848 u72 72)⟩,⟨⟨Z1221,Z6476,Z1221,Z1221⟩,⟨(R u45 Z2306 45),Z7612,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3652,(R Z5044 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5217 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1326 26),(R (R Z6600 u64 64) u94 94),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2457 u16 16),(R Z7658 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3764⟩,⟨⟨(R u26 Z469 26),(R Z5450 u86 86),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6880 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R Z2679 u124 124),Z4220⟩,⟨⟨(R u78 Z819 78),Z5773,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u109 Z1930 109),(R Z7339 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2886,(R Z4741 u72 72)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R Z6262 u16 16),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u43 Z2214 43),(R Z7456 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3392,(R Z4890 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5281,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1412,(R Z6764 u16 16),Z1412,Z1412⟩,⟨(R u113 Z2513 113),(R Z7703 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3861⟩,⟨⟨(R u107 Z551 107),(R Z5488 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7138 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u126 (R u102 Z2777 102) 126),(R Z4332 u86 86)⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z5803,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z2018,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2018,Z2018⟩,(R u43 Z3009 43),(R Z4780 u72 72)⟩,⟨⟨(R u87 Z1178 87),(R Z6316 u94 94),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2237 107),Z7483,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3498,(R Z4949 u124 124)⟩⟩,⟨⟨⟨Z187,(R (R Z5324 u86 86) u124 124),Z187,Z187⟩,⟨(R u26 Z1530 26),(R Z6792 u64 64),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2552 113),(R Z7770 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z3990 u72 72) u86 86)⟩,⟨⟨Z605,Z5665,Z605,Z605⟩,⟨(R u107 Z1818 107),(R Z7249 u28 28),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u87 Z2828 87),Z4498⟩,⟨⟨Z996,(R Z5851 u124 124),Z996,Z996⟩,⟨Z2066,Z7406,Z2066,Z2066⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R (R Z4806 u72 72) u86 86)⟩,⟨⟨(R u87 Z1199 87),Z6434,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2269 107),(R Z7563 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3613,Z5001⟩⟩,⟨⟨⟨Z344,Z5399,Z344,Z344⟩,⟨Z1608,(R (R Z6839 u28 28) u94 94),Z1608,Z1608⟩,⟨Z2626,(R (R Z7793 u64 64) u94 94),Z2626,Z2626⟩,(R Z4062 u86 86)⟩,⟨⟨(R Z747 u16 16),Z5697,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1863,(R Z7308 u16 16),Z1863,Z1863⟩,Z2859,(R Z4664 u124 124)⟩,⟨⟨Z1026,(R Z6028 u64 64),Z1026,Z1026⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7429,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3263 u125 125),(R Z4863 u72 72)⟩,⟨⟨(R u87 Z1234 87),(R Z6490 u64 64),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u45 Z2310 45),Z7623,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3683,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5249,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,Z6656,Z1360,Z1360⟩,⟨Z2480,Z7668,Z2480,Z2480⟩,Z3799⟩,⟨⟨(R u78 Z492 78),(R Z5466 u86 86),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1658,Z7069,Z1658,Z1658⟩,(R u113 Z2713 113),Z4236⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5779,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 (R u70 Z1976 70) 102),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,(R u113 Z2921 113),(R Z4746 u72 72)⟩,⟨⟨Z1099,(R Z6284 u16 16),Z1099,Z1099⟩,⟨(R u43 Z2224 43),(R (R Z7460 u64 64) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3432,(R (R Z4895 u72 72) u124 124)⟩⟩,⟨⟨⟨Z139,Z5294,Z139,Z139⟩,⟨Z1456,(R Z6771 u16 16),Z1456,Z1456⟩,⟨(R u113 Z2518 113),(R (R Z7736 u28 28) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3866⟩,⟨⟨(R u107 Z558 107),(R Z5493 u86 86),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1731,Z7146,Z1731,Z1731⟩,Z2804,(R Z4352 u86 86)⟩,⟨⟨(R u87 Z967 87),(R Z5808 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2043,(R (R Z7382 u16 16) u64 64),Z2043,Z2043⟩,(R u107 Z3042 107),(R Z4787 u72 72)⟩,⟨⟨(R u87 Z1182 87),Z6332,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z2241 107),(R Z7503 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3512,(R Z4957 u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z5359,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1579,(R Z6808 u28 28),Z1579,Z1579⟩,⟨(R u113 Z2556 113),(R Z7777 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4014 u72 72)⟩,⟨⟨Z610,(R Z5669 u124 124),Z610,Z610⟩,⟨(R u107 Z1830 107),(R Z7294 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u87 Z2833 87),Z4564⟩,⟨⟨Z1005,Z5859,Z1005,Z1005⟩,⟨(R Z2072 u38 38),(R Z7413 u28 28),(R Z2072 u38 38),(R Z2072 u38 38)⟩,Z3211,(R (R (R Z4810 u72 72) u86 86) u124 124)⟩,⟨⟨Z1213,(R Z6456 u28 28),Z1213,Z1213⟩,⟨(R u107 Z2275 107),(R (R Z7588 u28 28) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3618,Z5022⟩⟩,⟨⟨⟨Z359,Z5404,Z359,Z359⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z6844 u28 28),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨Z2647,Z7805,Z2647,Z2647⟩,Z4106⟩,⟨⟨(R Z772 u77 77),Z5704,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1879,(R Z7316 u16 16),Z1879,Z1879⟩,Z2867,Z4692⟩,⟨⟨Z1030,Z6146,Z1030,Z1030⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7435 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 Z3304 126),(R Z4869 u72 72)⟩,⟨⟨(R u93 Z1292 93),(R Z6540 u28 28),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R Z7644 u28 28),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,Z3708,Z5199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5271,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1388,Z6668,Z1388,Z1388⟩,⟨(R Z2484 u110 110),Z7675,(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3828⟩,⟨⟨(R u43 Z519 43),(R (R Z5470 u86 86) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1669,(R Z7081 u64 64),Z1669,Z1669⟩,(R u113 Z2726 113),(R Z4254 u86 86)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5785,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 (R u70 Z1985 70) 102),(R (R Z7360 u16 16) u28 28),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,(R u26 Z2956 26),(R Z4768 u72 72)⟩,⟨⟨Z1106,(R (R Z6292 u16 16) u64 64),Z1106,Z1106⟩,⟨(R u107 Z2228 107),Z7469,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3437,(R (R Z4902 u72 72) u124 124)⟩⟩,⟨⟨⟨Z160,Z5309,Z160,Z160⟩,⟨(R Z1464 u124 124),Z6779,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2524 49),(R Z7744 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3881⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5498 u86 86),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u102 Z1769 102),(R Z7192 u28 28),(R u102 Z1769 102),(R u102 Z1769 102)⟩,(R u87 Z2817 87),(R Z4366 u86 86)⟩,⟨⟨(R u87 Z979 87),(R Z5815 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2048,(R Z7388 u16 16),Z2048,Z2048⟩,(R (R Z3074 u28 28) u64 64),(R Z4793 u72 72)⟩,⟨⟨(R u87 Z1187 87),(R Z6348 u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2245 43),(R Z7526 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3546,(R Z4962 u86 86)⟩⟩,⟨⟨⟨Z304,Z5377,Z304,Z304⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z6819 u28 28),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u49 Z2576 49),(R Z7783 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z4032 u72 72)⟩,⟨⟨Z614,Z5676,Z614,Z614⟩,⟨Z1849,(R (R Z7298 u16 16) u94 94),Z1849,Z1849⟩,Z2843,(R Z4580 u124 124)⟩,⟨⟨Z1017,(R Z5867 u124 124),Z1017,Z1017⟩,⟨Z2080,Z7419,Z2080,Z2080⟩,(R Z3236 u64 64),(R Z4843 u72 72)⟩,⟨⟨Z1217,Z6468,Z1217,Z1217⟩,⟨(R u45 Z2299 45),(R Z7601 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3635,Z5028⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u16 16),(R Z5409 u124 124),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R u87 Z1616 87),(R Z6852 u94 94),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2661,Z7834,Z2661,Z2661⟩,Z4118⟩,⟨⟨(R Z776 u77 77),Z5756,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1885,(R (R Z7323 u16 16) u94 94),Z1885,Z1885⟩,Z2874,Z4708⟩,⟨⟨Z1034,(R Z6198 u94 94),Z1034,Z1034⟩,⟨Z2177,(R Z7447 u28 28),Z2177,Z2177⟩,Z3319,(R (R Z4873 u72 72) u124 124)⟩,⟨⟨(R u26 Z1312 26),(R Z6560 u28 28),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7649 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3724,Z5204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5213 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z1317 26),(R Z6588 u94 94),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7655 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3761⟩,⟨⟨(R u65 Z440 65),(R Z5447 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1646 u16 16) u28 28),Z6872,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,(R Z2675 u124 124),Z4206⟩,⟨⟨Z810,Z5769,Z810,Z810⟩,⟨Z1890,(R Z7336 u16 16),Z1890,Z1890⟩,Z2882,(R Z4735 u72 72)⟩,⟨⟨Z1040,(R (R Z6254 u16 16) u28 28),Z1040,Z1040⟩,⟨(R Z2206 u110 110),(R (R Z7452 u28 28) u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3357,(R (R Z4886 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5278,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1409,Z6736,Z1409,Z1409⟩,⟨(R u113 Z2508 113),(R Z7684 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3858⟩,⟨⟨(R u107 Z545 107),(R Z5477 u86 86),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1674 u94 94),(R Z7109 u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u126 Z2771 126),(R Z4329 u86 86)⟩,⟨⟨Z906,(R Z5799 u124 124),Z906,Z906⟩,⟨Z2003,(R (R Z7365 u16 16) u94 94),Z2003,Z2003⟩,(R (R Z2996 u90 90) u124 124),(R Z4777 u72 72)⟩,⟨⟨(R u87 Z1175 87),Z6304,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z2234 107),(R Z7478 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3465,Z4942⟩⟩,⟨⟨⟨Z175,(R Z5321 u86 86),Z175,Z175⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),Z6787,(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,⟨(R u113 Z2549 113),(R Z7759 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3974 u72 72)⟩,⟨⟨Z596,(R Z5505 u86 86),Z596,Z596⟩,⟨(R u43 Z1789 43),(R Z7239 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u87 Z2822 87),Z4485⟩,⟨⟨Z992,Z5846,Z992,Z992⟩,⟨Z2057,(R Z7401 u28 28),Z2057,Z2057⟩,(R u45 Z3119 45),(R (R Z4801 u72 72) u86 86)⟩,⟨⟨(R u87 Z1193 87),Z6404,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2250 43),(R (R Z7538 u64 64) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3578,Z4996⟩⟩,⟨⟨⟨(R Z324 u23 23),Z5386,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1605,Z6825,Z1605,Z1605⟩,⟨(R u113 Z2603 113),(R (R Z7790 u64 64) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4046 u72 72)⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R Z5690 u124 124),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1859,(R Z7304 u16 16),Z1859,Z1859⟩,Z2852,Z4620⟩,⟨⟨Z1022,(R Z5994 u94 94),Z1022,Z1022⟩,⟨(R u102 Z2089 102),Z7426,(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R Z3260 u125 125),(R Z4859 u72 72)⟩,⟨⟨(R Z1223 u23 23),Z6478,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 Z2307 45),Z7618,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3654,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5218 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1327 26),Z6606,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7659 u64 64) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3773⟩,⟨⟨(R u26 Z475 26),(R (R Z5451 u86 86) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7053 u16 16),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R Z2680 u124 124),Z4228⟩,⟨⟨Z822,Z5775,Z822,Z822⟩,⟨(R u102 Z1972 102),(R (R Z7343 u16 16) u28 28),(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2887,(R Z4742 u72 72)⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),(R Z6270 u16 16),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u43 Z2221 43),(R Z7457 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3394,(R (R Z4891 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5282 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1444,(R Z6766 u16 16),Z1444,Z1444⟩,⟨(R u113 Z2514 113),(R (R Z7733 u28 28) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3862⟩,⟨⟨(R u107 Z554 107),(R Z5489 u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7139 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2787,(R Z4346 u86 86)⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R Z5804 u124 124),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z2020,(R Z7371 u16 16),Z2020,Z2020⟩,(R u43 Z3018 43),(R (R Z4781 u72 72) u124 124)⟩,⟨⟨(R u87 Z1179 87),Z6322,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u107 Z2238 107),Z7484,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3500,Z4951⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R Z5326 u86 86),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R (R (R Z1543 u14 14) u29 29) u62 62),Z6794,(R (R (R Z1543 u14 14) u29 29) u62 62),(R (R (R Z1543 u14 14) u29 29) u62 62)⟩,⟨(R u113 Z2553 113),(R Z7772 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨Z607,Z5666,Z607,Z607⟩,⟨(R u107 Z1819 107),(R Z7255 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2830,Z4500⟩,⟨⟨Z999,Z5853,Z999,Z999⟩,⟨Z2067,Z7407,Z2067,Z2067⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R (R Z4807 u72 72) u86 86)⟩,⟨⟨(R u87 Z1200 87),(R Z6448 u64 64),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2270 107),(R Z7568 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3614,Z5012⟩⟩,⟨⟨⟨(R u87 Z345 87),(R Z5400 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z6841 u28 28),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨Z2628,Z7797,Z2628,Z2628⟩,(R Z4064 u86 86)⟩,⟨⟨(R Z748 u16 16),Z5698,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1866,(R (R Z7310 u16 16) u28 28),Z1866,Z1866⟩,(R Z2864 u64 64),Z4672⟩,⟨⟨Z1027,(R Z6108 u16 16),Z1027,Z1027⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7430,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 Z3292 126),(R Z4864 u72 72)⟩,⟨⟨(R u87 Z1236 87),(R Z6492 u64 64),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 Z2311 45),Z7627,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3684,(R Z5055 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5254,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1383 u28 28),Z6658,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2481,Z7669,Z2481,Z2481⟩,Z3800⟩,⟨⟨(R u78 Z498 78),(R Z5467 u86 86),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1659,(R Z7072 u28 28),Z1659,Z1659⟩,(R u113 Z2714 113),Z4240⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5780 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 (R u70 Z1979 70) 102),(R (R Z7354 u16 16) u28 28),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,(R u113 Z2928 113),(R Z4747 u72 72)⟩,⟨⟨Z1100,(R (R Z6289 u16 16) u64 64),Z1100,Z1100⟩,⟨(R u43 Z2225 43),Z7462,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3433,(R Z4897 u72 72)⟩⟩,⟨⟨⟨Z141,Z5299,Z141,Z141⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z6773 u16 16),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u113 Z2519 113),(R (R Z7737 u28 28) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3868⟩,⟨⟨Z565,(R Z5494 u86 86),Z565,Z565⟩,⟨Z1746,(R Z7169 u64 64),Z1746,Z1746⟩,(R Z2810 u23 23),(R (R Z4357 u86 86) u124 124)⟩,⟨⟨(R u87 Z968 87),Z5810,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2044,(R Z7383 u16 16),Z2044,Z2044⟩,(R u107 Z3044 107),(R Z4789 u72 72)⟩,⟨⟨(R u87 Z1183 87),Z6334,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2242,Z7507,Z2242,Z2242⟩,Z3519,(R Z4959 u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5373,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1582,(R Z6809 u94 94),Z1582,Z1582⟩,⟨(R u113 Z2557 113),(R Z7778 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4016 u72 72)⟩,⟨⟨Z611,Z5671,Z611,Z611⟩,⟨Z1837,(R Z7295 u16 16),Z1837,Z1837⟩,Z2834,Z4566⟩,⟨⟨Z1008,(R Z5861 u124 124),Z1008,Z1008⟩,⟨(R u102 Z2076 102),(R Z7414 u94 94),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R Z3232 u64 64),(R (R Z4812 u72 72) u86 86)⟩,⟨⟨Z1214,(R Z6458 u94 94),Z1214,Z1214⟩,⟨(R u107 Z2277 107),(R Z7593 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3619,Z5024⟩⟩,⟨⟨⟨Z360,(R Z5405 u124 124),Z360,Z360⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z6849 u94 94),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨Z2648,Z7819,Z2648,Z2648⟩,Z4108⟩,⟨⟨(R Z773 u77 77),(R Z5706 u124 124),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1882,(R (R Z7319 u16 16) u64 64),Z1882,Z1882⟩,Z2869,Z4694⟩,⟨⟨Z1031,Z6160,Z1031,Z1031⟩,⟨Z2155,Z7442,Z2155,Z2155⟩,(R u126 Z3305 126),(R Z4870 u72 72)⟩,⟨⟨(R u93 Z1293 93),(R Z6546 u28 28),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2330 45),(R Z7646 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3716,Z5201⟩⟩⟩,⟨⟨⟨⟨Z88,Z5272,Z88,Z88⟩,⟨Z1390,(R Z6670 u64 64),Z1390,Z1390⟩,⟨(R Z2485 u110 110),Z7678,(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3829⟩,⟨⟨(R u43 Z522 43),(R Z5472 u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1670,(R Z7086 u94 94),Z1670,Z1670⟩,Z2734,(R Z4256 u86 86)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5787 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 (R u70 Z1988 70) 102),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,(R u26 Z2962 26),(R (R Z4769 u72 72) u86 86)⟩,⟨⟨Z1108,Z6296,Z1108,Z1108⟩,⟨(R u107 Z2229 107),Z7470,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3439,(R Z4922 u86 86)⟩⟩,⟨⟨⟨Z161,(R Z5315 u86 86),Z161,Z161⟩,⟨(R (R Z1465 u90 90) u124 124),Z6780,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u49 Z2525 49),(R Z7746 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3883⟩,⟨⟨(R Z589 u28 28),(R Z5499 u86 86),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1771,(R Z7193 u94 94),Z1771,Z1771⟩,Z2818,(R Z4368 u86 86)⟩,⟨⟨(R u87 Z980 87),Z5839,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2049,(R (R Z7391 u16 16) u64 64),Z2049,Z2049⟩,(R (R Z3075 u28 28) u64 64),(R Z4794 u72 72)⟩,⟨⟨(R u87 Z1188 87),Z6356,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2246 43),(R (R Z7530 u28 28) u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3550,(R (R Z4963 u86 86) u124 124)⟩⟩,⟨⟨⟨Z305,Z5378,Z305,Z305⟩,⟨(R u93 Z1601 93),(R Z6820 u94 94),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2578 49),(R Z7784 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4034 u72 72)⟩,⟨⟨Z615,(R Z5677 u124 124),Z615,Z615⟩,⟨Z1850,(R Z7299 u16 16),Z1850,Z1850⟩,Z2844,Z4594⟩,⟨⟨Z1018,(R Z5870 u124 124),Z1018,Z1018⟩,⟨Z2081,Z7420,Z2081,Z2081⟩,Z3237,(R Z4844 u72 72)⟩,⟨⟨Z1218,Z6470,Z1218,Z1218⟩,⟨(R u45 Z2300 45),(R Z7602 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3639,Z5038⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u16 16),Z5411,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1617,(R (R Z6855 u64 64) u94 94),Z1617,Z1617⟩,⟨Z2664,Z7837,Z2664,Z2664⟩,Z4120⟩,⟨⟨(R u78 Z804 78),Z5757,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1886,(R Z7328 u16 16),Z1886,Z1886⟩,Z2875,(R Z4712 u124 124)⟩,⟨⟨Z1035,(R Z6234 u16 16),Z1035,Z1035⟩,⟨Z2178,(R Z7448 u28 28),Z2178,Z2178⟩,Z3320,(R Z4875 u72 72)⟩,⟨⟨(R u26 Z1313 26),(R Z6574 u94 94),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7651 u28 28) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3756,(R Z5205 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5215 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1324 26),(R Z6594 u94 94),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2435,(R Z7656 u94 94),Z2435,Z2435⟩,Z3762⟩,⟨⟨(R Z455 u77 77),(R Z5448 u86 86),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z6873 u64 64),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R Z2676 u124 124),Z4208⟩,⟨⟨(R u78 Z815 78),Z5770,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7337 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2883,(R (R Z4736 u72 72) u86 86)⟩,⟨⟨Z1041,(R (R Z6258 u16 16) u94 94),Z1041,Z1041⟩,⟨(R u43 Z2212 43),(R Z7453 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3359,(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5279,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1410,(R Z6739 u94 94),Z1410,Z1410⟩,⟨(R u113 Z2509 113),(R (R Z7688 u28 28) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3859⟩,⟨⟨(R u107 Z547 107),(R (R Z5478 u86 86) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1675 u94 94),Z7110,(R Z1675 u94 94),(R Z1675 u94 94)⟩,(R u102 Z2772 102),(R Z4330 u86 86)⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z5801,(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z2006,(R (R Z7366 u16 16) u94 94),Z2006,Z2006⟩,Z2999,(R Z4778 u72 72)⟩,⟨⟨(R u87 Z1176 87),(R Z6312 u28 28),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z2235 107),Z7479,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3467,Z4943⟩⟩,⟨⟨⟨Z176,(R Z5322 u86 86),Z176,Z176⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),Z6788,(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,⟨(R u113 Z2550 113),(R (R Z7762 u28 28) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3976 u72 72)⟩,⟨⟨Z599,(R (R Z5507 u86 86) u124 124),Z599,Z599⟩,⟨Z1807,Z7246,Z1807,Z1807⟩,(R u87 Z2823 87),Z4487⟩,⟨⟨Z993,(R Z5847 u124 124),Z993,Z993⟩,⟨Z2058,(R Z7402 u94 94),Z2058,Z2058⟩,(R u126 Z3195 126),(R (R Z4803 u72 72) u86 86)⟩,⟨⟨(R u87 Z1194 87),(R Z6410 u28 28),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2251 43),Z7540,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3599,Z4998⟩⟩,⟨⟨⟨(R Z325 u23 23),(R Z5387 u124 124),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1606 87),(R Z6828 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2604 113),(R Z7791 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4048 u72 72)⟩,⟨⟨Z724,Z5694,Z724,Z724⟩,⟨Z1861,(R Z7305 u16 16),Z1861,Z1861⟩,Z2853,Z4652⟩,⟨⟨Z1023,(R Z5996 u94 94),Z1023,Z1023⟩,⟨Z2092,Z7427,Z2092,Z2092⟩,(R Z3261 u125 125),(R Z4861 u72 72)⟩,⟨⟨(R Z1224 u23 23),Z6480,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 Z2308 45),Z7619,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3656,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5219 u86 86) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u26 Z1329 26) u28 28),Z6608,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7663,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3793⟩,⟨⟨(R u78 Z486 78),(R Z5453 u86 86),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z7059 u16 16) u94 94),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R u49 Z2694 49),Z4230⟩,⟨⟨(R Z828 u72 72),(R Z5776 u124 124),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u102 (R u70 Z1973 70) 102),(R (R Z7344 u16 16) u94 94),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,Z2889,(R Z4744 u72 72)⟩,⟨⟨Z1096,(R Z6272 u16 16),Z1096,Z1096⟩,⟨(R u43 Z2222 43),(R Z7458 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3395,(R Z4893 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5284,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1445,(R Z6767 u16 16),Z1445,Z1445⟩,⟨(R u113 Z2515 113),(R (R Z7734 u28 28) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3863⟩,⟨⟨(R u107 Z556 107),(R Z5490 u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7141 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2795,(R Z4348 u86 86)⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z5806,(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z2021,(R (R Z7376 u16 16) u64 64),Z2021,Z2021⟩,(R u107 Z3037 107),(R Z4783 u72 72)⟩,⟨⟨(R u87 Z1180 87),Z6326,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z2239 107),(R Z7485 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3505,(R Z4954 u86 86)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z5356,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1572,(R Z6797 u94 94),Z1572,Z1572⟩,⟨(R u113 Z2554 113),(R (R Z7775 u64 64) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4010 u72 72)⟩,⟨⟨Z608,Z5667,Z608,Z608⟩,⟨(R u107 Z1827 107),(R Z7261 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u87 Z2831 87),(R Z4504 u124 124)⟩,⟨⟨Z1001,Z5856,Z1001,Z1001⟩,⟨Z2068,(R Z7410 u64 64),Z2068,Z2068⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R Z4808 u72 72) u86 86)⟩,⟨⟨Z1201,Z6450,Z1201,Z1201⟩,⟨(R u107 Z2272 107),(R Z7569 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3615,Z5017⟩⟩,⟨⟨⟨(R u87 Z346 87),Z5402,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u93 Z1610 93),(R Z6842 u28 28),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2645,Z7803,Z2645,Z2645⟩,Z4088⟩,⟨⟨(R Z749 u16 16),Z5701,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1867,(R (R Z7311 u16 16) u94 94),Z1867,Z1867⟩,(R Z2865 u64 64),Z4680⟩,⟨⟨Z1028,Z6122,Z1028,Z1028⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7433 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 Z3293 126),(R (R Z4865 u72 72) u124 124)⟩,⟨⟨(R (R Z1253 u72 72) u86 86),(R (R Z6534 u28 28) u94 94),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u109 Z2319 109),(R Z7629 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3688,(R Z5193 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5268,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1384 u28 28),Z6664,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2482 u110 110),Z7673,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3820⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z5468 u86 86),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1661,(R Z7073 u94 94),Z1661,Z1661⟩,(R u113 Z2719 113),(R Z4244 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5782,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1981 102),(R (R Z7357 u16 16) u28 28),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R Z2942 u125 125),(R (R Z4748 u72 72) u124 124)⟩,⟨⟨Z1102,(R (R Z6290 u16 16) u64 64),Z1102,Z1102⟩,⟨(R u107 Z2226 107),Z7464,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3434,(R (R Z4898 u72 72) u124 124)⟩⟩,⟨⟨⟨Z158,Z5303,Z158,Z158⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z6775 u16 16),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u113 Z2521 113),(R (R Z7739 u28 28) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3875⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5495 u86 86),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1754 u38 38),(R (R Z7178 u16 16) u28 28),(R Z1754 u38 38),(R Z1754 u38 38)⟩,Z2815,(R (R Z4358 u86 86) u124 124)⟩,⟨⟨(R u87 Z969 87),(R Z5811 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2046,(R Z7384 u16 16),Z2046,Z2046⟩,(R u107 Z3045 107),(R Z4790 u72 72)⟩,⟨⟨(R u87 Z1184 87),Z6336,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2243 43),Z7508,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3528,(R Z4960 u86 86)⟩⟩,⟨⟨⟨Z300,Z5375,Z300,Z300⟩,⟨Z1591,Z6812,Z1591,Z1591⟩,⟨(R u113 Z2558 113),(R (R Z7781 u64 64) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4026 u72 72)⟩,⟨⟨Z612,Z5673,Z612,Z612⟩,⟨Z1843,(R Z7296 u16 16),Z1843,Z1843⟩,Z2840,Z4572⟩,⟨⟨(R Z1015 u28 28),(R Z5863 u124 124),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u102 Z2077 102),Z7417,(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R Z3234 u64 64),(R Z4839 u72 72)⟩,⟨⟨Z1215,(R Z6460 u94 94),Z1215,Z1215⟩,⟨(R Z2294 u124 124),(R Z7599 u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3620,Z5025⟩⟩,⟨⟨⟨Z363,Z5407,Z363,Z363⟩,⟨(R u93 Z1614 93),(R Z6850 u94 94),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2651,(R Z7829 u64 64),Z2651,Z2651⟩,(R Z4110 u124 124)⟩,⟨⟨(R Z774 u77 77),Z5754,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1883,(R Z7320 u16 16),Z1883,Z1883⟩,Z2870,Z4696⟩,⟨⟨Z1032,Z6174,Z1032,Z1032⟩,⟨Z2175,(R (R Z7444 u28 28) u94 94),Z2175,Z2175⟩,(R u126 Z3306 126),(R Z4871 u72 72)⟩,⟨⟨(R u93 Z1299 93),(R Z6552 u28 28),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7647 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3719,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5273,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1392,(R Z6672 u64 64),Z1392,Z1392⟩,⟨(R u49 Z2505 49),Z7679,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3830⟩,⟨⟨(R u43 Z525 43),(R Z5474 u86 86),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1671,(R Z7098 u94 94),Z1671,Z1671⟩,(R u126 Z2762 126),Z4277⟩,⟨⟨Z883,Z5796,Z883,Z883⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R Z7362 u16 16) u94 94),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,(R u26 Z2966 26),(R Z4772 u72 72)⟩,⟨⟨Z1110,Z6298,Z1110,Z1110⟩,⟨(R u107 Z2230 107),(R Z7473 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3460,Z4928⟩⟩,⟨⟨⟨Z162,(R Z5317 u86 86),Z162,Z162⟩,⟨(R u93 Z1503 93),Z6781,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u49 Z2526 49),(R (R Z7747 u28 28) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3884⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5500 u86 86) u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u102 Z1774 102),Z7200,(R u102 Z1774 102),(R u102 Z1774 102)⟩,Z2819,Z4474⟩,⟨⟨Z982,(R Z5840 u124 124),Z982,Z982⟩,⟨Z2054,(R (R Z7394 u16 16) u64 64),Z2054,Z2054⟩,(R Z3076 u28 28),(R Z4795 u72 72)⟩,⟨⟨(R u87 Z1189 87),(R Z6364 u28 28),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2247 43),(R Z7533 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3564,(R Z4965 u86 86)⟩⟩,⟨⟨⟨Z307,(R Z5379 u124 124),Z307,Z307⟩,⟨(R u93 Z1602 93),Z6822,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2579 49),(R (R Z7786 u64 64) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4036 u72 72)⟩,⟨⟨Z616,Z5679,Z616,Z616⟩,⟨Z1853,(R Z7300 u16 16),Z1853,Z1853⟩,Z2846,Z4602⟩,⟨⟨Z1019,Z5972,Z1019,Z1019⟩,⟨Z2083,(R Z7422 u64 64),Z2083,Z2083⟩,Z3242,(R Z4845 u72 72)⟩,⟨⟨Z1219,Z6472,Z1219,Z1219⟩,⟨(R u45 Z2301 45),(R (R Z7604 u64 64) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3641,(R Z5039 u124 124)⟩⟩,⟨⟨⟨(R Z378 u16 16),(R Z5416 u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1618 87),Z6857,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2666,Z7843,Z2666,Z2666⟩,Z4192⟩,⟨⟨(R u78 Z806 78),(R Z5758 u124 124),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1887,(R (R Z7333 u16 16) u28 28),Z1887,Z1887⟩,Z2879,Z4718⟩,⟨⟨Z1036,(R Z6236 u16 16),Z1036,Z1036⟩,⟨(R Z2202 u110 110),(R Z7449 u28 28),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3325,(R Z4883 u72 72)⟩,⟨⟨(R u26 Z1314 26),(R Z6578 u94 94),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7652 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3758,Z5207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z5216 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1325 26),(R (R Z6598 u64 64) u94 94),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2456 u64 64),(R Z7657 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3763⟩,⟨⟨Z459,(R Z5449 u86 86),Z459,Z459⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z6877 u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R Z2678 u124 124),Z4218⟩,⟨⟨(R u78 Z816 78),(R Z5771 u124 124),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7338 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2884,(R Z4739 u72 72)⟩,⟨⟨Z1042,(R (R Z6260 u16 16) u94 94),Z1042,Z1042⟩,⟨(R u43 Z2213 43),(R Z7455 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3388,(R Z4889 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5280,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1411,Z6758,Z1411,Z1411⟩,⟨(R u113 Z2512 113),(R Z7695 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3860⟩,⟨⟨(R u107 Z548 107),(R Z5480 u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7114,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u126 (R u102 Z2774 102) 126),(R Z4331 u86 86)⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5802,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2017,(R (R Z7368 u16 16) u94 94),Z2017,Z2017⟩,(R u43 Z3005 43),(R Z4779 u72 72)⟩,⟨⟨(R u87 Z1177 87),(R Z6314 u94 94),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2236 107),(R Z7482 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3489,Z4948⟩⟩,⟨⟨⟨Z177,(R Z5323 u86 86),Z177,Z177⟩,⟨(R (R u93 (R Z1518 u77 77) 93) u125 125),Z6789,(R (R u93 (R Z1518 u77 77) 93) u125 125),(R (R u93 (R Z1518 u77 77) 93) u125 125)⟩,⟨(R u113 Z2551 113),(R Z7764 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3984 u72 72)⟩,⟨⟨Z603,Z5663,Z603,Z603⟩,⟨(R u107 Z1815 107),(R (R Z7248 u28 28) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2827,Z4488⟩,⟨⟨Z995,Z5849,Z995,Z995⟩,⟨Z2059,Z7405,Z2059,Z2059⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z4804 u72 72) u86 86)⟩,⟨⟨(R u87 Z1197 87),(R Z6416 u94 94),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2252 43),Z7552,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3604,(R Z4999 u124 124)⟩⟩,⟨⟨⟨(R u87 Z343 87),Z5389,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1607 87),Z6833,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2605 113),(R Z7792 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4056⟩,⟨⟨(R Z746 u16 16),(R Z5695 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1862,(R (R Z7306 u16 16) u64 64),Z1862,Z1862⟩,Z2856,Z4656⟩,⟨⟨Z1024,Z6012,Z1024,Z1024⟩,⟨(R Z2100 u72 72),Z7428,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z3262,(R Z4862 u72 72)⟩,⟨⟨(R u87 Z1232 87),Z6486,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 Z2309 45),(R Z7622 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3680,(R Z5051 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5221 u86 86),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R u26 Z1330 26) u28 28),Z6630,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7667,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3794⟩,⟨⟨Z489,(R Z5464 u86 86),Z489,Z489⟩,⟨Z1657,(R Z7064 u16 16),Z1657,Z1657⟩,(R u113 Z2708 113),Z4232⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5778,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1975 102),(R Z7351 u16 16),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2890,(R Z4745 u72 72)⟩,⟨⟨Z1097,(R Z6280 u16 16),Z1097,Z1097⟩,⟨(R u43 Z2223 43),(R Z7459 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3399,(R Z4894 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5292,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1447,(R (R Z6770 u16 16) u94 94),Z1447,Z1447⟩,⟨(R u113 Z2516 113),(R (R Z7735 u28 28) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3864⟩,⟨⟨(R u107 Z557 107),(R (R Z5491 u86 86) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7142 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2801,(R Z4350 u86 86)⟩,⟨⟨(R Z959 u23 23),Z5807,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2022,(R Z7379 u16 16),Z2022,Z2022⟩,(R u107 Z3041 107),(R (R Z4784 u72 72) u86 86)⟩,⟨⟨(R u87 Z1181 87),Z6328,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z2240 107),(R Z7502 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3506,(R Z4956 u86 86)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z5358,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1578,Z6801,Z1578,Z1578⟩,⟨(R u113 Z2555 113),(R Z7776 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4012 u72 72)⟩,⟨⟨Z609,Z5668,Z609,Z609⟩,⟨(R u107 Z1828 107),(R Z7263 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u87 Z2832 87),Z4554⟩,⟨⟨Z1002,(R Z5857 u124 124),Z1002,Z1002⟩,⟨Z2069,Z7411,Z2069,Z2069⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z4809 u72 72) u86 86)⟩,⟨⟨Z1212,(R Z6454 u28 28),Z1212,Z1212⟩,⟨(R u107 Z2273 107),Z7574,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3616,(R Z5018 u124 124)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z5403,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u93 Z1611 93),(R Z6843 u28 28),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2646,Z7804,Z2646,Z2646⟩,Z4096⟩,⟨⟨Z750,(R Z5702 u124 124),Z750,Z750⟩,⟨Z1877,(R Z7312 u16 16),Z1877,Z1877⟩,(R Z2866 u64 64),(R Z4684 u124 124)⟩,⟨⟨Z1029,(R Z6130 u28 28),Z1029,Z1029⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7434 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 Z3294 126),(R Z4867 u72 72)⟩,⟨⟨Z1254,(R (R Z6536 u28 28) u94 94),Z1254,Z1254⟩,⟨(R u109 Z2322 109),(R (R Z7643 u28 28) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3691,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5270,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1387,Z6666,Z1387,Z1387⟩,⟨(R Z2483 u110 110),Z7674,(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3826⟩,⟨⟨Z512,(R Z5469 u86 86),Z512,Z512⟩,⟨Z1668,Z7078,Z1668,Z1668⟩,(R u113 Z2720 113),Z4252⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5783 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 (R u70 Z1982 70) 102),(R (R Z7358 u16 16) u28 28),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,Z2946,(R Z4750 u72 72)⟩,⟨⟨Z1104,(R (R Z6291 u16 16) u64 64),Z1104,Z1104⟩,⟨(R u107 Z2227 107),Z7468,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3436,(R Z4900 u72 72)⟩⟩,⟨⟨⟨Z159,(R Z5307 u124 124),Z159,Z159⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z6778 u16 16) u64 64),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2522,(R (R (R Z7740 u28 28) u64 64) u94 94),Z2522,Z2522⟩,Z3880⟩,⟨⟨(R Z587 u16 16),(R (R Z5496 u86 86) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u102 Z1768 102),Z7191,(R u102 Z1768 102),(R u102 Z1768 102)⟩,Z2816,(R (R Z4360 u86 86) u124 124)⟩,⟨⟨Z970,Z5813,Z970,Z970⟩,⟨Z2047,(R (R Z7387 u16 16) u64 64),Z2047,Z2047⟩,(R Z3073 u64 64),(R Z4792 u72 72)⟩,⟨⟨(R u87 Z1186 87),(R Z6346 u64 64),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2244 43),(R (R Z7522 u28 28) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3545,(R Z4961 u86 86)⟩⟩,⟨⟨⟨Z302,Z5376,Z302,Z302⟩,⟨(R u93 Z1599 93),Z6814,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2574,(R Z7782 u94 94),Z2574,Z2574⟩,(R Z4028 u72 72)⟩,⟨⟨Z613,Z5675,Z613,Z613⟩,⟨Z1847,(R (R Z7297 u16 16) u28 28),Z1847,Z1847⟩,Z2841,Z4574⟩,⟨⟨Z1016,Z5865,Z1016,Z1016⟩,⟨(R u102 Z2078 102),Z7418,(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R Z3235 u64 64),(R Z4840 u72 72)⟩,⟨⟨Z1216,Z6466,Z1216,Z1216⟩,⟨(R u45 Z2298 45),(R Z7600 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3633,(R Z5026 u124 124)⟩⟩,⟨⟨⟨Z372,Z5408,Z372,Z372⟩,⟨(R u87 Z1615 87),(R Z6851 u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2660,Z7833,Z2660,Z2660⟩,(R Z4112 u124 124)⟩,⟨⟨Z775,Z5755,Z775,Z775⟩,⟨Z1884,(R (R Z7322 u16 16) u28 28),Z1884,Z1884⟩,Z2871,(R Z4700 u124 124)⟩,⟨⟨Z1033,Z6186,Z1033,Z1033⟩,⟨Z2176,(R Z7445 u28 28),Z2176,Z2176⟩,(R Z3315 u124 124),(R Z4872 u72 72)⟩,⟨⟨(R Z1304 u90 90),(R Z6554 u28 28),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7648 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3722,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5274 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,(R Z6700 u64 64),Z1407,Z1407⟩,⟨(R u113 Z2506 113),(R Z7681 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3831⟩,⟨⟨(R u43 Z531 43),(R Z5475 u86 86),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1672 u94 94),Z7103,(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u102 Z2763 102),Z4278⟩,⟨⟨(R u26 Z894 26),Z5797,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1996,(R (R Z7363 u16 16) u94 94),Z1996,Z1996⟩,(R u126 Z2978 126),(R Z4774 u72 72)⟩,⟨⟨Z1113,Z6300,Z1113,Z1113⟩,⟨(R u107 Z2232 107),Z7474,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3463,Z4933⟩⟩,⟨⟨⟨Z164,(R Z5318 u86 86),Z164,Z164⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R Z6784 u94 94),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R u49 Z2528 49),(R Z7754 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3885⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5502 u86 86),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1781 u66 66),Z7203,(R Z1781 u66 66),(R Z1781 u66 66)⟩,(R u87 Z2820 87),Z4476⟩,⟨⟨Z989,Z5842,Z989,Z989⟩,⟨Z2055,Z7398,Z2055,Z2055⟩,(R (R Z3077 u28 28) u64 64),(R (R Z4796 u72 72) u124 124)⟩,⟨⟨(R u87 Z1190 87),Z6384,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2248 43),(R Z7534 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3572,Z4993⟩⟩,⟨⟨⟨Z309,Z5383,Z309,Z309⟩,⟨(R u87 Z1603 87),Z6823,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2588 49),(R Z7787 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4038 u72 72) u124 124)⟩,⟨⟨Z617,Z5687,Z617,Z617⟩,⟨Z1856,(R Z7301 u16 16),Z1856,Z1856⟩,Z2847,Z4608⟩,⟨⟨Z1020,Z5976,Z1020,Z1020⟩,⟨(R u102 Z2086 102),(R Z7424 u28 28),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z3246,(R (R Z4846 u72 72) u124 124)⟩,⟨⟨Z1220,Z6474,Z1220,Z1220⟩,⟨(R u45 Z2304 45),Z7606,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3651,Z5043⟩⟩,⟨⟨⟨(R (R Z379 u6 6) u16 16),(R Z5444 u86 86),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1625,Z6869,Z1625,Z1625⟩,⟨Z2670,(R Z7845 u64 64),Z2670,Z2670⟩,(R Z4194 u86 86)⟩,⟨⟨(R u78 Z807 78),Z5760,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1888,(R (R Z7334 u16 16) u94 94),Z1888,Z1888⟩,Z2880,(R Z4728 u124 124)⟩,⟨⟨Z1037,(R Z6246 u16 16),Z1037,Z1037⟩,⟨(R Z2203 u110 110),(R Z7450 u28 28),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3339,(R Z4884 u72 72)⟩,⟨⟨(R u26 Z1315 26),(R Z6580 u94 94),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7653 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3759,(R Z5210 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24993 ok24993)
