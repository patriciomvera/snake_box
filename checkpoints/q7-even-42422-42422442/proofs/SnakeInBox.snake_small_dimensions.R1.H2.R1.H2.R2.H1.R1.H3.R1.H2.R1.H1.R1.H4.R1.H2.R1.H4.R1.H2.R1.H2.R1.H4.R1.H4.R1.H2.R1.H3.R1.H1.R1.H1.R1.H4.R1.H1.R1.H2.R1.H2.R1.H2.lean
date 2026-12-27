import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s17211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14966620196) (lf 57349) (lf 57349)) (lf 135802102669491) (lf 1990887) (lf 3457359)) (node (node (lf 46731190509573) (lf 828755795293700138) (lf 46731190509573) (lf 46731190509573)) (lf 46734412161093) (lf 9224444023324234301610) (lf 98966985769012)) (node (lf 1302681) (lf 129757137707204) (lf 68727329300565) (lf 12482723868)) (node (lf 59926403964941) (lf 6510288969) (lf 3162371) (lf 112162266251316))) (node (node (node (lf 2483101701) (lf 11006148620) (lf 2483101701) (lf 2483101701)) (lf 31339772813353) (lf 6778560549) (lf 3490145)) (node (node (lf 2080579607) (lf 134152767569976) (lf 2080579607) (lf 2080579607)) (lf 15503794375) (lf 139104396091565) (lf 1597504)) (node (lf 99517413531813) (lf 53331750412361) (lf 8523800691) (lf 16107044892)) (node (lf 1974441) (lf 104576584825608356753915930) (lf 3408153) (lf 112162668904506))) (node (node (node (lf 40133852209159) (lf 15838576654) (lf 40133852209159) (lf 40133852209159)) (lf 101717040758936) (lf 15638257863) (lf 3187075)) (node (lf 10330573011789929414664) (lf 1044953874296258756) (lf 8523735119) (lf 10200776728)) (node (lf 819747502366670982) (lf 102762974726248130400632852) (lf 16980599027) (lf 138549069316126)) (node (lf 8929061900174174208146) (lf 6241820749) (lf 3162407) (lf 1080977167783411776))) (node (node (node (lf 2080497675) (lf 101166076067876) (lf 2080497675) (lf 2080497675)) (lf 140200551866527) (lf 132506789159081) (lf 10939990040)) (node (lf 10671579275) (lf 42336231399437) (lf 62129856913489) (lf 116558433779736)) (node (lf 15637749927) (lf 1777863) (lf 2089087) (lf 100067101294636)) (node (lf 134702322573477) (lf 1843423) (lf 3350935) (lf 113263388508236)))) (node (node (node (node (lf 1204357) (lf 1827006) (lf 1204357) (lf 1204357)) (lf 135802102669479) (lf 1925315) (lf 3391829)) (node (node (lf 117108257235091) (lf 129753781469226) (lf 117108257235091) (lf 117108257235091)) (lf 112713432342661) (lf 68727060930637) (lf 12215148598)) (node (lf 15033680024) (lf 100948774286038799349235726) (lf 139104664576181) (lf 927851479636181020)) (node (lf 11611234469) (lf 14564368585) (lf 3178761) (lf 139650057355316))) (node (node (node (lf 4630618117) (lf 655372) (lf 4630618117) (lf 4630618117)) (lf 31339772715033) (lf 15638241445) (lf 3195235)) (node (node (lf 10268893331) (lf 13153992772) (lf 10268893331) (lf 10268893331)) (lf 15503777927) (lf 139104127393965) (lf 927853686511222860)) (node (lf 8412526040113757855906) (lf 62127843418185) (lf 17114783987) (lf 92369580261406)) (node (lf 63225878470707) (lf 1827019) (lf 3440925) (lf 131953878499386))) (node (node (node (lf 9740205152082650513412) (lf 97866467393556) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1414197357163462698) (lf 16577781927) (lf 3416479)) (node (lf 12416393365) (lf 127557845983428) (lf 132507192058063) (lf 98966247473176)) (node (lf 1384489) (lf 9003002018649834406036) (lf 16846315707) (lf 102265856147496)) (node (lf 31339638579221) (lf 6241755165) (lf 3359023) (lf 1080987063388209216))) (node (node (node (lf 3422724115) (lf 129753378816036) (lf 3422724115) (lf 3422724115)) (lf 139650796011678) (lf 1080992019110232232) (lf 98966985670684)) (node (lf 837756402512576650) (lf 59928551661581) (lf 16175194349) (lf 139648178307096)) (node (lf 1044936279962468516) (lf 1728663) (lf 14093884496544902529118) (lf 112161729380396)) (node (lf 134702322458773) (lf 1843297) (lf 3473729) (lf 138552290541646)))) (node (node (node (node (lf 1204359) (lf 98312) (lf 1204359) (lf 1204359)) (lf 7010591510958326464662) (lf 1876069) (lf 3391835)) (node (node (lf 117110136316053) (lf 1098971775352045610) (lf 117110136316053) (lf 117110136316053)) (lf 117111747289221) (lf 68726792233005) (lf 12482723875)) (node (lf 1351843) (lf 131405532717255) (lf 139104664330421) (lf 927853678659469340)) (node (lf 7449436199) (lf 14564270233) (lf 3326217) (lf 113261912113206))) (node (node (node (lf 13221798021) (lf 16375513100) (lf 13221798021) (lf 13221798021)) (lf 11511056563710617616408) (lf 16443547845) (lf 3342697)) (node (node (lf 12282159251) (lf 15972810832) (lf 12282159251) (lf 12282159251)) (lf 44535120437257) (lf 9298240007368015970476) (lf 15033172003)) (node (lf 1368103) (lf 696403) (lf 16577781943) (lf 102265185058846)) (node (lf 133602945179827) (lf 1663131) (lf 3359007) (lf 927851479636181056))) (node (node (node (lf 11476885643) (lf 134150351650836) (lf 11476885643) (lf 11476885643)) (lf 855786745484361882) (lf 62129453998121) (lf 3359103)) (node (lf 2080612379) (lf 15772262603) (lf 1144046262788374758) (lf 900803493190172696)) (node (lf 57727112241161) (lf 729159) (lf 1711436586065756268) (lf 11274813480)) (node (lf 64324987412501) (lf 16980386013) (lf 3359031) (lf 17046683712))) (node (node (node (lf 7748434236364146507923) (lf 8781713118765142343716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2621505) (lf 16040960235) (lf 548892)) (node (lf 1279072873654468620) (lf 100344827939109294114897932) (lf 1974505) (lf 810742494416699420)) (node (lf 837764100167843978) (lf 2023623) (lf 17114833137) (lf 131952938975276)) (node (lf 9002839869819446395028) (lf 1585320401457315920) (lf 3195205) (lf 139653010145376)))) (node (node (node (node (lf 1597587) (lf 15838576648) (lf 1597587) (lf 1597587)) (lf 9076653869361651826838) (lf 7852630117) (lf 3375457)) (node (node (lf 954862087250813074) (lf 12752191544) (lf 954862087250813074) (lf 954862087250813074)) (lf 8412670172895966150788) (lf 139104127639725) (lf 131952334995520)) (node (lf 1351717) (lf 1071978770998051014) (lf 1135041812513849524) (lf 13825064988)) (node (lf 166033638080526) (lf 761883) (lf 3162383) (lf 138550679928886))) (node (node (node (lf 11208417415) (lf 93463857414158) (lf 11208417415) (lf 11208417415)) (lf 101717107875993) (lf 7047274535) (lf 3178869)) (node (node (lf 6715326495144419672198) (lf 134156257230956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 99135164195684672269221896) (lf 8523751535) (lf 16107724912)) (node (lf 100616656707719) (lf 1728659) (lf 8523833459) (lf 113260301500446)) (node (lf 133603213631667) (lf 6510321749) (lf 3490079) (lf 927853678659469376))) (node (node (node (lf 42334217805837) (lf 747687703466000420) (lf 42334217805837) (lf 42334217805837)) (lf 1126002723126591642) (lf 132506789404873) (lf 3473791)) (node (lf 2080595987) (lf 15772246155) (lf 1144045712696983758) (lf 1143997876692058136)) (node (lf 57728185999369) (lf 778263) (lf 16980599029) (lf 123156577386536)) (node (lf 64324987297813) (lf 794719) (lf 3277113) (lf 8855365006862502707272))) (node (node (node (lf 15944596496389) (lf 134151559610406) (lf 15944596496389) (lf 15944596496389)) (lf 1614019) (lf 16846282987) (lf 10603749406)) (node (lf 1288081172555055118) (lf 120960038027460) (lf 16846315699) (lf 11543085084)) (node (lf 1053944578863022218) (lf 1777753) (lf 17047716080) (lf 102266661453876)) (node (lf 11437512781245968695318) (lf 1925349) (lf 3424585) (lf 1728524))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1044957720103157796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 105015777091751) (lf 1892547) (lf 3539279)) (node (node (lf 46732801187861) (lf 12752076842) (lf 46732801187861) (lf 46732801187861)) (lf 97926681079912863791333380) (lf 1941613) (lf 12080930868)) (node (lf 15100797081) (lf 1695823) (lf 68727329169461) (lf 116553870213148)) (node (lf 59926403915789) (lf 6510288921) (lf 3227907) (lf 123157382692916))) (node (node (node (lf 4630585349) (lf 11408850956) (lf 4630585349) (lf 4630585349)) (lf 31339772813337) (lf 15906709733) (lf 3514795)) (node (node (lf 3691192343) (lf 882806687403638840) (lf 3691192343) (lf 3691192343)) (lf 13490512007) (lf 132507057627309) (lf 918844288233209928)) (node (lf 99517145063557) (lf 62127843434569) (lf 8523800679) (lf 1144046255204073500)) (node (lf 16107536552) (lf 1810635) (lf 3424537) (lf 113262180548666))) (node (node (node (lf 22541666164741) (lf 130849266335758) (lf 22541666164741) (lf 22541666164741)) (lf 101716906541208) (lf 15638257831) (lf 3219847)) (node (lf 10330573028832560988180) (lf 118760746303684) (lf 140203907735787) (lf 86871619387416)) (node (lf 1035927981128999074) (lf 134704470204565) (lf 16980598971) (lf 139648580960286)) (node (lf 8929061901273685835922) (lf 8389369941) (lf 3211559) (lf 13825065024))) (node (node (node (lf 2080497671) (lf 12752027684) (lf 2080497671) (lf 2080497671)) (lf 140200551833759) (lf 1080992019110461640) (lf 10201096216)) (node (lf 12550660251) (lf 59928551710733) (lf 62129722695761) (lf 123155503644696)) (node (lf 12416524453) (lf 2023641) (lf 1720444884832141406) (lf 102266124582956)) (node (lf 101716973625493) (lf 1827023) (lf 3375425) (lf 123158993305676)))) (node (node (node (node (lf 1335429) (lf 680016) (lf 1335429) (lf 1335429)) (lf 105015642841255) (lf 1925283) (lf 3424597)) (node (node (lf 117110136283283) (lf 130853293113386) (lf 117110136283283) (lf 117110136283283)) (lf 125908377215173) (lf 68727060930605) (lf 12214362166)) (node (lf 303139) (lf 100949364644900102929465358) (lf 134706483601589) (lf 1008916274136809500)) (node (lf 15906218155) (lf 14564368537) (lf 3211529) (lf 102266795671606))) (node (node (node (lf 2483200005) (lf 15570108428) (lf 2483200005) (lf 2483200005)) (lf 35737953542185) (lf 16443613413) (lf 3309923)) (node (node (lf 10268893319) (lf 129755526299716) (lf 10268893319) (lf 10268893319)) (lf 8486430125394151096454) (lf 9298240007368016167116) (lf 13691805772)) (node (lf 8412490009117514285188) (lf 62128917192781) (lf 16577880247) (lf 94568603549726)) (node (lf 92487031301390908245950482) (lf 2056415) (lf 3473693) (lf 138550948364346))) (node (node (node (lf 9740205152083657170950) (lf 101165002326036) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1414197357163462682) (lf 15503777959) (lf 3441021)) (node (lf 14563877013) (lf 1663051) (lf 140203907735759) (lf 100065759117336)) (node (lf 22542605918217) (lf 9002984002601856041108) (lf 16846250171) (lf 900812289283194920)) (node (lf 64325255864371) (lf 8389369885) (lf 3457327) (lf 15033172032))) (node (node (node (lf 10403094675) (lf 130852890460196) (lf 10403094675) (lf 10403094675)) (lf 21475369016) (lf 1080992018976014504) (lf 131952334995484)) (node (lf 1279038238836817932) (lf 100344827939109294114947140) (lf 1974511) (lf 10603446300)) (node (lf 3959791659) (lf 1827015) (lf 17114816751) (lf 113261241024556)) (node (lf 828761849185206420) (lf 12986944728738600517712) (lf 3506497) (lf 123159530176596)))) (node (node (node (node (lf 1597575) (lf 11006148616) (lf 1597575) (lf 1597575)) (lf 9076653869361651925158) (lf 7852597349) (lf 3490139)) (node (node (lf 117110136283269) (lf 101167015591986) (lf 117110136283269) (lf 117110136283269)) (lf 125908377182341) (lf 132507057873101) (lf 12482797626)) (node (lf 1368227) (lf 122059683872966) (lf 134705544077493) (lf 1008918473160097820)) (node (lf 7449436175) (lf 1008925627771322520) (lf 3195149) (lf 116560447045686))) (node (node (node (lf 107763146588293) (lf 11006148622) (lf 107763146588293) (lf 107763146588293)) (lf 11511025036863824265240) (lf 16443547813) (lf 3285391)) (node (node (lf 10671546503) (lf 129757942218856) (lf 10671546503) (lf 10671546503)) (lf 57729259970569) (lf 9298240007367613317292) (lf 15033720928)) (node (lf 3691323431) (lf 1745107) (lf 2056315) (lf 10603724830)) (node (lf 102816485367955) (lf 2056347) (lf 3408159) (lf 1008916274136809536))) (node (node (node (lf 13624500363) (lf 1098982772616101908) (lf 13624500363) (lf 13624500363)) (lf 1126004372998078634) (lf 13282160193960349040680) (lf 3383707)) (node (lf 1946378259) (lf 13758980235) (lf 1080995317913796814) (lf 918817891968090136)) (node (lf 31338833158153) (lf 974937) (lf 1711436586065756252) (lf 7600959370658021179432)) (node (lf 31339638464533) (lf 14832804045) (lf 3424567) (lf 7600977402648716738632))) (node (node (node (lf 1220629) (lf 12752044070) (lf 1220629) (lf 1220629)) (lf 21475369016) (lf 16846266603) (lf 1597468)) (node (lf 1279072873654419468) (lf 130305886871749) (lf 7852679219) (lf 900814488306286620)) (node (lf 1053944578930204834) (lf 1630359) (lf 17114833121) (lf 138550008840236)) (node (lf 1098979476296204436) (lf 942183) (lf 3293509) (lf 122606552645640)))) (node (node (node (node (lf 7158066364012550996100) (lf 127550328799240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 9076653868811560468630) (lf 7315693637) (lf 3408225)) (node (node (lf 954862087049461892) (lf 12348686392) (lf 954862087049461892) (lf 954862087049461892)) (lf 1630279) (lf 139104396091621) (lf 524323)) (node (lf 29140078370853) (lf 44535523156041) (lf 1103514964915290292) (lf 1144027563506122780)) (node (lf 1417385) (lf 1007691) (lf 3227925) (lf 139650191573046))) (node (node (node (lf 13356032135) (lf 12348489742) (lf 13356032135) (lf 13356032135)) (lf 101716973658265) (lf 7449927719) (lf 3195253)) (node (lf 1253401) (lf 99135754527527676485877768) (lf 7584211023) (lf 16913031292)) (node (lf 127005875314855) (lf 1744981) (lf 8523833451) (lf 116558836432926)) (node (lf 6863008549520194945170) (lf 6510321741) (lf 3522847) (lf 1008918473160097856))) (node (node (node (lf 9887652997285959254020) (lf 93469494558756) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 9224227823600260169882) (lf 128108608430249) (lf 3506559)) (node (lf 2080595979) (lf 8634004080183119200394) (lf 1974385) (lf 109961363914776)) (node (lf 11342766245) (lf 974919) (lf 16980599021) (lf 131952670539816)) (node (lf 101716973740197) (lf 778319) (lf 3359035) (lf 123158724870216))) (node (node (node (lf 29139004497941) (lf 1044926379995037734) (lf 29139004497941) (lf 29139004497941)) (lf 1630403) (lf 16040943819) (lf 13087522846)) (node (lf 1288081172555022350) (lf 129756131049668) (lf 9224480056519836713138) (lf 98960341893148)) (node (lf 1417261) (lf 6510288981) (lf 17047716064) (lf 1008905279020466228)) (node (lf 11437512781245968597014) (lf 1990885) (lf 3391821) (lf 1826828))))) (node (node (node (node (node (lf 1106053) (lf 14161362986) (lf 1106053) (lf 1106053)) (lf 135802505339063) (lf 1892515) (lf 3211601)) (node (node (lf 46732801122309) (lf 11409162282) (lf 46732801122309) (lf 46732801122309)) (lf 97926681115941660810297348) (lf 68726792478765) (lf 13087703092)) (node (lf 1843359) (lf 61028331806735) (lf 13724904574675183108148) (lf 524316)) (node (lf 1351139264859291684) (lf 5973286937) (lf 3293443) (lf 131953475846196))) (node (node (node (lf 1409392645) (lf 12348489740) (lf 1409392645) (lf 1409392645)) (lf 35737953558569) (lf 16443580645) (lf 3539297)) (node (node (lf 2080563219) (lf 1556560) (lf 2080563219) (lf 2080563219)) (lf 15503843527) (lf 139104127590605) (lf 927851487487967304)) (node (lf 125906229469349) (lf 62128917192783) (lf 8523800631) (lf 16912449564)) (node (lf 1466419) (lf 2056413) (lf 3375389) (lf 116560715481146))) (node (node (node (lf 40134926082057) (lf 90169885884436) (lf 40134926082057) (lf 40134926082057)) (lf 1531963) (lf 16040911047) (lf 3375485)) (node (lf 10330573028832560988168) (lf 127556839325892) (lf 132507192090831) (lf 92369177608216)) (node (lf 1035920284480454790) (lf 9003002018649834406084) (lf 17114816755) (lf 94569274638376)) (node (lf 1482805) (lf 6241820701) (lf 3391789) (lf 1144027563506122816))) (node (node (node (lf 5301854223) (lf 11006509092) (lf 5301854223) (lf 5301854223)) (lf 105015844192414) (lf 1080992019110461608) (lf 13087473688)) (node (lf 12550627475) (lf 44535388872717) (lf 1657386792662171728) (lf 131951596797976)) (node (lf 15637749925) (lf 1777815) (lf 1720444884832075870) (lf 11543248940)) (node (lf 134702591025317) (lf 2089183) (lf 3408193) (lf 138552156323916)))) (node (node (node (node (lf 1597573) (lf 15839420524) (lf 1597573) (lf 1597573)) (lf 105015642742935) (lf 1990851) (lf 3473749)) (node (node (lf 99516071190661) (lf 134151828045866) (lf 99516071190661) (lf 99516071190661)) (lf 117111478853765) (lf 62129722466349) (lf 13087719478)) (node (lf 319523) (lf 100949364644900102929432590) (lf 139104664461525) (lf 1080973869248479260)) (node (lf 129753983303844) (lf 15101272265) (lf 3260681) (lf 12214337590))) (node (node (node (lf 11074183301) (lf 15838576652) (lf 11074183301) (lf 11074183301)) (lf 35737953542169) (lf 15906676933) (lf 3211625)) (node (node (lf 12282175639) (lf 15570108496) (lf 12282175639) (lf 12282175639)) (lf 1646665) (lf 9298240007368016167084) (lf 13826023502)) (node (lf 8412526037914533249156) (lf 62128917192777) (lf 17114783975) (lf 98966650126366)) (node (lf 92487031319405306755432466) (lf 1826971) (lf 3490077) (lf 139650460008506))) (node (node (node (lf 9740205152083657170948) (lf 9932767252) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1414197357163397146) (lf 9076870068535266164902) (lf 3506557)) (node (lf 972878684850667668) (lf 5302231115) (lf 140203773485263) (lf 837753097870065688)) (node (lf 57727112241189) (lf 9003002017000365523092) (lf 9372081034555501134010) (lf 918826688061112360)) (node (lf 29140480991253) (lf 15101305045) (lf 3162419) (lf 16107044928))) (node (node (node (lf 12013707411) (lf 134151425392676) (lf 12013707411) (lf 12013707411)) (lf 21475369016) (lf 1925227) (lf 286748)) (node (lf 10478164980977407000588) (lf 100344827885064449117683724) (lf 16175177961) (lf 92363272028188)) (node (lf 3959775243) (lf 2023647) (lf 17114718399) (lf 116559775957036)) (node (lf 1098979476296319140) (lf 1585320401457348696) (lf 3522881) (lf 131956428636256)))) (node (node (node (node (lf 1204363) (lf 11408850952) (lf 1204363) (lf 1204363)) (lf 9076653869361651925142) (lf 7047258181) (lf 3539291)) (node (node (lf 810731505810817156) (lf 129754318340146) (lf 810731505810817156) (lf 810731505810817156)) (lf 8412634141899923931268) (lf 132507057873069) (lf 13087752250)) (node (lf 1400995) (lf 130856783569098) (lf 1135041812513980628) (lf 13690830876)) (node (lf 7449403407) (lf 761931) (lf 3244301) (lf 123157516910646))) (node (node (node (lf 1006706695) (lf 91264834125838) (lf 1006706695) (lf 1006706695)) (lf 101717107974313) (lf 15369543845) (lf 3457393)) (node (node (lf 12282224791) (lf 130857453863016) (lf 12282224791) (lf 12282224791)) (lf 57729796874249) (lf 1957999) (lf 15033172035)) (node (lf 6912663591) (lf 1728707) (lf 8523849851) (lf 109961766567966)) (node (lf 133603213615283) (lf 9224371956932425629850) (lf 3440927) (lf 1080973869248479296))) (node (node (node (lf 111062084173963) (lf 882786896194338836) (lf 111062084173963) (lf 111062084173963)) (lf 1126004372998078618) (lf 108807456308923179341512744) (lf 3408255)) (node (lf 1946378251) (lf 15772278987) (lf 1144046262788374734) (lf 927825091357048856)) (node (lf 57728185999397) (lf 729111) (lf 1711436586065690716) (lf 112161460944936)) (node (lf 64325255864357) (lf 16980353237) (lf 3506487) (lf 8855355999663247949896))) (node (node (node (lf 15944596496403) (lf 11140726822) (lf 15944596496403) (lf 15944596496403)) (lf 21475369016) (lf 15906726091) (lf 10603487262)) (node (lf 10551960965571011592206) (lf 130306960629957) (lf 16443662515) (lf 927836086473162780)) (node (lf 1053936882281627786) (lf 2023575) (lf 17114734817) (lf 139649520484396)) (node (lf 1499191) (lf 106994141370981130044981282) (lf 3342661) (lf 122607894986760)))) (node (node (node (node (lf 872488965) (lf 114700) (lf 872488965) (lf 872488965)) (lf 1515577) (lf 7852564549) (lf 3440993)) (node (node (lf 954862087250813060) (lf 129754720993336) (lf 954862087250813060) (lf 954862087250813060)) (lf 5302198343) (lf 132507057823949) (lf 1335360)) (node (lf 88255274378863047984037892) (lf 53331750412365) (lf 1135041811574325428) (lf 14227767324)) (node (lf 16174653609) (lf 614427) (lf 3293461) (lf 12482773050))) (node (node (node (lf 108862792450183) (lf 1556494) (lf 108862792450183) (lf 108862792450183)) (lf 101717040857256) (lf 16040927463) (lf 3252619)) (node (lf 31337759285257) (lf 128106595147973) (lf 8523735147) (lf 17047249022)) (node (lf 127004935774343) (lf 102762974726248130400632900) (lf 8523833403) (lf 123155906297886)) (node (lf 8929061901273753084066) (lf 8389402717) (lf 3195173) (lf 13690830912))) (node (node (node (lf 9887797112474035109892) (lf 765702101975515172) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 105015911309471) (lf 132506789388489) (lf 3539327)) (node (lf 3959676955) (lf 1679437) (lf 62129856946281) (lf 112160387203096)) (node (lf 128104447402149) (lf 581655) (lf 16980549869) (lf 138549740404776)) (node (lf 101716973740181) (lf 1040479) (lf 3391803) (lf 138551887888456))) (node (node (node (lf 46731190542357) (lf 1071947978161913894) (lf 46731190542357) (lf 46731190542357)) (lf 1663171) (lf 16040943787) (lf 92369916002344)) (node (lf 12819095707) (lf 129757137707210) (lf 2007157) (lf 12080021532)) (node (lf 24741897609229) (lf 5973385289) (lf 17047617760) (lf 12080119860)) (node (lf 105015777091763) (lf 1876163) (lf 3457357) (lf 1004403882979688484))))) (node (node (node (node (node (lf 1138821) (lf 1044957721445335096) (lf 1138821) (lf 1138821)) (lf 101717107859607) (lf 1990891) (lf 3375445)) (node (node (lf 83418980840614172431630340) (lf 127554758180906) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 117111747322053) (lf 68727060930661) (lf 12214255651)) (node (lf 1843353) (lf 100949364644900102929465414) (lf 139104664576213) (lf 918844280247222300)) (node (lf 1351139264859242508) (lf 15101272277) (lf 3318163) (lf 138550545711156))) (node (node (node (lf 2483134469) (lf 1556492) (lf 2483134469) (lf 2483134469)) (lf 35737953558553) (lf 15638241477) (lf 3162467)) (node (node (lf 3691241495) (lf 15839248492) (lf 3691241495) (lf 3691241495)) (lf 13893165191) (lf 139104127590573) (lf 13423370312)) (node (lf 99517413499013) (lf 53331750395977) (lf 7986798647) (lf 17046683676)) (node (lf 32439284441139) (lf 1810587) (lf 3391773) (lf 123157785346106))) (node (node (node (lf 9740061028098481635332) (lf 93468420816916) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1414162721943142426) (lf 16040911015) (lf 3391869)) (node (lf 10330573028832560971784) (lf 127557845983430) (lf 140203907735783) (lf 94568200896536)) (node (lf 1035927981061849222) (lf 8117540287063797563540) (lf 17114816699) (lf 100066832859176)) (node (lf 31339638579237) (lf 8389369933) (lf 3457325) (lf 14227767360))) (node (node (node (lf 9961593097067773902854) (lf 127554355527716) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 139650796044446) (lf 1049465172316979368) (lf 92369915805724)) (node (lf 12550627467) (lf 59928820162573) (lf 16175194349) (lf 138548666662936)) (node (lf 15637881001) (lf 1728711) (lf 1720444884563640414) (lf 109962706092076)) (node (lf 134702591025301) (lf 1826975) (lf 3440961) (lf 123159127523406)))) (node (node (node (node (lf 1138823) (lf 15839518828) (lf 1138823) (lf 1138823)) (lf 135802505322663) (lf 8929278100447367282850) (lf 3359067)) (node (node (lf 117108257235077) (lf 1071950177185169450) (lf 117108257235077) (lf 117108257235077)) (lf 125908377247941) (lf 68726792429645) (lf 102265520652346)) (node (lf 417827) (lf 100949364644899552838074382) (lf 139104664461493) (lf 13422362652)) (node (lf 2886000655) (lf 15101272217) (lf 3293449) (lf 109963377180726))) (node (node (node (lf 13221666949) (lf 15972810764) (lf 13221666949) (lf 13221666949)) (lf 35737953443865) (lf 15906676901) (lf 3309929)) (node (node (lf 10671546515) (lf 15838576720) (lf 10671546515) (lf 10671546515)) (lf 57729796874309) (lf 8855504637150434525356) (lf 14228676692)) (node (lf 8412526040113556504708) (lf 12396716465226540220488) (lf 17114783927) (lf 100066161770526)) (node (lf 102816619602099) (lf 1728715) (lf 3522845) (lf 918844280247222336))) (node (node (node (lf 1006739467) (lf 129752305074196) (lf 1006739467) (lf 1006739467)) (lf 105015911276715) (lf 1908841) (lf 3539325)) (node (lf 1269787) (lf 13893214411) (lf 140203773452495) (lf 102264782405656)) (node (lf 31338833174537) (lf 729171) (lf 68727732084845) (lf 1008898681950699560)) (node (lf 64324987412517) (lf 15101305037) (lf 3309875) (lf 16912449600))) (node (node (node (lf 12013756563) (lf 1044925280483409956) (lf 12013756563) (lf 12013756563)) (lf 21475369016) (lf 7315742763) (lf 1335324)) (node (lf 1279072873654468628) (lf 100344827939109294114947084) (lf 1974509) (lf 11274616860)) (node (lf 129205167038635) (lf 1826967) (lf 9408965512754617893054) (lf 123156845821996)) (node (lf 1098979476296319124) (lf 1585320401457348688) (lf 3547567) (lf 138553498501216)))) (node (node (node (node (lf 1597579) (lf 655368) (lf 1597579) (lf 1597579)) (lf 9076626847213796245654) (lf 7047258149) (lf 3318163)) (node (node (lf 954846693886673028) (lf 134152364916786) (lf 954846693886673028) (lf 954846693886673028)) (lf 8412670170696942895236) (lf 139104127639757) (lf 113260637044800)) (node (lf 1466531) (lf 130856783569094) (lf 1135041812513980596) (lf 1008919572671741980)) (node (lf 166033638113318) (lf 1007709) (lf 3293453) (lf 131953610063926))) (node (node (node (lf 2617319431) (lf 11408850958) (lf 2617319431) (lf 2617319431)) (lf 101717107974297) (lf 7449944167) (lf 3482023)) (node (node (lf 12282159239) (lf 130857722298476) (lf 12282159239) (lf 12282159239)) (lf 99135754527527676485877828) (lf 69826572574799) (lf 15033983072)) (node (lf 88859811120682653817520134) (lf 1990867) (lf 8389615675) (lf 112160789856286)) (node (lf 102816619585683) (lf 1810525) (lf 3473695) (lf 13422362688))) (node (node (node (lf 42333143932939) (lf 91270471270436) (lf 42333143932939) (lf 42333143932939)) (lf 1126004372998013082) (lf 13282128667113555558440) (lf 3441023)) (node (lf 3959660571) (lf 13893197963) (lf 1144046262788341966) (lf 10201071640)) (node (lf 57727112224777) (lf 974931) (lf 1711436585663037532) (lf 116559507521576)) (node (lf 64325255864341) (lf 16980353229) (lf 3178809) (lf 112163608428616))) (node (node (node (lf 46731190509587) (lf 129753513033766) (lf 46731190509587) (lf 46731190509587)) (lf 565315) (lf 15906726059) (lf 10940039198)) (node (lf 1288081172555055126) (lf 1062970472097464516) (lf 16577880243) (lf 1008900880973791260)) (node (lf 8633913990596238000266) (lf 9076798002143725928598) (lf 16980517089) (lf 100067638165556)) (node (lf 31339772796967) (lf 1892581) (lf 3408201) (lf 127558314950664)))) (node (node (node (node (lf 1409359877) (lf 9932275724) (lf 1409359877) (lf 1409359877)) (lf 35737953558581) (lf 7852564517) (lf 3473761)) (node (node (lf 1237015) (lf 130854232637496) (lf 1237015) (lf 1237015)) (lf 13893181639) (lf 139104396091597) (lf 548928)) (node (lf 88255274414891845003001860) (lf 62127843434573) (lf 2023543) (lf 15033171996)) (node (lf 1974445) (lf 1007643) (lf 3375385) (lf 109963645616186))) (node (node (node (lf 22541666164743) (lf 655374) (lf 22541666164743) (lf 22541666164743)) (lf 101717040857240) (lf 16577798375) (lf 3449251)) (node (lf 10330428896601853558792) (lf 128107668906181) (lf 8523735143) (lf 1144052856904466556)) (node (lf 127005875298439) (lf 102762089264516544363790356) (lf 17114833147) (lf 131951999451166)) (node (lf 8929043885775664726162) (lf 6510321693) (lf 3309861) (lf 1008919572671742016))) (node (node (node (lf 9887797121270128132100) (lf 97867541135396) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 140200551866551) (lf 128108474212521) (lf 10200834072)) (node (lf 10671579283) (lf 44535388921869) (lf 62129856946257) (lf 113259898847256)) (node (lf 12416524455) (lf 974871) (lf 1139548161054703836) (lf 98967589650476)) (node (lf 99517816152213) (lf 778271) (lf 3506491) (lf 8855365009061525962828))) (node (node (node (lf 46732801155093) (lf 101166478721066) (lf 46732801155093) (lf 46732801155093)) (lf 1613893) (lf 15772246187) (lf 11544059948)) (node (lf 999903581552459926) (lf 1062970472097464516) (lf 68727329415253) (lf 12214255644)) (node (lf 59926403964965) (lf 5973385241) (lf 16913400032) (lf 109963242962996)) (node (lf 101717107957927) (lf 1925351) (lf 3359055) (lf 14161313828))))))
set_option maxRecDepth 524288 in
private def p17211 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dc3b0809f06be06bc11b8567096a084a33fc3bf01a20f7c4ad42138cfe01943b583e304260c5a4edc3ed11760de43b689658a2225924ecc22b04dd275e12880e70967045425949d58142030a4d4c33307aa26a24e7c3df139d274e07389d185a60ed24e7c35f01ed273603980ee8bff06bc0f6442187be10822e8c5d1020a1caa263c6530bfd031e2a184c6817f031c1aa80be93970e7c1cb80ee9393030c4c385e6938f0d541a981fa92f30ccc4bc49198666246231ac6370c692676051898c8ba326742e84925835e24921a2c28b068926762b881a292070ccc1ea8511120517463ba87650e5626744dd85d10edd26764ce876e938b0dfc4d0499d84ba17463a285d1044a1d824b2c33307aa26722e8c3bf0e8a0f743b08525026609cc2f185eb0ca6188c2e8862112ca07ea4e1c13303f5172e31b85ca9383127c1eb855e937f01f4077492b87be24aa492c237124926f649e85e4918f0f74463494787ba251a045c0930116006a4ddc3e7016a038c07f49b981ae265a4dbc37306e208524dac3d50abd26ce16783b4933f022400d464d87b20ef429a899e84270dc415382a5028a085a108c21106ea084a2d6c5ad0c461932463c8c701ed24d629e8934874b0e941d3825486930ccc2888348924f249c138494f84be253a2eec6490bb926c61988281067926be32985d0935b14a4296840e93570e7c4a649a987160d224d3c5ef0bd9269632c86018c6e18024d1c49f05f9268603e80c2930b0f7c4c2499f8ac6254c1f641a7834e18124cec0910691250e1ee8942926b037449a499b866e0ed24ccc5351299265e03d80ee932b10a4094491b81de246c49a49858a6a261421049938972159a4a4c3bf129126462f185eb0ca6188c2d8862112ca03da4c7c3dd097209c42f186530b62194407b835f0acd2446199891092b7256c4a445bb8bde16ea4aac9550c41174e31f85d2931b0efc1c189491317030c4c4c61d130f18fc2d14985918a2532495c92b01ed191e32486470aa9260e2f185eb0ca6188c2d8862101ee0e641f64945928a2532493c9270ca125be1ee83bf12dd26061ec80dd07d6256e30c86530142256a4aec95d0b61151619b854509f516e62dc895592aa09c24bfc3e50a8e09842b7497d86660f4c1a4497b86660d224bcc287068925de16782f892eb178c138497386660d124b8c6230c4106ee03681ba92df0e0c4ab83ec92db035c077496b8b4e168248fc0d10142247c07b459f8b3e030a4b4c0a10c95259e113827292cb0d541f649638bde18924b0c07d12670cc4499495f8a6e154a263c1af04a9130e26184c7081d25661ee895892bb194c30c493587ba24d24adc5b101ed25661f686190ca624d62d88651126924de1e5893692af09bc31089558c4617aa4a9c61912a3194c328494f835e08524a6c3dd0a4a158a4a5c3990aa525261c183ec928f158c4a2c6510ca6178c1374943897215924a0c525124524fe14f82c6927b1924323464b87be037407b46098c96182c1a045f78c1219242fb460b8c7e182a49dc33106f60d0449cc8df1175248e1ee85351246158c32386490ca924de1ee85351246191c32485b30caa24d607b835f0ac524ce1a0860b0c7e16a407748d791ae191a498c4fd0aa524be31185b88b4f19242d3492d917e24ae13789298b62249e32985e2924b02b42978214924714d42a9492181a222fc48fc0ef123b16c448dc6530b4924661e98287068d170602485c10c821622224c44b08920dda48bc47d09a1243e089823d04120ddc225890e8817101c205806f03811196211846488ef11dc0b9491589da108c489c44302c21192488c3cd0691243e01d81448be7185c2f9490d8546006a485c38906ed242623884ac920f039c072801a8b27190c2c945818b02000a482c0e504a9166e2cd863d0b29240e1c4834885eb0bd417983b48b9b19042e649018886119214cc279053123fe01d837691fb19042e048fb822200c421a812c91f310f42324475895611ce2398475076923de207801b027e103c00d853111eb02dc10c430182b6044447a812b07ee0fe418048f5800a001c0a283ff02e923ce13c8031086a0a52478c56d0af9167613c8031086a0a5a2c3c0870b0e1672180c145001e05d217dc30107460bea477c2d305f9165e30b859691db13d40e048eb822200c421a812a896711f40ba44b189620fe425948e98ca616c2469c4f503c2146a235c053076911a623583f708d1233e1f088d2857f0f8c46742bd857e0af41bb48e788fa134a472c54b0a92103a471c8c301fe038400d42c985420a8c0a342c585920d84162447988f611e41da48e18722033246fc61b11bb192430448db8c1618fc2d448d98b4e235e324861a919b0e3414f88cd11a20b1c16a843d08c213421acc35f06b2158a46ac3e3053e234e167831291a30f84467c29f062d233614f83e10625232e2a1855e91930b3c17b44d788fa05e226ac4d707fe13522cfc5b10ca6167a463c563118b16e4311865a8c0b035c12542538be2190c302425184a60ecc12848c3815e037c07f48c1892e129420748bf87be034421044998932129c20741f9843e069c0fc48bd8d0a1a0c20744df89c2137c45948bb87b20dec1dc83ec90e322ec438878d04461df245dc6d70d96087c3644871845a089c3bb4421814e03da08ec10b0239106e20d842110e1) (ReplayFast.packedGroup 6 0x17ce30a85f3050528fe0d78a3d8a8e095251dc4cf099a103a51cc0d101ed28de1558376946b14dc3074a3385a60bfa518ca2711b20e3a517c971071d28b62a3856e94570dc41634a29853e0c624cec5a7127a2672513c0d101dd2896166860e94470ec417e4a21853a258250fc3b906f60c9c14089c28c1b18341a04a1d92ba0faa50dc1b909f528661b083730199147614e851c853310d414c4a178c02187a50ac31d12c1284e460855e942303742104a0f88e212ba506c5a701d9282e30085b6836314ac0d884fa94130e7c4f24a07851a0b0a4d5c9ab0841281620782d5098a0c62501c0e301fd27f6263830a93f313042b3462d8a7e15f2309c2d305f1114e22986130c5927a616883b48c8302dc32049e3925e03ea46fc8df0679276e1df838f01a2186447480f48c1b237430d838e8bfb0a042e882eb0bfa18324e1c5d111ba186c1f545ed87820a042f685d0937702bc00d49a18a6a27924cec9cb0aa5265e288834c932b10c414a4855850221524c8c2cf0631147625d830a8a3314741fd8518931b0b34184498588f2134a4c1c34d11e607ca4c0c5850c2925e62b1892f0cb6238a4b7c4dd060d25961e5895e91eb04e447a4963806210d40974961859a0c1a49ac3bf126925260d78210927700bc14a40038006017a48fc2cf0625238e25c85668b2b14d44a1400380061652329c29f0581192614f82c28c8701cc1a546418162006a31ec22d13d118ee1ec898c8c6f0f644c1463387be247a318c3c512c118ae1ec89908c530f9c47146278a4a270a311c383130115a61dc893a88ef0f2c4cb43f1822a11da07cc3df01f106ae1ec83f0821f043c0d541ad821e06b2141c27705050a1613b828486130f6c184434186620d0219ec33106790fbe1ec83ee81eb0f7c07a40fb87be03ea2b2c3dd0ac90c3e1ee8568861b0f6c187430b87b60c32183c3db060d047e1ed830a8217042c08f46118c461842001c63d0005184e32186128c2f190c31d45f18c8617c22dec6430b7917f631b85fc8b8f18dc2e345838c92160a2fdc6490bf5171632485c48c1f194c30745db8ca6176a2e4c6530b9117862f086308beb17842fa458f8c2e163a2ecc6330bb10fd632083f48b0319042c045998c8216621fac62707e9185631583f48c2718a41fa43a18c2a0e82308c6130741183e30783a08b0718441d040038b06000a09bc10d026d03de1ef80f6926b0e0c1f5c3d907d505c61278173080e05c400a81c092670e241e989788acf0f742b3434587aa0d120ddc1170375234e21988d291db045c47642c982260b22473c44711cd135e08a84d6825f0444097412d822204b214bc279052d13ee19b84fa80e30ce40384129822204a2095c1110255051e089814682e304540b84145822605120a1c113028505060898140869b0ccc1a6434786660d1a1a5c33306950b6e13e82da852b09e414a431387c60c4a155c27b055505e608a817882e704540b94177822a05da0bac11502e90c561f18314862f0f8c18b431987c60c622b7c3e50add070608b81c08387045c0e141bf822e06fa0dec1170379151612e89ba8a5314a42a2430183120c02461c3e7118503fe1f380fe8eeb0a841bb476d859e0bf21a2c3330a1a0d123b3c3e3053e0dda3b1c1d703b221823afc5dd0b6517de28185f68c7f0f64114899c8c430f2c4b643ed8a060fb2304c0d1130917de19883cb0aa6020c30445ed8bee0ada2d8c3d91291168e32985b108410fb61e58932871f0f641f6421387d215ea081c10304260e3a2b1c3df014203da1e8c3c500fa25b2109c2130eca1d144f183d904ea1b1c2f6896312910d26088899484271d94109810306920e3e2b9876e86931d141ec83bf069208ac3af895513b50d261df83d90ec609d42f185eb0ca6188c2d8862107da0d54080864b0e55040e3b282130e8a040c1a4896f0ec61dbc1c68766869327f43b1876f0eea0f444f1853d0d8e09ac4a385e706be0d4c31f89e90b461d7c4d080c30eda01cc1a441038ac6040c1c7876e82071d94109874513f225943ba82710bc6194c49a81030e5527e610987628ac71d9410987630eea0f6429e89f906a6249c2b148db874e0ecc2af45f98c7e17e219fc33100fa25b446d833e9403168c31f85e704dd27fe4f0826a8bdf18944b685af8bde16ba3b3c38713c61b1c3b3876d008a0f1403e80bf12d625b24fec6c713f70e0c4fc496f93c61b1c4b7877492cb1dbc3b187750a7a27e41a9837b128e1db411589650ebd194632983dd0ca2158a4fcc3bf13ef0f644aa83ec93eb14f44a149f38a7a25324f8c3bf0a7a035c4acc95906aa0d4c46349ef87ce0a7c18949ed871625924f5c53d13cb0f742b145d186620cfa109c2130ba21d9406889e50e8927a603d89e7939209d24f2c9e31256028436349e3845e1b1a4f0c5a70bc9084e083821285770a7415d49df844a09ca499c0831265277614082b692b7020c0774771874e157a3b5c1d101dd084e3b785d10eca1d14109876b0ebe256c3b849938b9e161600186170b09256e1df80d107be264433f82730d8e08943b0892584be24923b8c7710ed61d7c1df80d107be1dd433f86c713b6186432985b10ca2273c4c9476b877e03441ef822b132209d2109c2130ae21dd2109c3bf0ba21d9406883df0e8a26444ec875f0cfe1b1c4ed86190ca616c432888bf01f2)) (q (ReplayFast.packedGroup 6 0xe3a550c39b053a0c845504b058c32186c2d3893d01e20f1c3078b0385c61552580c3c70aaa0e6c175498d863a2632151c4cb15f902ae05582a295ff2bd41da47758a621dd257ec52f04be28b257dc0ad0472033257cc0ad04722382537c3c714dd2bde2878509081d2bd62a3846b04ae2bce23f82da95e323941da45c78b8e17a2488c38712212bbe1c68648921b09ec4864aed8b26162a575c48d05dd2ba627e821d03dd2b9e21184629327264c0874ae5859a012a323c5e5073e191a571c50d12f51136154844c95c31434253855e8937143424d855e94e70c7c0328a7295bf132c18a4add94c6118a56dc0ad04312b664a88566853300c414c41e383c62b5e016812c872b01b40e041418282050c01c844885e3014c0bc42a38546242a176c2ed072a0bc24c1c51113052b561b18365042928d61ef8a348cb30b3418e84c10cb2159a569c31d15392b461ae830c959f10cc0964acd87c60a7c48548d791ae257a16bc29f05ad237e193828111be0faa235c3e50a8e11ac12b498392f60e244c14a7987f229e2565c16b049929ce25d8a72937b26f41384ac9871a24fa563ca0b06112b1603984fd03e52b0e495839f128d15462448550957f09ec19a837694e302a403843c1815600f2026c1170226085a025c3310782160a000c04b0002013251ac0dd1469297618f84e4947f0f0452e47d582262afa3e9c3c714e1088e051822283af1f4c3ea41d383ae074a503c389140d289e12f8a3e926f0efc51344f981a224da063c25d018d13de27b84070802134c27c856e93870dec1dc89c284930e1c1244a6b83d229aa1a2c38906892b060da85289463020c5184ab98b7203e2541c317062a0a9c541490b8666242a4a7c52f129d07ae0f581f28bef0fb41cf85f69563038c1f3854307ae0ed2518c3b906f628c2557c387079a25ca4d5c27d081209ec20189aa955b09e413d8a5f871a0b0a28bc279081a0ff41c5834712e6024428b49b986fa1aba4d5c4d10631208e4118884900f273c4f246a987ca0cd413d86a58a5e201a351c6a3063a0c9c35246a38d520c84351495d84f209f404c495387760c741668a5f148d24d613c827b07220b0a404c31b1355201e05683768c6324d446c89b88bfb02d410c4121824207b216bc2d7062517b614e83c9070a0a0403e85d10bda181c26385fc84930f341a3424784920e7c123455786fe18c22a8c551072e155a400c48b09c91ff62d8895313e51fee1f7895d01f11fd62dd865d13f114560f9842b03d707ac27a851484ab077c12a43ab8fa213043e142698fea1fea133c117022a09620d6c4f3035905560aa880907ca0f841f38ab082ab20241b683ad07561fec557826715720964134830103da157455a84f1034205543a287f59002060c407415582aa1ff43fa8157100d200e024858f0b7d1fde277857c8fe7040c37c426784ce2ab2221c447028505560aa815902a6200a0aac7f702aa1fca1b7c4430289099e1f283e7049e099a1b6c19f156909a61d683ab06da0f941b783e704aa085c1344abf828a004c20749598a6a256255ec95511752aee223814495730f941f38266956f00dc09b4ab587ca0f842be4ab1956209a2559c43708a92ab61f283e7155a09a2558c23702112ab65568266955f0f941f0857a955b0eb41d58aac948f0dec5234aad835e09620e9c1d310d9214e04188528fbf00ec18945f58bea16423ecc4c10ac906fe27a81be8fab1f643ea83210fbd1f4e1958325065a1f4a3ecc31d064e1f62555c4c9054a0c62554c3d3059e127414782f6954f0e0419083ea95230e045484aa5870206aa551c35106ba0fac4ae80f69543285c18346598cb2196c3008971060e0d441f54a9f877e255c1c7482390ca05f4414418195420604411817f104106060c08a9e954320b4434817d111104a62198128953f060c42d40f388fa05ca04dca4b1371005600a809a81d703ac1cc80f2823f047c1ca83ea88c3118449f4a9d87760faa54dc3bb06560faa54cc4fd12652a5e0168031068d2a561fc84d2828f051c29684470add2a4e03280fa94bf297c30d4a91877a0faa506ca0d0b652a3e1c383cd151725cc545897a951b25ec4b9806d151700bc04a4a8988c20b1a543c8c3150a03fc31483b114f52a161b980b306262a0e16b801a95030ec407f49198712246253fc383071d29f60688a45948a108253dc2a7062529e6203851a8c1b0ee43064a7788aa01242c7862e81bf037c1da4a75863a29ce166811e94b3150c12a49bb814629624b7c0b3137517f619482cd12de17f22cfc07d06fe03442cf456381a2158a538c4890a6e1552429c50310a5167e053859f084129be248855494db100428d4a6b805a29a6219812e94cf0e5c1c74a65814e028c3614a63888210fc1bb4a618dc20e0c3f54a5f8bf60bba061c0a30185297614085d094b7001c0ba4a5981421cba52bc0d7079603c2111c07b0445295624f88c8813b261c4e2409987ae127c17b4009813a002404c4a5380fa18ea528ca170615238e29288e2949f14d42fb45a38b461862526c07d078a03442d8861b0b4e03ba525c8d90b61088e11180c2949309f41da40f580ca03d2523c3b907d529164ae88ba9487140c4af49ab850222a2497c47f00a605d232bc0dd01f117562ea85d3125e195c4d540c781c6031a520c53d12b1117e22d845f081d) (ReplayFast.packedGroup 6 0x6b25d9c33b0a0922b600e82e511592ec64f08270975f03445d6c3bf16192eae063857a97530d4c062459f844e167a5aac3c516a92e9e4b78376974b2d9c4ba4ba381ba16e25d0c53d0ac92d3e5a782728a8303442dc827106be178c2f289510b4e272c4f241b18a8206c25cfc07d0ba12e761e580d70c1e2dea5cdcb19073e29ba183c3c5060d2e66049828c81db0f1403e80ec97130f541da495981a225625bac5a50b4e254430d8b2d93ca0d4c1c74b298a7a27ac32a85dd17212c761aa8b068ebf1d7c5c74ac987620e9c59449438ae62b2426a41e9886607a245ac11702260842456c41516e92166071854704c2095a40dc8ad10b2054440d48ad8232055c40d48a189722e2413948939286231451c41998976066242fc9570b61096e08b811504b51d8e19b81c08d4b0f9435244e387ee2cb220fc41f1639137e1c280c289bb138c26f88ad09ba22ba271c8b1116a138c45b41cf8ec6212a0e5c1cf0396075442f41cf90c2073c44947638ec622821a4c165069128a62628a28972f087c496495b878a256a424c3d70952232a0a0c84902812d761e58b5c972b0cac1f7436f82c20dba5c9c5db171d2e4606b8aca971f14dc5654b8d8a6e1812517c353145d193629a83bd07060e3c32686190c361894291852112a224f44d385650aaa154c13784bd083208b458dcb1b0a092e2e4b28073034a13f40f84b898c6e178a5c3c535128927a64f4840e970b14945a94b49924e27d256bc03b0289259e1de83831692259a1acc5e306b218ac504c95106a62822563c4b90c6d25161138944953b18dc4ba490f863a2a745128618912f2cc42a3852f04ae23d448345f384ee17ca02ac2d909020ecc02a486d884e0a5a424c207121d13b625182fa88cb13b423241cd839a211443681d110bd07360e68849039e21420e6c1d9039a225a043c069010d042e279810e8057107c0ec802b02150fce0fb83f2956f02d44d28931876603fa061c227018523f603280f915462b1a309c39107a60a1c48c8b3f05860224309890c80d701ac07447fb81a21fea2e6c93112210fce47e85cd156e0fcc08745f58bea0a0a0f4c1e915ad2e0e01a8aff803a01220a3c26101c6151c1f28afe8167051c05980fe851b0e2414641c7912e21b40e388a0970322740fb88948ca314d406885b904e20d7c3284b7f87862d525bec3cb0b4e24f43108b3512bd2dee2d286450c42259459ac073166912ce259800f02892de62248a3696ef01ec3194a2587b60eec51249a58a5e15ba187c0fb01f20d741af839d073e0c344d2830e96eb0acc1414b738106207a5b8c0a716df03442dc492386a6248a5b6c3bf071d2dae05b821496ab01f43194a85843e09aa185c0fb01f20d545aa411f8b6e047c3008351061506de1de83ee81cb03940db433d86f60cf250dc52b143528fe1be8a3e85e311fc1784959877a2562057c0af150917b618f85ec96cf03744a888e90a7a201a578c4b70c6d124e167854304ce127c5b384930abe10c45784a67814e2daa160c2a10581194632885e28c6f23a44a885650ace0e7c4e743598bc617ac31b895112e2299c1ac4b598a6a15524f1c7d90cb601944f1486f8a6a1592184ca17061108a611486268f6b2d6443787b496b30cb45ac4b6b8a4a231a30ac29b0631140627f85010c292da629a87d896cf152c262836696cb0e0c583436787c60d9a22ec45d08b2103a5b1c2d300a9284e2528a3a8a1f284c284840f0a1e284a524c33514912be626589b295532aa432d4a7191d610d457c8296836f06dc5384b618952157a19ec3b906790d9e167836706312d7e29b8b5d89161552554c971035526ce167831493370ccc1f182cf15562aa2464c3e313651276148834689270f8c1678aab11921274249899a88c723542314b5b859e28a2578c3e31556266a554caa915e1266e20788e513352d561cc83ea823f16dc47486010c32047a4d1c2a5062d21ee1eb89a28b47168c1f5486f865a2d5240dc81b10de052c43d4b59864a1ec25abc2a506ed196601782c286830eec32c430780fa0d02170c323060d012e170804a96ab0c843e04b53928e2d4659c826e969f17ac4b88aa493af14bc4eb4b4d865a06aa5a2c3d716892d2e1f4857c932b0d1c4ca897a969328bc2f54b4787ae12a43b64b45893e232a509c1b114252d0e2f282749683029c07d4b3f8722023c14649cd939a25ea516c0ad0a5e097c59e8a2d07ca150c19983d507161aa41bb8907088a0aac18883b4967b045c089821a967708ec0b44b398bca169c4e54b378a22244259ac4fd12212cce2838a1a9663045c08a8250936b14444da498387aa260a473c3e3059e2aa455588e5076a29ec483442d8a5e097c516821b11ce096a215c42d085625ca4ebc25f144e06bc4eb8a2c89230f2c24845ad9232079c499449189222c642d68554965f0fa42bf44c38a5e097c2618a2c965b0ffc2564b2b85220be2594c28705f12c9e28581b0964b13c42bf4b2387220b1a590c271163f27840784b1d8042042a58dc3f50c712c661e4805901e12c5e0d2824a8b37166c02f458780d2161a58ac4eb0add161e2c385ce962708d44a7428d851a2a5c01945b98b7203da510c31b14412c460328ab886cf0d9c1da4b0f850e0b12586c62b04e12c2e29b89bd0aa52746320890713a12b461ce8ad096130a3c5574b07877a))) (q (q (ReplayFast.packedGroup 6 0xefc2f788ba8f4b1e5445d87928d771e9c45d87a482e7002435d81ec81cf05d4497817301ce0ed249ac9350d8925760b9846b02e924d611782250d95243e1ea8ae291fb0374315826e91ef0f2c4ce48df955e24ec48840c3844e280406146af84c21aba46bc1e1159d1b163628751044e1d1a08ec41702ae04723ffc17d0ffd22f61eb82fc916b0f4c3b648938a2625ea43eca6106f60dfc371485f839e0e540e3485b870e2a2a19ac6e30db61b7c19a86dc8c8b2d7c5c9864487db0dec1f6485582760862428c0ad11fe086a0a0c1410435206e213842512e5026e1df809a8b0f26f42aa410b80d200942c3810a901717941384809823605ac42d47fb8a7e15fa0a0c23902811d8e2ed85e28b2f0ce43b14515939e268222ac53d04de251c51785ea865f013c2cb805e848b07cc2ae8514829b105c0a6843908a906b612281ac850713a423884d284a70a0c129832e8ee7206c40b46bd87ee0fe4268437d86fa26c20eac0d11571073e0e781d3108a075442846bb80da025a35cc18f032621f2357c0e314790a16159828489270f5c24944ab86f612aa356c37f173d107e1dd88de83a3054c20f41ad83a206b2183c37f060d1aae16a8a288d0b152434246a793560062029c05315e5143e1eb850e8d4722d447b46a187462bd2249c95d092510b62a3842c8d2b00c4538446b81ce11aa1e1c3c314851a361c08b4c8d0b14ac599449b87aa126a339c3bf143918c606e83bd161918362a48a1a893b0f4c24e45ed847603322a6c0a11125145e1df80d1059a0c7447e424986420efc03287fa83cf09240f38aae895701f430643fd87aa292207cc0d101f1027604e85e6869701cc31f433f863a0eec1a9835b07d6285c4b04335870228842638bda8577019407c427988a20aea00cc33f04f209f419a869500320ff433d8ab10d7619cc1e5810502021adc33285b10c36169c49e834b073e155424182fa869713b41a586ae87fb0ff433280190d5a19cc20686b708130efc20480f4881b09e413e83cf05f11026474861914fd0ff600c833f0d2a1ab408389350d6e1a9c1c083210ce60efc1f5861911d20ff435e8af112b21ae44ae86ba87fb1024206840307fa22fc3468843124a1abc51888bc8033006425581070d6d12ae3398019020219ec06886ad0d560064080867b07761a8c16688fc81eb028406880f480331994356833f0d2a006435b86730d4204242a2868d0637089c42f40198ce61aac13c827b09561ae400c831b0a99006628b827904f600642a6ca5f0d4d145e13c8aaf09fa04142ba867b0d7a153427c86ba8033199413c800d00321abc04b807d10a912ae33286ab08120ff426d831f155a1a9c2f686af0a9a1aec2558bc489db0efc4df44b780e613f4276434b84f209f41e982f8867f0cfc25b86b70ce60d2c35789350cca292c1e844b7955a0cfa1a5c27906961adc1248aaf00e613f425b86bb0ce613b61e586210b5e193c4af44b7820e15321a5c9350cca0e2413c800d00320d2c03984b707aa145c4b944b787061aec1de8b070bde19ca1a5c38904f20d1c1a58673076e0f5427e85b111ae1aea19fc6ad04f20cfc25b84ed0ee60f5435c86b70d4e0c941c0880b0cca2d3430d85a70ce60efc318896d10121a12405c38104f20e2c3398347077e01cc2f78b4c901301cc4cb47738d4212dc19f86ad0d6e1ae4357832512aa291a35fc451056d13b625b833f0afd12de35084b7020e13b22a6c279001a00642a644ed8ae613b22a6c249155e145e288809489db19cc33286bb09da1a3429785170d5e2ec41e8451789da1a341c38b7d17ae16cc4b4867a89db089c051826f178617945be86ae896f0cfc35c86a10d5a1af449384b6867f1ab427686a70ce615d419f840d048a10242bb854d07c21aac1e7810517790cfe2ba85770d7e0f6c166831b0a2e02ec35d833f10162e7228bc57704f2199428b88090d5d0cfe1e489b90cca1abc140833e89db1a9c35086ad0d6e0e0419084ed059a0eec56986190c4a131c4d38a21096a19cc06b890f11d21af4548868d0ee620e433d490f95a618644a8853d13ca0d5c4874a91942209bc33d8227020219923b9c0dd11f913b635686b706422a443558409048a005c0bc827912ba13b45ee8772952314dc1de8a910c3624f42aa8483156d2f760b58884956f09e417d86aa90870cd413d838b0d4920e61318ab6906b20e441a81911085237e1bd88de97b7186456941cb87020c842d141c78396071a50eca1d14711afe29e85370d7d289618e8a250c3206da25bc53d096e15925ecc22f04e529262a183e701c6292228bc3cd0a2d2f5e1f380b5157d1a8e49a86a28f8b12ec3e24bd587aa25ca20fc1d5083d2f4e583835313412f461eb88c894a32a9c14e8a50979f28040624289858e0b14144890c836314240d84bcd81422dba5e5c53d13a92f2629581b904292f1e1c783550c952f1624488ae93ab249c2b2407f845a01fc4ea4a69952e29a25bcc3c5137d23fe47f8b7881ef034449b891d01ed037e19c80de94ab09fc1eb8a548453028c11441f9935e07e22d1c3bf01a2168a5e1c3d112d627125e0c2cb15bd2efe101844293370f4c4cd4b7787962dda5dec017003203a452449899312030a257c47109d212ba5ddc589008d2ee61c58972976f178422a43f380d20fca5dac0370872054409b41ad80d2) (ReplayFast.packedGroup 6 0x1cfa04bc125035e075c05f821d04be24fc1e2807d085e16a4305830709fa252404b815b03e1025e0eb8125017e08744a780b1013e06bc12f89b715aa24fc57e84b500fa0dfc00983c50676025c0178211144e033c2ab80ef09fa16942d485ab024223a44c3860b0c6a030435680eb05620b0c2b1873481d7200427284890ed102fe03e83c508e2027c0508b130e7e19d433c872904ea17942f385a711ba24f44c389cb01d61ab42aa8b5d05d202fa238c07d078a27142d085a7085f1d7407741dd816a098c29785fd03ba086a092c1250d96004c08286c3076729945b743758ae61b9a092c1d70026030c3978b7f0ae604920ebc1050025005e48e82ba80270cec43e83c503ae004c00b433596aa1d02092c7410b3e1e62009c013067621f41e28175024a075e4fb86e282eb14bc13180b512622c52092c01302ea02ce27580a8802f01f4009833b10fa0f140eb80170ae22bf409284e716aa1cf41c7861b0b4e237449e80eb13961ab42aa827f05d20bec39b401780fa0cec43e80b31376005c4c542558ae21fba0bac07d06760954051822702e909562f7878a848b034458641d796aa0f1439e87310dc20e3a009c013021105d652987ea824b1fbc3738a4d0e8102ce19d88bb0f4a1b8c2cf873c802f089c3ca8a4d0e5d004e19d8375002605d4131852f024a075a009c17506ea098c297833b002e004c00680b2802f0dd42978263016a03fc2bf8245034623e400b80e109ae06340d88255043a2cf419d8499088e111410d803d03ba02cc019827f078a202c13a88dd0bd61ab44b888bb0dc509560d188f9016a098c2978b3d0bfa111c0a28005001e004c26b8a8705060632122c17506ea02d4131823511f2005c07f83a7019e0ecc070819b09ae15fc1e2833b04aa0914039873a84ab06042af876f0d8e13f425541d791f202d4131852f118603fc1d383b301c215fc0d881d703b6079410d855f088e11c421787d483af06c405a82630a5e17f410a844711a605142af8005002611c421786a282eb005c19d8956824b048c11a88f5016702d459e80ff0c520ec4057c01917ae27bc1c940178a8a02a425a857f01c609842a3825b11b202bc438823f0166216423e863b002e06240d140af84c2038c2bf88590a8e096c46c84b508fa049410e8241002f066c0ba892f1406001c00b8365013e0da41b980af15620b1c19a809d04e904962bf885908fa12d413080e30a8e02cc35781b504b6236431d818904aa068c0ba892f024a280c00b8a3b06ca0da41b98ab1058e0cd403e884b044e1e540eb884c8c7705a449a8a0306ca027c1b982c70c761b8c37286db065a2d3a31dc07d138a18ec4c387950eb2179c4ef49579016169c50080d70d9e1de435d822d12ad28061e2895b01de01f436449e183f21b2246cc8d911f20dd246cc37504c602d44b2846911b22a044f7496582ce05842fec52f04c617f21bac95506e923e629782630ff502a6054897e91b310f454a88f88ff71fec2b747eb97861e9a1bac33b10fa0f141c786e301861e52054c26106ea280a008c011015228da3b8c4010fd5000e3b8806100c6029404080028fd7101c26940c380fa0dfc06147d3976225b213cc32304f11f1e1bd89f68ee3034439dcbb101dd0f6e15d83db0b651b8646c83d08b0f12242c34621971a2e2c310463d8c7a2c6a31cc0a1158507ee0fd81070999149e4de87d2899b166c3f54431820210c2243c0d1164111be06b80f083f71b840fd81050f8e2f3439d43f584ea278458c41fb8dc21f1c4fd87ea835314fc26784cd01fe126457b8770826b0f2c06b853704de069c2f185e5135e176c49e8b8d049a25942aa81a908de121c282863907ea149c09a81fa939f177450048cf94e6282c07a4211835e0f3c57e825f162608d41b982110276233c240c4d305a211c417e42d585aa12024dcc93d0b4e2e6a4bcc05915d51a5606889788c8b035c1e58644810f25d42ed824b010e09322cdc9b9139d10c65d7873a810f035c138816d164217942d3896d004a166c04341eb846e1a540f9843103d528762d285a711d2186c5e34a1b962e07ba123c247032e0694098821a9423186430d85db0b4e280649e810a939f1b842d889550f8d26fe5c7876304e126e64dc81010e7526e65d787c69363186c5b649ab86d2280a0fcc21f153e09bc1aa835303f2178a3b5c4b91539083e16a83148217035c5c683cb12ca188452b876b0215060e4598867030620aa106c20d041e23fa13cc385008a09e24d1c3cf1191132626489a2932f0c9c5524905806e10e453b42598a86096218cc27d132d09ee13d827d063200620d9c1b31209267652d812a932f09ec189801887b70f6c572497d86662e224b1c38b12c5005600a806a92c70f544b18a6917a90d361ea834c88cf298c2334015800e0052094c1e50251258605083830ce524fe4a48afd035e111c3a3475d819e289a3abc1b70eb91d561eb8b608e8f050c0a2852f16d506de0db8728834f069c3b18a84836f1d243ac8747077a037405386ef01ee284452280730b6623a43ab85a7127a186407883bd0a6e25941c781b70aaa13f41bc82e712fa1d52490c8bf0b6617745c681a5127a0f2c4908073125a2ba44af40d587a628ca069c391127d02fe07580ef017e007406a80d3007e000a3c9c2710bc617ac4a8897117a517be3ca86ff0f26)) (q (ReplayFast.packedGroup 6 0xa441b0836306ca18a43fd803d096a04c40cb45278fda1ac435a807f0fdd146628c85450f291466371800303f607d4113857d04c215fc28c823f113114662a380e307ce0ccc1ea851111960ed442c818b125d145e1df8a1d12d9142604780cc8a070284116892a81d70efc07544ff811e1272265c90708f10e8629b80d7077e0f641d0826e81ef24dc07b85a706aa26c2264c2271259069e0d38b39150912de1c189f68817102c23c44ad91ca27a2243c31d06fa29d223ac3bf0a7a2dd44b644718a6a0efc5088b7517a6273c32a446f874e033c4e644498a7a1122228cb51085d112603d822d085f251c137835f06a627221a0c4c1067f0cfc1a0405780f6015a1eec333085611d21d0ca9f0bca269c1a785a7127a0e845818a5686fb285c1f740eb86560fbc30d85a70bf624f4075421185be184209ac537144a0d3c4fb408781ae26fc29b808681d7154427e84890aaa2c044e5827f0c85030e4dc8b42813b246425b893280ff000c11380a30269011e23984ac8007027403f800316aa03444c786e5008e19442bb86e680ff011c07580c3008e01fc10885770e81084603f892700fa0dfc001853513ca0d7c0d08729045e279a061c003008e030c075c1050d85030e023807d020a004c39f4003808e000c03f874316aa041c374409d820e011a03fc105008f10bc0618003078a1e0c3f8808301d61fbc04e873d0422034403f87ed12b61b8c2d285a911d2182c15d8a390fce0d5402385d114aa1f8a04ec0c30f06000c3f8809d02021b8a061c42f01850cc639889590f550c1e06880d70e6107be06886b30d6e0aec3f384c9081e131410740c388920c1c39e80c3174a1e9a061c0c308920c1c39e8b550dc608dc05683c5035e150454e827100e612d426085e511c207bc3f388dd0fb613f44d9837d0fc50c1e224800301862eac3d3853d01ae0f741e2833104e22f2c2f184b50982183c18387e683d707ac20f40c3885e1e5406186e3020202fa224c0030fe210be1bd83c513ed0f6e1c8846087a30c9c4ee43c382421d121bac9f31282195427e85dd056d0cd649389f8865f27fc4b6430785960c5204ec22d00fa2d4c137835f01390ade06b853d056e25b2174c1f1042d0b8e424892f15610ade0398a1a84930f5c4bb42118106004a0f8c37708922b5a0f5cac5147d03ae1e285031246293a009c013167209c203fc0d106fe01fa02bc21f1709005e25c853513a9004e25c89d48007000c0838abd002e1e0c009873d01a22ec44ad40178006041c00b4047947e174410887da802f005c2b883c50f8e005c0f581f10492034400180eb046e02b405d83c50d6a1ac43f187ed1016169c138896d08de179c55c85b900e601dc04080570bf2018c1aa835d11c216043ed858905020ca415b82b908a2011a124c1f1000603ac492833b0f4e1aec3d086190c3a189447485f9134e15c41bd800301d62494349869101a208dc05681f5038a02ec1e287a906560aec13980f914722a8c3d1806300c202941248073010223842c0879f0bae0a0435f82328493287c4e1879f042309fc1c8864883e3000c0758101046e249405683c506761cdc39e873106f60e3c30d85a712da01cc4708735083e0c9c14084fd03e60a6445441eb802e14fc00180eb124a0f941eb8101177a02b40d882370a5e01341e281eb01a22c341eb8b110fce1db450989b283d7000c08083c50f8e1cf20ebc4cb057d075615d87e6802f004c00180eb124a08dc05683c5066215fc00b81d507be03440eb81eb0b4a28743f787e303e228d416687e683d7000c07580ad124a08dc1ef80d103ae0f1407880ef00e623840f582110f8e1fba108c3c5066225d40f8cbc1146907ae06883c503d607c43f785170fd107c6198853703e20dec1c786190c3628d449e8b0283e30f6c3f341eb8fc61f5c12487e083af0f1419d83310f4e1aec3d587a10c36169c2fd893d01e203bc03988e10f3e107c193828116020b8c2a7858283ab0f14198873d0e821cc439b83d906f60e3c29b80d71609005e2bf8af90676000c07589250afe07540eb80d1078a005c077807309de0bec0cf81ea802f287400b87e683af034435d861911d20aec57c87a283ab000c0758925046e02b41e2833b0e7a1d04398837b071e035c29b86190c36176c2d3893d01de1554039848311c20bec2ce8620824b14dc2c340eb81d6041c0014121844a24b2087c509158103ae00983c50f8e02fe3ca8b710e79025e29b8b9080270404001c09700061b2405f86cf01ae004c50085af0c9e15cc1e186e68007025c0098375012e03ac36180bf0d9e004c32f8663021e0f1432285271746121c00181d481d7025c00980eb021f15d437240eb812e02fc3678125002615cc3738537016a098c1e281c501ae14bc0fa864504e22c8458585870bc6179427f86dd0b92176c2d3893d079e2e344b68555034a01dc04084830436043c3b681310b9e1b7c1978198817f025c09280130676097c2b986e7017e0024364851910a502fe04b81d70d8603440928afd04be14bc0d78b1116de1b7c04f84cf1626086c0a287df0762289a04bc09706fe004c2b981d7017e17dc5aa872c817f0dfc3c3874101a201fe03f896b12b5025e00985750026075c04b85730669025e0eb8097176201f41e283d101de0344398409783ae01f409283c5085e169447480970ac6) (ReplayFast.packedGroup 6 0x1f9c15187f10ca21fbc2a1868503521f8c1e4849b03de16cc47485a70bc603bc4ec807315f61d620eac3c900b22c820d4c3d5093e1db20d2c0750e7a0344588419781ee09bc0bac073043a0332075c6130e690316207850d051e2ee203cc04100f204045d780a900ae1cb4397821f0cee0efc020838b010e2a142f185eb135e25c41c783ef0702271c39a81330c261ca439b8461063a1ce203cc04100ae04040d440578082015c2b080790151030e3c9874080af030c03a8057175e1d0a02bc0c3008202a403a892500ae067c0434057808202444f6808701d624640b680c500ae2ebc397405796e21d0439480570e6d0316062876082db02441c5823b14322a22075c3bf04e227dc2f1838111d21cd445f878e818b0f0c39540c38fe201d439e8041124a0752054c003099901e64f6857a80eb04040204057844a030a020c1090152010437186e9077e015c36784550a7a11d403a86c9039218142ef85dd12e219545964075877e1b3c29e8b7508ea01cc22a821d000607ec03a83d50a2225ec1bc838f0c32176c15b4075877e1b3c29e8b7508aa087400186e706ea11c202bc041010e1b8c05486e901c6015c0cf86c680af0efc3328661000607ec13889f70bc617941a989510b4e0cd44f286df073e266c58c86dc808305d402089fb032d01064fd80eb02ea015c0fa80a9010e1fc43d3853d008208bc3ac8075033a1dba03ac2710ec62e42020c0a90fe214f406b86b10d6a071400181fb04de11444a385e30bce01cc03c807506be0d4c29085db130e240c062824d04961f6c020816d1325065e05487f10f4e11243c141758a8a015a075c0a90af5015e02b89fb01521fc43ca87a70a7a251202bc0eb13f6000c0fd83d50152021c3f8879500ae089c3c185111196127c25087e30ede0f2402c894504de0e7c58f40eb815203ac10a800306361e6c34586870c9903ae3f88795170e1fba054c109015205d404340a9821206941df83d9000607ec07580a901ae09c44fb8b210bca17ac1a783830702169c4b886cb0db625b41f7819700e6240c48c82430dba14dc10842438dce085618d8798841f1ce414e8734834b042404380eb0f4e0954098c0d7010e26fc0cf876e81d702cc043c0870af902fe3a1879b172e1e22043c1a5017e1fb43d483bf01ae021c586873e810f02fc0d287a90fda000c0fd808701d61e5c0fc81310f0902fe0d2800303f6021c1c58333017e02b429786a90d4a03ac2bf820f077e09141df800303f609c42f589f712e20e041f78735064a2b3439c420f87aa0c1c35987a70e7a09c458885e30bca1f9c2ed85a7054a0854039890f12f6141c51d820f081d085607789cb07922b2c3f18b470edd03ae199838b0d4a1aa429780ad07ca23e41318445167a03ac2bf83d5034e102c26982a7118618a4476808f12f5069e056814182820852075c0ad0716024411b80cc817f021c00181fb034e090c07580be848f2e5c0fc873083ab2dc43ca41a5834e069400181fb010e0e2c0ea87ed0e7e1e141df80d1172e1e5c07b862b00e6276457d875a83ab000c0fd857f07aa069c0d283e5010e0e2c1998243015a14bc12f8afd0d521a943428b3d088a091c487897b1476103c2ae847908f60334067821d04ea178c2f588e912e207541df83ef064a0cac17e87e083ab075439e4247800607ec04381a5034e15fc1218afd06660e2c352844504be02b42978b3d0d520f541f2808f048e134c23c89070076032410c424786660e2c352852f015a1d9c1538a2c848706a41df82470486096c122872e84b70efc5cb821f04e617ac4fb897107020fbc39a832b0c261cda123c3bf0e5a1a0c3bb88bf11d218641f7868d06561dfc3098780848719dc5cb868883531e0c39e8b970f29069e0808086834b000c0fd8087026327b42bf40eb800607ec1df89ed048a0efc1c586770e8203ac39b812593ee184c1c08734810f021c08440a9824a1e2a043c57d010e04c40d283bf000607ec0cb80a9016a14bc4fd86e504e227dc2f5838112e21b6c1f78acd064a1b7a0d2c0870a8a08fc43882611131065e18d89e10d9d021e043857c824b0c6c36740878afe021c098812504c602d400181fb0a220efc13889f70bca0de42d3846f01fd051e24c89b4824b0efc054c4b70d95021e0e28131000607ec0548087000607ec28883d5077e000c0fd831b0d9e1f4c4fb807306f225ea043c3bf00060c6c37386e50d9e049404340a987ce0ccc07182610a8e096c2bf83d507fa144408783b511962164171892f028e129c51d80a882631b8c28c87a701ae065c0988783045a01ec13581a7065e178c3ca83970bb602d429782630496069410a821b02be090a0cbc7ed16921fc2098c5190f4e04c43ca88f9096a098c29780b50fda1acc35b800303f609c42f185e90b92176c31a824702d61dbc2bf856b0a2206c40d489b50eaa1f9c2418a5d0fc504c609885190f4e1b8c293853f000607ec1ea83e7066603f41da82f1000607ec371852707aa089c0fa87ed11e2065c3b7819b0482227c43f81931075065e13585e50b4e178c2ed80d7172205ac1fa89cb0fc601cc48c83670fb61f9c25d8323111d04c600181fb0dc614643d385270a22089c0fa81310ede066c1208898826309ac2f285a70bc6176c2e4800303f60f5406b86b30d6e2e440b583f513961f8c039834d12f6)))) (q (q (q (ReplayFast.packedGroup 6 0x91649784d5048a245a0bfc87f113a05fc4304245888a0c4a121c875110a06444584235831e2222115c83d10e6063c4414227887a245a112c8f3116a167210ec3e7174d085601882fe8423062423e899c80bb00740278b8315da0172104c20906ed083e25c872309761c6a0f7c82510c205f443f41e781ce06020b6c7f5057504d608386d6824b21ac417817d111501ee0b681e7024a04d4001877d03de01ec0fc8577000618cc2b183970b7619742b284b90f9907e600187ce83df000c5bb877c83cf04d4083812083932d9c5bd41b9820a1cca0dbc4b909821f020d7c0030f190696001879c82db000c0b68197820a1f2a009c013159905d6001877c82db000c399413580061f2a098c7cd09121ef2092c0030fa1048600186d6823b14c442a40eb8c822b32072c4b5017d033e26584d280f30ec403c40bf84f62a0a05bc415050901d60e480748153008408e409f878a1ab2048c38b09fd021e12f889680ff15dc4a14079875e1a8203ac14f07e5015e48682c680831524593401386e214ac50240038026000c0fd40198a262c22009c0750032041c00980190082015c2bb808700f2132437240798032004c0208057010e15cc45f85bb0cba2994068892b11c6089c37440578aee1cbc39f86c3044e09cc2f1895111c6015a020c041003201fc2ba807880ff02443a0807f017d02461d9808780261b2c4dd8b6e80ff004c00c867b0cee19d433c872f0e7e1d04361807f0796089c13787310122178c2f285e70a8e1cdc263893d130e030c05b84bb010e01cc48c85cd013e083c1cd82e0810f137c47b8a99015101e60098019010e01e405fc0130e5e1b0c5c3874280f301e43cd84c90dd102de00987910e72132436f40a98db6027e009878f09921cd2049c093093901e61e580d109f214d427e891100e6246a00bc08901c9004e00181fb0032041400980bf0026006403c80a9002e15e429780d1020e103405b825f0a8e2dbc588809f01421b7c59e80c2816f00645b78271014217945be86ce8163158c4748b7a802f02a439f80170e86202c03c8019020e1b0c33b867b079a0e1c2d38b7d0e62151c06180b70e5a01ec23b88f7019e13f442d8a8d016210b205bc5470186097c1e6838706660f8407580b7024224fc0f3829113a1048657e825f046a252409d848081d706bc12f852f162607c410d40c3879a0ccc16789a314f62cac48340a9802602a405fc74101a202fc00c40a9803215d406180a9020e2f3437440a98032030c1e584f909fa041c48880a900e618ca061c079003215d43a1853507960f3413889d50bca130449e873916b2120c3b6407980ea006400980790e82034405fc5b90142041c3734079803201e439b8b6f0142041c36e407980f2006405f8091179a041c37240bf80f2006439f80918796161c138839f0bca169c49e80ef166a154203cc0910032041c2ba8078812301d400980910fca194439b4091803201d400981070122021a054c6510d85024629a83c9000609c432889d50bc6179433a86790d8612f425f8951127a26842a98b5906be0d4c290848f0c79021e3a08bcd0dcd004e00181fb0082004c03a80190ae601e63748bcd0e85004e0208075003215dc03c8b3700e6004c39f8bcd0dc901e604380130ed601e436140878e7e1b943c280d10a0501e603d872c80eb041400c40578ae61d0a020c107003301d403c8041020201041c58057003202a4061809101d50066020808713da15c402b8019024200641838057077e02fc520812480af010400184310082040400c8057175e1cc202bc041071605d402b852f00320c1c05681f5077e02ec00181310cee1d045088b0707021cd456686130e7204d439b413180320c1c5d640578032010405681f5017604c402b816c82eb01041c583bf0032021c4f681750ef21cc42b887ad06b203dc4ec807315f61d220bac0870ae201041c580ad00ae0efc3a1847502ea11520b6c0030e8211c43a1413186621eb2092c72f03f21cb2090c78b048e1de2075c019077e23f410e80eb0eae0894115877681d7145c03983bf0082021c0668a19013e2a2432588e90c320e3c1c0878f03f21dfa048c0c3015200641df80410176000c47e8a1d01221d5c112879914220e3c1aa864b139e16ca048c3bf0152030c02080910716021c0b685ed013e192c4748619071e0e043c789210fb9030e05480410cee1cbc3a081f90e5a030c3948225153e0e841c080eb0e6d030e1df8041010e05b40dc40a980320efc02080870f161cc43d588bf048e04844748779036e18640b6838f07021e7a03cc0030b3501d600c8041010e040403a85710f4e1fc45d2873c80eb00643d381310fdd015e06883bf0c56065a00cc1a5175e00640d28075008201e405680a907160ccc043867b0cee1ce4151874300ae1cdc06185430d0a049439584a1093606a420781d5898a05bc16a41a987c614c45ab4125877e09c40ea89f71412178a061c075010e01e415180c30e85015e03a808700f20a8c3a180a90352030a00cc1a5175e06941df807500f202a402b8041010e00643a184c1024a0cfc39b41258cee04920dcc735034f0e044fb40198cee0c0c00c83bf07160ccc1f2825f15fa14bc35284b509ce069c14d81b9098607bc39b831d06fa28520f7c28f05f5069603a8079008202a41c58057010e1e0c39e80d1034a) (ReplayFast.packedGroup 6 0x46e1ea8ae0810f27b41ea823901e2021c0c640ed800619ba073c699000619aa043c0c9010d023e34080030cd1021e2ae89a880a71a142a1800d07aa067c0298115031605bc2af850d081e210c35340538a8602b41c58053075a023c55f808681ab0adc3a84087810e1a14006849907aa27b411c80f10319023e102820104a1021e0cf8b3104be048202cc67d0006199a029c25703fa0962006c053001a0a84200840307fe101422e8b2280a70ccc1c580ad00b2003629884030802002c056838b13da00340cd81a1047204ec08e8afb020e085c1ca8171010e15f2006c9ed07aa03c4056840508060e2c19981a90a620ffc005800d1352265408385590aba014c1b584450552112c04788bd0036005c06a81a305e2063206ac3d50666067c073818102061bd437b86f30642090a029c107015a1a941bb857d075221ea006c08913da0f5407883ff07ee002c199800d033e13bc07682950fe62ee42ac826903cd00364f683d501e214c41fb800b015a0e2c19981a30246014c0838ab506ee046c222834301aa0032029c00b07ee048c4f683d501e20a545dc8559156a014c0c6412387aa157425482951771046e316855e81db14c4202840309d613c4477801b027e1132048c7330e0a03dc3e5408f85a622f202ccab50ee9014e1c58333015a06a40298531080a100c3ba8377076a26541548051133d002e00580ad06660e2c091853106ee11141ea8a97011e26a402c8007020e067c2ae800d87fe06340bc8afd0af9002e199838b015a001c005800d01220f5454b808f052626a4283805901da103c24c818d08fa0c541ea838b167e001419982ab0d4a046c090c1070af9046e0cf805881db0484207849908fe063202cc08f05260f5459f8333015a0e2c07682390246119c4d48a97012227b42ae81070fe6060c08d82b70dda1d3c3a6874b00b20c9c414411b82d6000c3be80030236204c4328147056a1eba0b5c6fd0236204c4328147056a1c1a0a3c82110d20b9c4324123815a03b411c83e507c20f541c58a9706da1fcc3fb826882430ffc0d482da81db0e2c284404b91ba169c076804b013d04660688a0d0ac502ce059856281e30e2c47d8a97159e2ee2077c1c70376073a06bc33310860e2c00d86a5011e2862060c1f300da07b2059c0a10b6a261c06040af8a162b02051c29f140e03aa04dc08d0245025e0418a1e80670cac19286970c261ee2015c1010066000c09083830b6218744c3802b04461e32019c545006501e600187c2806704840018033005700ac0ba403381361e72015c03301ae02cc015812106fa212403c81fb018e028c04b4079821e0984071854304ce0f9c1fe80788147028c03e8a530c7e066c362409781ae00cc06381ae80f325f40a380790a5a133c4bf403380061e7404b80d70a7e0484019802b015e14443aa819b00061e3412087510696260a057c0030f1a07ec03e863f03361d4204bc02b006604840cf8003012e1f42019c0b301ae04842d8837d0c3e18d401980d7005614fc3aa800301de26d2019c1210b62186c46e80d701660df413180b50a5e2cf429f856f036200ac1f481fb013e09fc05780330932236c07f403384c602d42978b3d088e11142fe81dd0436076c019803d0c5102be13e80ae81df120c131852f0a7e15bc25a85710f9a1ef419584e4816702cc5a540d78056067c59740b3833e00aa04bc5b10c3225443fe89f50f2d00ae04b80d7016600aa04bc0d7005615c40018765024216c430c85db03f2000c04b879c81af035c01585450242084c2a180ef03f613bc4da40ef8b62186c2d3861900061d9425584fd168a03c402c80ed073e1f444a8894d0f19035e06b80030eca1e742d886190bb6000c1b887d081af000c3b283bf0d9a1b641b885df145e2ca2015c285165e00ac2a180e300061d941f383bf16962164497897d03f622ec30d85a70bf6035c55880ef01e20cac246805905de0e7407640f180061ef2077c0030da60cac246805905da254c14086d513de1b4206bc261135500ae1428b2f169614fc0d18149024216c430d85a70b8a0df40d280030eca0efc06b835302d603c407781fb136a120c1f88185111a046401588230b7e20dc40a832d0b1e2e0a1bec4fd0a2212ac0fd4123824607ca0dbc4db036d07562a581d485271434149433993da258a008c33900210de60a8890486eb165c205434d8776121a149c29306990dc629e8b9086cf000c380435984e2178c1ac88e912a20e641cb880686bf2564399435584be24fa1a9c0d709d9037606e875f12d10d3e1fb8a6c83f307e4392433f850a15dc3e740c186fe01f406042218f1a1df41108750836f06dc3e240eb85ae03aa19ac0030d8109ce139892915250cc624582710b720e64323428b81420f1c2c3839f0b71004e1458012865f278c3e1431b80e6224a183c9bd14dd0bfe5aa870485c707ec38142e1814209c42f3898717522b0a16ac72709821c62022c70f008a1b02163c0030e1d0ade00186ee81530ad440180a8853b02841c189da8413108c257843d08c60a0a103c20704110a6e41b817d106509be1378810852303f408440b7804602da142c7cd00061c8213dc7cb00061c7a137c81502fa204a135c0030f7d096e40287ff0ff10956433882b02fa221a126c863110605f4413415d82ba10a4480424b888e12ca123c03715fd)) (q (ReplayFast.packedGroup 6 0x826393802b0fe1069646a81a5057d08161898315054a13ac26841a58d7a069201ec36106ca00f2100c8b31032056444e41f1853620720eec1dd15cd078602a86fa80970344025856283ab0e0c4c48b6483530b3418e806501fe03ec185835d0611004e355833307122b340d4852b002604e43294099850e24cc04c83450a0e0b4406641bb87762e520c5c32115521f620c0c38107a103be0e280ee8047008c0f8416f8646147208bc18b0375026e11d809a81c3045c27a80cc81b713a40ea403380ca130401940c5820a05ba049c0c50a6a024c1838184818b15dc0fc409380061c5401fc03f037200fc382857703f2038429a869d01b615d41f480a105fe0b8c1c3807b0392024c09080c5065d038601f85750fa100fe2ba80030e4e036c2bb80bb03f2068401f40db820e0cd409a40d989de014a021c2c70f6d00fe0828535000605bc05082b7045e0604336867117b218e421785b90bca0384170852300e60e6406c80db127a00fc0218045123215542c2871d090a14020c0c181079e1db40b780a10a6a000c4f18718838f073c0e3800900da2a3a0d7c2370ef9066611786c082df000c375413f8006087c37f413384021c12093c003045a1b02088c02b0e0903fe47486190b6e18045698351131900a61578029082a0b9412940b587ce02d2055c0ab0006083a070c5e30bca23a44a8893d1296145206fc1330331035e1c186c0811f084c10480df0ee208642b6808f07ae08243b8821302220384115844709a6033c1fc80d681c311f407989ab035d035e115844709a60b4410a815b0255023e109853f07ae04440b5816f011e035c10280e1144603fa070c43302220d9409f8127152e146a06bc3e709ae0bc4007800701c20ed41b480d6811f084c35781e1011d086610481050afd037e10982cf123e29ec1b9856b0ada03fc1d380e101bd083e107871706461c2a107c32d064a1c220dbc1b70006083a109c209020a15f2104c1850342066c27782fa840b03845b1420180561f2a06fc3e701be044400d803105f107c620a82b306f1079e49c833c82f70f4c1678b2b018904a60bd8128823705ec484404d823601320eec17b09c507560bd8208838305ec12241bf82f6092a0ddc1d50099011e0bd804683632d1c02641af82f625720d2c17b141d068e0bd8348833f05ec4eb40f382f603ca0cec17b14d5066e0bd88ea824f049c026412f82f604ba0c4c189009904ae0bd812a831b05ec0d1418b892a01320c2c19f0099060e0ce804c8303128c026417782f612c20bac17b02ed05c60cd804c82df1d54026416b8952013205ac0b50ee9028e18c80a281d70c6407540138632004a0a3c3190439050618c84ac81870c64061413f863225ba09cc31908b9048e18c850e822b0c6432041038632241a078c31908bd03b618c8a3a81170c6404540e9863226b206bc3190c51033e18c88c0819b0c64207401b8632006a062c31907a60ccc4734095812a00240178bd4817f071403d40ab8f6a1ecc3df83230f91023e4618545037d02262238282810f0d8c515407181da1a72037c3f7152901ae58e80fa80b31df402ac0030df9012e02585b280a706340c0804c80a30b4423982f6809b1be4001876480671f64462830e8023004429780ad009a2cf412f823900b227b404781150222021c01980030206202434740338cde00461ea8333071614bc1f280ad02720044029825f04c615b4037803300d626a41a3855d057a1372019c06f00a615b429780ad00222b34421800d0ae604e40288055126600cc199838b00220f54421800d00de0144029856d00aa2ee429780ad07ca0af44d4825f055a27b406480710a520ba410b819b02b6208c42f876500061bc2038c9ed07aa082c038406f80a615b412f852f015a00445668345055a0e2c421800d0ae604e429f800b13da0f5419986a507ca25f4178806f121a0b4c16c8055081e2ee427d82bd03fa082c019807180e2066c19c816880e3205c05d80f10ee6000441a858b0d7216f442e888103a22242019c03300e20c7c135871680e31eec001871280670c94019832b00061c42037c0ad0716022403881fd0199014e29783e5002202ac0568acd108600342b8853f00160f5419989a5019e14bc00880ad159a15c429f89a5001a27b41ea83e509a60dd407440118716210c2b981390a7e002c4f683d506661a941f280ad00220a9c5168053017e15b418883b501d2035c03780c481af0f94199853f07aa0ed44f6808900d60144476839517720fec06b893a81d327b429783e5015a0e2c199814081af0f5417e828f02460ce406b800301d204fc196824d0de504fe001824d0ded03a641186f881af09343b240bf8022002c06b8089017d015628685070aba015420740d780220e2c00583d513662652029c2630c51004600689ed06660e2c29783e5015a004447f80530a8a098c2fe88510192031647689a880a715c406280d70472014c0d140c586660e2c352800d0556003c1f2852f0022210c2b8853f07aa03a44be82f1027e0b6c062833307161a9400682ab001e0f9429f852f002203a44be857105e20f5409f82db0a0e2ee417a855e827f0f94297838b0666003405688ff002227b420381c1042e08e404381a2827315c414240d78a5e02b402683d507ca0e2c199801704be086423581f10272035a090c3670f39) (ReplayFast.packedGroup 6 0x2638c800300561efa002c02301b20634029855d0002059c0f680c1092e101420080f10882264406c8023036e003c00280150011003e21f8401107225fc0e1400980a6125c202840101e2059c220899101b2008c002800f0012003200ac0230002014c2ae81670012003412d81f3094a03640aa80ad01962b72007c021036d0026011800100a61574060825b03e6156c25280d902aa0f5c2ff89d30036022c046802f0172092456e83930ae606da002c00100a615740b381f301b2008c00280a913da0022002c0050002014c2ae816703e624541eb803d078225cc0b94009834a0422000c00101b20a12000c0590002008c00783e9020e02fc093800902fe15740e3400989b6008c0838059047e014c2ae8047001207340fe824c801f136c000857c801b099412640018ae600040068859002a014c007855d047e03ba00ac101001b008c00085730212016402982dd001a07bc09f855d03a60242006c82300a608f40b380c9029209542ae89a90436016413781f1056a003402e811a801b020c0be8b728003000400680230ae2063400a815f04c608aa00ac0150ae60004029810904c6230c007855d012a073a010c965001900560298361000201c400a80cf0ae215cc2ae81090a52098c48f84f6802b0d9400085710046063408e8263001b15cc08440018ae2008c0c68239015a01c400081610276014c067800d002a15740e78058802b01c40678337020214fc2b883e507ae004400a88c9130a0bd44d282c501960832006c25f179100062b88023031a08e42978adb04be02b410b8053092e0004200800d072a008402c4001831a08e40f78053015a085c0b48adb020e02ec0a4802915ce0ab44788125032209bc0f880010b1616f40ca81d110ad008e0b580528043073c0e682390379007e3828003033100361fb84010019007627588f0801f078402a802b0ef5001e420882d000e21a400788b3082e007440c88af056a2e0c2c885e1003e22dc26e8ab2803f007400788b3000e21a44208819006a22bc0108053004600c40e0401d801e22cc003886902ae2062007c00700a621a4011880d101e00741fb83f9084a2064012887702c2050c0a2800f007605e400f8153113a080c10381ff074a11a4465838d1649007e00e80071032109c4558411105a21a4013801f10810096420882d000e21a4013801d0822109c45588190296007e45782b105ca17d45c1401d800e014c011891310ee007445b8031044d00760ca8840800f008c003842902ba009443b4007806e00e402f882d103200744208035003e213c0168007116601a4012887702b6110c0f4812b025a078c0fa88b9038a077c44e8413112a02dc455804f00920ab4112404f89e6013c2c4858b0b1a16642c986170bb2019c02d806f0a0902de00e8035009e0acc5c185890b1616342cc85930be21764033805b016e01be5aa823280d3210440c8007105a10d445582b31706162c2f888ad115d017e4208303007222dc18288ae806f22dc4208177116e210418080368073007c427802d004601bc26a802510ee056c223812d03c6077c2b68746804b01a44168819003a210401a801f109e00b4003812b033a04bc0b18165117207140ef889d116622540fd8439082607dc27988ab026e08742e182ad0c2e2ecc2ce401f803e056c1808151116622244168025000e21040278023101e20640c688af03260ad445b8b831576162c01c803b0b2617c402f88ad05ba0534455401f90ee007c034c17100d1007e43b881900e6001c4208023031a058c44e80bd003e063c0ca8889116e229c12780f280d32104011818d031208d2003c81902922104416804f006a007407088b30852061c4448189060208440cd81a3025621dc45b88ab000e00b4086814f087609dc427889d0252076c45c8895083a01a427989810b0a11b42e781ad02e9061e07088b3108205240a8818f10ed05462148023120103860a48841089e05441008877060203844444177832a21da070c193031e22dc43b8bbf114d00c62b688a6805310940704023804606840bb8abb116e00c41b788b3115622bc26d8841060a00a44164177903200c445588af0562008c420803b0342136c0c284f109d622cc16288b7062e0c1401487530f62055c0ac8186829b23cc14c8087121500de0c98888806300c44208819115e0ad4416801d0046068426d8035030a066c434805302ae105c0df8049116e164421b8bb6804721dc40c802302a200c627888b2804700c401184f111660ad44574031803a20b2011c0370342136c02485910bc213c44598023029a0de410e88ab10d2104c01888fb1172079446b8b808237046c41840a9805e21b2010c0210151046e41081d9103d011e1e6838708560ccc1f081a51046011c0bb811b159204940ee825509c20a1210fc2b504dd06de0db8284834b0f341c3842b0ae615741428911155e00bc0db81a5052a0bcc24b8204836f13540db812484271c143e5873314621df203ac5070a1a033200fc89d109e225443b881900ea007c01b8bba83f710541094083810607ea0c3c1870b8e09b210ec0370b822ed204cc38901320a1c22c82c0824f049c382421b83f61c7210cc7bd00061c52109c2b304250646446819110f108560bb88ae801b003428d42138872115c159862f0b1e091a107c601061905f6423817d1089))) (q (q (ReplayFast.packedGroup 6 0x3fc1a68657096a2bf4090400b801207e400380210e0a1b5c005800d0026041439980d101ea16cc2d384770efa05c406e819f0241004e00581f9000e00843e88535006606e2006c6d70012003410c803f050a03540fc800700421c14082873301a203d42d985b50b76169c2fc865d08ee09e42ca877d00861f440098b790435004e2d6809d06aa0482006c6d703f2001c0108705020a1ccc07a88cf0b760a1432e857516d21f42004c009001a06e43c6800d0dae001c010870501a203d42d985b50b4e174c0098219119e2c64142857503061f4411480d480271c1436b8007004203d42db85cb0c021e340fc8b770efa019400683e100e200fc1e7828502de037c02180d500260ccc5648b0f013a24cc00c845b0242142c0a040138e0a1b5c5aa821a8017001c010870504f604cc204873280131e3400380210e0a01c4083810104f61ccc03288bf01fe086453e821b0c26072c0214007801204d400480070e0a0094399856300fa16cc46e809f04fe2bbc0218a3f04320f3c4bb4009804609ec0038a470c36237430c88e9004a1ccc382837b0b461e3434d869f0012004c01780430432287c04b828100fa020403b877d0dae08dc01681eb00c2018c47985811146175c118400984f6008c01287330e0a001c1bd85a30f1a258436b8a470c36169c0048121001606bc33980a50c3223a432b806300c21a6c34f801d010216042eb823111350076382827b004a03dc399400b878a0cec041896c80131c1401287330046001c13d828512c21b5c5238619158e1f441bd85a30f1a2494109400780460094399870500e2086c003804300260a14005827b002e0efc1f7878d0c32002456387d0802f0074382400b800e010c013821a80130a7c503852f01d5001e10d8023004a1ccc38280070dae041c13d83bf07020fac2d1878d001600440fc800914220482005c0070dae041c13d838100461c141df83eb0c32009439985a30f1a01c43e889590f9e002c5b38121002e039431b4007804600943998705000e1f444b0856304f616ec32e802b024227d40e4833e8057009439980230e0a001c3e8896104f6158c2d985fb055a01c401585770a860a14061854d04320e5c1cd8979009a237c288807a805709ec2d380250e661c140688579007e086458c8184800f0e1401180250e661c1400383b7079a0f5413d86230b460484004878c800f008c01287330e0a001c4b0827a800f1c140128733055a008c1f18071070e15d42b981f9016204842a380c30262085401583b107ba001a015c38706660f8c53d83b502062a5c0b8831501aa11a455d877280470094399870500e200ac0218031006a15d414283290432041c36b8023043615cc0fc80b10242151c0614023820e1b5c3828563016616cc1588022806b00c40158043004a1ccc38280710fa200d410c803f020e0a1436b8ac70a9a181c299853d0242030c10d80b30562027a01ac7d100620fa438280bf0efa04d4015804306520a1401880250e6615dc0fc85350e0a0f2406883df00e202842b18b7f0c12124446385b311d2086c3c6835716f60e1c1e6858302420b2c16f811700822aac08c831b019900c6015804304f60c9c1c0832d04320a14017c705004a1ccc5b68619059e26cc56f84b50c6e1f42016c0f90e0900ae012873300260a14015827b0656235410c402b8e0a009c10d80250e66041c5aa86d6804f0e34012873300260a1414f82d70e0a01c41e681070dae00ac016878d117e16ec013865d11c61f442b981f9016204842a380af11a215b407681b31036015a016c0eb0a3e14bc34a87d0805719641464027820e1b5c3be856316ee16ec3e7865d0ae61f4434a88e30a3e028c3c64025820a04ca009c705004a09ec2bb81f9004e041c36b8b7700261df2013c02504f615d43e8857703f214d401f821907be1c1410d804b0269004e2ba87d10aee07e429a870501a20b5c03883cd1732299c3c68115002500960eb87d10e0a25643e780d10d560a7c038867f13e21b5c090839107b6034c16180d508b204e413f80250c1a1e3452285d5014e189c10d89ed0441009603884fd00ea079c10d402391ba027a010c0790e310076001807101a2108447486190d1a06ec33f8a4500861ef436b8613043500064d981b1011e03cc000401b8036003c0cb401b8222003e021800f020a000c38f83bd034d0056452856d097622c2007c003001e1c942b9871e801f000c39280430ae20a144aa868c80130a8c2bf40058c32001414280030e3e01c458388bb071e07e410d83bb01321c52002c0030e3e2a6c38a81ab064a235438c400180a6125c06c8023000215cc0db82cf0409000601180d9000a095400480010212003c12d80530ab6208c0558bd101fa0932007c7ed00561c3410f8822801b04cc084400181b2008c0c68009000a096c029855b0aba129424b800102aa041c4f6809b167608ec2be8297022603040f6824901d202243fd820b001e0404006400f8226129424b83d7021e274c066813d003500260118823000a095412d80530ab6125c06c800102aa0634162808705ea00240928b5b09c206dc07385730ff60a445918b3b0542048c1644009800a008c03f801d04990016029802301b6014c2ad855d092e03640008023000a2b9c2328b5b02ce01c40f680cf024606d409281b7001a15cc00484bb0509) (ReplayFast.packedGroup 5 0x114c0ac82748003001c001800d0dd609ec002804312aa0e040058021000e000c0388b07132e1c9410c817b000100160038003001600840078209066609ec038829f02020afc16b8389140e035c25a81470a3e2b64002400f83ae006a006c27b000e00342b881f9077a003c0d38042801f002c0eb8020801b09ec00380030e4e0d64003400b800e000c181800d001e09ec00982850022002a009c065064a12ec08f80fb05760c2c1ae839d061100460038003001e09ec00680650ae207e41de8013096a18c40908afd0dfe2d044748619154e00440214013801a0194007827b002a0ef400980430022186447480fb15a20aea008c0070006003c13d800d0352086403888bb00222c1a00ac603098e16ec30c806a80270c84528400f800e000c0068303001e002e16a872700660e7c005400f800e000c00685750ae60a140fc81070d8202841398331003e05c406a400d8606001c001800d05aa12ec14285750606001c001800d05aa12ec142800f0ae21c92007c00700061bac006830305aa09ec00d84bb050a005c10c831d001e098c452400f84f6001c00186ff12ce0404360400d801a003c142857d04f60c9400a400f800e000c375800d002609ec007801704320c74452856d1161005e13d83e7000e000c0388571002e07e400c833307a60e2414389331232184c27e80730d822d940ea861b0dfe24f405a895f0242038c357854713a6014403680290511006610d827b117618944d38271000d004e00380030dd6003400782ad04f60c0c336807104120d0410c8017002627e443787d91742148c29085250e4a14cc29d81210dfe127c04c89c101c6031c12e821b09fa29e41a781e114b215a40f384d9010a234c20d85f2802f001c0018071077a0ee439280990435004e32d897112a2001c13d800304120d0410c801301ae0e3a009c27b000e01c4309821b06f60012008c21b0c26035a007c27b000e010c0078321070208240c58aa10355003606280068013024c2ba8726800f001c010870500121f441d580110266003439940118372001c00483ab0fa20084382800d81a2002e0328033057605b41cd85b706b6083a004c0090ae6002413d81330e66002c3c68571002e0a12005c007004204cc399806504f600243828571050a0c9425d800b053a086c00886d680170dec45d89db0c320d744fe4009801607e400487d1020e1c1413d813306bd002600580bb001207d40fc800700421c14083827b02661ccc0688065001a086400981210cae16cc47485a70bba24f430c88bb0215004e004800b03f2001c010870500e224943be83ed0436184c0218321107d0036003802100ca)) (q (ReplayFast.packedGroup 3 0x1bac00680d5000a1b04050857303f20cc40b8400d800e000c00286c100860e14050822f008a2f3a002c1070003001c000828504f609c400580210bd625c40dd868d04322354021400184f6000410d83b9000e000c00686eb09b6002c01086710cda003c10488bb0c32186c30e862512a217ec2fc89a7000a048407185450dfe25344cc852513be0e6c29c853b0e4a159c24984b5097e086415f80430502107c19382eb09fa120c20c88cb08a60e8c30a8180800b22ec31289a70c3a17e430c8951000e000c1bd84db00160084338866d174227ac25a84bd097e0d6c29082bf1366010c10c8281083e060419382b90826) (ReplayFast.packedGroup 2 0x1c00180010012002c010800d11aa001c00180050d82000408286eb050a086400780d5045e22840088726801f08640008007000604143758285000a1b0400780118ae60a2c0fc400f801a000400588cd004100360038003000204143758285001a1dac393400d800e000c1428001020a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17211 : (runProg 6 (evenMask 217) (s17211,get4 s17211 0) p17211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h60 h64 h72 h78 h80 h87 h88 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u24 := (R u88 Z1201 88)
  have u96 := (R u128 (R u88 (R u80 Z1671 80) 88) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6316 u30 30) u94 94),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1390,(R u113 Z2512 113),Z3684⟩,⟨⟨Z477,(R Z7591 u104 104),Z477,Z477⟩,Z1742,Z2731,(R Z4430 u96 96)⟩,⟨(R u80 (R u72 Z808 72) 80),(R (R Z1995 u70 70) u104 104),Z2963,(R (R (R Z5145 u60 60) u78 78) u124 124)⟩,⟨Z1105,(R u43 Z2247 43),Z3317,(R (R Z5629 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z6937 u30 30) u70 70) u94 94),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1415,(R u49 Z2532 49),Z3762⟩,⟨⟨(R u43 Z519 43),(R (R Z7739 u30 30) u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u107 Z1818 107),Z2775,(R (R (R Z4580 u60 60) u96 96) u124 124)⟩,⟨Z920,Z2054,(R u43 Z3011 43),(R (R (R Z5187 u60 60) u78 78) u124 124)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R u45 Z2312 45),Z3433,(R (R Z5729 u60 60) u124 124)⟩⟩,⟨⟨⟨Z150,(R (R (R Z7141 u30 30) u71 71) u94 94),Z150,Z150⟩,(R (R Z1464 u96 96) u124 124),(R u113 Z2604 113),Z3866⟩,⟨(R Z587 u16 16),(R Z1884 u104 104),(R u23 Z2807 23),(R (R (R Z4918 u60 60) u78 78) u124 124)⟩,⟨(R Z983 u87 87),Z2178,(R u109 Z3137 109),(R (R Z5310 u60 60) u124 124)⟩,⟨Z1305,(R u45 Z2334 45),Z3498,(R Z5770 u96 96)⟩⟩,⟨⟨⟨(R u23 Z314 23),(R (R Z7444 u30 30) u94 94),(R u23 Z314 23),(R u23 Z314 23)⟩,Z1614,Z2673,(R (R Z4110 u60 60) u124 124)⟩,⟨(R u109 Z659 109),Z1950,Z2846,(R (R Z5044 u60 60) u124 124)⟩,⟨(R u88 Z1022 88),(R u107 Z2228 107),Z3211,(R (R Z5451 u60 60) u124 124)⟩,⟨Z1342,(R u109 (R u107 Z2409 107) 109),Z3613,(R (R Z5820 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6572 u30 30) u31 31) u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1395,(R u113 Z2516 113),Z3708⟩,⟨⟨Z489,(R (R Z7601 u30 30) u94 94),Z489,Z489⟩,Z1770,Z2748,(R (R Z4502 u60 60) u124 124)⟩,⟨(R (R u80 (R Z826 u78 78) 80) u96 96),Z2018,Z2979,(R Z5158 u78 78)⟩,⟨(R u88 Z1122 88),(R u107 Z2270 107),Z3351,(R (R Z5651 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z7003 u30 30) u70 70) u94 94) u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1421,(R u113 Z2552 113),Z3767⟩,⟨⟨(R u107 Z542 107),(R (R (R Z7776 u30 30) u94 94) u104 104),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u107 Z1830 107),Z2780,Z4624⟩,⟨Z931,Z2061,(R u107 Z3037 107),(R (R Z5205 u60 60) u124 124)⟩,⟨Z1267,(R u109 Z2319 109),Z3454,(R (R Z5747 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7239 u30 30) u94 94),(R Z164 u8 8),(R Z164 u8 8)⟩,(R (R Z1488 u30 30) u31 31),(R u113 Z2616 113),Z3875⟩,⟨(R u80 Z603 80),(R (R Z1889 u68 68) u104 104),Z2819,(R (R Z4988 u60 60) u124 124)⟩,⟨Z989,Z2204,(R u109 Z3150 109),(R (R Z5370 u60 60) u124 124)⟩,⟨Z1310,(R u45 Z2338 45),Z3536,(R Z5779 u96 96)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z7457 u30 30) u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1623 u87 87) u96 96),(R Z2679 u124 124),(R Z4138 u78 78)⟩,⟨(R Z665 u78 78),Z1962,(R u88 Z2870 88),(R (R Z5055 u60 60) u124 124)⟩,⟨(R Z1039 u68 68),(R u107 Z2234 107),(R Z3237 u31 31),(R (R Z5485 u60 60) u124 124)⟩,⟨Z1353,Z2435,Z3617,(R (R Z5850 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z6722 u30 30) u68 68) u70 70) u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1407,Z2522,Z3735⟩,⟨⟨Z501,(R Z7621 u104 104),Z501,Z501⟩,Z1775,Z2754,(R (R Z4541 u60 60) u124 124)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2034,Z2991,(R Z5165 u78 78)⟩,⟨(R u23 Z1161 23),(R u107 Z2277 107),Z3359,(R (R Z5690 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7007 u30 30) u70 70) u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1436 u60 60),(R u113 Z2556 113),Z3800⟩,⟨⟨(R u107 Z554 107),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1850,Z2784,(R (R Z4697 u60 60) u124 124)⟩,⟨Z936,(R u45 (R u43 Z2103 43) 45),(R u107 Z3045 107),(R (R Z5265 u60 60) u124 124)⟩,⟨Z1284,(R u109 Z2326 109),Z3460,(R Z5754 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7263 u30 30) u94 94),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1513 u94 94),Z2647,Z3880⟩,⟨(R u45 Z622 45),(R u109 Z1924 109),(R Z2835 u87 87),(R Z5012 u96 96)⟩,⟨Z999,(R u43 Z2212 43),(R (R Z3180 u30 30) u64 64),(R (R (R Z5379 u60 60) u96 96) u124 124)⟩,⟨Z1317,(R u109 Z2358 109),Z3572,(R (R (R Z5787 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨Z455,Z7483,Z455,Z455⟩,(R (R (R (R (R Z1649 u16 16) u24 24) u30 30) u31 31) u64 64),(R u113 Z2708 113),(R (R (R Z4179 u60 60) u78 78) u124 124)⟩,⟨(R (R Z695 u16 16) u30 30),Z1969,(R u128 (R u88 Z2884 88) 128),(R Z5089 u78 78)⟩,⟨(R Z1089 u87 87),(R u107 Z2238 107),(R u128 Z3292 128),(R (R Z5503 u60 60) u124 124)⟩,⟨Z1357,(R (R Z2460 u16 16) u64 64),Z3633,(R (R Z5867 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z6852 u30 30) u68 68) u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1411,(R u49 Z2527 49),Z3758⟩,⟨⟨(R Z508 u78 78),(R (R (R Z7733 u30 30) u31 31) u94 94),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1782,Z2769,(R Z4574 u96 96)⟩,⟨Z883,(R Z2048 u71 71),(R Z2995 u124 124),(R (R (R Z5175 u60 60) u78 78) u124 124)⟩,⟨(R (R (R u23 Z1173 23) u24 24) u31 31),(R u45 Z2301 45),Z3382,(R (R Z5705 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7101 u71 71) u104 104),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1447,(R u49 Z2579 49),Z3842⟩,⟨⟨Z559,(R (R Z7792 u30 30) u94 94),Z559,Z559⟩,Z1859,(R u23 Z2796 23),(R (R Z4712 u60 60) u124 124)⟩,⟨Z970,(R u109 (R u107 Z2141 107) 109),(R u45 Z3117 45),(R (R Z5295 u60 60) u124 124)⟩,⟨Z1293,(R u45 Z2330 45),Z3465,(R Z5761 u96 96)⟩⟩,⟨⟨⟨Z267,(R Z7405 u104 104),Z267,Z267⟩,(R Z1517 u94 94),Z2660,Z3884⟩,⟨(R u45 Z631 45),(R u109 Z1936 109),(R Z2839 u87 87),(R Z5020 u96 96)⟩,⟨Z1009,(R u43 Z2221 43),(R u128 Z3185 128),(R (R Z5409 u60 60) u124 124)⟩,⟨Z1327,(R u45 (R u43 Z2383 43) 45),Z3585,Z5798⟩⟩,⟨⟨⟨Z470,(R (R Z7537 u30 30) u94 94),Z470,Z470⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2718 113),(R (R Z4243 u60 60) u124 124)⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z1991 u70 70) u104 104),(R u113 Z2937 113),(R (R (R Z5099 u60 60) u78 78) u124 124)⟩,⟨(R Z1094 u87 87),Z2242,(R u128 (R (R Z3312 u96 96) u124 124) 128),(R (R Z5605 u60 60) u124 124)⟩,⟨(R Z1383 u31 31),(R u113 Z2507 113),Z3654,(R (R (R Z6066 u30 30) u70 70) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6332,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1391,(R u113 Z2513 113),Z3688⟩,⟨⟨Z478,(R (R (R Z7597 u30 30) u31 31) u94 94),Z478,Z478⟩,Z1754,Z2734,(R (R Z4458 u60 60) u124 124)⟩,⟨(R u80 Z810 80),Z1996,Z2965,(R (R Z5151 u78 78) u96 96)⟩,⟨Z1114,(R u43 Z2249 43),Z3321,(R (R Z5644 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z6962 u30 30) u70 70) u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1416,(R u113 Z2549 113),Z3763⟩,⟨⟨(R u43 Z522 43),(R Z7748 u104 104),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u107 Z1819 107),Z2776,Z4592⟩,⟨Z923,Z2055,(R u43 Z3016 43),(R Z5189 u78 78)⟩,⟨(R (R u88 (R Z1249 u87 87) 88) u96 96),(R u109 Z2315 109),Z3434,(R (R Z5735 u60 60) u124 124)⟩⟩,⟨⟨⟨Z155,(R (R Z7160 u71 71) u104 104),Z155,Z155⟩,(R (R Z1465 u96 96) u124 124),(R u113 Z2605 113),Z3868⟩,⟨(R Z588 u16 16),(R (R Z1885 u68 68) u104 104),Z2815,(R (R Z4934 u60 60) u124 124)⟩,⟨(R Z984 u87 87),Z2201,(R u109 Z3141 109),(R (R Z5311 u60 60) u124 124)⟩,⟨Z1306,(R u45 Z2335 45),Z3500,(R (R (R Z5771 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u23 Z317 23),(R (R (R Z7453 u30 30) u31 31) u94 94),(R u23 Z317 23),(R u23 Z317 23)⟩,Z1617,(R Z2675 u124 124),(R (R Z4111 u60 60) u124 124)⟩,⟨(R u109 Z660 109),Z1953,Z2852,(R (R Z5048 u60 60) u124 124)⟩,⟨(R u88 Z1026 88),(R u107 Z2229 107),(R (R Z3234 u31 31) u64 64),(R (R Z5461 u60 60) u124 124)⟩,⟨Z1347,(R u109 (R u107 Z2419 107) 109),Z3614,(R (R Z5829 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6577 u30 30) u94 94) u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1397,(R u113 Z2517 113),Z3710⟩,⟨⟨Z495,(R (R Z7602 u30 30) u94 94),Z495,Z495⟩,Z1771,Z2749,(R (R Z4503 u60 60) u124 124)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2020,Z2982,(R Z5160 u78 78)⟩,⟨(R u88 Z1125 88),(R u107 Z2272 107),Z3352,(R (R Z5660 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z7004 u30 30) u70 70) u94 94),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1424,(R u113 Z2553 113),Z3773⟩,⟨⟨(R u107 Z547 107),(R (R Z7778 u30 30) u94 94),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1833,Z2781,(R (R Z4640 u60 60) u124 124)⟩,⟨Z932,Z2063,(R u107 Z3041 107),(R (R Z5219 u60 60) u124 124)⟩,⟨Z1278,(R u109 Z2320 109),Z3455,(R (R Z5750 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z7248 u30 30) u94 94),(R Z166 u8 8),(R Z166 u8 8)⟩,(R (R Z1489 u30 30) u31 31),(R u113 Z2617 113),Z3876⟩,⟨(R u80 Z604 80),Z1890,Z2821,(R (R Z4999 u60 60) u124 124)⟩,⟨Z992,Z2205,(R u109 Z3151 109),(R Z5373 u96 96)⟩,⟨Z1311,(R u45 Z2339 45),Z3540,(R (R (R Z5780 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z7458 u30 30) u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R (R Z1646 u16 16) u24 24) u30 30) u31 31),(R Z2680 u124 124),(R Z4174 u78 78)⟩,⟨(R (R Z692 u16 16) u30 30),Z1964,(R u128 (R u88 Z2875 88) 128),(R (R (R Z5070 u60 60) u78 78) u124 124)⟩,⟨(R u23 Z1044 23),(R u107 Z2235 107),(R u128 Z3239 128),(R (R Z5491 u60 60) u124 124)⟩,⟨(R Z1354 u94 94),(R Z2457 u16 16),Z3618,(R (R Z5854 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z6784 u30 30) u68 68) u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1408,(R u49 Z2524 49),Z3739⟩,⟨⟨Z505,(R (R Z7688 u30 30) u94 94),Z505,Z505⟩,Z1777,Z2763,(R (R Z4543 u60 60) u124 124)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z2044 u71 71) u104 104),Z2992,(R Z5167 u78 78)⟩,⟨(R u23 Z1164 23),(R Z2294 u124 124),Z3373,(R (R Z5695 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R (R Z7073 u30 30) u71 71) u94 94),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,(R Z1437 u60 60),(R u113 Z2557 113),Z3823⟩,⟨⟨(R u107 Z556 107),(R (R Z7787 u30 30) u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1853,Z2786,(R (R Z4698 u60 60) u124 124)⟩,⟨(R u23 Z941 23),(R u109 (R u107 Z2129 107) 109),Z3105,(R (R (R Z5274 u60 60) u96 96) u124 124)⟩,⟨Z1286,(R u109 Z2327 109),Z3462,(R Z5756 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7270 u31 31),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1514 u94 94),(R Z2650 u60 60),Z3881⟩,⟨(R u45 Z625 45),(R u109 Z1925 109),(R Z2836 u87 87),(R Z5013 u96 96)⟩,⟨Z1003,(R u43 Z2213 43),(R (R Z3181 u30 30) u64 64),Z5383⟩,⟨Z1321,(R u109 Z2360 109),Z3575,Z5789⟩⟩,⟨⟨⟨Z459,(R (R (R Z7531 u30 30) u31 31) u94 94),Z459,Z459⟩,(R (R (R (R Z1650 u16 16) u24 24) u31 31) u64 64),(R u113 Z2712 113),(R (R (R Z4180 u60 60) u78 78) u124 124)⟩,⟨(R (R Z697 u16 16) u30 30),Z1975,(R u49 Z2902 49),(R Z5093 u78 78)⟩,⟨(R Z1090 u87 87),(R u107 Z2239 107),(R u128 Z3293 128),(R (R Z5506 u60 60) u124 124)⟩,⟨(R Z1359 u94 94),(R u49 Z2496 49),Z3639,(R Z5972 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6869 u68 68) u104 104),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1412,(R u49 Z2528 49),Z3759⟩,⟨⟨(R Z510 u78 78),(R (R (R Z7735 u30 30) u94 94) u104 104),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1784,Z2771,(R (R (R Z4577 u60 60) u96 96) u124 124)⟩,⟨Z894,Z2050,(R Z2996 u124 124),(R Z5177 u78 78)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R u45 Z2309 45),Z3415,(R (R Z5706 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7128 u30 30) u71 71) u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1453,(R u49 Z2588 49),Z3843⟩,⟨Z565,Z1862,(R u23 Z2797 23),(R (R Z4724 u60 60) u124 124)⟩,⟨Z971,Z2155,(R u45 Z3119 45),(R (R Z5300 u60 60) u124 124)⟩,⟨Z1301,(R u45 Z2331 45),Z3467,(R Z5763 u96 96)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z7414 u30 30) u94 94),(R Z268 u8 8),(R Z268 u8 8)⟩,Z1518,Z2664,Z3885⟩,⟨(R u45 Z633 45),Z1939,Z2840,(R (R Z5026 u60 60) u124 124)⟩,⟨(R u88 Z1016 88),(R u43 Z2222 43),(R u128 Z3186 128),(R (R Z5412 u60 60) u124 124)⟩,⟨Z1335,(R u45 (R u43 Z2393 43) 45),Z3589,(R (R Z5808 u60 60) u124 124)⟩⟩,⟨⟨⟨Z471,(R Z7552 u104 104),Z471,Z471⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2719 113),(R (R Z4244 u60 60) u124 124)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z1992 u70 70) u104 104),Z2942,(R (R Z5117 u78 78) u96 96)⟩,⟨Z1095,(R u43 Z2243 43),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z5612 u96 96)⟩,⟨(R Z1385 u31 31),(R u113 Z2508 113),Z3672,(R (R (R Z6068 u30 30) u70 70) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6414 u30 30) u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1393,(R u113 Z2514 113),Z3690⟩,⟨⟨Z479,(R (R (R Z7599 u30 30) u94 94) u104 104),Z479,Z479⟩,Z1755,Z2743,(R (R Z4460 u60 60) u124 124)⟩,⟨(R u80 (R u72 Z812 72) 80),Z2006,(R Z2970 u60 60),(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124)⟩,⟨(R (R Z1117 u24 24) u30 30),(R u43 Z2251 43),Z3325,(R (R Z5647 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z6992 u30 30) u70 70) u94 94),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1418,(R u113 Z2550 113),Z3764⟩,⟨⟨(R u43 Z525 43),(R (R (R (R Z7770 u30 30) u31 31) u94 94) u104 104),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u107 Z1827 107),Z2777,Z4596⟩,⟨Z924,Z2057,(R u43 Z3018 43),(R (R (R Z5190 u60 60) u78 78) u124 124)⟩,⟨Z1254,(R u109 Z2316 109),Z3451,(R (R Z5740 u60 60) u124 124)⟩⟩,⟨⟨⟨Z161,(R (R Z7193 u30 30) u94 94),Z161,Z161⟩,Z1466,(R u113 Z2613 113),Z3873⟩,⟨(R Z590 u16 16),(R (R Z1886 u68 68) u104 104),Z2816,(R (R Z4949 u60 60) u124 124)⟩,⟨(R Z985 u87 87),Z2202,(R u109 Z3143 109),(R (R Z5324 u60 60) u124 124)⟩,⟨Z1307,(R u45 Z2336 45),Z3528,(R Z5773 u96 96)⟩⟩,⟨⟨⟨(R u23 Z320 23),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R Z1619 u87 87) u96 96),(R Z2676 u124 124),(R (R Z4112 u60 60) u124 124)⟩,⟨(R u109 Z663 109),Z1956,(R (R Z2864 u24 24) u64 64),(R (R Z5051 u60 60) u124 124)⟩,⟨(R u88 Z1028 88),(R u107 Z2230 107),(R (R Z3235 u31 31) u64 64),(R (R (R Z5470 u60 60) u96 96) u124 124)⟩,⟨Z1348,(R u109 (R u107 Z2420 107) 109),Z3615,(R (R Z5835 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6586 u30 30) u94 94),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1403,(R u113 Z2518 113),Z3712⟩,⟨⟨Z499,(R (R Z7603 u30 30) u94 94),Z499,Z499⟩,Z1772,Z2750,(R (R Z4504 u60 60) u124 124)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2021,Z2989,(R Z5161 u78 78)⟩,⟨(R (R Z1146 u70 70) u94 94),(R u107 Z2273 107),Z3355,(R (R (R Z5669 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7005 u30 30) u70 70) u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1425,(R u113 Z2554 113),Z3794⟩,⟨⟨(R u107 Z548 107),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1837,Z2782,(R (R Z4664 u60 60) u124 124)⟩,⟨Z933,Z2066,(R u107 Z3042 107),(R (R Z5244 u60 60) u124 124)⟩,⟨Z1279,(R u109 Z2321 109),Z3456,(R (R Z5751 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R Z7259 u30 30) u94 94) u104 104),(R Z167 u8 8),(R Z167 u8 8)⟩,(R (R Z1490 u30 30) u31 31),Z2626,Z3878⟩,⟨(R Z615 u68 68),(R u45 Z1892 45),Z2827,(R Z5002 u96 96)⟩,⟨Z993,Z2206,Z3153,(R Z5374 u96 96)⟩,⟨Z1315,(R u109 Z2356 109),Z3553,(R (R (R Z5783 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z7459 u30 30) u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R (R Z1647 u24 24) u30 30) u31 31) u64 64),Z2681,(R (R (R Z4177 u60 60) u78 78) u124 124)⟩,⟨(R Z693 u16 16),Z1966,(R u88 Z2879 88),(R (R Z5078 u78 78) u96 96)⟩,⟨(R u23 Z1056 23),(R u107 Z2236 107),(R u128 Z3246 128),(R (R Z5496 u60 60) u124 124)⟩,⟨(R Z1355 u94 94),(R (R Z2458 u16 16) u64 64),Z3619,(R (R Z5863 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z6809 u30 30) u68 68) u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1409,(R u49 Z2525 49),Z3741⟩,⟨⟨(R Z506 u78 78),(R (R Z7701 u30 30) u94 94),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1780,Z2764,(R (R Z4544 u60 60) u124 124)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z2046 u71 71) u104 104),(R Z2993 u124 124),(R (R (R Z5169 u60 60) u78 78) u124 124)⟩,⟨(R u23 Z1167 23),(R u45 Z2299 45),Z3375,(R (R Z5699 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7089 u71 71) u104 104),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1441,(R u113 Z2558 113),Z3829⟩,⟨⟨(R u107 Z557 107),(R (R Z7788 u30 30) u94 94),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1856,Z2787,(R (R Z4699 u60 60) u124 124)⟩,⟨(R u23 Z954 23),(R u109 (R u107 Z2139 107) 109),(R u45 Z3108 45),(R (R Z5282 u60 60) u124 124)⟩,⟨Z1287,(R u109 Z2328 109),Z3463,(R Z5757 u96 96)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z7272 u104 104),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,(R Z1515 u94 94),Z2651,Z3882⟩,⟨(R u45 Z627 45),(R u109 Z1930 109),(R Z2837 u87 87),(R Z5014 u96 96)⟩,⟨Z1004,(R u43 Z2214 43),(R (R Z3182 u30 30) u64 64),(R (R Z5394 u60 60) u124 124)⟩,⟨Z1322,(R u109 Z2361 109),Z3578,Z5792⟩⟩,⟨⟨⟨Z460,(R (R (R Z7533 u30 30) u94 94) u104 104),Z460,Z460⟩,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R u113 Z2713 113),(R (R Z4241 u60 60) u124 124)⟩,⟨(R Z746 u16 16),Z1986,(R u113 Z2928 113),(R Z5095 u78 78)⟩,⟨(R Z1091 u87 87),(R u107 Z2240 107),(R u128 Z3298 128),(R (R Z5507 u60 60) u124 124)⟩,⟨Z1360,(R u49 Z2505 49),Z3641,(R Z5992 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z6892 u30 30) u70 70) u71 71) u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1413,(R u49 Z2530 49),Z3760⟩,⟨⟨(R Z511 u78 78),(R (R Z7737 u30 30) u94 94),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u43 Z1789 43),Z2772,(R (R (R Z4578 u60 60) u96 96) u124 124)⟩,⟨Z906,Z2051,(R Z2998 u124 124),(R (R (R Z5180 u60 60) u78 78) u124 124)⟩,⟨(R u88 Z1240 88),(R u45 Z2310 45),Z3418,(R (R (R Z5714 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R (R (R Z7137 u30 30) u31 31) u71 71) u94 94),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,(R (R Z1461 u96 96) u124 124),(R u113 Z2602 113),Z3854⟩,⟨Z579,Z1866,(R u23 Z2802 23),(R (R Z4728 u60 60) u124 124)⟩,⟨Z972,Z2176,(R u45 Z3121 45),(R (R Z5304 u60 60) u124 124)⟩,⟨Z1302,(R u45 Z2332 45),Z3489,(R (R (R Z5765 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z7417 u104 104),(R Z269 u8 8),(R Z269 u8 8)⟩,Z1610,Z2666,Z3886⟩,⟨(R u45 Z634 45),Z1943,Z2841,(R (R Z5033 u60 60) u124 124)⟩,⟨Z1019,(R u43 Z2223 43),(R u128 Z3195 128),(R (R Z5415 u60 60) u124 124)⟩,⟨Z1336,(R u45 (R u43 Z2394 43) 45),Z3591,(R (R Z5814 u60 60) u124 124)⟩⟩,⟨⟨⟨Z472,(R Z7554 u104 104),Z472,Z472⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2720 113),(R Z4274 u96 96)⟩,⟨(R u80 Z753 80),(R (R Z1993 u70 70) u104 104),Z2946,(R (R (R Z5124 u60 60) u78 78) u124 124)⟩,⟨Z1101,(R u43 Z2244 43),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R (R (R Z5614 u60 60) u96 96) u124 124)⟩,⟨Z1387,(R u113 Z2509 113),Z3675,Z6312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6552,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1394,(R u113 Z2515 113),Z3707⟩,⟨⟨Z483,(R (R Z7600 u30 30) u94 94),Z483,Z483⟩,Z1768,Z2745,(R (R Z4501 u60 60) u124 124)⟩,⟨(R u80 (R u72 Z821 72) 80),Z2017,Z2978,(R Z5157 u78 78)⟩,⟨(R (R Z1121 u24 24) u30 30),(R u107 Z2269 107),Z3326,(R (R Z5650 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z7001 u30 30) u31 31) u70 70) u94 94),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1419,(R u113 Z2551 113),Z3765⟩,⟨⟨(R u43 Z531 43),(R (R (R Z7772 u30 30) u31 31) u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u107 Z1828 107),Z2778,(R (R Z4612 u60 60) u124 124)⟩,⟨Z926,Z2060,(R u43 Z3019 43),(R (R (R Z5191 u60 60) u78 78) u124 124)⟩,⟨Z1255,(R u109 Z2317 109),Z3452,(R (R Z5744 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7218 u30 30) u94 94),(R Z162 u8 8),(R Z162 u8 8)⟩,(R (R Z1487 u30 30) u31 31),(R u113 Z2614 113),Z3874⟩,⟨(R Z591 u16 16),(R (R Z1888 u68 68) u104 104),Z2818,(R (R Z4963 u60 60) u124 124)⟩,⟨(R Z988 u87 87),Z2203,(R u109 Z3147 109),(R (R Z5360 u60 60) u124 124)⟩,⟨Z1309,(R u45 Z2337 45),Z3531,(R (R (R Z5776 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z7456 u30 30) u94 94),(R Z322 u8 8),(R Z322 u8 8)⟩,(R (R Z1622 u87 87) u96 96),(R Z2678 u124 124),(R Z4126 u78 78)⟩,⟨(R u109 Z664 109),Z1959,(R u128 Z2868 128),(R (R Z5054 u60 60) u124 124)⟩,⟨(R u88 Z1033 88),(R u107 Z2232 107),(R (R Z3236 u31 31) u64 64),(R (R Z5478 u60 60) u124 124)⟩,⟨Z1349,(R u109 (R u107 Z2421 107) 109),Z3616,(R (R Z5844 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6588 u30 30) u94 94),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1404,(R u113 Z2521 113),Z3733⟩,⟨⟨Z500,(R Z7620 u104 104),Z500,Z500⟩,Z1774,Z2751,(R Z4514 u96 96)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2022,Z2990,(R (R (R Z5162 u60 60) u78 78) u124 124)⟩,⟨(R u23 Z1160 23),(R u107 Z2275 107),Z3357,(R (R Z5677 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7006 u30 30) u70 70) u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1430,(R u113 Z2555 113),Z3799⟩,⟨⟨(R u107 Z551 107),(R (R (R Z7783 u30 30) u94 94) u104 104),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1849,Z2783,(R (R Z4684 u60 60) u124 124)⟩,⟨Z934,(R Z2072 u8 8),(R u107 Z3044 107),(R (R Z5255 u60 60) u124 124)⟩,⟨Z1281,(R u109 Z2322 109),Z3458,(R Z5753 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7261 u30 30) u94 94),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1503,Z2628,Z3879⟩,⟨Z618,(R u109 Z1918 109),Z2830,(R (R Z5009 u60 60) u124 124)⟩,⟨Z997,(R u43 Z2210 43),Z3163,(R Z5377 u96 96)⟩,⟨Z1316,(R u109 Z2357 109),Z3560,(R (R (R Z5786 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z7474 u104 104),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R u49 Z2688 49),(R (R (R Z4178 u60 60) u78 78) u124 124)⟩,⟨(R (R Z694 u16 16) u30 30),Z1967,(R u128 (R u88 Z2881 88) 128),(R (R (R Z5085 u60 60) u78 78) u124 124)⟩,⟨Z1077,(R u107 Z2237 107),Z3263,(R (R Z5500 u60 60) u124 124)⟩,⟨(R Z1356 u94 94),(R (R Z2459 u16 16) u64 64),Z3620,(R (R Z5866 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z6850 u30 30) u68 68) u94 94) u104 104),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1410,(R u49 Z2526 49),Z3756⟩,⟨⟨(R Z507 u78 78),(R (R Z7703 u30 30) u94 94),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1781,Z2768,(R Z4562 u96 96)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z2047 u71 71) u104 104),(R Z2994 u124 124),(R Z5173 u78 78)⟩,⟨(R (R (R u23 Z1170 23) u24 24) u31 31),(R u45 Z2300 45),Z3378,(R (R Z5702 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7098 u30 30) u71 71) u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1442,(R u49 Z2576 49),Z3830⟩,⟨⟨(R u107 Z558 107),(R (R Z7791 u30 30) u94 94),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1858,Z2795,(R (R Z4700 u60 60) u124 124)⟩,⟨Z960,(R u109 (R u107 Z2140 107) 109),(R u45 Z3115 45),(R (R Z5289 u60 60) u124 124)⟩,⟨Z1292,Z2329,Z3464,(R (R (R Z5758 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨Z256,(R (R Z7402 u30 30) u94 94),Z256,Z256⟩,(R Z1516 u94 94),(R Z2652 u60 60),Z3883⟩,⟨(R u45 Z628 45),(R u109 Z1931 109),(R Z2838 u87 87),(R (R (R Z5018 u60 60) u96 96) u124 124)⟩,⟨Z1005,(R u43 Z2217 43),(R (R Z3184 u30 30) u64 64),(R (R Z5405 u60 60) u124 124)⟩,⟨Z1323,(R u109 Z2363 109),Z3581,(R (R Z5793 u60 60) u124 124)⟩⟩,⟨⟨⟨Z466,(R (R Z7535 u30 30) u94 94),Z466,Z466⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2714 113),(R (R Z4242 u60 60) u124 124)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1990 u104 104),(R u113 Z2934 113),(R Z5097 u78 78)⟩,⟨Z1093,(R u107 Z2241 107),(R u128 Z3304 128),(R (R Z5595 u60 60) u124 124)⟩,⟨Z1362,(R u113 Z2506 113),Z3653,(R Z6012 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z6908 u30 30) u70 70) u94 94),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1414,(R u49 Z2531 49),Z3761⟩,⟨⟨Z512,(R (R Z7738 u30 30) u94 94),Z512,Z512⟩,(R u107 Z1815 107),Z2774,(R (R (R Z4579 u60 60) u96 96) u124 124)⟩,⟨Z907,Z2052,Z2999,(R (R (R Z5184 u60 60) u78 78) u124 124)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R u45 Z2311 45),Z3432,(R (R Z5722 u60 60) u124 124)⟩⟩,⟨⟨⟨Z149,(R (R (R (R Z7139 u30 30) u71 71) u94 94) u104 104),Z149,Z149⟩,(R (R Z1462 u96 96) u124 124),(R u113 Z2603 113),Z3861⟩,⟨(R Z586 u16 16),Z1877,(R u23 Z2805 23),Z4732⟩,⟨Z982,Z2177,(R u109 Z3134 109),(R (R Z5307 u60 60) u124 124)⟩,⟨Z1304,(R u45 Z2333 45),Z3495,(R Z5769 u96 96)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z7435 u30 30) u94 94),(R Z270 u8 8),(R Z270 u8 8)⟩,Z1611,Z2670,(R (R Z4109 u60 60) u124 124)⟩,⟨(R u109 Z657 109),Z1947,Z2843,(R (R Z5039 u60 60) u124 124)⟩,⟨(R u88 Z1020 88),(R u43 Z2224 43),(R Z3209 u94 94),(R (R Z5440 u60 60) u124 124)⟩,⟨Z1341,(R u45 (R u43 Z2395 43) 45),Z3595,Z5819⟩⟩,⟨⟨⟨Z475,(R (R Z7588 u30 30) u94 94),Z475,Z475⟩,Z1731,(R u113 Z2726 113),(R (R Z4358 u60 60) u124 124)⟩,⟨(R Z776 u71 71),(R Z1994 u70 70),Z2952,(R (R (R Z5135 u60 60) u78 78) u124 124)⟩,⟨Z1102,(R u43 Z2246 43),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R (R Z5622 u60 60) u124 124)⟩,⟨Z1388,(R u113 Z2511 113),Z3680,(R (R Z6314 u30 30) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17211 ok17211)
