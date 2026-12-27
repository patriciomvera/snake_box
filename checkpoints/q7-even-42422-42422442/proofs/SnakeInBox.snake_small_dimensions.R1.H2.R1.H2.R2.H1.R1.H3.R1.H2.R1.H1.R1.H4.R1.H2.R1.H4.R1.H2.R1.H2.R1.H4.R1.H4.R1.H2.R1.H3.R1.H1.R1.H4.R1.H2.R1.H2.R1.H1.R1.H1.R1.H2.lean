import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31130 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 1153051260938453072) (lf 90117)) (node (lf 1044936279962468488) (lf 100066161770526) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120437257) (lf 140752455139384) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1153025968144105492) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001391241) (lf 918841536568459288) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369129474381414440) (lf 113261241024556) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 131405532717199) (lf 1044909887320358920) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584177088541540430) (lf 855787287454646308) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 2080579607) (lf 1080980471888609364) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558569) (lf 8855365002464456196160) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 846770192460890124) (lf 581655) (lf 581655)) (node (lf 2089207) (lf 8560172049193664806954) (lf 2089207) (lf 2089207))) (node (node (lf 1581215) (lf 1008916277358231624) (lf 1581215) (lf 1581215)) (node (lf 12819325111) (lf 122606955347980) (lf 12819325111) (lf 12819325111)) (node (lf 1810645) (lf 1062927584633159694) (lf 1810645) (lf 1810645)) (node (lf 3252619) (lf 8707908135768241799218) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 7600959365160463040542) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 639585914816921608) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 801731996492808228) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476885643) (lf 878304193193394216) (lf 11476885643) (lf 11476885643)) (node (lf 3825623077) (lf 109963377180726) (lf 3825623077) (lf 3825623077)) (node (lf 62128917192781) (lf 8560136001704948105224) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 1044949469739221028) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560988180) (lf 837753103238774808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638710399027) (lf 112163608428616) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023575) (lf 828760191729549324) (lf 2023575) (lf 2023575)) (node (lf 16443580601) (lf 1098979471933243440) (lf 16443580601) (lf 16443580601))) (node (node (lf 1368227) (lf 17046831230) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 122606955348004) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101272273) (lf 747678904554389524) (lf 15101272273) (lf 15101272273)) (node (lf 3162383) (lf 1153025970560024632) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 59927477755949) (lf 139648580960286) (lf 59927477755949) (lf 59927477755949)) (node (lf 8634004080183119200394) (lf 6567707497755597504520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 1044928579017981988) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671497359) (lf 900827140072210486) (lf 10671497359) (lf 10671497359)) (node (lf 7852236837) (lf 9371810782835944980538) (lf 7852236837) (lf 7852236837)) (node (lf 132505178579089) (lf 747675606019325964) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363565) (lf 1098969576328527910) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080595979) (lf 1144001176435408926) (lf 2080595979) (lf 2080595979)) (node (lf 7010609527555859234970) (lf 8855446073854818779212) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564270233) (lf 1044939574134423564) (lf 14564270233) (lf 14564270233)) (node (lf 17114816699) (lf 1098986069003108400) (lf 17114816699) (lf 17114816699))) (node (node (lf 15503646887) (lf 7084369463003828371480) (lf 15503646887) (lf 15503646887)) (node (lf 1614019) (lf 134154579509284) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 6789167512429386874900) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 8560145037491505184828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 12819193999) (lf 9371810772940340330536) (lf 12819193999) (lf 12819193999)) (node (lf 1062970472298815690) (lf 747672308155727880) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057823917) (lf 855781789896425508) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 9371954898024021098554) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 97859890610188) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 9003056034351061729318) (lf 16577896691) (lf 16577896691))) (node (node (lf 1810621) (lf 900819990696493110) (lf 1810621) (lf 1810621)) (node (lf 1564735) (lf 116007603830792) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 747675606019506190) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 6936804531906789441586) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 26940786647049) (lf 123155503644696) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 122608163455024) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 8707664924895688933396) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 8560172060188781084734) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1153051262549065832) (lf 1106053)) (node (lf 10994520700901422022666) (lf 7600896314765679738910) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135164195684672269221896) (lf 1004410481794383934) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 9002947938064399990804) (lf 16577781927) (lf 16577781927))) (node (node (lf 6198790635083801870468) (lf 13087473688) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466419) (lf 131952938975276) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 7231925392399170682888) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 1062952873400696868) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671562903) (lf 15033720928) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 8855392024062220468288) (lf 3825541145) (lf 3825541145)) (node (lf 1827033) (lf 140748897206284) (lf 1827033) (lf 1827033)) (node (lf 16577880247) (lf 936846584397054000) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253521) (lf 927853683088670796) (lf 1253521) (lf 1253521)) (node (lf 17114325179) (lf 122607894986764) (lf 17114325179) (lf 17114325179)) (node (lf 1040479) (lf 1153022669206519822) (lf 1040479) (lf 1040479)) (node (lf 3326211) (lf 8781713126461723738162) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 7600977379558972555294) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 846751500762972168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241449) (lf 936839987327189028) (lf 15638241449) (lf 15638241449))) (node (node (lf 1207006482449645572) (lf 1080971124227833896) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4094058517) (lf 8265096208204882935862) (lf 4094058517) (lf 4094058517)) (node (lf 132505178595533) (lf 7674701293364533772296) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 1071984262045827108) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84122774184073) (lf 1008889889079164952) (lf 84122774184073) (lf 84122774184073)) (node (lf 105016045559987) (lf 8855365006862502707272) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385289) (lf 140749434142732) (lf 5973385289) (lf 5973385289)) (node (lf 17248755897) (lf 936852081955274800) (lf 17248755897) (lf 17248755897))) (node (node (lf 6778363941) (lf 7600770210677578252312) (lf 6778363941) (lf 6778363941)) (node (lf 1441187619047669808) (lf 122607492284452) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 828743699055018004) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 9002947957855609290808) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 8264961092519480180776) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 747672307484622856) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 97859890708516) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 900827140340645946) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 109963645616186) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966728) (lf 765693303332175884) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419363537) (lf 6936804525309719674918) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269899) (lf 900812294115098664) (lf 1269899) (lf 1269899)) (node (lf 9224218816401005428890) (lf 8855392031758801862734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761883) (lf 1098986069003108364) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 1071971067906097200) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 8264979098121896673304) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 122606686961702) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 828743699055116308) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 8560172059089269456956) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205152082650513412) (lf 107213658325027) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583335) (lf 113260972589096) (lf 16040583335) (lf 16040583335)) (node (lf 61028331806735) (lf 8560036922513145774088) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 1062947375842476068) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 927851487487967304) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 7527172407557188288576) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771093) (lf 107756703219724) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 846770192460939306) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960965571011592206) (lf 864793392700719162) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211743) (lf 1004403881100640264) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 828740400520134670) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 9002839868166017318962) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112224777) (lf 6862945487022662680606) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 1004406082942500914) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 7010591491709087449108) (lf 16443580645) (lf 16443580645)) (node (lf 3506487) (lf 1153035866567475262) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 102265185058846) (lf 12550774955) (lf 12550774955)) (node (lf 110514274869385) (lf 140752455188542) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 9003056024455457079316) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793767399558) (lf 878307491057238046) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 133603213631667) (lf 8264979114614571089974) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 7674674271766769500168) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194319) (lf 1044939574134423588) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159251) (lf 16107044899) (lf 12282159251) (lf 12282159251)) (node (lf 101717107875993) (lf 123158187999296) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728711) (lf 104457765781516) (lf 1728711) (lf 1728711)) (node (lf 17249001717) (lf 1098976173398310960) (lf 17249001717) (lf 17249001717))) (node (node (lf 1843345) (lf 1008919575893114958) (lf 1843345) (lf 1843345)) (node (lf 140200551833759) (lf 17181696012) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 8560145012202737745934) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 7010609525898806263864) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 8855364983772758523934) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 6124958618387998687240) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 140748628738084) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1207006484530044932) (lf 900827139401121836) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 7852154901) (lf 131953610063926) (lf 7852154901) (lf 7852154901)) (node (lf 114912858284177) (lf 7674728314962298044424) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722695729) (lf 140753326932004) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876937) (lf 756691608480841758) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393267) (lf 8855446071655795523656) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973286937) (lf 140749836845068) (lf 5973286937) (lf 5973286937)) (node (lf 1153056760913395896) (lf 140750105313328) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10847144912192706764834) (lf 6715371531134182948888) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17248559295) (lf 122608163455012) (lf 17248559295) (lf 17248559295)) (node (lf 1892581) (lf 936830091722522644) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 9003056044246666379320) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 12617883818) (lf 7822257249148155150376) (lf 12617883818) (lf 12617883818)) (node (lf 130306155323595) (lf 846751500763168776) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 107756703318052) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 12483584058) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407855638) (lf 8265069188806141919290) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609906933904) (lf 882786895388639244) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419314385) (lf 1153022670817132582) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550660251) (lf 11275468840) (lf 12550660251) (lf 12550660251)) (node (lf 35738222026797) (lf 139651802185806) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 140751447654412) (lf 614427) (lf 614427)) (node (lf 14093884494345342271550) (lf 1071984262045827120) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57727112241189) (lf 105563317338136) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 950360687853895722) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1071938082557001748) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 8781587031169715273788) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92919001325703) (lf 1179715) (lf 92919001325703) (lf 92919001325703)) (node (lf 130854635782310) (lf 131952670539816) (lf 130854635782310) (lf 130854635782310)) (node (lf 100948774286038799349235726) (lf 7674611221371986198536) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994217999302828) (lf 855785088431357988) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10268876947) (lf 1144024269602144328) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 8855337980866691924032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 130849265975308) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 140748897255466) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579279) (lf 1144016569598197818) (lf 10671579279) (lf 10671579279)) (node (lf 69823216705591) (lf 1044951121154342920) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 1098956382188896270) (lf 1810525) (lf 1810525)) (node (lf 141304358904033) (lf 9002857882564526833714) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 57728185999369) (lf 8855193846986918133790) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 1099000916571226162) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 9002839851673342902292) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 8781587035567761784900) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 129204227498123) (lf 8855301933377975222302) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035269) (lf 140753059438696) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960214593576) (lf 1153051256911921172) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2885787659) (lf 1080971123556745246) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 105565330604086) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434569) (lf 1153022668803866632) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 1044942872669356068) (lf 17114718439) (lf 17114718439))) (node (node (lf 6715326495144419672198) (lf 17046986878) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 139650862661696) (lf 12953526425) (lf 12953526425)) (node (lf 2023647) (lf 129749620228108) (lf 2023647) (lf 2023647)) (node (lf 17248985321) (lf 936849882931986480) (lf 17248985321) (lf 17248985321))) (node (node (lf 303139) (lf 1080987065535823968) (lf 303139) (lf 303139)) (node (lf 35738356260921) (lf 1004417076045676564) (lf 35738356260921) (lf 35738356260921)) (node (lf 12986944728738600517712) (lf 9002947934765865107470) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 1153024871048380472) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 123155906297886) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772262603) (lf 8781289765007005958152) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 846770192460890148) (lf 7449976939) (lf 7449976939))) (node (node (lf 1216014781350232070) (lf 11543273516) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 3825508373) (lf 7822284280641524072506) (lf 3825508373) (lf 3825508373)) (node (lf 132505178579145) (lf 9002947931467330224136) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 846767993437683750) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877001) (lf 927828394321231902) (lf 14563877001) (lf 14563877001)) (node (lf 105015911211163) (lf 8265069198701746569292) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 1044938474622779404) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 1062953972912341040) (lf 2056315) (lf 2056315))) (node (node (lf 15503532199) (lf 8264898033328603856920) (lf 15503532199) (lf 15503532199)) (node (lf 17248559289) (lf 127557509644324) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 1098959680723779604) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 9003083065844430651448) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 15839232173) (lf 7822284270745919422504) (lf 15839232173) (lf 15839232173)) (node (lf 130306960629957) (lf 1044909887320260616) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 134148203610148) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026940553) (lf 918841539252813888) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957911) (lf 8265096210403906191418) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 140747420631052) (lf 1728707) (lf 1728707)) (node (lf 1153054011731837136) (lf 1153024869840420902) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1548443) (lf 1008900884195442732) (lf 1548443) (lf 1548443)) (node (lf 12953559227) (lf 139652204838996) (lf 12953559227) (lf 12953559227)) (node (lf 2056413) (lf 666610812592488462) (lf 2056413) (lf 2056413)) (node (lf 141304358953199) (lf 1099008059235991600) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 31338833174537) (lf 109961363914776) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 140752455024682) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 6936777493816350752788) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 1153049060572987452) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110510650499205) (lf 878296495538143256) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416605737) (lf 105564659515436) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858300615) (lf 846751500763267080) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826438291535) (lf 1062950674377408548) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295441557) (lf 13691805772) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 8855355995265201438784) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 846767993437601804) (lf 974937) (lf 974937)) (node (lf 8523800691) (lf 1153022671085568042) (lf 8523800691) (lf 8523800691))) (node (node (lf 12819095695) (lf 1080969473349779520) (lf 12819095695) (lf 12819095695)) (node (lf 12953575611) (lf 116008409006092) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 846754799298150414) (lf 15101305045) (lf 15101305045)) (node (lf 1157564758318907584) (lf 1153025970157371442) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 128104447402121) (lf 94568603549726) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503777927) (lf 1004417078461595704) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 9002857866071852417044) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 8781695128555888640080) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 1153052360450097232) (lf 90119)) (node (lf 1044936279962468488) (lf 9371765731446508404766) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259970569) (lf 1099000917242314812) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 7674728321559367811092) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187435657) (lf 1008913529116033048) (lf 110511187435657) (lf 110511187435657)) (node (lf 11216124835161333661736) (lf 116559775957036) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 131405532684431) (lf 1098953083654111240) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 882808885621522468) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691192343) (lf 14228414548) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 113262583201856) (lf 35737953558553) (lf 35737953558553)) (node (lf 974871) (lf 855777391849848844) (lf 974871) (lf 974871)) (node (lf 2023655) (lf 8560226092389193351210) (lf 2023655) (lf 2023655))) (node (node (lf 1843359) (lf 1080973871396290632) (lf 1843359) (lf 1843359)) (node (lf 105015911309471) (lf 14160363532) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810637) (lf 1098956382188994574) (lf 1810637) (lf 1810637)) (node (lf 3260675) (lf 8781695112063214223410) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 8265042151815214858270) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 74769206706184) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145189) (lf 828753594659684388) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624500363) (lf 878307491728326696) (lf 13624500363) (lf 13624500363)) (node (lf 3825623061) (lf 8265060179407863906358) (lf 3825623061) (lf 3825623061)) (node (lf 62128917192777) (lf 8781496930589865377800) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1071971067906097188) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560988168) (lf 864774701003046936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638576115755) (lf 9371864833728054919240) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 936846584397053964) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443449529) (lf 140749836845104) (lf 16443449529) (lf 16443449529))) (node (node (lf 1400995) (lf 6198817661073102192664) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 14160363556) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17248821465) (lf 765693303332306964) (lf 17248821465) (lf 17248821465)) (node (lf 3211535) (lf 1153029269094957112) (lf 3211535) (lf 3211535)))) (node (node (node (lf 107762072748165) (lf 3162479) (lf 107762072748165) (lf 107762072748165)) (node (lf 59926672416781) (lf 94569274638376) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 6789068426640514777096) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1062942977795899428) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892722831) (lf 12215148598) (lf 13892722831) (lf 13892722831)) (node (lf 7852236821) (lf 7600959380553625829434) (lf 7852236821) (lf 7852236821)) (node (lf 132506252353737) (lf 78068546912268) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 140748628820006) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959676955) (lf 819747500822282280) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150620029098) (lf 123158993305676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777817) (lf 1098982770468175884) (lf 1777817) (lf 1777817)) (node (lf 16846315707) (lf 140750642249776) (lf 16846315707) (lf 16846315707))) (node (node (lf 15503515783) (lf 8264961083723387158552) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 134155384815652) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 7674611227969055965204) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 9002866895261339729980) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541666164743) (lf 3473791) (lf 22541666164743) (lf 22541666164743)) (node (lf 16040583339) (lf 7527172394363048755240) (lf 16040583339) (lf 16040583339)) (node (lf 1062970472097464516) (lf 6789149491433807593480) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057627309) (lf 882803388063301668) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 1144021520621748288) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 131953878499386) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 101158828146700) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 1153055656166457382) (lf 16846332147) (lf 16846332147))) (node (node (lf 14832607381) (lf 1008906381753581622) (lf 14832607381) (lf 14832607381)) (node (lf 35738356244535) (lf 122604673597448) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 765690004797423630) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 7010591508201761865778) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727649128485) (lf 9371954879332323426328) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 127558314950704) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 9002812830075578630164) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 1153029269497610302) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3539273) (lf 1153052362060709992) (lf 1138821)) (node (lf 10994736881380184383522) (lf 7822257243650597011486) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135754527527676485877768) (lf 1044951124778221630) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 1153035863748902932) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 1144021517937393688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3959873587) (lf 139649520484396) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125265038) (lf 7674647250169005228040) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 1098981670956531748) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893319) (lf 15033172035) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 116561118134336) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777863) (lf 97859890708492) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 1044932977064558640) (lf 17114783975) (lf 17114783975))) (node (node (lf 1581209) (lf 1008918476381487180) (lf 1581209) (lf 1581209)) (node (lf 140200551866527) (lf 116011093688332) (lf 140200551866527) (lf 140200551866527)) (node (lf 778271) (lf 7674692289463813898254) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 9003074055346641010738) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 8265060166213724373022) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 882780298318807048) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 1044926379994693668) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887797121270128132100) (lf 11275624488) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852236851) (lf 116560447045686) (lf 7852236851) (lf 7852236851)) (node (lf 114912858316945) (lf 8560145008904202862600) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913457) (lf 1099005860212703268) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893321) (lf 1080947483117223960) (lf 10268893321) (lf 10268893321)) (node (lf 105016045559979) (lf 113263120072776) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385241) (lf 846777889042399244) (lf 5973385241) (lf 5973385241)) (node (lf 15638143161) (lf 1044938474622779440) (lf 15638143161) (lf 15638143161))) (node (node (lf 88255274378863047984037892) (lf 8264852997332330070040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187618913452080) (lf 116010825220132) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 876645) (lf 846758097832935444) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 1153035866164822072) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723149) (lf 100066832859176) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 74770012209160) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 101158828245028) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480967) (lf 918841538850160698) (lf 10671480967) (lf 10671480967)) (node (lf 34638307680295) (lf 9371846811632964010042) (lf 34638307680295) (lf 34638307680295)) (node (lf 8265082710607389065360) (lf 81367081844748) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419347177) (lf 7674674288259443916838) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1532059) (lf 918826692624613416) (lf 1532059) (lf 1532059)) (node (lf 9224227823600260169882) (lf 116562057658446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007699) (lf 1044949469739221004) (lf 1007699) (lf 1007699)) (node (lf 14093884496544902529118) (lf 1098992666072973360) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 26940786663461) (lf 102264782405656) (lf 26940786663461) (lf 26940786663461)) (node (lf 55530505183301) (lf 1004403883113906214) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990819) (lf 936830091722620948) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 8781532987974186729532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 84122371432583) (lf 107214866432035) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040386703) (lf 116559507521576) (lf 16040386703) (lf 16040386703)) (node (lf 61028197556239) (lf 8781397851398063046664) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855504637150434525356) (lf 1098976173398310948) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677893651) (lf 954873085252239432) (lf 1677893651) (lf 1677893651)) (node (lf 135802505322675) (lf 7600959383852160712768) (lf 135802505322675) (lf 135802505322675)) (node (lf 134705007206549) (lf 114354578292748) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315699) (lf 855777391849898026) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399830) (lf 900822189719748666) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956087) (lf 1004407179635572744) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 882783596853886990) (lf 1663131) (lf 1663131)) (node (lf 17249067249) (lf 1153022671622438962) (lf 17249067249) (lf 17249067249))) (node (node (lf 31339370061833) (lf 7084306415907579953182) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 1004407182454145074) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 7674674278363839266836) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 1153049060707205182) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 9371783745845017919518) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 1098994321514725456) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040680) (lf 1153049057888632852) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7379454317793767399556) (lf 900827138461597726) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 133602945163411) (lf 102266795671606) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412365) (lf 8560117987306438590472) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485263) (lf 1098982770468175908) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671546503) (lf 16107044931) (lf 10671546503) (lf 10671546503)) (node (lf 12416639145) (lf 9371954901322555981888) (lf 12416639145) (lf 12416639145)) (node (lf 2023635) (lf 107756703318028) (lf 2023635) (lf 2023635)) (node (lf 16577896633) (lf 140749434142768) (lf 16577896633) (lf 16577896633))) (node (node (lf 1843393) (lf 1080977169931173966) (lf 1843393) (lf 1843393)) (node (lf 17114325151) (lf 116008409137172) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 1153025967741452302) (lf 1826975) (lf 1826975)) (node (lf 3227913) (lf 7674692312553558081592) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 113260301500446) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663051) (lf 639585917098639368) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 93461709930532) (lf 15638012073) (lf 15638012073))) (node (node (lf 1171471) (lf 1080971124496269356) (lf 1171471) (lf 1171471)) (node (lf 4094107685) (lf 139650191573046) (lf 4094107685) (lf 4094107685)) (node (lf 132506252353743) (lf 8560226073697495678984) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 1099009158747635748) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416393365) (lf 837756401773658142) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 123158724870216) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272277) (lf 855787287454646284) (lf 15101272277) (lf 15101272277)) (node (lf 1108019664322756792) (lf 882809985133166640) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10847144904496058220550) (lf 6862945483724127797272) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953559225) (lf 122608297689124) (lf 12953559225) (lf 12953559225)) (node (lf 1925349) (lf 1044916484390027284) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 1153049060304551992) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 15839109290) (lf 8264979106917989695528) (lf 15839109290) (lf 15839109290)) (node (lf 130305886871749) (lf 855758700152127496) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 114354578391076) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956873) (lf 13087752250) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 8855364999165921312826) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855446076609772716176) (lf 936830091722391564) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464107210014928) (lf 7010609516003201613862) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550627475) (lf 1144006673993547816) (lf 12550627475) (lf 12550627475)) (node (lf 4094124077) (lf 123159530176596) (lf 4094124077) (lf 4094124077)) (node (lf 1007643) (lf 1099008059235991564) (lf 1007643) (lf 1007643)) (node (lf 141304358985975) (lf 1099005860212703280) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 31339370061863) (lf 9371810764144247308312) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 950362886877184042) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 1098959680723877908) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 1153035866433257532) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110512261111943) (lf 1597584) (lf 110512261111943) (lf 110512261111943)) (node (lf 130853293572238) (lf 139649252048936) (lf 130853293572238) (lf 130853293572238)) (node (lf 100949364644900102929465358) (lf 8560054936911655288840) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 882806686598234148) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 927853686511222860) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 109964048269376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 134148203511820) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 1153019372550635562) (lf 16443547861) (lf 16443547861))) (node (node (lf 12819095707) (lf 900825488254632000) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705567) (lf 1044957718224109576) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 140747018108942) (lf 6510321749) (lf 6510321749)) (node (lf 141304358904001) (lf 1153024870645727282) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 89464347826474012186542088) (lf 92369580261406) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 13490512007) (lf 140751649783858) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 1153022669609173012) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 9002947964452679057476) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 105563719991326) (lf 12550758539) (lf 12550758539)) (node (lf 114912455598217) (lf 140753327874156) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145191) (lf 1153052356423565332) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885804043) (lf 10940039198) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376418857106) (lf 9371810780636921724982) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62128917192783) (lf 7010609499510527197192) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 1071964470836232228) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 7600977402648716738632) (lf 12416524441) (lf 12416524441)) (node (lf 1826967) (lf 130849266073612) (lf 1826967) (lf 1826967)) (node (lf 17248985305) (lf 1044936275599491120) (lf 17248985305) (lf 17248985305))) (node (node (lf 319523) (lf 15033565280) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 140752454844436) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457348696) (lf 1153035863346249742) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 7674701319752812838968) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 9371954882630858309662) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 9002650693891923230728) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 855777391849848868) (lf 7315742763) (lf 7315742763))) (node (node (lf 1216014782356905994) (lf 13087637548) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 7852204069) (lf 8265006138411358617658) (lf 7852204069) (lf 7852204069)) (node (lf 114912724066449) (lf 1153035862943596552) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312605488242360368) (lf 855775192826642470) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14564139161) (lf 1008893187614048286) (lf 14564139161) (lf 14564139161)) (node (lf 138001528610987) (lf 8855365009061525962828) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 1062952873400696844) (lf 15101272265) (lf 15101272265)) (node (lf 8523833403) (lf 140750239547440) (lf 8523833403) (lf 8523833403))) (node (node (lf 100616656707719) (lf 92369177608216) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231151800) (lf 127558314950692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 140747420762132) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 1153055657374416952) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 12819194023) (lf 8265006128515753967656) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898132676) (lf 1071931485487136776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 17180262436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114358941237384) (lf 954870336271843392) (lf 114358941237384) (lf 114358941237384)) (node (lf 135802102669491) (lf 116560715481146) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990867) (lf 91262015537164) (lf 1990867) (lf 1990867)) (node (lf 1153054011731804368) (lf 1153025969352065062) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12684845205) (lf 1080958478233501740) (lf 12684845205) (lf 12684845205)) (node (lf 12685107373) (lf 131956428636256) (lf 12685107373) (lf 12685107373)) (node (lf 1810587) (lf 666610813397794830) (lf 1810587) (lf 1810587)) (node (lf 141304358953151) (lf 140753326932016) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 57728185999399) (lf 112160387203096) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 116010825220144) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 7010564470111323176980) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 1153051259596275772) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92919001325701) (lf 878304192119652376) (lf 92919001325701) (lf 92919001325701)) (node (lf 62125695672361) (lf 109962706092076) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405666967755) (lf 855758700152225800) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503584177088541573222) (lf 1071957873766367268) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14295408773) (lf 1144026468625399884) (lf 14295408773) (lf 14295408773)) (node (lf 4362543159) (lf 112163071557696) (lf 4362543159) (lf 4362543159)) (node (lf 729111) (lf 93461709930508) (lf 729111) (lf 729111)) (node (lf 8523800679) (lf 8707709972986590625834) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140077751713934) (lf 12886081600) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117051) (lf 122605478772748) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305037) (lf 882783596853985294) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 8560226096787239862322) (lf 3187075) (lf 3187075))) (node (node (lf 101166412513416) (lf 6863008537417445982238) (lf 101166412513416) (lf 101166412513416)) (node (lf 8486430125394151096454) (lf 1044957721445335096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 1153024868632461332) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 9003056057440805912656) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548875) (lf 3342661) (lf 1153055658985029712) (lf 548875)) (node (lf 127555698237576) (lf 7084387480700872769566) (lf 127555698237576) (lf 127555698237576)) (node (lf 57729796874249) (lf 140751649865788) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 8560226080294565445652) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261177481) (lf 1080971123154092056) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369155862660481064) (lf 123156845821996) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 8781650092566125297862) (lf 140746615554056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 936852081955274788) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691241495) (lf 14228676692) (lf 3691241495) (lf 3691241495)) (node (lf 4362543145) (lf 9371873836529263165504) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038938879508502) (lf 1062942977795899404) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023607) (lf 9002947950159027896362) (lf 2023607) (lf 2023607))) (node (node (lf 10671562897) (lf 13422952520) (lf 10671562897) (lf 10671562897)) (node (lf 140200551866551) (lf 14965669900) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 140747018207246) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 9003056040948131495986) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 8855337962174994251806) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 74770012012552) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388457) (lf 846767993437601828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 909820593553129611) (lf 900827139132686376) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7852204083) (lf 112162400469046) (lf 7852204083) (lf 7852204083)) (node (lf 114912858317001) (lf 9002857859474782650376) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946257) (lf 1098992666072973348) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560971784) (lf 900803498022076440) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94905178124558541550665754) (lf 7822347338732888768584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 1062947375842476044) (lf 1777753) (lf 1777753)) (node (lf 17248887001) (lf 855787287454646320) (lf 17248887001) (lf 17248887001))) (node (node (lf 1466531) (lf 7084261376612771282968) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 14965669924) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821457) (lf 81367081975828) (lf 17248821457) (lf 17248821457)) (node (lf 3293455) (lf 8560226100085774745656) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 7084369471799921393704) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 7674512142180183867400) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1098971775351734308) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 13087719478) (lf 10671480971) (lf 10671480971)) (node (lf 7852040213) (lf 8265042167208377647162) (lf 7852040213) (lf 7852040213)) (node (lf 123709085524113) (lf 1071934784021839884) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363561) (lf 6936777503711955402790) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302683) (lf 837761899331797032) (lf 1302683) (lf 1302683)) (node (lf 9224227824150620029082) (lf 131955086458956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761931) (lf 140750239547404) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 1044949469739221040) (lf 16846250171) (lf 16846250171))) (node (node (lf 127005875298439) (lf 100065759117336) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 17181597732) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1153014973027663892) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1153025970828460092) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209157) (lf 3506559) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040419471) (lf 109962437656616) (lf 16040419471) (lf 16040419471)) (node (lf 1062970472298815684) (lf 6936723444023752441864) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307497500845) (lf 936846584397053988) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013756563) (lf 918844286085726280) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 9372026955618059157562) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 103358119837708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 801734195516145706) (lf 16443662515) (lf 16443662515))) (node (node (lf 120958896783508) (lf 12214992950) (lf 120958896783508) (lf 120958896783508)) (node (lf 35738356244511) (lf 1004393985495842824) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 78068547092494) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 7674674294856513683506) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31338833158153) (lf 131951596797976) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 17181696048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1153019371074240532) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 8707800055974254477374) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1153052362329145452) (lf 1204357)) (node (lf 10994736873683535806474) (lf 8264979101420431556638) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455614661) (lf 1044957721847988286) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 8707908119275567382548) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454313395251101828) (lf 878296495940796446) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92487031319406406267060242) (lf 7084387493895012302902) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092016033906830) (lf 9002812823478508863496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 140750105313316) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282175639) (lf 15033983072) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719529) (lf 9371900858127027437632) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023641) (lf 101158828245004) (lf 2023641) (lf 2023641)) (node (lf 17114783927) (lf 1062947375842476080) (lf 17114783927) (lf 17114783927))) (node (node (lf 1843353) (lf 1080976070419546188) (lf 1843353) (lf 1843353)) (node (lf 12819292319) (lf 122608163454988) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 8560136005003482988558) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 1153051258925187122) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 112160789856286) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 936823494652559368) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145161) (lf 1071947978161569828) (lf 16175145161) (lf 16175145161))) (node (node (lf 1207006484530044938) (lf 13087604776) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 3422855189) (lf 123157516910646) (lf 3422855189) (lf 3422855189)) (node (lf 123709085573321) (lf 8781505937789120135176) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 140753058463780) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393367) (lf 10201727000) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 8855392028460266979400) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288969) (lf 1062950674377408524) (lf 6510288969) (lf 6510288969)) (node (lf 1153056760913527000) (lf 1062952873400696880) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1368103) (lf 86871619387416) (lf 1368103) (lf 1368103)) (node (lf 141300197744829) (lf 122607894986788) (lf 141300197744829) (lf 141300197744829)) (node (lf 876647) (lf 855765297221894164) (lf 876647) (lf 876647)) (node (lf 3473689) (lf 8707908139066776682552) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 7084387486198430908456) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 801715503818375176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 103358119936036) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 1008913531397734458) (lf 13892706439) (lf 13892706439)) (node (lf 93694038668630720082395158) (lf 112162668904506) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855378520966094717072) (lf 801722100888010764) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 8560118003799113007142) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671579283) (lf 1008898685172187176) (lf 10671579283) (lf 10671579283)) (node (lf 1548349) (lf 8855446074954330406990) (lf 1548349) (lf 1548349)) (node (lf 679963) (lf 1071971067906097164) (lf 679963) (lf 679963)) (node (lf 14093884496544902398014) (lf 140751447654448) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31338833174565) (lf 9371783742546483036184) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 1044957720237375526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 1044916484390125588) (lf 1597603) (lf 1597603)) (node (lf 3326247) (lf 1153029269363392572) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92918464454791) (lf 1179683) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040583311) (lf 123156577386536) (lf 16040583311) (lf 16040583311)) (node (lf 61028197523471) (lf 1153012773199069192) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218401956012) (lf 140749434142756) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1677893637) (lf 13423108168) (lf 1677893637) (lf 1677893637)) (node (lf 7010591510958326464662) (lf 7822320312737077985344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 127550328438796) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1062942977795948586) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399822) (lf 1008908580776837178) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 950373879711924232) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 936826793187639310) (lf 2056347) (lf 2056347)) (node (lf 17249067233) (lf 7010609522600271380530) (lf 17249067233) (lf 17249067233))) (node (node (lf 57728186064937) (lf 7600815249972386922526) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302198343) (lf 950373882530496562) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 8707691946493453205524) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 1153051259730493502) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 7527136360068471586846) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 1099000918584492112) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 8781713109969049321492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1138699) (lf 918841536971112478) (lf 1138699) (lf 1138699)) (node (lf 837769598262853778) (lf 9371783759039157452854) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843434573) (lf 8781478916191355863048) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718443) (lf 140750239547428) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282224791) (lf 16107724912) (lf 12282224791) (lf 12282224791)) (node (lf 12416639129) (lf 131954281152576) (lf 12416639129) (lf 12416639129)) (node (lf 1728663) (lf 114354578391052) (lf 1728663) (lf 1728663)) (node (lf 17249001705) (lf 846777889042399280) (lf 17249001705) (lf 17249001705))) (node (node (lf 12953264273) (lf 13825605710) (lf 12953264273) (lf 12953264273)) (node (lf 9371810785588751548574) (lf 122605478903828) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843297) (lf 8781532962685419290638) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 8560136028093227171896) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 8265096195010743402526) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302231115) (lf 6936615357632695353352) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 801734195516096548) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789794827) (lf 11543085091) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094107669) (lf 7527136375461634375738) (lf 4094107669) (lf 4094107669)) (node (lf 132505178595473) (lf 8707800026287440527368) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 140753863868452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715094446217) (lf 900806796556959774) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393259) (lf 131954818023496) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368585) (lf 882808885621522444) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760108089528) (lf 936853181466918960) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 12282306727) (lf 7084306412609045069848) (lf 12282306727) (lf 12282306727)) (node (lf 141300197728441) (lf 116012436029476) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 1062930883167944724) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 8781713129760258621496) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 129754989961386) (lf 102265856147496) (lf 129754989961386) (lf 129754989961386)) (node (lf 130306155323589) (lf 882780298319003656) (lf 130306155323589) (lf 130306155323589)) (node (lf 59930162339885) (lf 127550328537124) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 114908697059465) (lf 1144021520219095098) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015777091763) (lf 113262180548666) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 1062930883167813644) (lf 696403) (lf 696403)) (node (lf 1153054011731837160) (lf 7231970444888118886438) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12550627467) (lf 900814493138354220) (lf 12550627467) (lf 12550627467)) (node (lf 4362575917) (lf 9371954912317672259668) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 140753326931980) (lf 1827037) (lf 1827037)) (node (lf 141304358985967) (lf 140753058463792) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 26940786663433) (lf 7527172385566955733016) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 1098994318964588586) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 140747420860436) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 8781695117560772362300) (lf 3244331) (lf 3244331)))) (node (node (node (lf 84122371432581) (lf 878288798956634136) (lf 84122371432581) (lf 84122371432581)) (node (lf 130854635782286) (lf 100067101294636) (lf 130854635782286) (lf 130854635782286)) (node (lf 100949364644900102929432590) (lf 801715503818473480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 936849882931986468) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408787) (lf 1008918479804039244) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 7600977398250670227520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 17180164108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615636) (lf 6936804527508742930474) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671546511) (lf 927847086018904128) (lf 10671546511) (lf 10671546511)) (node (lf 69823216672799) (lf 140751649439752) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 7231871352502177021966) (lf 6510321741) (lf 6510321741)) (node (lf 17248952545) (lf 7674701316454277955634) (lf 17248952545) (lf 17248952545))) (node (node (lf 101716168335497) (lf 9371702681051725103134) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503843527) (lf 140752455090226) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 7010609506107596963860) (lf 7449944167) (lf 7449944167)) (node (lf 3408193) (lf 1153035866970128452) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 15772115115) (lf 9371810767442782191646) (lf 15772115115) (lf 15772115115)) (node (lf 128107668906181) (lf 140753462091886) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 1153055654958497812) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 13087522846) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 7527172402059630149686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395977) (lf 7231970428395444469768) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 1098986069003108388) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330428896601853558792) (lf 711652313672171544) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845495894168) (lf 8265060189303468556360) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023623) (lf 134148203610124) (lf 2023623) (lf 2023623)) (node (lf 17248985273) (lf 1062950674377408560) (lf 17248985273) (lf 17248985273))) (node (node (lf 352291) (lf 1144037460319125600) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 122606686879780) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 8781695092272004923406) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293453) (lf 8560145035292481929272) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 131951999451166) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 666607514057605128) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 882798990016725028) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956875) (lf 878304194132918326) (lf 9731956875) (lf 9731956875)) (node (lf 7852204053) (lf 8855301948771138011194) (lf 7852204053) (lf 7852204053)) (node (lf 132506252353741) (lf 1153049057083326472) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312604388730732592) (lf 936839987327270950) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7969822186296669536392) (lf 1080950781652107294) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 113263388508236) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843417) (lf 1071960072789655564) (lf 1843417) (lf 1843417)) (node (lf 17114816755) (lf 936856480001851440) (lf 17114816755) (lf 17114816755))) (node (node (lf 127005875314855) (lf 94568200896536) (lf 127005875314855) (lf 127005875314855)) (node (lf 1597507) (lf 129756532932644) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 8560036929110215540756) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 7231979464182001549372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 11476983951) (lf 8855301938875533361192) (lf 11476983951) (lf 11476983951)) (node (lf 990906280989769924) (lf 1098953083654012936) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307900154029) (lf 828760191729549348) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 1080971125838446656) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8855446063959214129210) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 93461307228172) (lf 1728659) (lf 1728659)) (node (lf 1153054011597586640) (lf 8560226090190170095654) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1548437) (lf 11543904300) (lf 1548437) (lf 1548437)) (node (lf 12953559213) (lf 139653010145376) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 9002677718788222386190) (lf 1827019) (lf 1827019)) (node (lf 141304358887615) (lf 140753461166128) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 57727112241161) (lf 113259898847256) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 122607894986800) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 7674647256766074994708) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 1153052359107919932) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110511187370117) (lf 878307490654584856) (lf 110511187370117) (lf 110511187370117)) (node (lf 62126769446957) (lf 8855355984270085161004) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858267791) (lf 882780298319101960) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503521126143666995278) (lf 1098979471933243428) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 954846693886673028) (lf 13825761358) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655849) (lf 7822347334334842257472) (lf 3825655849) (lf 3825655849)) (node (lf 778263) (lf 801734195516096524) (lf 778263) (lf 778263)) (node (lf 8523800631) (lf 1153024870108856362) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302681) (lf 918844284810657864) (lf 1302681) (lf 1302681)) (node (lf 12953575607) (lf 14160265228) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 936826793187737614) (lf 1843421) (lf 1843421)) (node (lf 3195139) (lf 9002947954557074407474) (lf 3195139) (lf 3195139))) (node (node (lf 127555698237606) (lf 7084369466302363254814) (lf 127555698237606) (lf 127555698237606)) (node (lf 1646665) (lf 1062972119954849848) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 7674701299961603538964) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 1153049061915164752) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 8781713156148537688168) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7527109338470707314718) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 140752455172156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 8781587009179482718228) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261243017) (lf 10939990040) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369155863667154988) (lf 9371954890327439704108) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 8191291231262545068174) (lf 6936777487219280986120) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 1044938474622779428) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893331) (lf 15033172003) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 8265096213702441074752) (lf 4362543129) (lf 4362543129)) (node (lf 1777875) (lf 1098971775351734284) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 828760191729549360) (lf 17114783987) (lf 17114783987))) (node (node (lf 12953313433) (lf 1144024266179592264) (lf 12953313433) (lf 12953313433)) (node (lf 12819325087) (lf 116010422517772) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 1153019370671587342) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 1153049059901898802) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 33538393350187) (lf 109961766567966) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769540) (lf 828737101985054728) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 882796790993436708) (lf 15638241481) (lf 15638241481))) (node (node (lf 1206988890263601156) (lf 918841537642201128) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4094058533) (lf 113261912113206) (lf 4094058533) (lf 4094058533)) (node (lf 123709085573325) (lf 1153024867827154952) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946225) (lf 140751447654436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893333) (lf 927825095786348568) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 8265069196502723313736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288981) (lf 1098976173398310924) (lf 6510288981) (lf 6510288981)) (node (lf 17248886969) (lf 882808885621522480) (lf 17248886969) (lf 17248886969))) (node (node (lf 3020234789) (lf 7379409281792660979736) (lf 3020234789) (lf 3020234789)) (node (lf 1441187619047702576) (lf 116010422517796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9445746397716005191888) (lf 801722100888141844) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375385) (lf 8707800052675719594040) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 7600878305864728363048) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162573) (lf 9002677715489687502856) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 140748897206308) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955787) (lf 878307492936286266) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363716799950966112292) (lf 8855337977568157040698) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 132505178546321) (lf 81366276538380) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074449) (lf 8560090982201348735014) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269907) (lf 864783497096069160) (lf 1269907) (lf 1269907)) (node (lf 9224227824150619963546) (lf 139651667968076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007709) (lf 936856480001851404) (lf 1007709) (lf 1007709)) (node (lf 1144052310303654074) (lf 1062963868517138480) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 8486322021408760414342) (lf 7084387477402337886232) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 17181696036) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 801722100888240148) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 7674728343549600366652) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819161231) (lf 112161460944936) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 7674593206973476683784) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 1044932977064558628) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7748434236364146507923) (lf 918844288233209928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 139650460008506) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307415701) (lf 104457765683212) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846348531) (lf 828755793683021866) (lf 16846348531) (lf 16846348531))) (node (node (lf 1302559) (lf 1144014370574942262) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 122604673695752) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 801718802353258510) (lf 1728667) (lf 1728667)) (node (lf 9445881518900173848766) (lf 8707691962986127622194) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57728185999397) (lf 139648178307096) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 950360688390766642) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 6936804515414115024916) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 9002947961154144174142) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 8855274911780210950174) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128106595147973) (lf 140751649882174) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 8781695095570539806740) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793297612932) (lf 878304192522305566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 102816619585683) (lf 7822257256844736544822) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 6936804508817045258248) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 936853181466918948) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546515) (lf 1144037463741677664) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 8855446067257749012544) (lf 12953526455) (lf 12953526455)) (node (lf 1777815) (lf 103358119936012) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 1071954575231434800) (lf 16577781943) (lf 16577781943))) (node (node (lf 1581201) (lf 13691387980) (lf 1581201) (lf 1581201)) (node (lf 17114325175) (lf 134154579509260) (lf 17114325175) (lf 17114325175)) (node (lf 1827023) (lf 1153024868229808142) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 1153055656971763762) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 8265069173412979130398) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 639585916293333000) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145129) (lf 1098969576328445988) (lf 16175145129) (lf 16175145129))) (node (node (lf 9887797121270128132100) (lf 1144021519011135528) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852154917) (lf 9371954895824997842998) (lf 7852154917) (lf 7852154917)) (node (lf 132505178595529) (lf 1153025967338799112) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 1099008059235991588) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094462601) (lf 1143997877900525592) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399648923) (lf 116561655005256) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288921) (lf 1098979471933243404) (lf 6510288921) (lf 6510288921)) (node (lf 1153056760913526968) (lf 1071960072789655600) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10846928731713944436742) (lf 9371657641756916432920) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575609) (lf 116011093688356) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 882786895388770324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 8781695115361749106744) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884139) (lf 7600896320263237877800) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912724082885) (lf 828737101985251336) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 104457765781540) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892837519) (lf 1080971125435793466) (lf 13892837519) (lf 13892837519)) (node (lf 93696104730989123407855654) (lf 9371864826031473524794) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855446076609906966672) (lf 828743699054886924) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419347153) (lf 8781478932684030279718) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671579275) (lf 1080956279210246184) (lf 10671579275) (lf 10671579275)) (node (lf 4362575931) (lf 123159127523406) (lf 4362575931) (lf 4362575931)) (node (lf 1007691) (lf 1098992666072973324) (lf 1007691) (lf 1007691)) (node (lf 14093884496544365527102) (lf 1062977062656868400) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 22542605918217) (lf 8265006119719660945432) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 122606955397162) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 1062930883168043028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424553) (lf 8560226102284798001212) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110510650499207) (lf 1335440) (lf 110510650499207) (lf 110510650499207)) (node (lf 104465014505614) (lf 9371954888128416448552) (lf 104465014505614) (lf 104465014505614)) (node (lf 100949364644900102929465414) (lf 7231889363602151653384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 846777889042399268) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704458261) (lf 13423370312) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925158) (lf 8265042170506912530496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 129749620129804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 1098971775351783466) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777367054) (lf 12483428410) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576148511) (lf 1004417075240370184) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956932425629850) (lf 1071934784022020110) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067201) (lf 8560136024794692288562) (lf 17249067201) (lf 17249067201))) (node (node (lf 57727649128457) (lf 8264898036627138740254) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 1098994319501459506) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 8781478922788425629716) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 1153055657777070142) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 102815948431499) (lf 8265006123018195828766) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147913) (lf 140752455336016) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960348811304) (lf 9003074038853966594068) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1006739467) (lf 1008913529518686238) (lf 1006739467) (lf 1006739467)) (node (lf 1089973376620322978) (lf 8265006136212335362102) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750412361) (lf 9002839845076273135624) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 936856480001851428) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282159239) (lf 1144046259834699888) (lf 12282159239) (lf 12282159239)) (node (lf 12953526441) (lf 9372026958916594040896) (lf 12953526441) (lf 12953526441)) (node (lf 1827015) (lf 127550328537100) (lf 1827015) (lf 1827015)) (node (lf 17249001657) (lf 882806686598234160) (lf 17249001657) (lf 17249001657))) (node (node (lf 1008911880251703440) (lf 14228258900) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1581121) (lf 950352989795991572) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 8560226076996030562318) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 9002857885863061717048) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 116558836432926) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 7674485120582419595272) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 828755793682972708) (lf 1925227) (lf 1925227))) (node (node (lf 43432789794823) (lf 11544059948) (lf 43432789794823) (lf 43432789794823)) (node (lf 7852236857) (lf 7600923351756606799930) (lf 7852236857) (lf 7852236857)) (node (lf 123709085556937) (lf 8781587002582412951560) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 828753594659766310) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393353) (lf 918821195066474526) (lf 12416393353) (lf 12416393353)) (node (lf 105015911276715) (lf 139651399532616) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777877) (lf 936852081955274764) (lf 1777877) (lf 1777877)) (node (lf 1153055660596461752) (lf 1044939574134423600) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 11342766215) (lf 7600815246673852039192) (lf 11342766215) (lf 11342766215)) (node (lf 17248559293) (lf 122609505796132) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 1071938082556903444) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 9003074058645175894072) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961386) (lf 9371783751342576058408) (lf 129754989961386) (lf 129754989961386)) (node (lf 130306960662733) (lf 936823494652755976) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016382146554406048989228) (lf 129749620228132) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14026940559) (lf 900827140743299136) (lf 14026940559) (lf 14026940559)) (node (lf 101717107957927) (lf 9371873833230728282170) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 1098959680723648524) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587536) (lf 8560136018197622521894) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269909) (lf 918828891647868972) (lf 1269909) (lf 1269909)) (node (lf 106115557187757) (lf 131955623329876) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810635) (lf 140753863868428) (lf 1810635) (lf 1810635)) (node (lf 141304358985919) (lf 1071986461069115440) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 57727649128487) (lf 8265042148516679974936) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 140751649718314) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 6789203541226405904404) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 9003056046445689634876) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92918464454789) (lf 878294296514854936) (lf 92918464454789) (lf 92918464454789)) (node (lf 130854635749518) (lf 102266124582956) (lf 130854635749518) (lf 130854635749518)) (node (lf 100949364644899552838074382) (lf 828737101985349640) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 1044936275599491108) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268876933) (lf 13691543628) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 8265060184905422045248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 91262686642188) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 7010591503803715354666) (lf 2023543) (lf 2023543))) (node (node (lf 12819095703) (lf 1008911879311720512) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405495) (lf 140752454746120) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820749) (lf 828740400520232974) (lf 6241820749) (lf 6241820749)) (node (lf 17248952513) (lf 9002866889763781591090) (lf 17248952513) (lf 17248952513))) (node (node (lf 128105521160359) (lf 8264916051025648255006) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893165191) (lf 1004407182856798264) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 8560136008302017871892) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 8707908152260916215888) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 7527172388865490616350) (lf 15771984011) (lf 15771984011)) (node (lf 119310502109321) (lf 140753864745076) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257833) (lf 91262686642212) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 1144021518340046878) (lf 13624270987) (lf 13624270987)) (node (lf 4094107699) (lf 8265042165009354391606) (lf 4094107699) (lf 4094107699)) (node (lf 62127843418185) (lf 7674692286165279014920) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017742) (lf 140750642249764) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573011789929414664) (lf 756688309945958424) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 8855355999663247949896) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 17180262412) (lf 1630359) (lf 1630359)) (node (lf 16443580633) (lf 1071957873766367280) (lf 16443580633) (lf 16443580633))) (node (node (lf 417827) (lf 16107307120) (lf 417827) (lf 417827)) (node (lf 35738222010417) (lf 116009885581348) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457315920) (lf 1153055654555844622) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326221) (lf 9002866893062316474424) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350157) (lf 9372026940224896368670) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 666607514862911496) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 936842186350477348) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 878307492667850806) (lf 9731956871) (lf 9731956871)) (node (lf 4093943829) (lf 105565599039546) (lf 4093943829) (lf 4093943829)) (node (lf 123709085556881) (lf 78067741605900) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107241) (lf 1044926379994775590) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080595987) (lf 10604380190) (lf 2080595987) (lf 2080595987)) (node (lf 138001260109995) (lf 116561923440716) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777865) (lf 140750105313292) (lf 1777865) (lf 1777865)) (node (lf 17114816747) (lf 1044942872669356080) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282290311) (lf 6863008534118911098904) (lf 12282290311) (lf 12282290311)) (node (lf 565315) (lf 129757338239012) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 765693303735009300) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 7674701321951836094524) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040419495) (lf 105564391079976) (lf 16040419495) (lf 16040419495)) (node (lf 1062963875027697860) (lf 140746615455752) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057823949) (lf 846774590507466788) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10403094675) (lf 12886237248) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 123157785346106) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 3221520396) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 1153035864956862502) (lf 1990771) (lf 1990771))) (node (node (lf 1810581) (lf 837769595913191478) (lf 1810581) (lf 1810581)) (node (lf 105565801365676) (lf 139654083887216) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056415) (lf 1153002877996924942) (lf 2056415) (lf 2056415)) (node (lf 140204310388927) (lf 140753863868464) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31339370061861) (lf 116558433779736) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747289221) (lf 116011093688368) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 8560090972305744085012) (lf 7315693605) (lf 7315693605)) (node (lf 3309873) (lf 1153055657642852412) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110512261111941) (lf 900827138058944536) (lf 110512261111941) (lf 110512261111941)) (node (lf 62126769446953) (lf 112161729380396) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405666967695) (lf 936823494652854280) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541573198) (lf 140749836845092) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 8265069192104676802624) (lf 3825655833) (lf 3825655833)) (node (lf 974919) (lf 828755793682972684) (lf 974919) (lf 974919)) (node (lf 2023667) (lf 7674728333653995716650) (lf 2023667) (lf 2023667))) (node (node (lf 1302673) (lf 927851484065415240) (lf 1302673) (lf 1302673)) (node (lf 17114341567) (lf 14965571596) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 1044913185855242254) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 1153035865762168882) (lf 3227907) (lf 3227907))) (node (node (lf 127554691580040) (lf 8264961087021922041886) (lf 127554691580040) (lf 127554691580040)) (node (lf 57729796874309) (lf 1098994319904112696) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 9002866873271107174420) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 8781713142954398154832) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p31130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd43a650b9843a173a85bc1c105ed42d631686daa16714bc2cd50b18e9a42be42d885d0fe60e9207bc0f701e20092856c3ef085d428629584d50ae64282855c58b06ca050c0b550a181de4282853c4d50a4e42862729037202942762728121212b205c42c87a8a11305ac281874ca1030e243b1437b8e821c042c8876f06f61d8a82ac7010b22186c2e7873f0d061d82826c4d70de6191c2e74cb9904e1eda65ac3a519671ec442e87f2996314dc39841ab807606aa654c5350b0213c2648c57f07a613c23e2c0690f8a21543c74c678c1618242914c378e822dbe386876296db0684305909485072db41418c9e96db001464582a718ad0a0e0028c8b18ae0ab41414841849e0d7a415c5ed0cdd0286050856e800b00146488c570566327c62b82b90505200e0d288408fa3015429145a38a1614342d147c9813608323dfc7050a7e18cc399479d90361e740534737834a1b9414c46df9036200a16dd07f0f750a0e0ae8c4483630fcc012405d877e137c1e7400598fe315c00281cb18ce072416b81a503c632cc30081c700b6017400a8b6d16de427414c400598fe069462b819903620b5c16d831f050631c41128ca9196a071c0fb87c919661efc36f8c370f7621543e8882b2152001404d8737196d30de62b819919611efe62b8225034a066480887bf188a32dc01b826b035630dc3dd809b10aa1f441044cb598ae16f43038601196e32cc2ec87be99530c7c02b904d186e1b9465a8cb8850731fc0d882db05ae069462b8b6d16de097c12d832d196e32a464f823905061aac6598cbb03ee42223dfc1a518ae0664112863d04161f5442887bf035600dc8088c44a09b0b5c0d28015053132d662b85e30332089404d82090faa21443df8cb0800b18f42fa800485b706c416b81a518ae0a5c14a86e501c232e41628c4485070b6c1cd87bd21020a0a0d8cc7f18ae06640d888550f7632d465887c998ae178c3e48cb8996b315c11d8c2c8f93315c2ec87c885b7315c0cc834d04720b0465c82db196a177c658d05503550b6e0d286e52142315c0cc8b6d16de17b485381ab209a17942ec9011196232cc16d83c1008213b420e83e6a14f315c82ac033185906c66338c7f03624152852c097014d06c63e887c518ae066416481b1035e16b42fc8003009632dc61b90a7041a4292853cc57044a42961328c70a0ab319c63f81a518ae429414a82990dca32e482a8c57063e06648538c71065a0b0464f50a78fa21f1410582090b5a000c0d950a58fa231fc0d28c5701c2311485390a518ae42ac82ac239044a4152855c31f18ae066410590aaa14f315c07087d10f8a319c63f81990b5a06cc00190a7063e42a4855cc71065a4132854c199044a0822853cc5701c231140d290a5852e1b941628cb8a1471a8433341b198ae066416482d718ce072c0d850a185b2038c14c509f8a6a148a84ec6e90e56148a84dc5e90c69426620e8634a12f1afc31a509580ba071a81ec04120791cde1358c368e5f1cbc2868736800b083400285ae906f214441b50938c7e19a20a9c15502a60092848c6c10cd11e6642b87988efb1df4003508f8bea4236355861287a30efc2f084df07a11ebe22c84530add1e36091878d0f5d422e2b48460a11318040e3805b00ba1c9438a8522a10f016429143e987820fa2842c05d0a45420e3cc908190ae1f72420c0e120b91e2e3c58840a0ff21543e247c98e4232ca3bdc77b0f891e063c087c8906316bc3c5883089070f0c02c84830c0a0fea82ad05518e141f631d820aa0f7199c83cc6410c8615ba83bc1630add1f6e3e288550fb541d62e78025038a173c012870f20e7045c17a50718fb60a123bdc77b1066184a3f0c099045208223e9c8570fa51e163c287e0a0df052c1a2506da0d21e5a835c19b036141a642a87d0a0cf191433544658a1e0bd222fc4650aae117a832d03902c920fe41f906390361e72830c58109e5417e3cd880190a2200282ec6e5053520f641e905b90a21efa82cc64f0146088282bc0e10dca0cb414d5055865a327a338c797015d19b633685b30ce1414e0ce804b0365414642e87b0a09b315c64f82bf188925fe4bf904d093e12444c9497fa09a260c24a897ea09f06940a3814b053541364c4898d093225f26fbcdf71b660b0c7434df785820b146fb504b809217dc0d950498292411e051856e8b4716342d185a10ec215a42424809909a2022822c58d09ae14cc2914c4783ae072c62c4c3d987a311c1568c5c987b0ac41578c3ca087163c816441d883a103c2915041a0821ad43598faca0833c6c3578f1ca07f191c34f44318e8a1d0c2e7414fa03205ec0a78024885710c4285842aa07b0f0427685f107d1191e32486470add40ee2a0813ca073051c0a48024a06f207c30cc859102d185e30c85a90c2d40d60a780a4a06710d422650318b22148c3a9856e89fb140c27e874ca05f163c1f78437094a121a816c3ef091540ae3a08764a053163425b857b0b4d409e2c8870d0e821da41328346a04b1d04375829aa047318463b81db190140863d8885d0f4d407e3a6901d8f6e209c432501b8e1e173a1a1c333014208821a0c3430ada0d0280cc10f029a05ea80bc51d0a1a021c21650158b0a149c2b9859aa02704140b545978a5e165a808c0e10531403e0cc81aa9857403c019802d1855403e674802918a9) (ReplayFast.packedGroup 6 0x45d602083e4a29f030488e5095a12a138a87cc1b505d94376228856ea14f19d4237507d8c6610aa82ac5eb07c141363bf879aa0971f0483180b0a04f1c143994c478166036a42ec03d007e13c242cc0530a45215e1ee90e890ab17b42f7872d0a3a109a429c5790b4d21460888024908b0f4c277845f08ba17b421c86688b0f1bc482641698b0e05a22c2c58521f11ec62c287b0829f164c0a748438ed641523d4c573214d162e2c587a890770e04813482f8586453a092c279024920b62c790dc835717940d547c983361f223f0c1d5188d167e0ee904a89cb06743f043cd833a41f20b6c58b02d906be0cd81ae851b16142cf419f833e0a320d9c19b036508360ce820c84130674104420b833a082a107c19d041d0efe1df83cc879f0efc1e744718b0e11c226ac4d509c9138626a84e08b3b16142ce474d8b121d320b7c58b02dd1d3e2c4874e8e9716243a544778b0e11da23ac58708e911be2c3846e88e7161c239477f90a21dfa3c9c8510f251e2642b87888efb215c3be47ff90ae1ffa3dec8570f79141642985048f9f214c3e7480d90b220323f1c8590fc51f6642c87d88fd721743f547f18fe2211240dc7f1107520163f888048f4b206c3d2479590361e5240cc85510851e8642a87a08b5f20bc2d74789905a16ba282c8190a09001e3c480068f071e0c003477f8efe001a8b9c10502d7162c0b551718a5e16662c28598a2df006c14d513b8dca038c16c829889df14d42bf84ee8ea316243a850e58a8644ea82ec1a521c932a626b8ca887a300e41e847bf86261efa815c1a520b940962c8902a9917069481243e187820f821f3c3c107cd1bb626d86ec8687068c1a140e789ba039a0e3c1a1038d169e2c685a689eb135c27a44f189ae13c2220c3c508810f8e1e083e287cb0f041f244878b1e121a1fdc3c307f508860d182208913163c24444858b1e1212245c58f091512362c7848c8ed316443b447618b221d823b2c5910ec900160028c8a8537069414d429d834a0a7214cc1a505310a560d28294852f069414b5011834a40423b1c5910ec51d9e2c88766a23b0e0c88e50f38e0e43ca82cc1a320b140a629d9028a033164c80c516d807e11728b5c53f0c5a1cca8b4c115071a05ee2c9817a812716441b08092a2cf04040778120a2cb0fc4291416982d21544238516387de12c42175161807a023c8afc01501f9165e29785850246440c2cb515d886e11828adc78d105145660e0860ca2af0b14621515581b202428a9c4bb085145462c783ef0a45453e15e82c51cdd42062c887012101212620b8522900f212440344bd8b1a12f28a6c7010ed6452e2c890818e8242022cdc5850b3545262c5810102d5451e24b9136a28b1fcc1d3514390a6201a8a0d1030239205e29881228f571eac42987f707491ede3db8817074143562c890d4a27f1cec2c483710dfa1d32844d089227b13ec27c901ea2771c1418a873496df164c1c88b6ea05b164c067902c89c713542715139a2560eaa03ac58b00e944de1f6840a9093214c4245135860209fc1d451338e021cc23c3c00710361e1a859c58b216544c60808120a027162c1ba9012986f164461b512f83e2317a407c85d101d256e2fd869e824b09fc4ad411d824a13ec08e512d8e5a43cc82a512b824244a688087f689df135c2774c9189ae3242426c8290ff60eaa425c84d1095449e28785210e614496381861b0e59448e291872d0c5a0fea75dcc7b1d76073c72751218fe60ea2811cebf03e2408a65ac58b19693f9635186a91fc9447e1b2810119670e9465990aaa03f162480f50b18b1242c288ec593022a05440bd511b8a3e147417842ef886e15ba176c2ed0a420bba80fd01f02d544662ac855b068930de1c28c3680eb05ac65983a880d701d403580248fdb21643f647e590ba1f9288bc695222b1c1c38585cea22743241d4506189ae4182888c55321751ff62c684c30a76169a3fdc7fd0ff520464268810a21b10c4886510f89b615ba886c381068a0d1c14890b8a217180431a50dd896a122a413c7050e6112f62bd84bd0b4d2096061902e8f631fcc3fc885d104e1ec441290dd02d542ce8598101105205ac3dcc7fd0f7144261c082f0a20f0b0473647e790a61f9a882c12122072084880c8530f5543fe38186ff0b9d43f629e90fb8afa43ba42dc85d10b532d665a816aa1f31fcc3fc885d104e1ec4412816b0a92166a857c36b215e430287bc10306de43da867d0cf0f6143de2978585028640840b550f58e7e1cf42e750f389b61cf437650f18b221d041c5876889e7135c2bf84f2a1df135c27944ef87a613ba876c583095610dc22e50eb8bce19a2874c4d709dd439e4138824a1cb038414a5021a0420482871c101215543862c8839301271a3c3b340918122002404950df8e820d7a82ac62320a9425e2fd85e7212d437627d859aa1b71bc437990d98d2a1a642e750d78296059286ac68f0ec1434e34186870b9d434617f82d0a113162484450cf90ba207242dc58910b542262cd881d10ba216e3d8885b21111ea618387a8a13b14ac26a909ca19b4054865c3a52193209440bc8270ff11ea626a852b020203bc09087a70f52217442c87b1102e05ac2a484e4a18f070421850c58a7e18b439a50c390ba216a860c5890dfa0dac3a650bf903a405285ec123056a047a85dc5890dfa)) (q (ReplayFast.packedGroup 6 0x318696f81e903a2318271cce391df63cc296fd2df18953bee72d82451a3d38e671c8e8d047634fa71cc239047e33d268bcd171d0e34e411d8f2a9a2f38e468b823919d938e6122823f1ca9340601e808e846708cc71c8d010462339271cc2371c7108ce69d8e89045e3bea116c22d04660914721422d9a0a08b467752ed83a2075c72652eb82620222668c1570add00de01b803b00663342934c52724d14ba625385a6a5cf3a1469b823b1e5138e61248e38a5cb3c4c79182a11cb54b8e6798eaf04863962970c2af1c393ac672d8cf504863ac296fc1dd1c3d3b9677292df1cd60af46d352df85760ae46f14ee59ed2375c1628e5c9c6b38d467082251a1538d611782291c9133f667e8ee5047638d296ed291201d4b6e2a28598a5b31d943b3870b21e94b5e2ba8598a5ab160487452d38d1a12d436d527ba4f64946928859a8a9f153c23752d1852e1bac3748762a59f15642ad8346a59b06e430652cb89a2324426752c9a0324b240bd814f0ad60fdc24352c98a3e044c24392c7887e0092648c53519214b163218440a58744543b352c1817a02fc01252bfa1ea445e3b191170ec94af6297859aa577185495cc81b0f854ade287851f08590b6e2ec900f05b606ca8cac5732329460690783be829b05348c052b584220952959c23b0492373a958c9c50516272a957c61500d24ab63ca8838a55711fc26752a9886a11ca953c21106814a962b48764821f044c08750a7893e10d41f690a6a5470a9c6ed52a18d1e1b5293bc35724ed4a7e0308428a53b051c94dc4410add4a660a38294a04304148109172a52f088413292958e7e1da2777cd1d045e3bba949d0051efe0abc7535291a0b61e6a774d291252a4a4c774824519f54a56112823b04723402949c22d045e343a948d2911c9a337c1198e32a5234a4466e823f1c714a46114822719c9341e112823b1a0d4a3e06e8118a2bf00248af528d8016006c07e528b820240848a4528980820fa2943c4af0db5108e2a3859a8827108c2098522a50b17fc2fe8522a50715cc26a49d78a4e14ac29489d6833b067411281aaa4f308b411c8ef0a20f49e494191071ee54a0e15582af1d1949e675a92791fbd4a060818120a4ff038407e4c038792138a5f8c09b04112fa65f88c0317620abc5f44bf1a4fe2fc41608ba8a4ff0aac1538bc2a4fb2f1c60382a717e949ee2a48547203d49e61538f8ea4ef0de493ac211068d49ce1088250a4e34404090526f858a31323e9c7d30fb949b61b4810524d716141d252218976036a654c14b24410f6e1ed80fb195149a6867923ea4cf033c81752658a7e18b4213517f816645fa931c2910de9209e1878826a4c30274012525f819e123292ec4b30d221b6a92dc68f0ec9496608f90bd02460a8c192525781de495617f8120a4a74054928d1ad1039493e8088164a49b0f142b7524b861a0eea924c68f0ecd40963479024a48f0f1c22e5215861e4852922c3592481490e3bb90c4a4830de41dd523f8ae6166291ec68d090948ee2fd90f4a47314840bd41bb836a06ec176828f004948de10d9235837e0092919c7350e7e1cf42fd85e90b9d48c687a8760a13b40541b78143103a41448b95013820203bc17f8121213a1e9c2a49051202548be3f487e7197248b64309110a113050c1b9873b211148ae0da81fc8c5701fc01246218c4218ac2e752298bda18fc2e75227a42229e2912c58302c9488e31583d5084d487e005921ea4431d041a2521f8b06419290ed05f077d486e3198734a43308741a352178b0615ba8e9c14323a548561be83baa42707847915211831e2572907c8050f854836317872e8d2f1a5c34985cea41717bc1f2520987f6148a8c3c105230d481e2f883e0a40b1db48995203a1ce166a900c7410ed1042e1f7848480e301c408591dea3ff1bfc37651fd8ad611828fdc3ed22ed47e62a1862f06361cd28c7c5730a4e12741e4918ea3ef18bc18d872ea32b465426a51f58b0643b421b83e70bde11828f9c17b23e303140658024a3df0e143b451ed8ed61c0439a51eb8d2220b28f4c1b700bd479e3808760a3cb0a4437651e38c52173a8f0c4370919477e2a1831b027947764088822a3b7124c8bb51d986de050c8b951d787de133a419c05103f919ee41988190cf5475628e848c90c720444318750a3a70dcc8a451d18d2212128e7c69d22f9473608a870d07220bc28e5c3c701d213c28e4c5010245471e2b48462a38b1c1439a51c38a6a1bcc1ec90e8a30f050c8c351c1809a022a8dfc393237b1d043b1519382961d048c951bb8a3a1cd28dcc60f085946de01f845ea36b10e42e751b3871a41ca3a5c54f0e9546c62a9874ca35f086c1a351ada0a2430c888d111202546ae386838f0ec5214e2998852a35305440bd51a7807a022a240c647090211028d2c3ef090d468e21d845ca3430fb423847898c261e2441a519f807e0f8a8cec5ed0cd1466e21c856e90a3045c42851998a7a1dd42d3503781861222270d03709c1465e06180daa32b186440f859aa3271d8423d856ea32306b40ff518f89c6186440f8598821f043c012518d8a5e0a328c5c5f107c9462621b8484a30f1cec1b7901ea30b10d423851838bb2403a8c0c10f01cd16be3c385aea2ff19cc8bec1b504ed41ce0da82f4837706ec839517b836a080a8bcd051103a0a328bbc43508dd) (ReplayFast.packedGroup 6 0x9fc4a84a1386d20d9454a4a03a68e280c50953b58a7612b48564f9b8b4a3e6a9d9c27f04fa290a9d8c34f223d42ee1b68cb50aa642c2810c103024240843d38553218642ea9d7c14306ca01d29d6c29b05ed4eae07a80fb00494ea61c4874127494e9e0da8851042609ba9d2c14b06b649d29d1c3c309b2148a94ec01b09ba4a729d0c6530d714e7e96f853923164e4a02fc0bf037e017a9cec10701cd47a61f991e88293052421f80a499ab3354663823d19954e6e0d281a105e5017e1f9805e94070d945015399828e069414e85c920714e5e250849513214e5642f87ed064941ce1c7870d021a0c44839539381f241828d2c0c30962469298ac6912085300e2bb8c0294070d8c1b38a02907b092441e504183ae4c527d2d0411f494a5e04e929690ab179c42a4a0586d628129aec229261d2c7e58d8b1e963b126c58e52eb807a4baa990c1e726414c8e15e93229f7f16447df52e98be24d72902c57b25d104a60278128818f10fc06351a38b06468a0d5c53d240906660cc81aaa0af069482b53618a664d822a7c6750a9e1d3a9c0c3250fde1fb465c885f27014b1e245848907ee4b1a869c70b0e0e43d48698764a13f135c84f5391892e0fb423744818ade027c240538f80a610441fd4fbf89b20f0c2a187010a453e4e7df839d1f25201e0338806a71b030c264538b917623e43298914a7130f041e28583098211729c3c53725a94e162c18ff8a5bf160496f4ff987820f142314ff79fee3d143538ff8a70712ec22e53739dca37c41508db88fc331849b987e11c560784634538182864dfe1b9937d8e9a4dee281816aa6d308cc123822c86730ce42b748f38e1a4da2474c8f30926127447448f391e6125c47352df8a724b7a9bcc1450add4dde1e083c301061504214523d896a0f141e1923ca6eb131c044537398c2320472a81cf1d7d49961e083c324c94dc629b936f8b0213c29b6c53709e14dae2a184d907861c149b4c10d0a4549a6934816aa6cf04642914807893244dc40386bca6cb1dac8f35363a60e199c3208760a6c315e4278535f836a0e0417a535d89da0f9a8f1c61f23c548ce29e876d0e0248143b392330ec542ce2a385532165219e433874e8d0b1a2c34285cea62706d41794be3834a068c1a4459f80964c4a0cdc19b0b3d2dce5b98be2a6b74ae4309527b8dfa49ea9acc1a304421714012484d909a40525fecbd9045e2e425eecbdd04862ff25d8c5190b22163428487790d961cca5c6cbb1170a2e3411c8b7e97634d645d2823f17614d6611d824517c11e4e3c987d4a6af050c8a4535382ba04f29a7c1f926a54cf61b68367140d4c6e3ca87c0977708a498d4bad842a084c9ab933d038d2dce5d68b7303c22eea5d6c1e3269d2da613786070d3d2d9e30381c696c72da45b18ba503ca2d9a5b1c1eb03be2d8a5b4cbdd175a07845b453578b7e070c0124be3974a2d9c0f48be2a68b01440268272a46b084c91a4bcb8b22164c9a28bcb140a4d565608a1c97974d142c8859313fa2a6c5e4c37315192e765ce8bdd174a07345e44b9da6aa2e740ef8bcaa6ab074c0e58baca6a718049a8c051038d4d3e0f78b6296cb2d945e48b67039e2e925b2cb65039607545b14b6596ca07845ce534d8c72195a5e6d34d269e2e740f18bcca69f075c0e58bbaa69b2e945f181d11791461e37e9186a6970ff426453498a5a2bb29a2c593268a4d1e1b6836b06ce27ea9a2c5910b264d1454a836514054d162c8859306c60da45095343a522029a9a0d06321494cfe2c8858d0ef14cf600c85cea67715cc844532f8b22164c99785910b264cec4f58a6186e6298299dc5910b260d944fac36713e928161ba837114092b061b78ac0a6731ef43ee8284a66f18f410653358d5617d430a5333866e0e52998c04b26554cbe52689e914af0db452b532d809606ca995c5f903651f4e04d87d2a65319742e75327809617dc0d9523f8b3a0a342a284f708e1433e293923e9f63433c0b74bfb9f622fec5ee81e317594c962a18734a6470ad415c8e8a9f633ec45f181e717493ec60ef81ed1775314e73e8fb103c63c82167c2cf03ce079465542cf9d2207c462942cd859e140c166532183c607a463b531f8a7e150c047412982524a3a054c035077e417c054531d805a403a41ec5df263220f432b52bb8bea4aea98dc0990fa54aee2ec92bb263300cc807531787ca00fc10247d38c7a0a143e9820ca62b012c2fb9313850a1f6c0d953118b5216b432b530f813208326ebd30f1bae0afc72e530f85520a9c6d4530b87da125c2384f65819e447259dc5210ec209a43b14b29a61637ac73a82ad1ec92c7e5948b1f092e2cea986c2b905463922985d30b1bba0ae4732530b85420a8c6d85309a6120ae41518e68a61339e41568f669637128458d4b1d892a126458e4b1b8936128c58d4b298926127459453078c7e199a982c0d509a54c0e7058ea705723eaa980c04f0252340297fc68907ea121281ac57f086e12a432f83dd08b5031e0639034a5fb10842f5803f07cd460e6e58e051b62334c01981e323054bee2f385ed0e594be629684970b314bde296828ca5eb12d436b52f38cea429c37e8862a197432c2cd52f19a1e39341248f2ca5df18a43994fa7807e17ac21083e49f4b3e9c78c86b11f494b7e07c84f09df7212c4114c6198c2078c0eb81ef1891))) (q (q (ReplayFast.packedGroup 6 0x4edc39955118a6e13caa87c62d0855543680a8b0aaa174b0406d5509a33a118aa3fc719040949063bb830f24814bfe080816e88b71a44a3f85690952462497f83c30862197c22d85eb0dad51fe2c78437095251fc8c4550789365416864828caa07147c17a5501816a19e42d753b3874e4ecc4de54ff8a1e0bdaa7ec43b0149493626c924ca9f732444ec54f9a02a2d62a7bd015132d53d6339867529ce2772a79c887206a2772a72c28d091e238446f8b1528f25392a76d4ed12e553c6231845f086e1342a77c49712e9504e367941286230434188931286a70d4c55f54ed894625e2a75c31126bd53a62f88462a9cf030c2558489886e1222623c40902d2018462354e5a9762bcaa33c14b28cd538e21b947f091953862c294b5074a537e074834d02c9537646f8af3206a125c58154db838209c281ac4d70b1e10dc25492ff20690bbe2c782eea9b3324459b54d79922200c277524ba49629aa9e7c0c9279d491e2c180e9248e138aa26c1c104ed20d63ff8834a5b7199412c44a5a2da0592085c437094a042a925c37d249511c63da90511022207496d8470a06b40d4a26510f8b9e10c488754d58ad21232a47c583291d534e407881d22e153460778ada905b0fd4416542ba85611728f5c3ef23d5533e14780e69603128c58054cd89362baa8bbc3f50a45218e33a886322ed4f1e0208428a35f12849e3415382a646bc01250b7870242daa65c1b503f5532625184a115d12c0624b8b00a98f17bc1f454c582962f8a560cbc915822a6aa61c1b52983018410151ef8e1a47ba974c04125d152fe82890ab01fe521aa5ec7f921ce4bdaa5dc4a3051952e61aa90aea96f207497b54b5a51644c42a493b8a9670d541d247db850a1f6c0d747f18fe21f3252bc36514ad13c6278918b21dd52c61f692f7103a203c8ed54af87024f52a56d2030ff147d625591f4a9575114a54d0c92029529e0d281a105ed284e1b68a1295970d941b68aca80bf01bc08b805ea94b06940d18340a3d7030c8f554a385ae09daa50c66304b1527e12f834aa93b446c213549b80ae071aa4cc5ef0bda43a2a4bc461292b17bc3344b4987d62b4e263842e958f16ec3344ac39586128c24b8ad295872b0c24d8ac6964b2c94251849716912c96596849b1649524e3228342a2db160c2b5916d2071524625d948f87a611723e8c0590fa1085e10b8250a91b040408289c4a87b2b24a1e8acca76709f44f24a71a76629c413c8a88a8eb1d04a3a494f88664e42092c1252766253aa45c3df10ba010a2d1c5a30d1a12cc2ab8559090a14743b051fb892247eaa44d0d92875521e0da870d071e0bd2a42c3d325bd520e8af91a6a9030d3c56f547f8a2215baa3ec3d30a6a51ee0d8806f085151e61e98c91234650861ed9421275551de3318460a8eb1a3ca1d4927924a126449354738d3a50eaa38c21104a551be9d489bca8db09fc1d5546b892646125e4c3751791411e823856e95530f2455454698b0203e40b2517d870245f2a33c35b02c9519638683852401518e2f783e0874709e41d1546187024e92a2fc279129951761ca945b9ef238041568e94a8b31e043cd545784fa4e82a2ac1b503fd12b629d84ad0b4d514e1a6810521755146386838f286d411e3a09047068e513e3278440a89b10c42b7544b895a042aa24c65312b940961c49024a88f109c0d8c3c30361511613e83550755510e1f68b02a88317bc2f38426a87f1e643c8543d87922b6aa1dc70d071e1da2a1cc70d071e4922a1bc7712491168e3b8868d0966168c2d354358ee21ff2a19c70d071e1d9aa18c2251d1950be1b68369155d1f160cd80490f8950962ac9424a85b09e41d5542b8ad60592a14c3f90c19509e258904295c3509c55d836d15c1509e1b28373162550962b68164a8471984129542190a25012a0fcf97057e39f26ebcdd71cde3d841568de6a83b319c0e353ed8b624fb2a0dc2ad1eed506608682f4a82f2f1c5cd82ad17e950561f183e1007e17ac10254138d861d82a08d22f06ea0b42a07cf210582392aa06c5b30b6a1d1aa05c0e1053550264198073040943ee29990fb23164d82a03c41b10ba0f92a02c3f3213d500e82c856ea803191411053ff834609429fec2a71cf94fee0d2828f20e94fe61ae866ca7ef4fdc1b9836f155d4fde570837515214fd607082f0a7e7052c3a08346a7e317bc3218666a7df191433353ed8b76199a9f5c50f05e14fa63718746a7cf013404453e585da0bd4088829a9f6b3c747d686ab1f694c269848ded1b6a0a846f042eb85d60ba429153e38e1a1d9a9f0c5090add4f7e2f685ef09e94f762da85c30ccd4b5e24992d6a0430dd481053db8186410a91bc1a3115a48da916c7b324594f6677e8ef10472391a9ebc5810add4f561088274a06f12d43489036a7a7163c1f7909ea7a3084413853cf819a0092419c83304094c562579314a79b0fc430650d3a1a649229e5c65b0b9d20ce419808aa7930dfc924523584ee48d413a53c789262c028ebc42d23ae10aa944c5ef25111666028808c89c312741e484e10b314f16244848d07de134a94ac5ed260e4a5433353c38ade191c9e150478b221d048238346a7871a7422053c180fe010a9dfc49d13054e4e29c9392861b0c348bd53bda1661d329ddc57525794ee688192bca76f1434287935ea68f09f49d4895c952b) (ReplayFast.packedGroup 6 0x4144861874f0ea2154c9bd5247842e059c2ca8397032e116c29b92470a5a53ec93dc0f501f6221c44489d909760f4c8d1947b2755491e10b81670b2a0e5c0cb845b115a0db42c19443248e057494183a713ca09f493d528386aa49ee93989bca48f052c0b29467069a4eca456c21702ce16541cb819708b6279c10b81670b2a0e5c0cb845b24f6277c293821702ce16541cb819708b649ec2c1928301d2277c80a881f0c321ea43778573110e22b4382836d27121304a21924709c615a421c83c723ca117c32f86630b9e26f430d8355074a0be41828733276e26ea941c36d029605941a689df115a149ca2192db074949ee10b836d02ce16541cb81970982116c2c1928302ba03ec07a88870a6e49ec29689d90c5a52441e9843b288d49ee1b6927b288652844de92db2965510e1b687f30ff2161486190e727d7108c27e52db85f20c14a8e89baa4f72714a46927aa5074e240a5858302ca32441a694f313b24db41f6852d092e0f1c14688211052450c3fd840708120e941d3860f03de018417c82051375494e17d90ae988f0c4c399445b8296160c080852f060e209c1b6845b188e03a409091010fee05745af9273288a2a2a623c58328ce2a2c5af94450ff2439ca5d94d929f1116e2c1814b060e209c1b683612a4614bc080845b01d2057409094a52202208414694f9271213040a58583206a2acc5a892730e0a125c5458b37171a51e222dc4c10a5e04040a585831232116c5a88c4729f254c45ac4c4799224db459b83c7092e311a413c52f0202538210bc217104e2742925c24319c941d63818734915b277c92989c4904f063c10b892c861b20742ce428f93ce49444e24217aa26510c10b818f02ba03a4297859516321de480f8a99051e2c2ca86881f104218648809283115a44c2147c705031e0574074852f0296160c186882122020a3c898430d962a0a34a7294bb091e1574a478af2851f14dc26b88e111be0be418487310e6a297c37891e32a3e1d148cd42179342510ca898217051e407c0b38595032e0574074852f29ee2084880913105f20c3483a8964861b040429780e929ee2084880811f00c244c418482f9103e186480f81670b2a065c0ae814b0762529441389650e0a49dc3a2874325b6094419f82ed05e2143c088873301fa180400885ce851f489c80f81670b2a065c0ae80e90a5e0404a7b881f10421864880913106120a3c1869283115b0adc15d8e8c861b492c555428f8a5e03a4a7b88212202047c030830905f2207c30c815d0b060ec4a52830d0ad21d1441389650e0a0a3c3348ee90bce0cfc9f58732904f03a4413430da94a14bc07494f71042440408f80610612052c1a2834701c203f4008821d12ca0a444a891e30619209e377871925060814535421782ce16540cb815d01d214bc080858301f603d44138537042e0484a5a910106c22084a52828d091e54aca4791c307a613bc1e2843b08721bc42e781b10c3a109a10bc15d05f20c2410b88ad20eb0ddc1dd48ada03e2592422c1b90405085e07a80fb203e05740a5858307625294422938707820f744b292770e8a1d0c10b4845a94a407c074852f020213b437986f10e3249dc2b4874508ba123c14688212202047c0308845061a22b410bc21720e921161028a4a904f407c0b38595032e03a429781010b06209c090910110420a3424788452a55209e18482f902ba052c2c185952a52209ca9985690e8a5422a99cbe32a65209e29b882712c954ce17c853709ae13b437986f12a3e49342b78439233a173ca7887030c3a1cd2a94c53702ba052c2c183b1294a54cc2af85690e8a54249c3896507820f74382910f2a521ccc3008a4305da0cfc7745533a94a03d407d84d70296160c1a283472a6a4e1c1ee8965052254cc5c6895ca207440c08f553589ae13b437986f10e6e54cc2ae84630c8a19a2a99d24d0ade10ec21c9074aa1313b4a84551f980e0acc5e35443a886547c0c78b18aa6303bc8825443aa2614bc08085830b2a407ca8f818f162a1de454c944316165434077881f10421864880928322620aec6dd552f86520bd2a21c7050a5e324429b936d15e60f1c25194bb1042450c880944305f20c4c091806714bd510e39a93030c1e12aca218406aa5b17b437a552b930a128c4cf428fa51a3fe4231804101fa214414782f0aa531d0c3a291e308621c0c399551f82ce16540cb835902964892a89d5292712063c0a585832a3e057446f8b19203e2a64a8990352a562c0aa89c52f16165434077881f10421864880928322621bbc17c83092a26297aa95c4c10a5e0404648936d29ba2bcc1e38c47851a0fb440e882120a2203c8a18c46aa3f14bc080814b0b060594074951f2a1a20848809131023e0be4184806114be18bc102551f8b06052c0b280e927121304297810101f603d446f8b192a16407c0308a99023e1c148808821051a547ca6e552982ce16540cb83592482259480f89a0aa4f137426d8298aa4b1a74a735523aa32537c297830306d252d2899c76b0e0244cc39695218c5e0c72a8fd4910aba51e2a8ec62f2455546e317917aaa3314bc181926caa2f086c05254cd8f4e440482888212a2d2c06a668b0115e1533625194cca4b71dcc92d4cb9a1ce32e4a8bd2bd0a92452280fc52f02020dd437e92512166152480f55158dfa407aa89c7050c5e)) (q (ReplayFast.packedGroup 6 0x39f2123c2471c3a08e411d8d3a9c3b091c68c824525e1091e1238249047a343a120ce1d0482337c12592f0848309049254e1d9cae33bc11f8e88908f319c90442d38dfa0b4a2a2c847109e203c873859d051a151427b846e8e9738747dd82b91d6913fe26b84db0de911d6386876888e711d423984ff0e954b6e34894e6a53f1d043b05283801a002414c85bd038d37c620183be9bcf379c6f882c11b5149ee1b6816ca4e30434382927087430bec1d05271862a4e6a89ed0f529112c16313861d21e92b5e0a1873b227a0a320b6d0c320a205b255bcab706e60d945824ab7956e0db456b51e9a1ca1cc42f4884a90af1bcc29b8856a2f345e49ab407380e647a2931c3072761284e0a593989407284c50148558a7e215292dc37f24b5479638491e49807114c9f845298a52300a891d12522452eb60d08bac83770e040dd51938b1e464a338c0350ce1404e295901288cb119439a51efa92a11728eac7010ede4f228ddd1d50ecd46561fa848ca2132e342b74fb18db6115436a411f87a60f6c6488535234603a407a81b1253e047a425c6e50de9208e28591ba89fb050c86190510e764dfa1efc36d0cea1d421a3c1052a290806100818b0312052c2c183df09fa1c044bd83470d3a1d0417784d7132e15cc8f78823020a25921a3c99f268e1c040a58741132a126c9bd8fb11052212c3fd8965021a0e1418a82f504be0d1c1a683ab20e60c144a84fb1a02a4bdc4cb94851309212e1b4884a90471d042c8920106c20bbc28894e3231202cc247882299531a749bd484b90521fec42548239f62167227ed14d07bf08040c5818909fa26842ca87790a8625ec1ef88231951212e17d83a8904703e4a4286bb12ca25748ca8984861b46b418643df821a1c1418a90e50e6217a4884810d07bd13f610085431096062c0c484fd10460434382831521ca1cc43119109a4c64422425c2010316062427e884b134149b63118732a06b4bf401f83e70be21cca425c2010312208ca7b82010312208c18a87050a86207c41486190ff640d41b689970a4e15cc42583150e0a043435d895d06aa0e94182935f12a140d6100818b17c706244bd485b86da216a27ecbe3195226820b6c16d02de154c27e4ca999522074a7b4be38296160c96f80f9290a0f0435d926d17c626544379034a4db2c6459b8a8b1566465617d83550a5a49b25f1cbe3195220748ca854712ca257417d94b8a32b4be44c24ca9a35a25925f1ca9915e653748d694b6964b09e418283aa909703a48ca84e30dde0f1c39988278da21b2c22f4823862a1c14086854307bf4b7c07c948507be04f41c0935f05ea06fc04646bb82960d6c91246938c3a11c61f8842688b70c1c17f8a98842f2074238880f02d1080622d8217104e2f8c1c289df202a208c42588290ff61d048f781670b2a0dec0cb8b252506160c0a58591249a2794349815d19520d1c07082910c9603f412f803d288e221c17c83051376478c100469393ca1d048f786730b06519c4de869304fa51144ee82f9060a126c4dd86bb0c1e48aa5f1c217104e116c9418b2513ca52344ef89c50a4e0da417d946e964b0dec4e8445b904e4a0c2c1814b042e1d042c8924d020214bc22d818f24e20e148f792db01d205745f18ca9068e0384148864b01fa00f402090ed24f60c1c090910110424054146848f164a117c21585e70bf6173a93dc18f02961d042c18591249a49ea96dc74123de14bc2c1814b0b224934a33869324f64b6c80a828d16ae126c5a552db860e14bc410882922021fec89880ef16ae5114541527b8e1a14bc3a088df16165434077919510421bbc88091e52262522417c830914be4edc97752718a5e04040a5927b01d249c41839523024244044109015155549c60809270a4f704040a5946724e20c1ca918aab14ea52ac55852718a5e2c2ca868a9901de208417f9270904f4a0c2c1814b042e1d042c8924d09ae15bc219843b087210dc413927b0e1a0e1461b91ef0ce64b6c0ae8be3284227944ee89d9272214b48ee94baa4f7085c941882706f6059c2ca819713a214dca0289e5138a523493d836905f614b4a37c585288f5114a3754058296160c0b294fb069a2714882c52d21930bec9364827842e1d042c1814b0b22135c2b7843908764a0c926810108b644141839523104e0d84864870d186e47bc96d815d01f62f8c654834710a20a4412f82f50a6e1c74874852307ba18142e752db8296160ca88936d0de61bc438e83df25b54326183852f0e82160c0a5859109ae15bc21d924d219203a40ae80fb01ea04845f18ca9004a4404808873710421c1c277828d2582123c06d806d2602014c9d9c5370a4543262c19467192229d45508ab1288a4324a5d510588b6063c2978101042e1d042c1814b0b22135c2b7843708764a0c92693b301d2057407d80f517c60094a2388510e1a0e148f79405068e097c58082f5051a0be4882544781d214bc58a8b031532126c17f93fba20a0a329d9c7410b06052c2c884d70ade10dc2198c91162a2c0c57987012976207440793910ce64dee1c492008d27160c25590ed086e1a4ca4b52dba7f6527c1765283a29a085a923c68f26c922b6317873488b7085c2ca816706f6065a10bc59502ce085c1cb819708b6279c456821702ce16541cb819708b60db492389e513be53d480a881d0ea3) (ReplayFast.packedGroup 6 0x22d63809200915b06244ae47a3a41e42fa169c105245e0b4a049c44d150a0c1c3d187010ed6024c01590e113f11fa63b594388f470c1c2a8477f820614bc14694dd103a20843f2910105a20aa49404551951615444fc877d82fe25722a8c44d150a0db4015444d832225720b7c53d0eea22b20b5c4fd228903ae080852f117622dc380937b0d1e1a745448a8109360a344109101024203bcab990db1505018e3ba87fc805714bca5a80ef1506160407580e92ae64db41e387e90056290c913852f020253340918061236651fc73f402b8a5e0404a668123296a00ac07488b9116a019c0318a7b192229fc2ba93bb103a207c828880d02d605bc2a881410efa1dfc3d1879b014e113424980b88fd314bca5a80ef150614dc08094cd02460184075802b01d232e43f48585117222d439091911486019c031895d14f632448b18a7f150215d49dd8493103a207c828880d02d640cc0a0904d014d464618b831314f229d41d282a923220b32ab9c0e901de2a0cab8c53720c146ce080852f299a44c42c282bf0749459e08a870523654216183916692af06840fe4017802e00740689532908f4214423495592ae12744aa52298e06186c39a503b8e061bfc9144ecba0763c6476581cb1ce940ee81d8e5303a638a281dc1cd03be3af280bc521202e021c81e903aa4531b7491486daaadf31dc63181cb189d42e685c8274aadb17a491d556b8e0e0a5a6f8c02f1be14e8e00c802302324e8aab4c5370e69559e76681e31d6d48ee3808f7124761d8a40bc067102d55961c7837f0639558e01e80fc87c701041f1555385c60b94aa955498a565522a69c0e9250120560778814a55b534c8fd47d78bce1afc334429d808e100c03492ad0c2d083e19482968137026c23487d7041d017618f829c807300e402e556186620d7aaafc03f241555762e185ed06be1bd42c0814b20f1556e01484451be1556637f8298aaaf11144be4835906a185aaaac5c30cdd554e0df8846a9d70434a75554986ca050caa4520f86da1d427f8ccb708063fc21e7c5e5079e483c0cc512186da1d44890555189f2048a40ac8150a51553e0878522a1371c142a190e521361cc2aa6c73b0e9d44b6380912caa97150c380876b29ca1cb2a5ed4bd0751205640a880f23f54a961028085262d46ee95291ba9dff18cc77f54f9a50a18d2a54d4a9069e53e2aa4c307251703bc94546498c9211028a8c5b10bf61bd439650538a7e454277fc53f085d0bb60d281a105d937c62eb8df08f9341fc83490530b5a1f223bdc77b036536766ce8d95080630e2638ceff080631c2615c02f1855551e2f386668da7539436955458726033c3b485690ada123428f817aa3d31c1418a854323d145068a0859aaa87416432280a1044155061508f8aaa7f0d3c508420da0da0832a9ec4db053554ee22586a3080d04960928a79128e09ec4bc5539a0be02baa9bc403015123ce2c888f2846f08dc7194ac78b622b1aa9ac41500a60feaa99c1a1034609ca9e1c5910eaa4f0aa98c0e9283f14c494045fd8bfa4a1420e8de78a6e0f9a417cde7105e507aa94c2c11cb9548e1558f68aa3f547c15282bb1cbd547e73782af1ec10dde070901106ee0a6a419c03d1065486e2a1831b2435545636394e4827704ec0968522aa270cb414d550d8bbe092498c5509821a0bc2a82c4a10b3953ee1598e94a7031cec0a1837327014e5639d837105164e5489f520389f2480aa7cc367074953de1899486a9eb0c1c1d554f3896646628a5c7010eda452aa73d19b0b9d5396421873d26c95386182946c99670d3c65954438fe6510c3d890c3236313e48d85477870e0d12427c38d28ed1af629684a30d7a213c87394baa15f0c0c8574ad795ae13f440e54dd860e14bca8283a4a9b3049ca5cc0dd01f948e691c8768a96f0db43a891448f6f0bec3db9172a967197c2e754ab90ba13c2a4fc57910ba43eaa4bc5e70e5d52561bc82209ee31c043b34e8b8a1e0b8c1254de38c02092a2cfc66308bd092e5b681c700b6148a11ac5f90396167a119c24b046608d416082a71bc5092e1258f711d160ac472f4f7185520b0c735424b9b4e36ac1558db8846b08cc6ec82af1bf108ce16282bf055a3dc2116c233045a092c11a8cdca69b1a949a65491a7ce01340be80d0a63700bc98d80688faf02e43d287d6a91f045423a947d8ada05ea940c303250151ee25d83db19220f4c8d180f528fa4eaa979c37525e551e639d83670e9d51de08a80cf28df05140bd54118dfa5042a23c2d505295086a1082b9055a3daaa10cdf305423792a02c1cf03c23b0a9fed3fd280a36ec1548e6ca80b0afc1538de4a7fb3a346fd82ad1ee54fc665384031f994f261f8842ca76314fc29e84d2a7331aac358900c90c712544314a2989361284514531ba63606629c8cf3b1db6072c74a537fa6fe3d543548f4ca6ff1ab43558ffca08f1b9414b47ff8b0610dc25494768f8f011c0148068848f175c0cd83bf0ffe1f1a120c247048113ee3a08591208d102e27d850108153e5e32682209ed33e5c7358f7105663da27cbd37f1d160a847cb537f853e4ff29afc593028a49329a3c70506264d7a239c80f218611ca978c53d0afa169a977c5430e61492e9b686f49d13078c98c4037806e3a24663803919d13a2601880351b5d38767258e7703ae388a69dcda90562)))) (q (q (q (ReplayFast.packedGroup 6 0x5b44678917032a063c46e4195892615d41b6859d2886207493d91ad01662ac40ca888504f645f4454427b86160ea413c94af116506561c0870526d60c54a758bf7060a22a20b6c5c50b7e1a7c47f889d021205b413d8a7f092615d42ce881d032a0f7c48d4195892615d42ce881d101e4aa405994b107820f0c46388e311ae46b429f88bf032a194ca578a7884f723fc33a891a82db22742e285bf0d3e05b448d41959ffe151435b80d9237105b647f84930aea042433a859d0a8a207423991ad01662314469801100460de413a8277295e45f491b938b117609ec35c4065913a23fc08484d910e643444748889032a063c435914700ca246c26c887321a223a40b688e7118215d4186416da1a223a497b881d235a2312032d14721a21a840b6852f020221dc03283bd051a207405a927a877b23ec47892d707da2074828880f02d202d6059917c80cb040403288fb11e222bc2ba80670616165a032c1010a5e0ef433c867706da42cc14685851972533440e881f1042219493d885b101a450c9de80b3016e02d4236846b0a9204fc37c8879114e22944348789150a01942d783cb080d21e618581230752019c13c94af116121de080852f0236004400c88d711b20fb42ba92d7103a2084828880f228605a4059917d1146023c03391370b2e0b3e0f681e7189505b6868816d11ae236443e852d26d6043418a92d7268e2084451914316c62fec030860f226d05b68a390d1002200640c4887f11164bdc1b6881d02da0e04059917d295e21dc047887904f252f479d8f350da20b3a435d0d11196232446385750a5a4b5c40e88212186450c880889111aa19e433b9251117a21ec1b6852d10d61a841de8101277a1be4542806100ce42fc4504891a1a2232429693650fd215642b688bd112221ee0c4887a91234a04a6f9518832b43448b191471126236c0ca94b111f1065686888e70aea0de40ca887f22e2207440792a90166224246dd0cf11ce23c446b857511b61672867d4b1228a23ac46c4893a1a2224a444d0d111d223fc339888911272254a5888929113434444488e70ce623a4084914511d6063c46c48eba5ee236e907881c9113434447488ff031e19cc86888db078215d496f858126da03a444488d7255a21f2444c57511122074410880f220247ec8ed887f09ee0c1c8984889a2e2222246dc67321a21a8446d9167101e207496b90cf0a5a23aa8b3c67321a21a848fd88eb0d1e1e8c47848db91ae236c8fd91dd219d458e46588c91c7714b48fd880f1c75451e380876b253d4516465914d11f51e263c485d70ba6112a44cc53f0859224613b87770b7e00641ac924524820c5c0e344d989b221ca2a7c3070239136608488d302fe13642a7488d8c2244da2a7c8ff07820f142e285bf031e4e249c28fbf0b061a7c328845d0402035c247889f11222264449867507da4bdc2a2881d0d72203c861827d0a9e22341b093d4a27f1c043b591be89b31d042c883c509b2052c90b477d86ce1df2870c49b219e20848a1881f101a15cc29683ed086a0f24a9d94b0a0ef0454a374ee59dfa3cc41158fda8b3f13042cf4d3b81aa09ca5b7c391291d24061c88b6f022a51f2270c52709c123ae48090d111d50426084887295172a2c77282a5055e34ea7dfc3c1078a160c9c14e3b903a4b5a673c37f077508b69b4822c95072a0c7278e3b0452339a775cf691dd654a4a8f4eeb9ed20adca8f49838e324ff2482c15b20ed23be24d8982821304240c788e082133bac44488ef021216349b588c491df042448288ef1dd60634164853d0b1a4e8c380918711150426084890c920b0424775817d0306220a477c109112e3bac0c688748213042444e88ef21c2246c7df80ff2156414440e901507824b7c48250e186ca23fc56b849b21c22452477ceeb1111042677588ef02122222477c5931dd60c7c2e285c9123622243a3936b118a44fc43290e711de15c49af48ef91fe4be4477859d091e126c8709377133d04260848fbea1c323fc24b848f24ca23ba25ec53d0eea12f2868c4c724c942fe189951aa09b125c1464a8587da125c54281230812175c1858788a0670c4c8b3501b8e7619d43a74eeb9dd6498c44e4eeb82fe21ca761c7010ed64382688c30b28d9340e14583631ec533fe18394a895173b949b982a3055a39f2544c5650abe148a542c52d228d2a0e541823b045e3baa541cd11044a340a340c359068119fe33f85ad0d012a061248e4a8b4f0d94572457b8af6169a53fc5b70b8a199a53dc5190a2605840ac907894ef19849e54a75a0f243aa01cc5d5080600e24fcc53d0eda1cb24dec6e5208e40ac9f2802320352576081925491733434671822519fd22b60ef8ec28eff0c0c3bf477d8a5e0e943f987f70ff2430c88090e727d604823b8c62f0db9154689f88610fce0dc437e88b8889b073478d4153a98a054a075c705062605ba049c7050c5e0c4c39a402b8ee2484453c88ad137a00ac521830b01261544538877d13f204049d780eb14ed00ae2268a77242229e40158a75115a26f4189916724c627e2226d21114f222b44de802b14ea0c1c2a8831322ce03ac4fc402b92ba1134542877d13f222b44de82ff005525763be89f9115a26f42268a85203e2a2c1b7836914ee0dec53c4771889a2a122d1c7710b4522e6081828b21a122de384829105e1) (ReplayFast.packedGroup 6 0x38d67758e7f055e3eea67ece3519f9484e02485f7255d0a76285850d0c1900be017829c83bb100c0ee48ad8d0a09c20e9c1d324264d3c4568f23246b072c76848ad839a22b20e9ce7f1cb607ac0e98c5f269e38c2917d2131cfe396c0f58c5ea427484c64c81df1909484e0f29212844f4f6411394311e61089e93c82271cb5489e1e183c5090a01928e8c3c3078a019425a91d0a43f1a1436a409b8c7a026a342c69100ca1a126bbcd77012e343290bc1e11ea9480e2e5870924060092908c29305ed480e14986ec9ecf16f438793ac9e0f3c1c72e823d1ecd4806382912705e93426112823b1a113bc67788e5aa3e733cc1148e449b7350846dc8dba9a5b08f469282a11a592efe5df8243174947be04386330409309e8f78ce303c2309a8f7c1df03d6308a8f2d1e523de37241568f06a3df0ae41508dc6a3cb392c9868da49de33bc41178d1ea3bb3d6c8e4c2491a3d46fe1528ba69c8f33d472d82291c8d45165b09144a3770ae45bf51b987660edc3a545458a8a392a8d9c2431cf137ce1148da29b830b146e482251b811d2e3a58df305760af46dd4df39be60b1473f516f8b6616d48b78220a32303bc8c751819f3e37a41628e70a2cf0a2c7bc4c2ba2ce30ac6ed516785420a8c6d65163852e0a542e1801b04414516072856ea2473ac411e823b1aa943461098252a19f0edc7ad50b785ae0d02385c6990e164dea841d0890ae6265a370c73d0dc21da281dcf911d0240ec15d82b91f86200c6fa503b9f223a041508f6ca0471c043b14fbf8afe14dc8744e779cee07940f58e549cef3c6c0f08e769ed30a5c82386e925dd3bb63a0834a9a070bec6814eeb85420a9475a4ee79f2a3c6c1cd8f9c86870d0ca0140ab849202aa76ec48102f53b367668edd1e220a8472c4edd85760a947244ecd9e42392c1578f068f63050c1b287b107493afe08a838d23e53af6289864721fd3ade3bb920d20761cd2204c531228644048e484089d17177401a83be8f8b17640f4900e83bb077401487c49d1313fc3964e578afe0bba721c2df0a4510a629f84289c6f019495f869e9c571cf439f90d92585387e74a82a11ef13876417940b11b537e60d081a304e136e673f82a31cd91dee2fb85d90ef533ee67d88da9a0b14dc63b86f30e5933ee099823299bb143c5ea91269997526436a8c778bd617a48744c69a90e26ea631d271118530ae15c8e6097af0034046467b8ba618e433d861297ab17a439a4bd38b9e07049f24bd1a1b61c749f14bc98de643f25dec26b1db12ee61b2836915252e7e1288b979dd200aa54aca95133d2dc68f7866c96c31374a9e4ad781020812542c84705e929fe39d8367074a42c490187f893f3106c8cf4993a1060a1232bc6a70c72112432b492b9256078c0f08b7092572d840f78bb8924f075c993491b83ae516499349178a26145412f826305e9245631f919c87a354e41e8467d8cfa2e7a402c8050f3e02c2486c0d327cd23fe01f94c68c2b17640e885f70c29216e35682848cfb19f41628b97058205745e947f1826a558a123c403048d19f65ea867d17a21c745eb47cb808e01a23d2d3110c2519f615982b917a605745cb45f98a0e4f8211bc5f926621fc433e42318f961e9405c422b845608c468c885b1cad08c6118885b046d08c667d823119bd08ae115823b048608a4721422b845633bc1128d04845708ac11e8cdc91f308ec1218bbc91e30aecaa048e98bda13fa471c4d727ad237693d881c8ebf14743af848491af1004aab482f905e235c9918dab057637e246dc8db2a3e3da246dd5231dd5235e417932305660adc6dc48d387fa482a19cc33b067122e645c88d31c9608a471b48d3847608bc77348cf86260a5a465c36d288523262908e8a848f00bc12346b986ca2b5a01dc03b0d710f3e01d83ce918f14cca4f48c584763a22460cfbf28f513862ba84e0803b007c00e48bf8aea243245ec70113f11f5e31f87d6841f0b5410748bb80c230aa459c24f292522c6051944e90af15fc42b48afa47a019233bc6772a0122a60329122914f54cc91a48a580125022451c58f29c5228629794b4913b249c4954893820a504200ec01d243d224629694ba911314bc89848858e1e42da43ec36d179121ee3818601264921e62d885bd0e06187c43bd5690de921ae0e082f490d31d0c8f2485b849208bc77647899b7e08bc66547538b0616041f446b98bca46040cc46b78bbe403a055c0ab25225432055c033088e02aa072c32f01ca40aa33cc1d503a655ba2dfc2ad05623ad22d7c57f2915165e2cb85af1ca6075c75045af83a2072c7a245979dba3af40f18e288a8b39e41218ce283b7076c2a2902303da07ac634454583b6318c75b81ef1d99076e0ed854503aa075c649454583b631dc0ee8f1a83b7074c0ed81d9190111362a2844d1c3a074c0ed8e548a8b1514ab381df03ce3afa2a2ce231c3e07b4715444d8396074422644d99932073c73f446d8c8a20aa235d2e11b75118e9378c8c880f124c4c943df8bbe4c721e5c46109a20f5c23141af8f0206ba1ded00f0b524cb21bdc3fd07f509ee34e954482db0e4c34e80cf237655143a9923882130644439406590e60644486887302fe136447c810911a613644398065122a05b447f870126f619cc1bd849311c21514a2b8195a75200aa0b6c8ff113a04242e285bf0d3e)) (q (ReplayFast.packedGroup 6 0x2b7a422c68f115e0be4524862f241a255c95086db0bda036442290f49357050c65a911f020a270a1ddd3e7155e285a1bec2dd15823b621b8d1d506e2062c0c7921503264fdca3f89c913c6461c4b143718326283451d818b13560dc41dd837d15950dc6187947b06e227fa8ead1d501452b060e58e8c955f0e545608fc4943b28741ca89fd140a3f124e4c9c905fe2a424f1c9e305fe2aba565c55113fd028e051818d0f7306244cd40a38f72028a507c66d041a3f6a3dcc1930f7125fe51383c9146d028e0518a0f032228e2051c97f141e028c0c889e115be0d9488f8fc506060e3c556497f941e0644588486792fe13347e940a3814606444338a0e947f2b8c93189e4941f24fc4bd892d135f498c4b749418122329ca3e8922926726bc507893306ce2502507d47d134926be5078a5715960db403389ae941f51f44e98373138d169e50793370b4e2c5a50cd41113cd283e50c8a3f06ce283a99bc36d06e62af297cc37306da2afa433c1930147028c3dcc18f133508365ad92f91685028e0cb87b9041a34fc43392891f9a00d43368f311a7e088c6028c0702ae057c83d9079281a179c2b78fd904a23a3405184410d0641b606187c12682363a433c66d1bf6094474686450cce17b41628fde8c6f41b499b420da7ba301c2c08d3f041a055c9d6940b09d2441a106c66d044637ec9ef80310cce18dc3228efd0132083405347b99fb6278451c8b5b16222d7456f8ae121c605ac39d87b90d4e219aa4ac64d0e8d524e21c9059292a339aa47c4eb20f1522ea4c9382a3670754718509b847646ca43dc87b2135419e11190669a4b16d4aaa486b8e1e21aa677ccef055e3492329cb150ca62bea833c2411dd252648334eeb84263bac13a547fa8fe51ee1d7947aa8ff3e641d88f90868f0dd41a3547d928e019c4b9547b87723f12a36c7770125516634f847f04dd515e3bb83baa89f3c5411d8e6ea89b09f489c4edd8b263b72963c27f13e5495678982ad1cb52b4e0418ad2a343482c12c517f8cea4952408c1b911591ed640887b488df12641f691a122fe11ba169c37505a51b4e3b586d2a52f489c96351278a1e449a055c0970155232628a88c89d17098494b434b8e820d2a3e2c02d0f8933762248e8a922b1b0448a48c58a423372236c24f08d91a0e2ec88c4803b004c00e46778d0e1a0c34680650b9d02de05b86768bfb16c42fe46d3a44e1b4a945c52b251544b63b5912ca17306c421749cd8d0a513485c49af939a0d944d7481190224c429ebc3931c5506ee0da81bb10ba07ea80ec86927ad291680e8a44a8871cec3a7901d21c550c6386827aa2ef163c3879176a62310d4988542da1ea1da288bc3c3078a4992715ce2b222d50861e9845ea823498c5735409860e2222a01c30514e54fae296859aa4db14dc379926ca1731a1485c501b8202406a988c491234129265249310a7cf0e545018fc4a7c30a2418853d9871e50ec17690d8a7af43649bd4ad18ed62b4225bc70104f511c629e9029096e0f4c27786f10e3211c49e250afa15e258a9ead0f321b14f2e3469364a78b135c42b857f0862539a8cdc70321fe10c48cd4a85894627623dfc7050a6e135c18987bf15094ef6183912ba1620e9428184f922554ebe185942ca75b135ca4c907aa753075476c51278a42449c0fb872ca747121c0324a4986060c2c52453898342068c137538586c61eaa349c4bb0d254e0e83c8668a583019496043a3860a0e8a0b5c36d02d50bc6195832d05e1405e38186ff14ed3bfe28e862f1dfe405a9bbc50f0a421cb29b9c31324194da64dd827900552a1e543827914dd4d8e3829508a6bf181481f495f86d60d9c4af5091860642428dac76707ab117c23083d5236949d638294ea82a305441c39274837b06f40fe53298e0a043418a91e905e11d9e33293288ecb3f141ce8f9887171d9c3b2852128f90d2e1c5815106954cc618a80650a861dac38085910c5a1c84421912d09b60a54904c015020e4822993c2fb13894c8e17d89c2a623270c18089b8a1b31a7403290d8a4e343d48f342cb9ec23b241658f9095bb28441b18a008f6f0da43db4ad18b224394938936b071e55b49564ac58bd61074a7c4ac395862b745618ac515861264568530d8a7e1cb2940c1b921e91eae18187ab2501223608090ba9017198c36b478d911a019c3c6880aa5f3194c01552e18e024bec9b152d7a78a133a673c5690ad60d123b7c76f19cd4b0e39786ff0de94afe3548f2aa55f40ac7ef52ad862a1c1497752a9882a134294fc5590ad2117293cc26501b5074e26086630b3e4bf436e415583a6113205ec43b02aa02f4a8b526f8cb252ca77fc4b9010e3bfa932c48d00c9495624d8472a49b197410a8254a48b198c36a523d8e021da291bc0cf04e942461b5852f074a424485751419fa63eac1598ea6a123151ca564eb78c5e3ada80dc30719693dae12c825129324fba7b1c8b1067129161b9901a911b14c4033888c86670cd419988b10add20b62e385b921211a26344882c9363291418382fb1361291652282ff136937a66f48e71055a3d8a71ac52f228137ce032858f249923c66f98fbb047a23c26f9c2a1054a4b8a5e1ce351ed639b415d8f8e97530b147884ba7998e37cc6d24b9397262e9c1588bc0972b2ea45ca82b117853eee6708e49048639a2775cb6704dd) (ReplayFast.packedGroup 6 0x2e669f8f31017216b47e6919f007e3e9c7468e39273e3f6401986830f82418c85282091b1e3f4c06a91c08463025c493804b046116b62d686a106fa34fc01a80b91e623a3471c85e50c2a1f043e19063103608247e986cd0d863f647ee81e30bea184a30ace8d03321a0c0ef81cb1fb23e6476c934f05ae1c8488345ad86fa02e469f80351e62005c2ca8e8d1c7216b43e09063214a363c10493051fa5082610480b08b5b066434181c903963f6476c85e722150df669f8f311fb6090c11bc259005502e605c8fcd0b5a329c7988e8d03c238e41be8fd3046e34fc0148fdb07be1f0483190a501ae363a05cc37d1fa6329c7988d3f01723f6c30a86a10d9a1b0c7ec86251fb918561be8fd3046e005c2ca84c91a7e329c0148f311d1a38e40f085e520da403a23fcd3f00523cc47468e3903c2179496e80b081733f4c01480170b2a090c2ee844901621e6c3cb879f10021e843c58df10cae3f647ee86c70992119c23f8d8f008e025c05c437d846e34fc6538f31002e123c06d818f02fe062430a837d1f9a3a340f0863b0b5b518c2f7920b0b0245d40068165029637ec2d68e8c8c773a34350848f1a7e3f6c36c8447107a099431d8efc86fb1a842478f31080211145748a1f13aa546454e863d06fa3f640f788352ab50df647388e50d7e18bca728a6316460df41b68fc48c7b3cc436c877104d64ea4531461581862c7a11bcf311a7e329c00b8595046e18547e984d30d9a1a847ec81ef1d1a38e4318d3390d0518960f78bbb1dfa00a420185d7266a484c41c8ed90f2a1f1c12e8d8e8c2b34fc46b8fcd28c617bc9058e8d1c7216048ba800d12aa519c6fd85ad858a4abc9fe420b841612849df42379a7e329c79880171fb6090c11b86a11d1a078499c83de87770ffc1dd43cd816220fc9a643bb888a175c05443418ba61124a9b4255844619b211bc59509a63f4c223820b931a128c4be4209888e11147ed955f1f9906ce4a08796833b1f2c3c98bf082df111c2248fd308363f3200bc16f032205bc2be8017033a08dc3fe81b3031a02446538f31041238e452141b3831a15f43fe8091194e0c7c1088f311dfa06cc104c1e11d1906ce11186a120e241fc8348bf10412082c6c780030b5a18f40d98bbd1fb908de9398193024a3cc20cec01702de08dc12a8f31039215f40a5831f180a301c1dd9079079a3bf433785ef1f9a3a340ce83410f750f362be814b180a301c83c866f0c4a17b492e88b10ade0cfc88343bb846e3a3469f8fdb1e6208f435081c9267254321a0d06909ca34fa12ac2111dfa088c79881c9063e4bc43178fd904aa3f6c3618fdd0bea18f410587d5106e42342ec8e8c846f05bc00b8193046e49cc53c866d0ca63f6a11bcf31046e0e041898764846f060c79882371f8a0d041bad27300550d0613e8ab106d224f211bcf31039215f418f8c05180e08dc1fe84ad1ec63bf43198fd904a219b47ed8ee5079a1ac43ea88370c2d08de79881c910ce119c939866d1fb608dc772802a846f09841318d8f1fba1a9c11b42558ca2095211bc26304b63f7476c8639046d05be0b7817f0d0205bc00b8375030225dc1dd83411e62517c4ac4341870652940a882110e863cc41a0876505ae508c45643bb9eca0b2435081c9036a3b641dd83fd0c623f642fb906b0f9a206c30a8e8c8777132c48e8fd286eb1a040b78017030225dc1c38fc5204a26741b5896282df005c34083bb204a3cc4588816f07023f14a52876506260dd41b6890f14de2a1c5608211274a095433090c71db10dd61c0876513de09e456089f71db2084485b416f96220dd451c818902de3e64183932282df40940b782f9074a1fcc5ae91ad155925a62959084928341a42724933874a483c3f943bb802e1a040c783758296301c1ba819707760e04a5283150a8643949b592290c4644321ddc375032e052c499831b23ee47e47cc8eff28d250547e683bb05f62a8c5548a9e92670dd449d902512c626744bb894d020a1bf418090ba86eb40941bc8fc5127649044b1837513391a0600b9273141d0eee57b8b0707922bba1c5c681029649dc3a192cf249d05bea178b1306ea2a5a051c3930d1e0e2a00bc0170306005c0bf8017014606040b7838d1f8a25dc4b68367133905be051801712660eec0c0816e926705f400b40a3802e3b0c051491d931626442488980915f4fc47ec40a3802e060c0514371963a2c9c24f8b3881470dc4051817f002d0dc600b817f06e1211624f898a86e312dc0c0817d109e0dc41ddc92912da267439d90ae86e305f4427816f95762a5c4e785511625028e4cc84cf1fa64e5c4c5401781460dc41dd857d031a06443fe8017108a05bc45780eb0122329c4998fc5123a498c48fc96b00ce251248ec921125e247c1be816a915f15f43fe8191031a03ac4a0416f8afa1ff40c8818d01d60244653816f1239211600b9451077505be49a80671261005e00b93e7155e287200bc3bb0afa1ff40c8818d0b461a3c032853d1ee20d8449f816f002e53948f682f9074a1fcc828948d215625ba0b7d2470e7a1c04491884502de233c7b9896905162a62422c09128fa329a1ddc99b031228e442283bb15c23f147988b1106fa26ac4578a52935718bc4abc313245522be93189b886fb0df47cc81df1d1921164cd8189162250e43808a3921aa49241b088451356))) (q (q (ReplayFast.packedGroup 6 0x9d2543cb83045e2e8a53ec307264d29e6196826e94df013c029904482734e3c09c4a638822427a530d3891dd60092529d285082e0fea003c191000d293658c8a0513a129164f58a611499281655f85511531001e0c9800712f520c64189355153521f643e8b1893fb135ca45487da5f2286a418c87d106126be66982ad1a45244e1568f7a922329148e94831940a27f2383c70b071237e49bd87070ece51c23c3cc57188a0ab400246fb8b7616f43a3463987123bb2003c18d000d184e0c8899e8b4b088c1af400783061db452980070c2616940c889a08b4b06441ad814b0afa1dd41a685a502ba00ac13e858d127e04041b694b7060e273c85d89970dfa135c87e8bc912ca4e0c38c871d07023f947ce461394a606440d4c9af127d001e2be87750b1a0d344888913147a04043b68b5f06da498c571814b06b600ac183901b139e0e9485d8553027e05045ab87f30fea1fdc27c86f90dfa1bec89584d720a2483c3f19101024603a407692ff21fa2f2402386ef0e321c749c187830f0e001c3c28839033e0b1c0d481a71062184c31c8fac94a7064449642e185c2390a524c0e92271290e49f8997133e0404077944c939f0db418380ef2036154c89543cd888e0f3204dc047013521e643c89ce941f16c4507416f85c605ba50fc50d199528764aa90ff218902e605c8998942f25f457b4a0f8b7619ba4bec97d093a124c5754a0d92aa49c22d4c60703421a742d4451d8a16147497d47d58d3a01940d187d493ef2c7c5988b4109222d324f1c701261927560718294939f3f3c64f84031f8d0dc658d8370848f33e469c8c29048e34d24e4c5832855270e29b86f10e5926f61e183c527451dee025877a93734f2426849ab8a3e1832252c5830949264e5d78bdf04762e2a4c6c62f0c5a02323afc4850ebe0fd4918497d95de124457f45aba22a16aa4acc31f053525562f69496811300f4044494182ca05140cb41eb83d63cac78a81f118f1101e2038e4d18f207a4795491d809e2162473c559211523962ac91c691af156c8fe437d8b920f1486c837c90f321e47e48405193921e61ff8401194121de09a932490cf216c72f82a31b55216e15082b91bb120fe0d289bc907b150c18e48358bee176430992b92631206647186f4900b17640f4935b0f891f7e26b93b28faf0fc41fa84ca8fab098c7154341812e0d0209cc1390256148a3e9c71f0a451f36009800b011d1f1e3788cb08f3b16f48a84793852a1bb23c0c133032d1dc643c872e8d6f164caa746818dd60a5a33fc10f02f5195e17b87090d090cee371833b292902c618991c4815b21441794001815a000405846378e0a0c72318c09d00ab034402a90868c2b144c2b287608b5b457c98f4089a2be02222d5c60d246111fe39791e70e021cf443b405580aa03420f6c179032d07ae0f68ca103d63e520f6c1ef03da323a203c40718a207bc743440783c6078465043bd85ae1cda1bec3c324c908d61fe83e483f3068c2188f96802f38e47468f3103f23f6400b84430c6107e6746837d046a07e4143c2230fad07e6798801708fe0df411a81f91db2072c22182871dfa34fc01980b10f361e5c82d9069201e16ac9ae41f98d7e17ec2f3863f034207e484b826b0b590a1e11a8f31002e110c69f803301621e6c82d878104ca363c12f8ed903960ef211ace391e62005c2218e8d0cae3a3430a8fd31e623f7435686371b1e0a1c11a8ed8850f18547e98f311d1a18dc6c78fdd0d5a11fc9a78287080e09d40ef82dd1f310a1e7ee8f311b1e18547e984690d5a005c221825b1f8a34fc04b80ad0f2e418c3d088190fbe02ec33f836d050d18de30a8fd31e623f743568017088618dc76c81cb1a7e00cc4c980b08c6f3f7400b844304ba3bf469f8033015f026431b80ae8c2b0df400b8d3f08aa3f3423f8f311c721a043cd905b0c291a0635b8fdd06fa005c71c8d3f08aa3f3401a8443214a02bc6c780990d011ade1be80171c723a3469f84551f9a00d423f8f31088618543dd87c120fe418c85280af1b1e000c04c8efd04ba3b640e5932a8d03099477e46579fb218c669f803320961a0a2d6d02f0b5309a471b447f994e3cc400b84431d1a00b40f086311a7e38e423f8fcd016211543cd879720c63f4c82d878120d21f7c98e85a90b56216c7ee85ad04ca097c6c7932d1db118c66538f311d1a0784016801708863f6c11e86b70f82418c0588d3e883700b49a187c4880f3cc477e82270fa50b9634293cc82df0b9429140b9880e263200bce8d1c72005c7e6816f1f4e3f6469f80b908363f4c79881e30d6a18c20b7cd3f194e00a400b8fcd02de17bc05c83fd1d1a3cc471c81e10cae3a3480785e31fbe40f49fe86e5209e05942c086f487bf4294a1f87ca82df005c7e680b91a7e3f6c1ef841b1f4e05bc7ec8fdb1fa61abc69f8e8d0492096436e8a7c87bf3f6c05c8d3f194e00a41fe8e8d04923cc40f083df0caf1f048318795014e189600180688b5b4c3c77e4425812e0eea00bc5ad1a7e00d405c83fd002e165474685e50c4a3f6c7988e390c7a3f4c2128fd90d06078c3e087c320c6206c85293351b1e3f7406a86538d864aaa31ec035088a4874058463b806a54e41df46259d1a00d41fe816f19ba092440245ad81720ff46538d3f1e6200d47468e3903c2066498d87c100061e72104c4450151) (ReplayFast.packedGroup 6 0x418277fc4c72a1d3bf641091010206495a778c77306da0e9255dc869276e2aea775c38110d64432772c5270ae6166c410910112d12f465e8838a9d7b0d9475bc1051d630bec6594e898e760d3c9294e579ce20b047cf45858b0a44d2192c5490a8e0c92031c57d00c5391e3f987f9101e439c91f421787da125c2968101042e4bda50bca1717f907160e294289c874dfc7ae900b0d6a400a718d39920121a9c8054df197763d147a786a51ea12eee5dd86af0d523d5a5ddcbbb1e8d2ff67fb86ad0d66401a50bc6ab0d6a3ffa4b9c973142d2f4e2dd917708812c7e5fe8bc6887310e423049998c5609d2452d4d717ad202e260880a89df15fc2774317831e0c5a42dc6f110d11a4e1e98692908b003401180e1015918ae06192c087830f0487680648417082c4c0884513310a7e6eb885b056a0a7c6d346218c420814452862a8fdf151c1a343178326060449f831713350d761768bd2862f21bc4398df1020214bc18b89a106ba25bc844814309fa0dcc39d85750ae61e9c40e8cb9131e265c14687ef0a6e123c08f9259130a019c2518951163e267a1aec35d24e537c60c5892c9bb3530408e431786ba0c5a6e0ced118da07947184731852e411c37487309b57236c82e882e9b0f187c83a4d5fa5861cd25d7c4b928411dbe29f8bae862f0c5c3b74c5f839a317a691cead1f66079465e4d09909253e266ec5750ae62cfa3f3c0ef1c690ebe56f8aad16ba15444f043578c5a4a1a18bc357031e0c5c4a8435783020c3c1ab818f07720ebc4b2896f127e0be48ec836f0f664e443f381ad05160b32642c04123410e2e642838b280a46ca02ad52701a2337402a4d07aa4e09d4137860716ce092c66ec0152ab132161c58c5f039631b21c5cc85280a396a1bcc45504b10d5e187837906ae08441c54ccba772222264fce81055a3db264ec29911b5315e297810122b64af2622c52f0202440c95e437d80ca030c1be4bd7900640ac5eb813c985321ac89e4c078c7e1a7a277c3d309de1a4c25d86f123692f5e00a8bd6980b2a243b4437d8b6e0df2565d21b159647da4b9d4ef12e52f4639387e090931c544244bc9932a125c4c24bbd83fa1c6446d4bbb8d463d225d7c70322c92e2e1dc820496df406414d4b6989ae395a5a6c1b904be50b2501c25f04ba2dba29cc539140516a634785a8906b074441a4b1b8876524a3b8c61f0ee102be11480ae8cf7144c58d45f58bea19ea4fcd40713f12d064de92c893ef0c6c8f7437186e227da42dc2b310b52ce601490a495a7150456946938a7e1a4a4e1c6ff1385232618a93628f8f1bfc3e3451b8a3623224e6d38913992cc6289919a964f186c99843d59ff20f52238c58d08e11e36298878c96470e3c5e848a7a22e229a58fc3171d6d2c7626e92089637141c7444b138a323af2575c2bb1b8119ee351867a95c323a4aae43a386aa0e8a565c31b1dfd17262e492029583341c8f94679835a19e255dd1e30e652abe067806523e12aa63a2921895473ba4a00824090db0db44364a43892e2bd23b9c36d0ee5287ea4a856e939f3ac489191c9219d26a689191dd1d61269e7788d091c8d232e26086d90db6186c93748c7934e47ac4d4487184763322436c3a70ee71fcc4659051218615242a3937c8d2f230459b466d819e265232ac4a113b514ce4c2806712a113362939348895b136c86c444f8a6e1cb205bc53310a60192049c39120ed003e347837f1bf21dcc347925b06fe49247158559143d001e0c98191000e19b44bd4007800e064422792f1012612b4266853d016e4b842be815d0e02135c682936f21fa43ec8c983c10de2003c1af869723ce3dc4938856907ea195424648538d3a50ca336c191031a24b440684ad0322113c4c2866d131d20360c18191127d12b60c884ad12f5168e6af8d87055a35ca256c57d000e12b403280b702ba14f40c1819125e21c040c6892d10de420442989971a0a4dbc87e8419081a1cd438090db1c56479c938956525021832049c19112f602dc2d18065000e15f43fe815d0a7a060c380818d089e163440684d71a0a4dbc87e90fb118e1bc4004800f001a210c869873501265592406c0070afa1ff40c18191031a113c496898f127e2614336c44b132d19561308252816f064c05b4577a0aa518c36e40b7832202dc259c18d1259112e2988576816f290c0c180b7035225ea05bc0b712f62684227835b0cda001c0c1834d133e24fc183944906da040485d8fed0dfa0e044b240b7934225ec00392f1096615f43fe815d091e060c227834d016e0d6c0d440b7939e265c9b090fb078e009c015887110da24fc4ca830712660db40808435074a42ec80d87f30fea1be42a4813f20a2203497f844b0caa02da4e7c9cf127d024e049862f03fe046498b8713108d1bde37b90b0953f1cec8954a43889e263a2bbc57701de0f2484a908492670c1c1b68932940704c4a55487b8e0a4f82253c705021a0c5493a838110f60bd2227c18d0322064c4bd892d094e060c0d48183097a0d341ad8741089e265c295802b060e290a253c1830352001c25e92f1094e060c1ad893f134200ac4ca899f0cea09f4183912090a724fcaa4896e8a670e3c715444f800e1634429853302b20574471844f26dd20c65018830953b14cc42e8a6f01152a0678e8a811a190526109814895371c0c81f4a9796d2)) (q (ReplayFast.packedGroup 6 0x40443a54919800e1de2487d40f1e29225628f850f22a50846108802a85fb26c417e83050612270241fc3fd0c690ade72b82b705663a4a1adc35514bd045e00885812932135c4668185000e4dc460188950ef24cfc487835b022e411c815914502221cfc3ab90f518ce20fa08bc8cd0b02526444a933f121e045c0ac93ac921f2b84334411780224dc422a8b290b5e324444a88cd267e1c44003877918061bc40c2835b049e1d9c8f28117121e147c48c860700b6462481c8ac311c61d5c4c581b91311262e5808aef15fe126458749899a062ac413f8a4a9233147c38c87110c1a1d540ac88e2921f004426b81850fbe319c30283f92072238c3ab8270822f16bc003877909ae473408b8c6705e5045e00880070ef206140868117022240e447187550eae26640cb48959b721bc48279371180616040c2890f06b6411c815870502221cd444a89032759225600884d70ece17ec942855f1129243e45f802a92131de46dc490398022f1c15c8b9a91fb17b442548eb91d6300247dc779178523e647c8bab17fe0abc5f348f991f246fc5e048f985420aec5f748f591d2523ca9648f1919a001c3bc8bc32a5a1c7c27593ad11db30045e382a117e923ae5e382bb183d238675382bb2009237e72d8f2305763d7a466c3b7119921c64388dbe915722ac5bf48dd8a861cca46cc8d91a5e0abc69048d985420aec69348cd862e00ac466919d11ab19144d348d18ade0bbc2c8869e919b05743a548c3978e2e4411d8be4917f52644fe86690c8a2c7a455c2291749227e8dd8b7a913733f48f288b905420a8c4404897876a0c7226ccdc109b2076462f48958886238c9128bc717223074127803317b202bc5f2488f802248a453b435f80560d7c774488b8022170c0c2952d275621fa443cb81174208ec5e7488387822bac15e8ba69103368c1148cc68b8f004456386690b8e18fc938487f8b864dc437a48758a6e4dc453184f090e72fe415c8b9890cf4acc66a45b797ba2e22124c5b704923d6411d85b6905b0aec1628dec8def24145df8b7e8cd74fe44e74639976a2edc2b745cd9b6a090c66a45cb847634b22e2c56f0bf2144c5ea84fe8b732e8c47c8b7c847b08f411d82491eb20abc786423d8b6e33bc157823d1a1516de6a9823d1a39161676688f11e0e426c69782af19c502e605c93970b0a126c4c54585a72e26221e1c18502ba053455743c195823bbc72c422d807a4f1a0c2c185045a237a129c25300550d2e2978307219506161e0834d0b9a0f0c33588d10696221c2db8185113616e42c28c6305f6041486483a5196a14b43fc87730a9223b48738919290a16743a088f72796124c47e45b98296068c0d2836106da3bb448c4185869606122dbc15d07810d2e18383c30cd623441e0834d0b9a0d2c44d9519118651d47788918869719ac46883c1069a0f0c0d081a5069642444618383022a1c1417b458587820d341e185cb0b72069437a89030c722a2a1e0c5cb0b7206942c283c111a216dc44d9263110e03e437a8cfa8b6f161446883c101d217341a785b71186318c38285c5022a221ca538919060e0d8454f45b7869e06840d282fb05163dcc7628e5f1ec21dac39389191ede15440e88887063622aa1e0c1a5078a0f022c2c5b7298a1ce42ac94a50b0a00ac1aa92530702230a2c2c58528cd16de2db89188c730be486645cd8cd60f0c468814b0dee226c416863912321dcc1b683a5060e0bec2e646398346069431c482d8b8e16e41a683550056080433392b48def05fc437466b878619ac37b8185910e061443746f7869e14bc18383251186171408a838d1232529c39d83670ded19ae44d926306ca221c75b8c628b9b318c443434b834606941a589188b8b1c340d081a50722045417b45b78e8253121e0c1a50782375a0b5c34f02d50f0e1e1890888d716fc235458582ba0df21e2d3fd0e3a08ca1e1c00706f90f060d2829f853e219a1bec1a327fe2e5a116c22d06fa0eb418b81a303420f04416827087830c5c01581a304550df618b802b0346269a116c3170056171c0d185b9045a19a43bb83170056068c113428da74a00aa12cc7f722021fcc8619051229246c489841e58022068c930410998d63b3c0f28e2c80cb4bec86c4023820a0da4293858480330d6c0154011803223842e6801110e6008c31589bd091e01941e183c5091a19cc1be91a504b20f0446e85c50b6e05fc0c4815902c205740848df328ce0cd4335425990e60f0446e85c50b6e199c12c41098212220445f828d110621d443f88eb11150a36084828d112e2334487836d28850a368b8881d20a2430c146888f28f2227a146c28d21c62352440c01910e60f0408488d911ea220447d828d1129096612c801910e60f0408488dd0b9a00ac1be938b0ef23d6c7ed823f1aa9273e18b89cf005523768e88872851b14bc1b68cb9216621943a78673244e445c24780b311ba0a327b2c57d29e5153e077854e8953099412b401f909e065a00cc3170022008c00f801909523dec9ac83591ec93dee18b822b005512a618b85c50b6e19bc2548668939f0edc4e7466b805619ac1154f65848200aa7abce491cb20ac46d24f5199ba1672254c06509521a44913425784ae08b4015432586c60a2c1d287f30ff21fac87383250b353d3e0ad87ae95770c4c55d4f498626532a7a3c5810b0e) (q (ReplayFast.packedGroup 6 0x2c8c393860d2a22147c07a8f66874308341d086550cef0db457346558a5a272a1d0c3970b4a1fa41d0452d869a14bc080830724d50e863b581bb072e001c54889bf07423b9454743a1830a1c0486a873d10861cfc2ac80070a6e34148f689cf0cee0c740dc85ab1e8e487c1f883f50db6093c29684ca83773af41d081bb00320bec082836905920d34a8c90c9074a13e43f987e505a24ac40c4896e8a5b34ec0ff43a185f604141b48cb303760064106c00715bd06ee1d08189069a0834a8c820d05f60da41a6852d219a06ea296c34d05f6083477889e683771a1c4ef852d072e052c164858103761dac2c341bb872e0e8410682fb020a0da41648185069a279465a83a50a921fe40dd90e7118219542ce4687841a0d34a8c45878a6e06142c88e8b23ce44cc34385868a5b0e5c2d243a1872e24bc745820d06d214b41d087f921ce0d343db85490b4a1674100898f248e12844cf492f841a14b41b483a10ee62682296c20d04fa14b4497834d05f604141b49519196624848a689e4925f0bec1a695191de224ba296d00704f20d3410682fb21923bc4296895313ee261a803c27d133e0e5c7ff4ff78a6e161c8304f3999fa0f0415882af1b4908367fb8369072e001c5ae85a50712401c5ad827d202e09541068f38a02f001c8038b5b04fa0da41d09129072e001c7fb8b5d0b4a0e2445a899b202e06244f05017830a001c4b48b53172214dc46090612a622cca803c3971fee001c5ae8fff9d16491a7fcc76b20453f967f2839504ed3fde37e82fb28a53f96139832b04ed3f7e322866e9fb7150c9a94fc9830a093ca6d8a769f8f1a345bf92d29f6714bc8bc4fad81ce00926f8d29d052916be07d85ae97fb126c7234a179be2285c3588bfc9f3f2ed43ef4f978c1a173a6abc00716212ebe6948cd90562355a50cc2130149162e71f8ceb0452394a0ddc9d1138a44144ec40bd9f3e001c1a68189031e05747cb80bd16ba27845888a3906da0c1c08092630b1642ec1d28adf16a61bf43f9951110ae2ab482886f107024bfc05989cc817b063c0c48185017a2c6450d89d116064284100852f16162afc46084fd15e6207482640bd82c2063c0c48185069a28644d68a41146642445008baf0032428451b88c1144e125c97b88290ff602f49d789f30e0a14dc18981ba975f0d342d28a110cc60d9c67f94dd146e125c5d78a269433063c0c4834d040216943318a1906da1dcc1d2830713ba272c84486b90ae6125c4ef8baf13b13e5e003834d16862d1c7cb8a2c9f3f001c1a692db02fe2d0c5a38a2d0312063c7cbc9db15f60c1c7784f7b8a6e4eb27b7c7df22bd3dae1aa81949a4b417440192ac8447088c849488f844634922e3c2230b8d00ae447802a86bf088c1af48bf844622fa0a4c14900552a8e1118aa29807300c015480b901600aa277c4ef00553216642802a9ec34a9c015437986f200aa18bc31700553d668d0802a941f088c50747078e0e00aa530ca6100552c6e1118b1a841b088c10641f9844607e27a3d24500553c8e111936897ab2f5401547678ece00aa78ac223270505460a8802a9e0f493401541d383a600aa777c22322dd3bb6868802a9dd7088c8b1434384460d0a767c2232a853b1611190ea922b088c48a4b7184462dc2092c22302493afe111940094eb088c53a4a7794ee00aa2cfc59f00553ade11195609057088c4154e8b8446437a72fc2231f2d1ffe3ff802a9caf4f440154e2da94200aa715c22323391aee35d802a9be7519c0154deda95e00aa538c22314e1229e453802a958f2b1c0154bad975a00aa6e0c2231d1536fe11190588cbb1974015424f849e00aa10ac2150055084e109802a84330864015465b8cb600aa331c663005519be111866e8443088c11046658cca00aa330c66100550946128802a8cd3088c3344d55a0ce3dac0154d5386fe2e82696c52b01de1eaa691cae120c134862c0838f0a6e4db483085f116461bc45ff4d0ba8c200aa1d0c3550741340e7a58dcb058a394a67dcbb50e6531ae18b8c6b005533be32585ce98d7219c6dd4c638e0a214417a4c5f8d0a232a008c0111e8d2aee0088aba98530044775462180221882601c011236913be00884ee86bb00441ae4c0180224f3a5ffc01118512fe6008913c969b00445a648cb8022232a007c011001d1c1e008870694c300445304a0d802228322d5c0110b5528760088a1c8ebf00443af44a5802212925f7c01125012f9e00892d883f300440fc40ad802202b235bc0110d6d19fe008867e97bb00449384bd980224f5a4e6c011139906ee00881ba97ab004480b476780221d9a238c01108e12cc60088b30979f00449e24bc1802249ba5dac01121fd2eae0088ebe962700445894ba78022434a5d0c0111c552c8e0088b2294ef004453b4b97802248ea5c8c01121b5043e008810e97130044aa54b81802244b25bfc01129c92dee008951482a700440a94b0580222c1258fc01129112c3e008950a960300448874aeb802245b2570c01127552b1e00893a690a300444284a9f8022478a531c011246501ae008806a81ef004407b45878022161a421c011108527f60089114939f004487a49c1802241924dec011207110c60088430829f00440a745cf8022173a012c011004926c669189b103ce07a464c49b1a25e39fa124c24925c526665b9824a9313) (ReplayFast.packedGroup 6 0x15fc21e4397872e267a21ec6f121de3d3c8744397862e05fc1b8cb15011a28f2178c317000e199405c817f06e2023451e8a2905e10dc60038371072e0bc6178849506210e5e8d7849b15e90dc65ad91af15f10556347869d000e055433285ed0bce278c1b841558d1e1a7418b8155162a001c588849b1605055618b869d0d1e06145ec8209174209b405b848f000e023451e839713fe0bec0dd815501b6020c042831c872f126c5194209800e262c046820916b6289424b8a308413001c10483110932288a104c4a3093628820aac68f0d3a18fc1278185000e34c477c809902aa174433285ef06e23e8c1fe820882ab39fc01980b7174216a40aa826d1da236243e4879721490c460038a2f011a2bfa178c0071456023457b41bb800e24ec046897682830cb477541239c5e36841588e2081e33bcc2df8dc4816b30f4626408d811a02d40dd926302822712046c0b5011a498c091408d811a062407880b5069a0a249c089a081e30e5c05a831f0b4a0234078815d062a1c1408682f1030a0d34464831105e62a2c12d81c104a6198c53b86f119ba4224a0187b081db0b1c18a810d01d903c60c4815d02c20b1c18a85a5021a001c3bc80eda55a439421e8db8811b02d418f8397058e0c542a187050b4a04341788365030a001c1a6859115a241cc1c788c910d60bd45b080ed037e23cc00680f1052605840c4808d082a348460183ef19ba02e43d88dfd05723a3a091c92d016a0c7c27c812305e2050c1b2834d13ce1fa44f2852d13b6549427789dd13be126c866926905f20c1407f8c688a5b0bc405a834d0aea12843d8859d05f20c1440e94bf137513be29b858109ae1fa44f2838f0b220614277952510ae19544ec89dd163e50ec44886f10ce62074877880f129e241227cc12305e202d40b38185069a1d2484486b91de215cc2ba9381054a277c4ed80bd09de2a144f242f1816a498c00382f113c1129e3b58fc6887b40ac0068015131a17a440186e50a860614425924b022e3e9c12988a5042a2a7a1d0c6cb12310bc600387b881db2d842a1902b053603b497742c7862a04347ed419fa4c627820b4c007133504fe16e8272824702d41cb831f0b4902d605a8123027e006418a810d0e0a0bc40b48315117105a60b4819f000e0c14536419f824604fc05a819f00320434382831505e2057444d88b906520e74541420daa5e0bca0cfc13f02460e5c05a819f28ea1c14086831505e20d344368019031222e4182934712a5067e08680070e0a0c540cf87790702129c99493d301f20624a4280b9099e4c0a0cfc10d062a150c382838505ea22dca328c370e821644178801927b232a40cf88470c4e409c48a822a833f2f6c5d1815d05721e220b4c123027e49d405a41238376048c4b241418312259209fc96f0247062405a40ed91ba16d468440b58376083407680b515560d34091813f060e3bc429780b500322d6461b870d0ed632a45ab8b4b2a0e511209fc9df016b048c0dd8ee5138a048c00c901510521fec34380b51dca06144f389bb28ca30dc386869506262aec38c922a816b405440e8ee503760db43a8927b0ce6271405a89ba8247001c5a98019000e278421e8007069a0404183896901de14ac88091390fee09f41d28b5b06da048a076c20d01da0db429683a102d2048e003947516b903b6106852d074205a4076800702d22782076c34d060e0e943f9905125fe02cc3fb91010fea1f8c80d813f028204040dd80070a6e51d4485890716ba00642c08933111a096433984f90df203a4076812321de011c37787830f0a067c16381a722fa29b2296c169087b06ec1d3c00715590e860b481bb000e2ab400c80070b02052c1cb853702ba43bc1d08779117e26a21d0c185172251920b4c3a10a5a0d841a683071de204040dd8185074e00640b48b5f288a26843fc90e72776224434b8b4682d30d341d083071de206ec080852d06c20e9c55987050a6e16040c287b702ba4dc487781690be20cc421881c1110a186c4d54169869a0e841838ef1037604042968361074e14dc2c0814b02ce0e5c0c2800726e243bc2f886ef0de205a45a8858f11c6065c21e80c30d12173a0b4c34d060e3bc40dd8ab30a5a0d844d0810102ce02f44e685752776124c0598c57103a085c0309051101e2cdc0b4862d16911ede29b8581030a05749b890ef0be21bc434243a78e823fe43808591060e14bc26b8185069a22d400c814b0b02191c1d38ab10e162e4455d8ff714e229221d3c5810b220c1c2978185069a09f489c80e90d323fda1d0c581074e279c0dd89c5072e06141d089e50f6e1fe4873889113b2470c3869465172240723dbc01909ae16440a5858103762714a3286470e1a061434389bb17222aea1d3c1bb069a0db47788773074e0be418289c51376006413e951d13c91a1e1a68b248b0f41e42f7866e874316040a580190ed651d42c3420d8742083434387b7139606ec0c2834d060e14b4778836115ce2b8c5498acd0aea4eec665882901d21fec68885371a4229548308111062640ac87c47b7841a272c7728ada8d0f272c10683a115c614b41b0834d060e3bc47728101072e16940dd8185000e2b9c5498adb12de1644460952515922b0c56a86550a6e1e3410b943b0b5e29540598b91158e1efa32ac73f0e7a1c340c2885721b22fe45d0835d0382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72431783eb09de06e40fa8a7709b647fc2b786f10e3a1104005809f07d209d43618d9b05063fd40178ffc89df09c413788ad09b612021f5c0cb062e093c045866102fa0c74317818517aa006432d86a10216008c1f58271081b1b043618ffd1aa23a9c41a8ede87d705f476193e9063a07d40db83eb04d61b04893946e87d73b0c3a385bd27d205740bf859d0b26061413a80b302ea0f0c02182cd0a160fac1fd840d20c213bc7a8881d101e168c4af89a0859b3e7c544853f28c5032e127838d0b3a0454330865b0116042c2c98023030a001c00c814502fe05840ae946f0196031422082cd1f9209c42de84db0e1215bc4e793e90b7e22a42a7853f099516fe05985930e5241840b78f5107d62074407898f28d619b22d1cb03230a2bea2a7c6db0e5622a2166c26b0cad022e127818501160b341c6811505ae09c42d186610d0a136c37581610a9d168e00382cd071a093c04582d704e209bc060865302e20314067863f00464f749f693070d3e17b400c8b61281605849e18534859b022c0858023049e0c5c00c82cc8b3b1a4491b42cdaa4e0be41448593069a411c14a905d052e27540b0800d0b864f7437586e9253a414c34880cf241651bc13984f506c206b466e859d103a20a43f287fb059a0e9454c408b8b26093c18b85a30032411c14a905d052e05140be817f02c2005400685bd0b864f74375929d0d22033c0b6931504e6022c0e3820507421d2a2d1c019071a0454435810b0b26008c0c2800716c205140bf816102ba51bc83c884f01660314220856f0dd60a6c3a385cf14ee0034a4385ef0bce4f7c26794911ea210ac40e880f131e19b498889848a9f09c413781711db914d67539005058a382a296cbc31f1e39b409984f9858a3792277cfe71d1e0abc7ba44919ca63d2c15d8f1888ef0abc1628ddc84db15bc31c8bed055e304a0ddc1450b26061413a817b04de05742878607002105562c085352759042e00380f182fe266a011c26d037611dc04685bf0046055427c81550cc6267a011c1bb02aa008c24780f1019e12244c740f1837611dc046815500461244078810b126d12460dd8477011a05543318936837711dc04681550046123c0dd8491205a24fa248c26d092605544ca426d82aa05a20ddc15508ee001c277808d0046093c18b81bb1302124400c8145132225b40b680cf04da09d40be838d125215444b144ef893a261223bc155062e25ea178c4ef12f1055623b808d02aa001c178447782aa0c46003831716210556011831702fe0554188849d0942124c2478477011a28949ed8a3088ef1274250848f235e4f6c578431182aa15d424e84930046093c18b8311160647ac579431182fe0d34046831106960d8413a80c30a590c460c488c682ab05fc0aa8663145a05543318317011a2bea0aac17f062e0dc42478023062e128c24d815501860c440468b028623126c23b415582fe0554581808d146505562449043164102ee4fe937a8047008c0aa8691062e153c18889190d36123c0c28655086e1d9c2c1845d0d0e1a4c05d40f1926a128c49e40bb862e0554348854f091e061434d8767086e160c22e868729da023426d831100462464233824f000e05640ae82ef0dce1bac3718bc3175e03c404c80010f2e1e8405d85a30b1e120c06786888d27136c2c1858f030a001c81783ef07ae03344de82ef0dce1bac3718bc324ce1a2609d81968d0f136c2c184370186209406d848702b2057401f850b05de47d437184f28cab1a4448c848f260e195457c8855299119560468a2d000e2464247817f10aa082a2a7c31702aa001c01180191622001c2a7817d109e0eba2a7c08d087b001c51c431182aa1a44011848f000e10f45ad849f08860c5c3488919260e001c18b831110aa2bba21ec1550d220c5c2508b15133e02340bf8a3c82ab0c5c0aa843d0a9e19542498b028cab2bec2a7c08d0a9e124c2dfc98f02fe28b22a7c08d0a5b265423bc17f146510f6003831716220c46003808d02d20bc60bf8a3884db001c51d817f13390556011863f0cc61a7c00383170ef209b40aa899e84db008c31f86630d3e001c18b87790cca093c178826d02ab05540bf820884db09b41b086070c0a17ec30185bd030a001c1a684ef06220e340be814529fa0e5c3ce86f50a7e1cbc44e82f9063a0e940ff87f700c244042a7899685e3008c31f8663049e2a5c1788317062205a424d866c872f135c29b85af0d6d0c4600384ef011a06ec24d893885e3198c12780230c7e2a5c34f8007062e1de4060820902ab180c349853f0f39008e339848f049e0614003834d062e164434e868f0d3205543ac875d0eaa0bc486c930709b60e5c296817f0412160c011831102b21ebc2b791a3086610f406d907d085202cc1f5847710261fec2d494e1162116a600389ef011a296a21ec53f010a01e403780d30b5209bc38e87190dca52749a84023862e1a7434781550eba1d543ac82f1260e061486c83970b2210f4296817f0412123c0c4849b0032136c12783170b7e036c13581590f5e10ac44a907d0e4e0bd45a58a3314d22a9c0118b028b7f14fc26d8185010a01e40378aeb0f5e468c01285a90e3a1c6437284272236147c5b682fd01ce113407489ed136e293c87b8a468b531bb42e480d31a0d14b60b484f989362652277c977093625d221ec4db0a6e) (ReplayFast.packedGroup 6 0x3dc018419da4aa375207bc07d0d9e1b0c330865b005e093c0c28007062e0f3c00c827504e6042c07b83c281db057403e80310d9e1b0c330865b005e06140038317059a23a4a0b801901da06244fe87610d121f5c4e740ed80fa00c4367815d005e0c5c0b88161031203b20b8c83128b904fe09b80d9032d042e09f827481ef02941ca40c7807a4dd468040a593fa2fbc3b040318046057401880a51e120ab46e540a58062008c0ae89af0062008c0ae807d018e1a841278033014a1f043de90630fba0a1405381e301323c0a052c6831226460a018c02302ba2ca403e80a5018e0064474865b0d42093c7328ceb1c7e2edc7298ea11b6200c438e86db0d1e4fa40ac8161090235b485290410f2e38a4834826917e20c8c74740c780461b2c75386cb004605740b840a58046067203ec023018e01f405280f70e4e1c8494940f780fa031c01183170216246407b8d511e9a3ff475385ed03c61a0c2ec93070f86400c40d908e8217008c063807d014a042c0cec15d00e5042e38e872325c103de48c929281971f8423140a580fa031c01180a480fb4f74063807d2a8e190432180cb033a056c4788591120a23d447c40cb819601f4085824f062e03dc13a827303ee0f0a07bc317019600bc1f540cb80fa551c32185e702164f7406380070312133c26992d7019a032420c80cb0e4e061407b888b0599032e0c280f7033901f6003807d01960c6c4fb8ad709a5032e08580c7005e008c1278317019610f42c084d702ba05649ef941720f510f618b824f004600bc063810b01964f74a96840d82ba0b32065c00712321c049bd80cb079e09d20ddc5731995032e48c859106c206ec17c871d0e52032c830858102b63dea065c0cb011a355c7a8881d20a21034450935729a1103604689d08197286c06589ac83774f740ae819c81970d34a6e843c80fb042c9f693dd018e093c18b807d04ea09cc06583c3033a06ec48c875b0b220e3c0e38b6d00b63dba1e1c2dd063906ee9ee88ed033a1cbc4aa816302b623a483d40cb8216093c03e827304ea031c01783170196150c0dd40cba7da061418b80cb0bda2f74872840c83774fb400389190eb616441c7824b0ac6062496b40cb87862f0a03ed3dd018e00bc18b815d07d6067418a8317018e4f740ae8007037600bc08583eb0a8206749f68023049e0614a4d82710896246438b859108c61f840658415025e01f4267852309ba3002231c9f3011a297a225c317000e06ec2a0802f25c2103600c839487d7001c1e7c0d7032d06766dc8a8b0e36045ca96410b800e042c06b865282ab1c3417b410ba60e17b42f7863f2a8e4fb4063802f049e001c0ce83eb0d3a132426783fd13c61d74137840d113214445b681c902b205840ae93c3006e02540858155191231046468c4d09be0f3a206c08526a10fae18b8919003209b2166c46b1cda13e47c7419da60e17b42f7863f2a8e4fb49ee80c7005e093c0c28007062e0b340cb801902b205840ae80d9006e010c38283eb0d3e13241c783fd256e226407381b1012a042c0aa84631881055601b81551b4e333420d8dde82ab05541628d2708363e120aacce11cd6399c73180a720be00e2085cc3d0216055415682b11c8a3aac6b8819d1cb1042e085840d1b4636946d98d59033b0c8c0f7819c881b0abc708841b19ad0fae31f869d08f624643a385f925f50b3698385ed000e0b3434e891911f60f0e296813308d50b360038189099d09b641883951fde3a541578f7883774e3426941798bf61804138415582aa3a4c1588e6082ab0b14a0d410b9bb636b41578dfe8197165c06a87e0818f00645b0802f0046093c0c28007062e031c9ee93ed0536502c0ac8161002a006c00681110216032c48c870517f2348494a93c30bce09c413a82d7036a409c46e931f0a7e065c06b8491050605540b6c1ef1ced05564dd89f314be299c535844b14c9032e9ee940b0216001c06582d7062a09bc1388197260e035c2f6853482170e3c16a891901971d2c2f6884b0a6e045a063c01927ba0a5a045c83100ff3fbc74a82c51c0101ce0398ea51cca0ac46d8407388ee3df41568e08805f042c2c98023049e06140038317011600bc9ee80cb02b245a40bc817d02fe057426984cf029a0554063816d2a5a2464545831d0c664ec4396852114f62ed403985ef004a01fc8eb417982fe05740dd839302f106eea3782750376143c28f8521260e510497d891902da265c4cf8995131e43844c24179923205ce75381719c160ab47bf40cb819e03149628023011600bc0608007099e02940b881790216164c1278317003205f40b0815d019609b4474856e81970f0c0608007019e133c06293dd0b261594320907b0e8e17bc2f68043019609c49e192928197030413581f5063a16fca1940a582ba2ca2017c02f0116008c0ae8b290d9e36e2017c6610cb6022c08585930046093c0c2834d062e0be4065802f06c20e4c1c3817702e605e40be817f02ba0c740a68bd507d615a49f480a5081a07d40db802500860b3428590611ea220a43fd83a512f5103601780cb02f20c5c0be831d0c5e1a84011824f08190fae18b831d0c5e1a84011824f07d61036206827287d70c5c18e82f9030a06e453b91ff0de20d344cb90cd12f500be06586610cb61a8404585930046093c0c283170b3a05140be8161063a)) (q (ReplayFast.packedGroup 6 0x20f4396408f87fa023a173cce1054a33ca14cce9b0806316a142c9cf0ed104d60e4844d0fc204d418e42759a024c0442c426f9db620d46a2426b83be3202134c18517a9022e222808b033104ee09d8930849f3d5c125c24b1b8e0abc6e9424b855a2ea2107c3f5041105e69a1900e82db396c6ea82c51ebd04ee0468946822f313c62182c5192d0346629807d22ae313a03ece7702da07a4725405596c223e201dcefd22e100c601a83d080572fd45e382af183d008e2cb8462800b0574002865d0cca198c0118317006224642c8802b0e4e1c6454581f700322d8402a818513fa1cf43ab835d052d00ae0c280050cca197418b8663006224644fe8591004600ac00c803b11d21c6c08b952d10961b8c594805582b203b201dc5831232164454581f70e662d84228850f00761d5c1c780f70add00ee5458b610b2200ec375807c807706145ff82968057061400286650cba0c5c3318031123227f4127871d0e5200ec1c7802b08ae11440688271095a0152068c2d7038243cc3b34055871e16440c282710eaa1a6434e93d50ade0b6429181452a6a027a015c317000a198c018803b062624641c7871d0e520614332865d13fa16442218023049e01cc16b82d9005e09bc2cb90d909b60a4c291846309062abc1fe83d7005500ee18b80050cc600c4394871d030a199432e891913fa16442218023049e01543aa90d90d321a749ea84db01ee1ebc076813b00760c7c068413b84d6092ca7e81f5036e010c215802501c6211a076c45721b9034601b859701da03442ec900f0f7641a409d82c51a9e3d2c2728f048277370c6698dcb013242a2076cceb1c7e394c74b809909ca41a4338403b862e00143318031123216440c2866500aa436426d87550e3a4f5407b87af0d3a1a64394865d13fa110c011824f052a27542c180150a4615bc1fd845107fa165c015c02b19d638fc7508ea51d2e02642ea863a805700ec0158e0280ab001418b866300621c7439481850cca197448c89fd0b22008c12780070e0e03b413882730eae0e4c04f813b02f20154039847d01aa4aa202ac58301ee511c177801b01a601520bcc18502761834291876713aa47fa09dc51109b618343b340ed800a0c5c331803112321c1c394871d030a199432e89fd0046001c076851109b615945b087670ed201cc0dc839304ce0f0c09f818908aa47844dc40ed800a0c5c331803112321c1c2c187290e3a0614332865d13fa1644076851f0c162db43b389cf03ea47fc3b480f704ce228c2b787af108e114421540ed800a0c5c33180310e521c740c286650cba24644fe85910a4627548798767037204ec44b40d19ff60b14702408ba522000202bcb29208e07da018c0050cba1994331824f030a00c422a845708a2015c04580cb0e9603442de84db0dd603b446880f7865e4a62076c2d7016e0b54a2c40d1800a00c422b84550cca0c5c127866300ae022c06584f50e9606143b3820f0c0e09bc34d85fb0c0e180c003879d0a7e134406080d5013d032e372924a8117114422b84550115027e0ff80ca80af0014018845108ae1154332805701170b34a0b88e924961b8c03ec1590add015e002803108a2115c22a824f062e01f42de84db0dd61b9437487610e9600bc045827104ea01fc02b949b03ea010c04f8a130add027e18b80191795022e04f859326f101f6002803108a2115c22a8665049e06143b3924b0e9600bc107829702f209c419783310c1217e43964031800a19743328023049e06149818ea7182e382c16282ad200a3dfc425913b0dca3e7c3b3820f0c0a182c13840058046061403e86610062001436086850d861b940ae853480570b147f94005800a00c4127802f0056006482e402f85ae0b54138402b806200ac375807d005e0c5c923808b013f0ca41ca408b806200ac372807d013e1b3c18b86eb248e00bc00c808a813f01f4018802b0dd6491c372802f00460c5c00c80f680570014018807d0cc200bc011824f030a0c5c53b820f02f222b413a8fc90386182c30481b92a4e0c7480882992506150c00d80e318ce15542c780d115a613c447e872d0d9e2edc5cc82c518290016018807d0cc20614002809f10961b94015853714ee1a145ea86cb01da200c823858103824f34a5540ed80fa00c404f802b0d9e06143308bd50dca1a1453b884b00460ca472b8fc90c16404414c80e30fbe21cc5db409f806201f401180ed0d9e1b040fb80e1013e0a6c80883291f91027e002824f00fa03b436080230d9e07dc01883171762006404f41f783ee36c475282bd1ce907de0fb8e09057637aa0fbc2b9058a3ea207bc831072a3f9c6fe82c51d1d027e9a2818501c200f404f802481db0014018807d0046093c0c2874b11d603b4070803d0d864d1401280192816027e37584db20ba241404f827505ce09ca05dc18501750016018807d0046001436686cb005603b64708faa805719840c2884b0dca14dc015400580620a2403e8661005e008c0c2820501da1b3c360800517aa03dc474884b0dca1c6c53b81f71006411c8159371038200349e6918a83ef01f40c28a7700620ca472b8fc925062db40e19011053210bc07184f10aaa507207bc317092205b423140ed806203b403e40bb8d1e27f405d94390d021d82076c661030a2f5439a872f0a6e212a018c07d00621b3c0ae8db901da) (ReplayFast.packedGroup 6 0x4bec0c885910faa029434a942503fe24748d34257800e0eb4128876d0a7a1c040c2873514c6095c1318a0d0c02187c0c6819101221db426c819112a1095e0c28a630a7a1c043b68735160a095a1f2caf3069e2b221edc34f139501963b686150a7a061426d870100c90eb63b6853d0e024bec1b985c685cf0b9c4c9823f048a2e8a12bc2630d2906ae0d588bd030a0dcc3b687010a7a001c2c883ad07b6187c3148313172e2f7412b8a9f2296136c87982950e9a00541fd8263240a0f9212bc64b0c7e095a1f2d2e104ad0f6e0c680070eda22f41d683db2aca06aa1edcf71212e08da1d6c373117a189c30e81850eda2e5c5ee82630a7a40a4970800704ad0dce3b692f1030a2dec45e86b90a7a15f4a1a8191031a1c04923868f286e559439e873f0daa4beca9680a50af207fa0c0c567123a26f208fc373125a047c1ac897b023e0eb40c0816900320d3418383db132e213413c903312a10f6e1d6811f02d206040ae814b022a533c88e80b30706164c00c8185069a19b45d583db130a125c72392f7275e20744a8880f08e606d4985867304e210cc19a88e28303060449f43ad823e0d644b2897b02d20dcc1a6909112590dce0c0818782fa24fa0c0c11f06b202344bd411f869a047c4b7818102864e544b241818302047c4b24181927e25bc0c08551125a061c2d2418182fa0c5c4b785511d12248a08fc96f0302023449f818106ce1cec0b4811f132e33fc187c17d1259047e08f8169069a16042d28005061e05f449694dd0696123c2ba898f192245745e4430f81d203e41f2892c830325ec08fc16912de060449f9083061e05a40c0893f06e60c5c0c2818b0a6e24b4297908902020eb4a668fb30aea2544247898f28da047ca9543ad8612069c73883ad1cfd0f961a693bc86ef0c242a5422f96f22e3c1588b8682c708bc1d98163045e0d6418b86450cde3bbc23684ac85cf1e2c4c9422f845e058c3228317111e095433785ed28ae0ddc417400f89ae0c5c767800f292908be18b83b91c71058e5cf8317045e0f040b1815d05ce0b1443842e7862e1e746d1422f862e1e5c447865307ca056c47a4163862e058c114822f111e0d641e082e719fa502c3ce8da485cf0c5c0b182290512057479c4163845e0c5c3cb888f06b22df43cf816302b6502c83c865307660b9a3cfccdf062e0f946638ac10f3b0af41d988b8845f0c5c4478359045e08943ce83e50f120b1468e479d97061e5c0b1815b281641e467e8653055e34723cbc887115608bc1128b8487cb0c5c447952d0b02194c2f683590cd6492c1d98a7b1136490c14d800d07c90b9e17388d919c51e365e28bc70add1e2e5c1823916f91e163c2944f048a08fc72547859a1a34ac11c8ce28f073ca41228e528ec320bc07088da8ebf08e4674475b8e1e540c3064751872a20c482e82fd23011d36395852305b22752167c1c30c1907c60f882ce876b0ed45cf437786ee236a017c6c1005d0ed63a683b50eee23323a6c3b704ad0fde070802481bf137406f87ae819b0fdc06684868e0f191433446f99cbe15ba376cb610a450e661cc8f3488470dac1d487f30ff2430c8738423218117062e084308dd322c496282568dcf0c2c40b46b98ed61c042be853d23322dec39a469f8606444a2d0c5811be514769e585690ed61a3436984850a3a168234bc4c721691a563b691e68aa715d4a82407582020db41d480750fe61fdc2a990c3220255443a645798af22a72045c23b01151a4e5dc8adc85db0bb46314687830a33ea2d9c5b310fd1a062b18bd28c0f006c42245c18b82181a0dec61f037919c60d180b68bab2c6c18b44e58dd617520a4c1a309c9032606481488caf08ac12946559c560012329c82b0009190e1c094a508620d1455482910b9d06960d286e50b9d18ee0d08bee8c73061459345a18ebe2f9a2c4c3811399153628c8b308a9712643c64505a8c608da259c39b1e9909063da92fe81d709043ba857d0ffa06440c18469127e261408085311eca03ac4ca896507da12cc2a6854b068d12ce2c486fd0a0a48b2234c191096509060c8818d125a20347b282410eea06342be87fd032202444a8810106da1dd42be87fd03220c2c23483a90c721fda234c775032215f43fe836d0c764bfc18581010b1a26142988067102e2dd464c87a70f5a483c8d6880908d232ec89b85a103ae31b4aa989648c770c2c08087b30c73440440b8984848306444ca4237848208da304c21104e5181e2de85b11021153e2a78c7c8c07086c01245f98cc6117a2eac33f292916fe2bc919883cb01340f245a3a34e05922cec2391d31153e11c8c548a8308e474b45358bce19ba296c09d03460794428921089f3265c3d4899a89eb2ac417f89e489e31434a7f44ef81de24b2272c5fb19dd0c961a7832488f711ec32444c9866a397a223c44700021e6c3cf88370f161e92173c8d905cd12b646d849182ba2a2a23ecc0b181a148a150cbb317d60a845fb44779c3e3e82235cc2b1bd1112e379921e87d70fac35686b320190fae80086a720050f461e883eb1e3a3c341518dce87d70fac21e82a31ba21a8c6e6443d9e361a8c78f43eb9e1e1a8c78543d187a21a9c3588e0f1f060a8c7d743d19f6a0f441518e0d0d5638521e8cf810d563e220dec31303790d7608a89d4865f1bac3a3426f9d2a09bc7f543238e5e))) (q (q (ReplayFast.packedGroup 6 0x9c24840a7839e3252035cb61049201aca0586eb120a16e415d85b680d7172c2a282bd0b9a3692013c3b7004d00c62f59098804f009c035801903be038c5b080050ed61c9c38a87250b221c6409580ab00620a5c37580a7072600645b082970b6a4a140028007032e045c32b81fb04c218d420980da822f096c12940318e32009c2c8876b00d600645b081df01c602ac002812b02ba1c9494287270e2a0614003813d0e7a1d5c39f8b05139e4f9454f85eb108e195c501801f0186118c1498117047a07846138e791b5239cc73e8d690892025c018413d804e077ca1d40e381c627541748c8b08e902ae3928715123a0574ab892fd02c200143938007250a148c42483fb0652036405581f6825705745b087270e4a1c6409582c713aa04f2095c72702ba05840c495710e4a001c97e812b10920ca6a7884d3077d077e035801916c20014013876b0e4e1c543928591000e17ec3ae875502ba05840ac865703be10a4132825f0d3a4f0c194819728320a544ea8b1d109204f2194c7270e2a0ca49f282ed0b6a0e4406c91b6872307ec910863486532d8438a8725052a275400a852307f62124910429386120c144e841df96c205141ae852328de058424184810826107422f406b804e16941968329116a0a1c32b40278742009c1968656804f0e442d2815d042a001c3bc862f0e4e1c642c5811f004e06243a84027823e0e842c580070ef2169438c87250e2a1c9c31786d10d8a188c31681df042607dcab881850c36173c144829300d617740139035006e176c2ef83cc804f07dc0c28b0f01b6009c12e85df079a388c33c8e4a8bbf0d341848305138e274c9c089a48bbb16a4534849714c901ae0c2806b058d077e0fb95710b4a1ffc1f0811f015700dc06185db079a0aec15c8dd31aba385c66b81df01550f362ee8fb71a5e3ee42ef83cc8bbb178c162882d1bde0f3466745db806e17742f08ce31cf639e42ed83cc8bbb33cc7598eaf1d3a17741e645e1806e0af46638daf1b6a36dc2f083cc8b970b14433458b82fe047a1c8c3a10cad02d605a8c3d191a0b1462042438722090a214d04904a50efe10581f68657117c214851707de4a6a174c2e913a9029e3b484752ad500a601480a6845708ac8f242a3a23a2dba121c11502a908f66868d771e42372478b8f1d089200c2112c2d52665050604694dd134500ee2b9852700762742054c0a9044a0cac0a0815d047a08ae2e593090a8a3eec12182a319a9050611280a9000e039437284d90cd60edc1159057065a05046df8eef0b0619c40c784610dea13945b492ca865702a419584d9076602a419583bf09b31694196822a877f0cac11280a90cd60edc37280e5045605740b0835902822a0463587b51dde19c415c8ba509b10cae11280a902ba479411ec71d13510896054823d044a1694115815d065a093a112c23d01520ecc766822b02ba089211ec15d015204941158225865a46e42d24125849208f47dd82b10b9902a605483b3119902a612a84430b4a052c0ae81610f6e1ee409283c10cfa29d478a85d10bde4f7c117833101da0894681832b19be39547198e5101320ffc054432b858a1e22112c15d065608ec11282c519910cae0ae80370b160cac6638ce919da137c1ff83bf0d6a1b7c584883904f2185a195c2291b46390471e84df0d6a10941ff89971ac62cb4069842a845f0f041278cfd055e0ac444041258b4a052c0b087b702ba0cb41278125172608ec11741258b4a05740a581610f6e1f0c1968a8b0e520cac00387bf116a099432286690bde093c76283350f72095407682ef00e6468c0d8817f2352049428f9223131609f44cf41b1830a001c104842b084e04dc28f819701ce01e40d847c3865a0b323dfc0070ef20b323dcc5a5000e16443cb8779065a505a3dbc2550f6a17b432a8f150c8a1e5a387c58d032d0d7e387860d0a3e3d9a051c7b7063605740c280650e261c7484087b906be2a8c11b86a51b82087c2f68e2b0dc6028c3378c5f032d1ee60ae8b9f0e421c740ae81850d4a085410986e3046e17b4a968ba10faa273c570825b07f216aa3dbc71d02ba0614099831d016e17b411b46f790a20552352c71d2046098c8f345b98b721bda1f5c3eb1eb63d743528f4c8f6b158c27f88e929d1132645984c904ca03b436d47ad90a20bda33ec67d150e08941148b7c8f4f00140b185a515160cb444188b888db11b475f832d15151e963908bcc8f43150c18d8d8686ef2bf41bb8aec8f3f19043a3479d830a1bc43798f9f07f2173a3c5c00326351e0e3c18e93055639823c1c2c1054e3dda3bdc77b18a231741558c4c8ef71dec64682c1190d1dee15382af19491db6272856e8ec31e0c68a474da452173a35cc0071211047e08f89a08d2b252424e894c8c9715f486b46378ed63dc2314cc01252d189e1c493f28c2b019c496450d8a1a142c8ac45f58ec232722e3c35112dd15e61aa83528a97363c7ec877b1db113666df8a1e88e714849a94433865a16921d6c5730fcd0dce29b93930e5a18dc3974341830a2ed418a8322853f0a7c6eb41ab98f206ac687406580ca001c11b42579c623d747ad85f51ea906ae7968f2b1af20d0479340a5923e2482032c18d04ae01943b6853d0e024bec0c29565174101963b6853d06e606140d58065000e0eb412892e12052095c39086450e02) (ReplayFast.packedGroup 6 0x58c18b8011001e0cfc72f86eb28160072007c317004e00bc0b18583002202d4007845305ce442205ac01101c20ee4417400f862e009c0178645001e058c2c1818b00220ee40c781650f0a02bc07e8d17007a07c45c58950801f009c0b183b51f7e0c5c017864502c615fc26b801108a611545c6856f067e1bac0078b70815f209c762402f8ada15842b3855b067a3b3a013c23700230edc00880af143602bc186802f004e02d44ab8d570402032c66e89d1161603bc22d8cca81970044003830d016a05740578027005e05846ab8201032e4db4ab885f10e3a4a9205ac0af000e2c44057830d005e009c05a8957149902f63789570816b02bc186802f004e02d44e88b0b037603bc2b982f908b6530c62240b58ed6169400280af02ba061401395710e3a2e4405a8b14815f02341868011000e00bc013834d147226b4057801901521dac520909112ae2802057c08d00220c344d68307000e28e40cb802f004e0d342d28a11000a0a8450083130e0a02bc51e876b148229fca548575146e02f437780aa815f02341838007147228441508a011f4a03648bd40ab8a6e311a039c6f10de62b8410c85ce805f0574017405f8526118a017c02f0ed6001c02f8073000a094c1098011061a009c0cb815902c202ac05780db06e200bc18680271f4a285c17e875d122e097c9e191b705d902be132825d142e113405740ab861a004402f8073000a094c01380aa816b0f4482380e31a4102be4f8808d14b902ae003819701b20dc404f846304be0a4c7da807d087a1ac4649405f80e600141298215042600bc008830d004e001c38e88972aca1dac1b8819702c2017c3aa8a1701b2027c23182d7049e07dc05a86b10d4e0784754405f8b22061423a94730d32097c132809f01b6008c104805f00f200942e483d52539027e06c809e80e700bc7ff80a8805f004418680070ef202ac2d2802f02ba065c0578a8b0456226c377821b00e611b2057c5a502c2052c19684d90662032c45c867d07821e5c36080f10f4e0af415d8db7006e110c6d28cc7015e368a017c011005e118a039c443017900be186815d112e1c7405585a5000e1de4039824f065a00bc26c4073861a00440ae8007032e225c38e80ab0ef201cc5e882d7024a08bc367825d01b501ce055830d0e3a001c394801102ba41840cb85a5112e21a41c08779004e018409f80d30b1201cc53c812280e716c417c8279061a355c008816102ba001c0cb81a70b4a21a40c2834d035a0b5c5c98b9504f6049411780730ca21b045e085ef040e0ccc66e9427099a166c40f88210fb21f3c12681f3084a3a746d782b11cc502ae08f80ab061a00440ae8019004e001c3bc8005030a0d342d481df01a255c437986f10d0a1b5c52f848f028102ae0028253042a05840ae81590032009c0038779064a061405584d72ae21c7437986f127d22fec342856f101622c2068c9f3011a26d452c8113037502ae002825304260c340b0815d02b200640038779004e02ac24786d70d16099412f80db089a2f3438e88970e2e1ca40918b6105b203442918649271e167a091c24f047a048c0eb813c81a32d843b640ab800a094c0038779061a009c14980ab0dae097c2cb40ab800a094c10a830d002205840ae81590032001c3bc802701ae036426084c70d921f84458825b01a20e5c02188a7063a0a54055439796e6481c1f085b5281a544c2b7892b049d03460138b730fc20c3494e93e9065e034407382e3112d092e16a94a2847b092c0f181cb0479032e2d2814b0f2e195c33e85ed02ba058444d8eb701e2032a0ddc0ef011a06ec6ab435d8dda0bda194c6a310090bc629793fa85df03d4ab8427b9ab2359c1588d708417144426d8f9682eb05fc496411393a20c2452f40f18f5e161a05cc00504a500462c5876b02fe05d400387790e02164c1868185004e0d340a283290b4a00140b080930226123c008850f0a2a147c0bb80f10ade02e4177845f08760bc433f839707ae2274561899713ae03bc9c289648173123c05c820b1682109c01f90ac8227044c003877902ea057419485a5028a0c34013839328de0d741e583930e0209ec0028185000e1c7412980730426133c268867f07ae4f021e5c50f07264064380827b000a0614003873304a62ca40fe8213042a097c26886e10c41044e003877902ea024c0ae8161065216940a2830d004e225c1c9946f02260d741c990190e0209ec002800714c20f3491c85690796133c59443cd96ce11344a843bf93ca2d6ca6e8b1482eb05d400840f1891e001c3bc85690eaa3a2c242800511ce02e2008c01102fe03c44bd4057a1422c2a008c0070ef20ca42d28005028a1c042c98185004e160429b87df02fe0e4c0ae906100221c7437987690ad2273c1fa860b25961d6c23080b900ad004629b8605002103c600380f106520c341a6817f074224b4183884d132d0e86496839120662a521c8c30712ca0a844b7432981520062192c69125e90c365f1808d02fa062449f42e999264c8462742a18a5e0c92124cabd0aa22c5a11ecdbd1d8e0ac477041f783ee08f47c582ad1c2d08f616282af1bc107de7578db5056239a20efca45011a073e4fa89e8827b3aac6d982b11ccd04ae18685490fdd045e2c8859317960e5415040bb8032009c14b85b50b8602ea055c831072a11aa013c7190e4e)) (q (ReplayFast.packedGroup 6 0x5341c6846300aa0c5c00892e500bf017c91a8e7e829b015400280110daa06145bf831702ee0e5205dc055062e0bcc2c5839480d7004460f878d058a2e6a02ac15d00d60154008814d02c605a405d86451166210432988e9066a03b40ce8db902e608ec390806b00aa210419a88e91166191432987af00223a7c07691a30caa132475684251ae505a6107816380aa10ca0a6c011118501ae02a814d0b4901561d9806b02c6061400888cd0cbe354c02a806b06b2191427293e9092101560358163119a0d642c186450022496c02a88e91186028202ac06b06b2058c2c1864500220154461834282b7061400887c70a6e1d32035c3591b7e056c1d9806b0b09056e1d9815b06b236fc0089057208e3bbc37280e518d619c4a4a88190b6e0ae45df889e82b70574115414d80220cb4206409f8d0a2ed496685ce804700445e1874b065a417200cc14d00e20c5c0088db900460c741668721000a061495080190de62e440ad8be680330c5c0388007002236e4166819d004605340028721254200640cb82530d4a1b8c1098749063a07240ac872306e21bd412b85f10d3a097c04f81b102e500660388019062e05fc4bd83a102d10536011801100320c5c2c58170804700141298011033a05646dc82cd0e4201c400c8317000e0c4c10c8197045e053404f86dd00460dc435a86b3201105360088db9000a0c5c16e825f28b61b540a685a6845f00446dc800504a608bc16e825f1ee108be18b8071000e00446dc82cd0e46056410c8197062600141298721030a1fa442980b70426027c2f881b10045086600282190486162a107c0111a5233d41568cd8841b0044104c7311b7107ce0088db910961d2a0adc0110a6e1c0439683610e9207240028317030a001c1a68bd91722095c5ee83bf259a0fc4107414d802207cc1168f87055a3ab2054c185002201c44e185370b0200640ad80a9052e0e542c98209063a02e412d8213042a07fc42e810f02ba55c40a6879d004908260ad80a900320e542c980110a6e00140c287350e5e208c29086f31f3e085432b40a98a6e0044054415b8a6e00440ad80a98e0a1cb42c580a882b7004400282091fda3fac0ad86b11e75056e00c8071000e0d340ad8b5b09ea2794558824921220a8457242098032039e418817f01ce08244af896684132a64073c83102fe25ec1b5836312e102a60ad80190a6e01c40028011000e0d3407380a9039202c44188fed1fd63cec2e986b11a8a111c1df40a981ce00640388209208e0c7441880a88413160400889c301ce1bcc117815b003214dc038800509ae0614382815d02b2195ca4a88e30852193c2e782090c0a1a6c3248f9f0b5e2142104c1c10be6001c0cb860d06be09dc1f883f5001a243406b82090419039e11780190a6e00444e183950e0a1cd416a82df02ba1bcc29b8005030a056432b80e70676084c10a88e30b9e1e7434085af004908be0ad80190a6e004400285930a32306460d8be50e6a1ac42d38c1102ba0e5416a941682b700444e18005030a112c00280110daa1b7400c85810a6e270c26b81850e5a55c428c815b0c8e2c4c3a3885711c610a423d422da7323d6c35186b11eb9086608a82dd02f6097432b420d800a00447fe87872002400c1948ea683ef0b5416641f39c32386c3518e1283bf04bc29f822d2971069e79492bf1e5d063e2b4944a814308849f48dbf0141062e3ba80071c7105063728982827b0d54585413b8bda1c1a096c6e527ca411a07bc2b71d023f0c15d8f90810f20bc008874a8103004426b853706e62b149c3407b8a6e16b2038c0810022021c8f4810d062a4394382807b00e2150c163818925be108401f8bd70b320832043c07b0102021c823408181020c6418a813301ee00640be813d026e04b4002818900f61c8438980710a86094c352813b151104f6008817081ef0574040831900e2062407b807b017623a43908713062a001c0be81370d1204ee5b687e1027503de0089416817700444d440a9802211da040c01102ba36e203dc07b00220c6497786ff255a2624248407b82ba020403d80878032004419689a680f7004495685a5010e0a5c3758b6113aa16d42de85c30dfe0a5400d80711ed20d04054817d00f502a607b800500e2150c2c880bb0a4618d4018841708260584195408782ba020600882cc80f700449568395106209b4692807e80e3004418d815d0e96057400887a10636061403891df118a01ec4e78b3b03f501ee18d815d00e200442a1847323f20b1c8ef81070e6e062c35c407182fa00440038081010e01c428c858f23f213440c58209182d01c6008813d00e247e4054407182ba0c6c0c586ff002204f4038818500f626f404387a10b4a0504a9684d9045505065e7939e827b0c5c0438081063605740be8011000e050409e85190b1e47e426882092605050618d815d00221b946dc413d800a0574038818500f626f409e939d1dda009209ec019000a0574038818500f626f404380110f42150c14b829b02c21c1487291e904a614e458e8a9f0c9a2da2092cb0513c5048e81185590e0234145cb844e823f04cc992411393a2286c54c8b11203e2c62071cdbf0df103466738dbe81971b2c3609429178102d66c18d7b09be356a017d0151335003e18b8011001e2e7c11b86450eee38aa013c94d040224c2007c3b5004e) (q (ReplayFast.packedGroup 6 0x312c1228c24810300142f68b9f171a0b9c322866f004e02a404088fd0baa02dc19c800511fa54b4371906e816f001401380811c72001400783b1223102060028027173e19142f6866f05ce2e341be8583010102b60028e388103191471585ed010202841bf8ba6815300145cf86451c5617b4337802709da13ac71c80050d9e003c2ea845c81031914715876b0141009e0028b9f0c8a17b433785831c5638e436582e7171a0df43b587110142086c01380811781009e002814b0e3a1e1425e8b9f0b7a1b8c372864328ee0d1412d8bbd089a0bf40c48026813300143b08239047e33aa046c1850b9d02060408ae12a5902060e180ca80ff144c105407d8d864654265407b92fa2ba45218af680e31a544a54057927e25bc8c3896480ab0014883402b800a08da00ec005003900a62778996804700f403d4019960e2bf42498b3e802301f41744007813200a2002c0050022269c05c400580aa0844015808d000e001400c8a391402284417d82a100e10066002802b00320044003817d00460ebc5568adf25a20d8c8b340238056008c002817f0721008e0be8174800b00ac046801900460044003834d00fe00145ad8a3d15c605f408a946f13ca099418393e314fe2d7a002c019000a045402b4005805602340038a391422001451b8081148233fc038c07113590206386801900221d8c39e93e3005602340028a370102001c51c8055062e0d3412f815505ea0be4426827f119e118a002c02b011a2844002836701522902002c0070056023451c801900aa0014008834d1e763fb4359893f29ba06244d640a98b0200640c280110e1a34145d04081805602345088007147201fc008834d01fe043408889ad0a5e0c1c2cd8a7f104229048d5910119160484074808080ff00ac0468055030a001c03f850f022a28e42ba8573145a28dc2d7821310a101fe015808d0032008c02a8005030a0044003807f1472284451e85750ae628b451b80a914821c343b188e507ba02da054c5470a920154002820700220d341b38f3b1fda0c9c35387ed10be553203fc01900af51bc132801100324f8c2c5403b812e0562015c0ad007600640118055062e061400880a915322c5403f90231ee209944808a1b0056040402b88530dde049412f920105f20c4c23181bb06ed01fe02a8317004601c40548b1500762a640568019000a004403f815b04ca097c4e8801101760be438280e50e5a1bbc02b40e5869a143c278946f0512286c0dd8ab927022c3205dc70508c901fe0ae80a9002201fc3a585e903e501fe02a83170b160064008872110fa01fa054c01900aa0c5c07280a9017605fc4bd40bb81ce160429b8c7700e201540c28011042a09745da80bb2ae202f439093e5041102ee26b8055062e061407d80f5180218ac05d40e78b0214dc63b8055042a048c13b80e70291048e2c0853718ee061430085cf01cf057405e40e58b02006400887011ee234143ea403b807602b602a831080770b2400c8055062e00440158a05157e2c64968802b0236015418b80ad00462c54002801105163c4c7c686b3007502b601580ad00aa0c5c58540ad8032061400880ad05fe0b2400c8055062e004405480e71f421c840a640ad82462e447b8402b80e2015418b89d08033015418b8071015a274402a8317005602b45858055062e00640568a9905fe06ec50d8a0507262c62056c361005601c400c80ad074e27141a68307219a2aaa056c08d005601c400380ad01ca058456c8a350aa20e4c5aa416186c201c405680e5069a34b2072c00713c102b617d8361069a43341b0802b015a01c44ef40ad85f60d3415090cd15b50066015802300aa001418b801102ba02b400c81f30bd2098c1c6815b06e1006602a815d05aa0062056c01103ee1d2a015c02b04c60044a1991e70e7a0a5c0ae808180aa0062015c05500560e340ae80e52ae100ae0c28055042a160418b80a90a6e31dc5da802304b6098c130821309ae00447f2802b19621f1c2e785ff0102415c48182ea8103008c02a8317030a02b407d86b88057015418b80110e42089418982df005602020adc22d201640243538f5482b300cc0bc405f96fe1b52011c05f004605360ae957081771c3c318406b9b3e3d7c771804b0fb5008e0a687e90b16017c008814d0fd2008c02a8317017601ac112840c8177017c008814d00460b5c206406b802201c402a8005062e001c03586d9079e09da035c0bb0c36061402a82150c46173c26d805f029a1fa413286910d8e01c402a83170022001c0ae816102b2065c00c80db03a61394458806b0add02ee02f8011029a4dcc0118055000a0c5c00386d50dba097c05d414d80e2017c01186a100aa001418b80112a421b54950826304ca097c9bb946f016320c4137405f80460154002801102ba017c36a86dd01620396823801881631c8c389825f04c6015418b8011000e02c407282f7022a02ea072c0110e4602c412f826500aa0c5c00380e522d202ee231813f0fc1017e390802380aa0854011862302b605740f940238046015400280110daa099412f844d03fa015418b8463028a05ec8b4815d0a1e0832011c055000a0044131825b0daa18bc05d805f071a008a02fc05500e20c5c008846300be237a05dc055042a001400882630daa188c0c2861b0b9e2ed40388b7f0c5e096c18b86e50176) (ReplayFast.packedGroup 6 0x4fa0dcc1b903da24720dcc00f0cb607b40dc8f65027d06e6a9a81b883db003c2c6813e83734a749b341698c5e1b5432d8f4725f61b6c0c285811386173c04f83f90372147c28b83f103fe03648d3885d10e9028e31786d525f61cb436d805f030a15642b2855f0ada1b8c32085cf0e8e027c02d81b907e2028c1ee81fe8147003c4658191141e0f3c304405f801e1c043b5805f02d218bc3968735248e028c1a4417382be0d320b4c00f02e605a43f4831c82d305cc02f876b0e0206140f68b890e5a2e0434686230d7e05a45cb41ed82e61dac390868f26ca1b5439e952d01f20d220b9c18500be47b43478b7e82d318e419b865681c7003c17e831d02e5017e02f81ed04ce05a4032853716a6150c4f080ef00be14943b5870101c62b7ca3a91bd155a0d843d540e383da01940b485830a0e1dac29b8b530a862784077825702ae164418f80e283db07b40b4853f0a8614dc03282a50ce62d0c59989e116a620545a742a582d2017c29f85430a6e1dac032914729022d0c59989e116a60f2407782e907c6095a0f6c00f0a86142c0328185094e4f2c34685690c6e07b424641699d86017c29f85430a6e1494283876b0b22491c2ac856d0e821cf4071816884cf0d5420940e381c6104a0b4ccdd01ce166c40e881f20a218641338169145a2b3487189da81c7269c23280e282d333741a483f501d2502c17484d502d250f44bf82a50f61099e66e859b103a41444ef8a3721c62b6a073c34f15b6003c1f2834f08b62b3202fc76b2102003c29f85430a6e1dac032818500be0d4c03d807d094e003c4e88b1116162c0c077918f092e2bec260817a80fb003c4bd407b801e2bca02fc76b00be01f403d866301cd01ee007818500be01f428e853f00ca25cc252405f801e019429f8185094e104c02f86610cb6099c361807b0949099e00781850ed62e9c2a1850b26ca2dfc23f85ab0c760f0a02fc76b030a1a3c02f407d830a2dec29f850b0ed61c0403284a90cc2198ca0986c30cb62e9c4e785ab0ad2099c03e44a98ed64a82252c00f0a7e14dc1fa876b02f63fd41f284a507922bea252c00f161512460078feb1fc632bc20183e4890b052c2c081648907136c2de89990fc1120600782fc88f70db43b983a888ef003c18e41b1869e0c140d842b592ca224c4d0428f81d20aa415a82bf028e0d541a4819102fe062423a8df30ae211dc4ef89ad13c2149c4f081951a160a3a23bc0e91be615c40bf8191069203bc5a98a370a5e06546858b5924a22aaa23ac34f15b603bc1ed4473869e25ba0a3c3550b0237cc0b281472ae240ac1e28e5c88db003c52f446b9e6e31ec2018f328277053409d802a88cb0614009800b251a0cc2231c87722c111862b5816488b71384161918e889702042564317a9321c1a007c00f015a0c5a068c0810055001600280d0834f00140d34449800a21e2223c005139103de00280f6828300140a041ab800a06aa21ec0050be910ee002877a85cf00141734433800a152a214c0050c951076002906e882f00143134247800a091a209c0051c5910360028642880f001437443f5800a14121eec0050b450f560028ee887a300144574151800a05421e6c00512810f1600283c48797001461443c1800a243a1dfc00515450ee60028e1c876f00146d543b5800a32121d9c0051ec10de60028378876300147ac43af800a2aa21d3c005132507ae00281ea874300142034397800a12921bfc00509f50b2e00282ca86fb00143b24377800a3c1a1bac00524f90dce0028d5486e300148a0435f800a40ea1acc0051dcd054e002815284670014119434d800a4ff21a4c00528490d160029224868700141ba429f800a0a7a1a0c00528d10cf60028b8c867700147c94339800a345a19ac00517d10cce0028df6866300144e0432d800a20ea195c00519f10ca60028e24864b001469c4319800a3b5a188c0051d0d0c360028fc085ff00147e142f3800a34ca178c0051da50bb60028d3485d700147de42e9800a3f3216fc0051e4d0b360028ed4858f00146c542c5800a3f2a15ec0051fa10aee0028ca2857300147ea42b7800a34f2158c0051fb90ab60028e8c853700146724297800a3a0a14ac0051d010a4e0028e6e851700145ef427b800a2f82136c0051e49095e0028dfa84a700147b64165800a0592128c00504a1093e0028c9a849b00147e74249800a3282121c0051e5508f60028fd6846f00147ca422f800a3ae2116c0051c9908ae0028f28844f001469b4219800a3a12107c0051d9108360028c64841700146874209800a31e20fbc0051b1907ce002834883a7001477a41cf800a30d20e1c0051a5506ee0028c8e836300147c8419d800a35e20c9c0051a7d05ee0028fd282f300147ec4175800a3b620b9c0051f3105c60028ca682d300147b94163800a363a0b0c0051e6105760028fc4801f0ee418b800f0056056e002829f0102236a0aaca4514ae073a083c107004905360028b9e802f001400b4149800a052464f8df4829305246d682a91cc1052615f92a280b70fe4291805b0c19049600282270c8a14d40028e390cc503ae0c9806512f603ac4d04123800a4bb479581cb1d0d044607482f081f70e3c37b40e78d1e1b62072c1871259032e4a3894306d60d8c38b895321e2251205cc5e9034902de00284a88133001404c92e68153))))) (q (q (q (ReplayFast.packedGroup 6 0x12140628ae081ef289c80f89d881e3444451340e786aa09b2071c4b31fd1031e0a5816481730c0c21140b18d961b3405840a5824608bc0f183288147112c045c2330e3a0a7a044c6eb0dc608ca038c00900c71b3c015402787f20b3a004c0ad001e00240c280270056198c5ea865b0cc20224038853f143a1cb4045831d00c6028c1a6903d1dfe4adc0a6800f014a0bdc12e9077032d0296007838d032d028e37281a505ae0b92045c18500562f540448071004e196c50e86610d42047c29f872d09fe0d340d2913b0be61dbc60c8bc7100a2dda038c0890056198432d818517aa198c01380090116028c34586c30d0a069497889c3014a150c8728189090601c4753817b054e3dfa052c6630d860534108826504c602e406d907703d9028e0048185004e00ac3318bd50112022c33084ff0db6028c05289c328c61a840a68211027e02e406384b501c61f845b989b10e46554a071c46d01ce05e41e882ad03264aec15840c7803e132a05cc00f063a038c4d880b8803f003c00f40b981ce11b2052c6e5023e0d32051c02b0cc20614045808917aa198c0048a770dea14dc39a80a325d20ec41a1800d20560d32051c00f030a4dc496f831d038218341fc8ae10123084c0a6408b811200ac330818517aa00240458685012229da045c00f00be00240c280270056198c5ea80890e5a14f422783230a861cbc350800f10d2015416a82d7071629cc236826f01ce05541b3817102fe0292044c02b0cc2198c0c2862d0c3629dc04485370de241848ba92d48113003c01586cd25e2061430d8a770c5a198c01380090aee022439080a3063a21a402a82d7071611b4073816105d20ab40c9808b02f502c61748171080205ea051c0890e42017c0c4805505120c5417c817d056a24fa044c05f0012009c01586630c5a1b349788089068605340078371245e01c40bf80db02aa098407b4089830a00ac30d8a770dc623f436692f10c5a198c0138009028205340af815706e20dd491785c500e2465c458406b801e0894a5140278056196c0c28bd5001201ac36680890e6a14dc0134089801e01ac36186cd0cc206145ea86630012022453b80912a5a1c8c2c089f924964b7c06381c50639024600791250a1a0c8a044c06b001204dc36689c30d8606145ea91550a7e1a5c396808911fa0d32035c6610cb606145ea866300121a8405182c901221a4435f868521ca270c01380b90e5a14fc01180b105ae0534132806b066603c40b681e3058210ca035c0f102da3b8c0e5806a8173270c47f88fd0dc61c8c05884270a2e0d343f8815f253902c6231834c804f1cbc47e80268123061433186db0c363e9c53b809101624ab2048c62d0012024405c8721270e458411980d3049502e631687c722c2050404340a3801e196c0c28bd50012028c36d862d0c3629dc26d814d0422052418e83b70e3e02e40a0811704e9052609b92ef016304c40a040a3801e198432d818517aa002435f86850646270c47e8027026e0c72013c185143a118c14f40098c5e002402f80a3062602b401381f5030a053413282630422084c05881450cfe51bc01e89d5069902c600786a10161009e01381fe827f064407540cf937a3eb2051c0090c5e027e0fe802784be0532004c62f0daa0024013877112aa18bc0c28543159647e46af86ff25be2f0498b40278012061431786d51046255401389c3013e19140a640278c5e1b6c004802701b20812013c62f241a1b5447e8027040a20cc14f402792aa14fc6af40098c5e1b5436d8313004e0024285805f0a6e14f429f80ad0146155c7a39463019e04fc0bf925f099504fe0078831072a04fc248815c819f02b41a140a3801e061431786d50db60c6c01380090a164b3428385090a6e14f405686610cb63d1c067814b01462c0434484b502a1033e007862f0daa017c36d8313004e00242848723015a196c7a380cf096a05fc418839502ba1e0c1978df0819f18bc36a86db06260c6c01380090a7e14dc29e87230a164b340568f47030a29dc26580cf029903c675a82ad058636ea067c00f079a520c82e81ff23fe0974a6a4027830a02b45ea400986360c4c31786db0daa017c0c2872d25f600242c981450306009c7a3865b0cf6028c82393e902d2033c07885570292054623284408293164c23c81770a45033e18d862f0e5a1b5497d80090306009c32d805f030a028c9f481690626411c33d8f47028a1bbc0bf8251042605241ab80cf240e19fc13b81f5008603a427c40e781ce52020a4c1450b2622c4078c1730add028e1c382110b820542013c00f0c5e1b6c36a80270146003c26085830799028e31786d511aa19ba004c31b01460024007862f0daa1cb4013818b25f60c6c18986db00be19ec0a4814b0372223c337952d0b6619142c0879701e106e600784c1032d05260078831072a15e40ae4009801e0c6c31786d525f61cb418986db00be19ec0b4884b03720024006811904a208444188395029200f40ff825703da16347b284c3108d095e25a869706ea211a0dcc00f0c5e1b54396831b014605a4a9685bd25f6212c33d865b1e8e0c4c36d805f030a531c0dc81f5036e0534108825b042620c40a48025251e095c0ae81ed096a1a5c1fd884707ca11f45b584031811095e2c6857d1eca4a720f6c00f032d06e6007831b062618bc0ff81b90afa) (ReplayFast.packedGroup 6 0x21bc03e8381206653ac1d790f9127e24b4148836d060e2a7c7d08f9d024a3e6c35486b52241024e00f89a100fa03ac4cd809312ca02e44968057132e405440e88290ff6051449f836d0f464cec93d867312de02cc0a4927512a1052603e83a31bd9051618780b981d6266c00f89a100fa02e44cb814519fe25ba0a2c14501d6266c05c8997202a207c30c85730a5e046c04989650e0a01f41c18307005242841d684e30dde45ac03d8533080618bc1ac414581d6266c05c8997202a2084880807d12d224fa05cc11b01d607b40a2807d060e024c4b2870524da03ac4cd801f134221bc05c896f08e629fc3be857501d20d144c740b9822a0f2a049c0eb1336007c4d0807d01262544072852f212202e413c834308e5039600f80e51341024e00f89a101d6266c04980e5925a052402b89970a4e49440724057925a007c0be8057127d052600f89a10a92151c1a38186812701f400f89a11d1225bc0a582fb0c5e1bf41b580eb133621bc29790910efe040c1aa848f202a166c4cb85710aea14dc4c786bb10ae17e42a684ed0e65007e00f8065133601f4049892d0722059c49f84b7132a01941c981451336024c496852f003e259403e81950362267c45a849b04fa19cc8c681491042263c88094d3068906c60b3913f127d059e049806502ce07b2049c01f12ca01f40be893f06d204140498eb112dd024e03e806502fa017c4cf8701127e266c0ca937b04fa19cc0a48201131d007e03e870d012624fc1c781b120e6007c1b2831512de5064a32825f082d06c6049806503d9024e0c1899b012602cc0be892d028a01f402f899f20660cb43368951152a126c1858e4708e60eaa086c3ef00f5007e032899b12a201f43f4899f152a0434496830b075207b400f8093132a02cc5fe410d80fa1fa454a838f12a20c540d880e7032a25ba07cc00b0cc5031e829807a80af2684496818d00fa059c1b680c7133625bc3b98057069e0e9418a8705021a4e04182828926262542063c581125a03e406342678a7601ea081c103103a20843f2910105a20aa44ae4259a202534c35d4251893645fc128425786060a82128c81d2319092e132814c836717940ac40078366001a00cc0b70dad003e0078018827b003c09e4233801e15e2089c00f022504d60078134845f003c1e74225801e0d6a102c00f106107e6007887c82ab003c0aa41df801e2ada0e5c00f265d07160078a988373003c50a4197801e2bda0c9c00f1571062e0078b0282ef003c58a4173801e2c420b8c00f15f505b600789ea82d7003c4e8415b801e2a32099c00f1569049600787788197003c58c40a3801e286a02dc00f0729006e0078abe8017002c2ad85670ac215b4015814d02963b3a005c00b005617bc32c80ad030a032c1ea86cb0672115404c833d0d8211643b58bb509ca056c1e283130e3a0c6c020805b1d7e1bec009801b251a18a41e9807b07f610143ef843b251e05fc1ee405b815a00ac2f78659030a032c1ea876b09ca056c1e280410e521c745da86cb05ce0cf4360843100b6028c06584e5078a01040c286028017002c22a802a8017002c065c33d00560b9c3d740898a7e379a005c00b024a05340c288e70bde157c2b2855901120efc0fc833f0a9a1a2c0568027011601040408025014703743b782ef07cd02260078125029a061447385650abe156483c8739097a004c10d809d176a02b402f86c10f3e139404480a301d20be439492eb0f0204cc8b4892d12f6120c2e38953019644aa005c00b024b239c050c6cb0249002e0c288e70aca157c2ac90790ad240dc0b5800b00362c3c05081398d8202b2050c14d043606144738fb10016004c2f7855f0aca15643b58bb5263e1e7c05086fb02721a1c044938f0f9a2a241e981de82d7003c0a6818511ce17bc2ac83bf03f20cfc2a6868b015a009c04580a3008204cc01280dd110a0c720b4c00f1499057630a807a8107020c03d4151885601ea0a4c4a127423bec2a940c587a21b3c224407b818a01ec59a40c5818a017c59b41418d3e463203dc98502fe01ec51340f1869e53d203dc0f1154226140c489d9130a050403d830306d222841479518828305040328b328283031459b40f1818a03c459b40f786ca3eca078c06501ee03c4513807b0282498c564414180f62ccc38683851dca2cbc08bc4d70b02050207bc11713b103c604980b302fa05fc164807b16661a84a1881691656391c49280f71a2203c207bc093028a0cb40bf896b069e01ea062c0c502a103c60078197129240cc4b040c5818a06444c240c5801e01ec062830702360db40b38b33032e3bc414788a0818b031403d80f7073e0bec182846913b203c40c4896b12c2252443d938081ef01ec2348b331de20d3c4ec80f1031225aa062c14901ee2764062807b02ba0db40a4816b07520964074842882bb057406240f780f6063407840c5829201ec59980c501ed05ae183807a82d32ccc477884f165505260a48a27159205ac03d415d8306289a0a0c14b040232a41bf40f19666050480a881d218641440be80f1018a2a820a0c14b028103de55080f702a3289c0a4c17f130903de0a58167235a03dc40e901502830d0459740c5818a045e0c48984818b2ccc4ec80c5022e16041838a2706da3bc44508355023f03a46f94117944e3b9459740c5a29e261202cc7df00b2)) (q (ReplayFast.packedGroup 6 0x7a03ec07d003d0216042801e80df01bc00f40838106007a150c4c1003d0a7e25f801e847712ac00f40d781ae007a06ac0d5003d036606c801e80ef01dc00f40c18182007a0c8c191003d01b6036801e817f02fc00f40d381a6007a0bfc17f003d06ce11d81b28453145c9af41818ac20602003c229000d008e2a1802281571c1405540218042181a14bc3fd07c10a561fe83e680f710bc03d4291884e01ea147c4af00f50a2620c807a84eb0f4c03d426f87ae01ea136c4bb00f509ae258807a80f301e403d4269882a01ea12cc41100f5094e207807a84a318b403d4085810a01ea124c3d900f5091630e807a8487108403d4239883e01ea037c06f00f508061f9807a83b30fc403d41cd8a7e01ea0c4c7090a5905e60d08178822f28f400f81cd00ca2d6c08b8201031228fa08bca3d039a01945ad81d915621c3400f8b45031227949dd881d20a2438c57183851dca045c5ab41d9839a019451e81cd16b608fc4f295190472498c51e41cd8c2628f45af81cd047e27920e6c17706da2d6c18392631dca53344448ef115c62d5c07483550b41047e1818369023e2282084c63300f5029e08480a718b6076473d40a7839a029a11fc189003d08e67b58ae284430d3c3d8421584ba036e06d801e841b15840b241f39d420b047fd41f198e20ffc2028c6e83db3c0c780840118e5058e215807b03da07c40b18c7e83e30ffc2028c7c83db10ac0f6807a83af10ac03d80b703e2075c0f98401190208e462c41f38b3a3cfa0f8c42b00f602dc0f881f3080a15040b141f38a9e02da0f8c3ff08060a0a054c187080602a405b8239047e308a0c3c1f1030e1d7c68941f185da0a5c11d82de82a700f412d8051083a03840a941ed9e8a32042008f3e83af3a8411c8f4483630d4405b40579a8e30b46a5842b00ad06b63c182ff052a0abc12941a9842a05320c7d1010812472c08e418d99da32fc4938cda830f08fc1228e5083071afc5bf417d997a485c7564011802207c473b826b18b105b61b1836f02d905e612d8b4c82eb173c4e786f123fd059e2018cac82c73cf42018f4482c314dc3e88ae082bb05ec0ba816302c205e435a9040829305340158dbf0c8a2dc209dc31f2815048603d84c5003d03b6216807a816f00ac0a68121016e03b404985ef0e0d03b600f80b7002e05240ae83a7067a04940768189027503b63a0814b01d904ee05b815d0276191422b84551f7e1194110415d816e09520a4c4bf04a902de0568121003e1b3c049800b016d048632280a11d8903163aa8124813b0824062824280c7018c049801f029202740a680b781b600642f78fde813b07fc049801f0292036c0c280b70dae053404e8121076a4a2402080f509ce42e2090c01f01b602dc36b814d02fe1a841a4821104d204843b4815505e20c341798835052902de36080b68293002c405866324f2195a0a2c02b0bda00ba061c0c3003d048e3678124824309840a64115a47a0492082c5f703a20b6a081c719010d03ae2c8812481cf143c4288de281cb075c12440c588060b7a052c123014a0c62058c0b1018902e615d82c508060ae204dc20d059a100c18c40938856112403d407d898e01ea02ccedf1aa2366c7d58ff51d4e025c2f281cd02b1015e201807a805f00ac9f7814c8053049400b401f803e268403e805912ca00a4744896e805301644b28057023600bc17c801f1342024c4cb852b0136266c0c1893f0052408204dc0570a56007c4d0805912ca1bf403e836b005e0be484881032029024e00f89a100b2259437e807d06d6015c01782f9012624fc0c1899b0a5e42441aa81030b36151c2ba90c1131e09644304093805e016402b811b08ee052c00f89a112ca1bf403e836b05f221bc80f82b5245a22344cd9101055203ac309941f2042047403d84f700c218cc23893b5131e218c4ca405980ae046c04981ed0136015c049899b0a5e00bc189895102360be488e80b300b2265c01490150ae60eb440e881f104201840ae880f0c3244042718121078e1404336814528d6267c4c784b92a1d016604d911d022a164c382886f00b1026e049899b005e0c4c4a8805705f2007c4d0807d12de11cc1b3873b295229fc3be83a52162265c2ba80e90fee140c4c7910119221b9c03d4093830601f4017831301d62a54309895100ae046c17c801f134224fc0d4836d224201d41c086730cea05740738995031e0a3202bc92d031a266c017831501ca2592017c01f1342026c4b78093127e13f440e80b9125a015c0c6802f132d02e60d4807c8127007c4d0807d013625bc1b3809301723a244b240b9a066060c1c68a95024a3cea04dc09301722544082896500fa2a544cf801f13420e04182809b0fe651141d48d0b07660db43a1893f054605f40c180b30cda24b4128899a813701f405c8951012604144b2830507022a5418f899f003e26848288145127e0db4890847b01ce3e844cd821108d23e6c77b807501364bfa0a2c01f134244740c180b30cda45fc4cd4105933e007c4d0807d06d60c0489a87f3235a051449f40b980fa02e44b282fb003e268437e836b0296024c4378145127e0ad4082922d05a642ec14482ab055244040d68355042207cc0a487450e86265c54f8dd900ad052600f89a120261ea4496818d133505161c38183024a3e8205cc7050296024c4cf801f1342) (ReplayFast.packedGroup 6 0x54026c6db056100560d48071059206dc0758df904e2084c15a801b00fe395c00982770572198c00a82c3039a14dc14b401580824a243a98015009a079403142c383522ed4009805f0fa208e401f82c28573045c0d3801304ee37e4164804d017a07fc01f82950109013629b80bd03fa07fc38e804d1a450ad60db80eb1cae004c13b8271042637e403882c9035200ac05f8bb5056a0d2411c87690322034c00683490056004c15c8029017a07ec7a48a9f0e421e4a15cc6cb00110ad603882c900822b849448089052a198ca6c82530212064460282b884731d4c19840eb836e03ac0c0c1a9059a05340d18071059200fc97e8753052a0fa400d807f0472096433182b50b1a2ed40c0852329b2059215ac01b007e0b2415a8bb5024a06042c887570f5d03ae166803f0b02024403882c9035206140a680150422009400980eb046a01ba075c18500e20b240758bb514dd03ae0158663022e013c01f807100da03ac05e81a681d7045c13a84d700e20b2441f85fd01d60a92166c071029a098613080da836f01c40db823d807e085610a814c836f068403882c90ea6053412e81b70662014406d41b7829a097403882c90122068411e81b715c20a5407a423d829a0974015807105921d4c04881a102ae036c11f819100a2023c121825915c2064ca6c88ff0cc6114c11e82b4850b27f414242c98bde17ac00d42c58df640fa0bcc1a302f10b0e0ff80bd00c50ae605e802880e30de401585ef00e200ba144c02b0bde00ba0d3c289034e1ad435682b8857b1a1c378808c856b3ec4158ce43022d0a9660b8be50d5a307207ac08501b5005600a80f506610a4e12285ce83e31ccc129852283db05440f881ec849f093c20182ea8437086c009428f8bde19a2144c1a7049a1aac15e423d824a0734818423780262d845f98321181d08367df84ed234606142bf845d0aba2b8426b870309d224740bbc17701b5080613280da83d72b8414a41bf866608f470882bf1d5506ee1c48012832b065400941b58422004a0c9c4dd0ac6159c50c8024831f1b34300883e82b70c7c119414787b605aa099c50f0a3e0a42068c5fb107d01ee0128201123a01ea05ec34f08d902aea32801280ef2474047401b942e1b5c08b4013803605fc0098a1080e719d48ed401383222b7c0098ee50375017e2aa820c80272b6c0c2805f039214dc2c081bb0236004c11981a900560244a4c807308ee2f440e081bf011a2b8405e4073830a017c29b8013046606a42c0802b29322ed404884d716c648bc00886cb0e32045c877938700e6058414480da80e7017c0dd806703222b7c29b8581094622444108309031d004e29b858110ba061402f81c90376046c0c880d9029a00ac3229499176a06040b280e900e64e1c009808f04ea04ca009c1bb0236017c29b858110ba0364015814d0c8a52640c28bb503020594039938703222b7c26b801300de014448e83bf046a2e745e684130e4e045c2518c1680e706145da853709ae072437884ed011a08640478051123a1e945ce405f94aa06140a3828f00ee01b402f858101560cc4068814d037a01ca02fca55051e01b403b818500be0cc452a828f00ee06140a383130e0a06ec08d928d01fa2144070931281572954147806d028e06142c0853721de02ac570862f029a00ac18b821282672b7c0bf81bb003628440f58acc80bf29540c88adf037606d429885710b3620a43fd85810b0604cc0ad811b08ea53d402f834a82b729540c88adf037606d429885710b362084880881f0c3216042c18133281208da099ca5503222b7c0da81bb026646440c9414783222b7c0a3815a851f29540c88adf028e3d240ad423782fe282c2948a06836b06d40c88ade836b051c0da815b8562056a10cc2450549083e2ab8460840742fc08b41478322051c00d41eb8aea0c1c66541df80ce224425186111042450c880840b0dcd074e21b82a2836b042418981b5010a080a0bcc9fd02f106ee11f89ca825b0434135848a8193135c2c8875517221ebc9c3405f82fe2844064811700be19da064c191028e2a4c13f80c906262952064c1bb0e02164413f827d047e064456f812d0a6e135c1cd8361030a160415a891d10ba0364198833b15c2128c24d80c9010a293a0ddc27f04fa0d840c2820502aa1c1418981b5056a0bd403b80d3158d04b62ca8147025a27ec5478ee5137d04b61cd812d06260b0c13f811700121c9c1d0812d06260b0c13f811704f200243938729073603640dd824d03c608620ddc05f037600ac20988fe8377123c2fc81bb0926127414781df141106ee99e8ace825b1c141b081bb03a601dc0da90f905ea04b4a6c808683a70e6c1ce836106fa0b0c13f8117038608dc0f1829283871b2c01541bb86c20e6c1be839d0376532c0e1800703a60b0c13f81d503d6045c10786d104290b0e52889b31dca27a215dc02510a24fd215acf4914a90ac62ca8147152501f603e8150855f01f408b42ad821a122c3488116846708cc05b4147847e2b7c0a389ca8557017c08b428f851e043414842a98fd2045a152c1d90521051e0bf825706060b2408d82a50d26546445080e905520afc0a38474854b05fc508417789ae058208bc17f022e05da151c10d090d09b61c7858109ae1c042c88ca90e16052c42d8bcf06fd007e136801e84d709ac00f407980f2))) (q (q (ReplayFast.packedGroup 6 0xc45ee8179003900c6005802b0bce00140a6837704760a8400f895b0faa097c068801d8e4e03640fd4017802603ac0a3834f1f6605ca005c02b0bce02840484005803a111c0058005007a092c06d40058b06007422e84370aba158c2238157002e06440058089000a00ac332863f047e0614018803f12b627f402687d5029901360c287190e4a4f5406f83f6807f06140a8808500de00940a6834301c2097c1318013007e03ec54d87ac807f04d423b8481017a0b2c52540318b06007422e84370aba158c2238157253e005c0c8800b0112001401586650c7e06140bf8bb500620a340a6825f04ca036c01f804d174238dc114804f040a1eb40de80bb05b2008c1ae404f9b263fac6a28fe9084a3f8a026c185001602240c8802b0c7e00143328017003a111c2c1845d086e158c2ae814d04ca036c01f8bb502ae08fc09280c924fe4f5438e871b013e01da01fc95b0bf61f5441f871900da0fdc9ea40318016098c0a6401d8322002c04480050056199431f8185029a007402f826501b60e5c01f805300de013c7cf8294803b023401540178056468c046801c800b00ac31f80ad024a16443ac875d000a0a3c8d14005830a160c31f828716e20a3c0a682e70132061c19c820f000a075c1ff80e1007a073403d400b801602b400580810062045c00b83eb011a468a018c6630db1005e0a682110322002c08b83eb0cca0a940268583002a11742b18437002e02fc06d806f00da013c028883f250a1cac02c849909462d3a00bc00b022e0fac3328031002a004c040823f02fe02bc006803d002e08541c580bd019a029c7a4905c819b3d2408c40af830a002c0408ae1022e0fac3328031002a4a7c2c1845d086e158c00982a5009a0094a6c80e1014e2ed405785bd0dea0152057c6650ece20fc8ff81cd0e42148c5298017245e02f2053c58308ba10dc2b1929f0016045c152804d030a2ed430f8a9f021247fc1bd87d28103160c0b2844711ae0b2407c80a70029002e2c180cd01020594223814b00160522040c0cd00560f5432280cd010203cc0698191030a160c046845d253e02bc6df815304ee0cdc1c4812523fe2f0406e80fd8132061c1ff833881e70f54119821d0056023405781d6819b03340a640eb863e041a066c031032208fc0c2817f0b060054108844708ba117c94f85f9002603a42b1855d086e19940928bb5022a045ca1d836104c2096c030803d02524174066915f01d6148c52981a7026a03cc05e82f9010a040c07e8107aa7e028a081c7b320a2440440e811d1122278207ec14326ae45cc4e240f3834e11340fe80bc81d71c9439481fd263d037e48e87d101b503760e68218819b08340ba40a78e0e269a046c0f90bde023400a80918e0e0532046c04101f2114c2f781850b06088c048814d0496098c108819102ae02342b2855f018a2e8416281d3019a07aa046c157008206440158089030a08fc04681250192164406f80fc811b055c015863f01120a3c0a685ef030a045c1258263051a2e8412f80db011a256c5b492fc811b057411b87af17ca306435a8c1681130a8404480f9005502262fc813908bd00c62c1865d0871005603880150062022401f823d0fc102260388031002a0b2404480f3011a16342c88bfb179a0614028804d0e3a049420983e90122348a046c07100620b240d480dd011a061403f408d80e206a407980a70592022448e808c814f0b240c28bb4811b023400a807101e60b2404481c9014e148c0ec823f011d0236018801501ba11340798071059202240e481a90a3e1484027860d01d60234170814d031209da075c12f08ed037603880f30592005408185bd038205340e4808901d60144a0e81a101b9040e03882c9002a072404480f3035206845da810300a2173c0e384db0a46024442841038a3e144430580a681e701c40188015042a1f8206ecbad01ba08e2075c4dd175a0532073c6db022d029e2918259271e08d40618488806303ac03882c90352061401884d709b60a541494031802a01c416480eb0062039c079838b0e322d940d48185176a053410980a7052a55c40b080da814f01c416480eb006206140d480f3002a029c073838b048a094413a812503020a12079c07105920054075803101ce06a40c28bb5029a084c04481c904864bf426b80f30b9e186c0818077123a041c2fe4103822e2e7439382a481e716f4209883e81cf06a40c2814d042602240e480710c0209742e780db00a2090c97e8025011e03cc37884f2806303ac03882c9011200540e481a91f4e0fa411a84d7048a094408181a1176a173c37880e7022e1c9c28d82a50061039e0d081c916c607c404880e6820703ac03882c907d23e9c00a8b6507161c5438c81852ae202440bb40eb802a01c401f8041047a0e2c5e88102814f005403882c90352029c015814d042203ac137813f0ccd03ae07582890b7e0a5a075c53d039212f42bd883f0e4e1c642de83b8814f14f403881a9059200540e48185176a01942c680a7046a0a540a684bd0af6135c109883f0e3217f4073810f10a243f407581270fa24a3a053c071059204fc01782530a7a06a403882c9002a07240c28bb50b1a09142e784db0a4604fc08b824300ca05342bd821304221c9c35b80e710a2029c765805b040a1ab475d40eb84ee09cc109821110a2016a00ac071056a) (ReplayFast.packedGroup 6 0x35c03d805f03220aac11f817f04b6003c0054011802e00840084017869e034400b40078002064411f817f000e003401f8119016e0d540b98171014605ac2ba92bd055614bc0808821022644041018115217a0894022830900ce332c03e80ef049204f2003c23f00a6013c0048117004600340bf8029002a06d403e8657016201b406d816303da02cc0618007000200f41cd804d168628e44f08241169d0136000849d0099001e141800700ad013624b8b3c807b05cc0b580a3042e062a014c001141e00aa011c2ab00a600340ad80150012013c03e8023010a028405880110cae096c03181c908ee076a011c053001a056c00a8117009e006c00481c1001d006e00680c101ae024c1a7814901d5003e006815b002a01f413b8361071a036c247806d002e018c04d81ab03aa0392006c0d3030a00a43828009025e003c2d885bb0b7a0704029829d0c1a01fc066851703b206f411f8077001a00f44ac808a801f00ac06c80d30052006c0c280590012016c085800f007a022c0bf806a801f000401480d901a6006c004805b02161914103872906261c7409b82f9030a04bc040870500c2008c13b8361071a007416a809501160cd402680bb002a03a403f91ff270e01dc39c82ad00a211b40518597014a050c007928b027101461a783a5014a1fcc3fb87eb22020c9c08e81431345008e01480d301b2002402d810b06261c7409b82f90102061402c805105ba0b8c16b808f029e022c0d682ad0046084c04a821a804703a40c2806115c200840da809900460d5402e8a6d16ba28e44f0827900e901760008cdd1c6a3c8c42689de804700040c58173092605c2010c0d106ce0d94520401b830a0024097805d0036053400087050c8a48ac011871b0bda069415e866f0116084c098803d22be5364010825b0575008e8138023010d017602d802a805300240a6800101ba02f439387290e2e04dc0c280d900b2034c015805b141e223c32285cf05ce0cf42f780df01fa01e407a82ad026603b402e8277043602fc014815f019d037605e8137030a036402c80d3029a00ac0da805b002a01740fa80fa80bb03ec02893510b7a0374047800d007a017404540bd829a036406980e70056016c0c28059036a028407d825b01e602f207dc27702fe002a079c23f0109039e0158001111e0534322866f0bda10f205cc05b002902860bf80f2810b0d3c0924059810a016405c812901cd02560c880fb028e05cc04a80a0828f03ec0c8823f036202540bf803081f7000407d823f02fe28b4000926313b503ee0008191047e05fc0dc8147032d028611f817f0362051c0514095800203640698099093a124c07a82ad02960d4401580fb015a05340508095043e016c19c866f0592061c1dd829b0416078c534414b82fe028c0c88149847e05cc0a3c00102d605c49dd8575103a422482880cb23b20aa40e240ed96da4d44076402180424e6c012414584ce0a4209fc6a1180d005e18f801682730c7c0a341358d424d2a009c26d0025045e09f8116823f047c009412f8386045a03ec07d022d04a60c18116824f1a840a240198032045a017c6a1005d018e0318116816302c408b4125863e05a208cc3430025002600481168143028408b4115881a004a087c8b5002504263508254820f342c00941039952004a07dc31f077d03e618f83b881e70c7c10240d1863e07e2066c0130b12045a064c6a1275903163508372817f3d8c00940bd863e0d7a05dca77022d02e63698116815f4dec00940a98d42551a053c31f288d027e8be801281231a849f6408d8d424f72044c741002502163b5811681031dd408b407b8da2045a036c6cf022d017e364811680b71b0408b40598d1e045a029c68b022d013e30d8116809b198408b40458c46045a01fc14b002500a619b8012803f1a84092401d8702004a005c31f00b500166198d7b080635fa000c001000a0364005801f016e00ac19c845501510006000800500e208fc0bf80d701b2002c15081170476007c14f848f029a00a41088013003a00fc7f0825b008900fe00b809d0d5602e200ec02b0ca2045c026803f04b6007201fc03f08d50136022825b008611aa022c02b0ca200760ff801c808732ac6a08d911d22025c0f081b2807f1aac0b34029800a00ac328814d000208fc0bf80d900160a8408b823b003e0a7c247825f03fe0844009801d807e184400e89ba804f00a400ec01d13e50046127830c800305fc2c1800501b2002c150801f053e110c1bb802b029a11443328211000207fca2a817904090006108802b06c201c411f817f030a035c06c81170002097c021861102fa00445b98123176a04543948285004e15941a481c1251e319a021c01306c205540b682850382292a000c01306c205fc0c287e104ee05540e5816d1742436406284db0ade02f40ab809b048e010c00089bd0f3601140d74031833e28e200ecfb314d9002e0bf800b0c1e00141508117053e08ec00f848f0056053432885e70422004c018801d031e08fc06b827706c200fe01f8a6d02e627845a7827f0a62201a01fd2f70d7a2074828802926ae4b1c0514029937609fc0b5401d807e002c002814d042200ac0bf829f0542007409180291e920814026805b1d2a1c841608fee809b07ec12d94fb1f4100fe06c8004803b002c0158005029a187c1bb85e7030a)) (q (ReplayFast.packedGroup 6 0x96015806100420534322800500f63d12010c021004a2d3a030c26b0025003e054800e806300c4007405f8442003a005c0730015017604a800e80b3095c00740578282003a02aca7d001d014e078800e80a303dc007404f8696003a026c0e3001d012e03f800a809329fc00740479c76002a022c07d001501068fd800a807b019c005403ba31e002a01cd0ab001d00de21a800a806b15d400540338736003a017c061001d00b602f800e80530da40074025809e002a011c04d00150086011800a803f0c14007401b860e003a00cc36d001d004e00c800b009a00ac0a686450006023c017807b0ba2004c7508d4b0076030c6cb4019830a0644061812d01b60a8c03780790ac610fc107802515c2536407080190126015200cc0110eb2031a009c00b001e013403080211e89003e0bf80a30016003c03281730046004c11f8093005e00ac0a6816b0b6a179c001810101f206fc17c8110802f023c01540138056023c0ca800f801e032a006c00d0231003e00587490322003400785750026422408c401382fe028a007c19102e5003600880ac8017006c0bf819100a6005c006801300160db480f90b31972003c432874f0ce6017402b80c3025a025400f805901ee027a009c01924c63b9402885810052004c0074029a4c654641aa811e802f08fc00b4015874200bc0a6802b0ba2000c19281f700760c42004c1f30499001e2f6805a8007023c0da808f002a176400281e3000600ec03180070126002415b822700e20bb40cc87bb20fe249c12f832a80130054159808f002a176400281e3000600ec00380291a9e01c4004402985820052004c08f002a176400281e3000600ec15f82a719ae34bc6938d4901c2066405387bd1a861f741cd82808007002406c808f001201c4002801503c6018c06b8029000600b420187c50f7641fc12f819b1ae900b600480d7012600540e782c11875000e047800500c600540f1800900e2035c01485d904be00b46108c31006605640018104805b17643e2802d0f821e54059806900923302014c60f187236546ce8cc50f16106a004c005002a078c2ec8063011e001c01480350d0600cc3e08795001202cc1008cb6801300140318007001208047f84009800a005403180070c1e0024020820101360afc7034035800e08046a64029802a001c06982c701260b046cc40158c8a02dc0028063011e001c0148ea319d63a5c12f8e29002a00d46b6401581a60052014c0d9002b0014031808f002a00a4038829901ae097c0c8800108ce00dc2018c2f184608c462440379c4e33a41188d6a805300140318007005100560028063000e0054014c2011d450056002808f00e2035c00a825f18c200a46178c551846312401ac03512364292014c60f117600a465f8d6103ba35aa014c7cb0f1e1e4483f8799214a063200ac0631d36316c6b78cf1006a07bc1ef4005811e001c0028e5300e2394400a8c4b080609ac03a80d7011e01c47288c4b080604840498e5919be2e8c5d28d6516721e6c40080391b4a00a40af8cd08053396c116806b024602243ab813b1c9e0c847244015800a001c06c8e52800b00140038d15002a03646124015811e00140038d1500e2344c20181e92636011c06b8cc2800b023c3078029000a058c1008014800b00a42ec808f0c1e01c401b80050bb2183c20d81590fc24c8415f82a7058230fc63a8c8301c20ef2002c08f005201c404b803d000a035c6bd403d8c1e07a43f0825d1865001604b80030c1e023c0148071007a035c002403d811e4c6c06b8c32806f0e84104809d05be1e2c0ac40298126176404780070c1e00a404b8159039200840e881e701060f0423b81cd006e0b041538ec105ae3c4201bc27b051608ac052826902dd00a60038029033a03541154029800e00a406c8d7c805303541608f4a800f0114003802b0c8a02dc7a18e5105be0b041598f410e3a3c5a003c045007a123c003808d04ca36042128d18800f0ffc2eb80450052023c31e8d1b011e0ffc1e3848f0c1e068c132821304be02ec05c80bb012601b4047860f078e123c1ff8151008a0244003859100de01e40c989bd0eaa01dc471815f006e02d467b8cdf1986012c08240b5878e01142228425016a014205dc0451a3e10946c240b98d3a04340a28010816f17bc02d40b38c4a0562058c701020502a678c83990455001e09f8006804f009c00340a187d6001a000c007000204d204dc1a7000d01ce0398006812b077c0034093800e0004093402f800e000401740918002101a047c0010212001a046cbbb000d022e4888006810f11bc0034085800e00040644081800e0004062407fa5e6001a03ed0e1000d01ee00080a9000d01de00093c280eb0004458406d800e0004048406b800202340034067a14e001a031c6ab000d018613f800680bf09f4003405d8cea001a02dc0012146001a02cc00114cd015e0008b3c80a700045a1405180022cfa027c495000d013624f8006808b1ad4003403d8d5e001a014c6a9000d008e250800680431844003401f8946001a00dc00102e1006600088f6802f00044ed4011803e001a007c001154900360008a2c801700045a340098002234a003c009025e0034003800b01b60644004815b003202e400d400b83220aac0048007001a056c11f817f091e01c4157807b0022001c004806d0cae) (q (ReplayFast.packedGroup 4 0x1451c8013169e001c001802300222d74025801901162ab400e8fe8800b004c003817f0006008c01a93eb103a203c002801102f60024028800b16a2407c026801d154d002e0018023000e05fc009803527d6207440780050012014401f8011182e0fb4023800b008a19cc5ac85810a6e02140504009800628cc52083ed00150016009803500064fac40e880f000e05fc02e8023000a00b40ca805100b228cc4f98a01006e0e3c0434005802605fc00380030046002400280470ce6003c02880591401003e0dd810e800b05fc003811b000a28cc0148aa68013004c003800300ba008c1c7800914d20c4c0074009806a000c9f588290ff6001c023867300a602aa003c007047e2782003c23f006a000c9f5881d101e001c0208673007a05fc82889ad13ce1c04057805f0072007c02a80ff29ee26ea003c23f13ba000c00389df007603a40bf89ad0692002400b80030046065408389e702562712004c03500064fac40e84fd213a279ca3989c4800f160429b808080070644001400580422d3c4ee8057154d000e0308021002e00ac0bf823f000a0534322800300f6001c02d85ef001208bc0698150801306d4017823f02fe002406c80150066009c0ff825b00863f82002c0170056009406b80d9029a1914002807b000e395400a82c11ea5) (ReplayFast.packedGroup 2 0x322005c08c8003000a00040bf80230012001c02880c300b2280402e89f3006a03ac00d8049009e29041b091ce8013001c08d817f0062000c002800101620032002c00300460024002809903290016002817f000e046c018400982fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31130 : (runProg 6 (evenMask 217) (s31130,get4 s31130 0) p31130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h80 h82 h87 h88 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31130 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7839 u64 64),(R u1 Z4 1)⟩,⟨(R Z1039 u82 82),(R (R Z5256 u62 62) u126 126),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1850,(R Z6568 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z7271 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z184,Z4092,Z184,Z184⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R Z5492 u62 62) u126 126),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2038,(R Z6824 u88 88),Z2038,Z2038⟩,⟨(R Z2812 u23 23),(R Z7453 u82 82),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u43 Z519 43),Z4680,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1418,Z5770,Z1418,Z1418⟩,⟨(R u43 Z2223 43),(R Z6962 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7613,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4871 u8 8),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u87 Z1609 87),(R Z6052 u70 70),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7114 u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3322,Z7723,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1093,Z5278,Z1093,Z1093⟩,⟨Z1879,(R Z6713 u70 70),Z1879,Z1879⟩,⟨Z2664,(R Z7400 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z4272,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1309 26),(R (R Z5678 u62 62) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2063,Z6851,Z2063,Z2063⟩,⟨Z2840,(R Z7474 u82 82),Z2840,Z2840⟩⟩,⟨⟨(R Z588 u16 16),(R Z4740 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1467,(R (R Z5794 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u107 Z2240 107),(R Z6982 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3093 124),(R Z7650 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4903 u8 8) u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1646 u16 16),(R Z6300 u82 82),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u80 Z2479 80),(R Z7188 u82 82),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3382,(R Z7747 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R (R Z5312 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1939,Z6753,Z1939,Z1939⟩,⟨(R u113 Z2712 113),(R Z7418 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4480,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1325 26),Z5716,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2091,(R Z6887 u70 70),Z2091,Z2091⟩,⟨Z2868,(R Z7510 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u45 Z633 45),(R Z4783 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1513,Z5828,Z1513,Z1513⟩,⟨(R u107 Z2277 107),(R Z7011 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3147 109),(R Z7671 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u87 Z980 87),Z4992,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6342 u82 82),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),Z7217,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,Z7771,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u87 Z1188 87),Z5381,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z1993 u70 70),(R Z6794 u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2773,(R Z7436 u82 82),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4584 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z5746,Z1393,Z1393⟩,⟨Z2176,(R (R Z6935 u70 70) u82 82),Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z7559,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4840 u8 8),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1572,(R Z5970 u82 82),Z1572,Z1572⟩,⟨(R u109 Z2321 109),(R Z7068 u82 82),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,Z7688,Z3258,Z3258⟩⟩,⟨⟨Z1001,(R (R Z5049 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1778,(R Z6460 u88 88),Z1778,Z1778⟩,⟨(R u49 Z2530 49),Z7244,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3559,Z7798,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R Z7845 u64 64),(R u65 Z19 65)⟩,⟨(R Z1063 u23 23),Z5261,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1859,Z6604,Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z7281,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z188,(R (R Z4116 u62 62) u126 126),Z188,Z188⟩,⟨Z1254,(R (R Z5504 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2046,Z6832,Z2046,Z2046⟩,⟨Z2819,(R Z7457 u82 82),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4702 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1427 26),Z5775,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2227 107),(R (R Z6970 u64 64) u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3041 107),(R Z7637 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4876 u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R u87 Z1613 87),(R Z6064 u70 70),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7136 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3327,Z7727,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,Z5285,Z1098,Z1098⟩,⟨Z1885,(R Z6722 u70 70),Z1885,Z1885⟩,⟨(R u124 Z2669 124),(R Z7405 u82 82),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4300,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1313 26),Z5693,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2078,Z6857,Z2078,Z2078⟩,⟨Z2846,(R Z7480 u82 82),Z2846,Z2846⟩⟩,⟨⟨Z593,(R Z4746 u8 8),Z593,Z593⟩,⟨Z1493,Z5798,Z1493,Z1493⟩,⟨(R u43 Z2244 43),(R (R Z6991 u64 64) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3097 124),(R Z7654 u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u26 Z901 26),Z4930,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6308 u82 82),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R Z7192 u82 82),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,Z7757,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z5358,Z1114,Z1114⟩,⟨Z1962,(R Z6779 u82 82),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R (R Z7423 u82 82) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4520,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1360,(R (R Z5723 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2096,(R Z6904 u70 70),Z2096,Z2096⟩,⟨Z2874,Z7522,Z2874,Z2874⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4790 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1517,Z5839,Z1517,Z1517⟩,⟨(R u45 Z2301 45),(R Z7020 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,(R Z7675 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z989,Z5007,Z989,Z989⟩,⟨Z1742,(R Z6356 u88 88),Z1742,Z1742⟩,⟨(R u113 Z2518 113),(R Z7228 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,Z7777,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3910,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1192 87),(R (R Z5401 u62 62) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2006,Z6801,Z2006,Z2006⟩,⟨(R Z2782 u126 126),(R Z7440 u82 82),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z459,Z4596,Z459,Z459⟩,⟨Z1398,Z5753,Z1398,Z1398⟩,⟨Z2197,(R (R Z6939 u70 70) u82 82),Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R Z7569 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4849 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1578,Z5992,Z1578,Z1578⟩,⟨(R u109 Z2325 109),(R Z7072 u82 82),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,Z7695,Z3263,Z3263⟩⟩,⟨⟨Z1005,Z5197,Z1005,Z1005⟩,⟨Z1782,Z6500,Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z7249,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3578,(R Z7807 u64 64),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1070 87),(R (R Z5266 u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1867,(R Z6628 u64 64),Z1867,Z1867⟩,⟨Z2647,Z7285,Z2647,Z2647⟩⟩,⟨⟨Z192,Z4216,Z192,Z192⟩,⟨Z1293,Z5658,Z1293,Z1293⟩,⟨Z2050,Z6842,Z2050,Z2050⟩,⟨(R u87 Z2823 87),(R Z7463 u82 82),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4713 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1447,(R (R Z5781 u62 62) u126 126),Z1447,Z1447⟩,⟨(R u107 Z2232 107),(R (R Z6974 u70 70) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3079 124),(R Z7641 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4884 u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1617,(R (R Z6100 u64 64) u70 70),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7147,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3352,Z7733,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,Z5294,Z1102,Z1102⟩,⟨Z1889,Z6734,Z1889,Z1889⟩,⟨Z2673,(R (R Z7410 u64 64) u82 82),Z2673,Z2673⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4336,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u26 Z1317 26),(R (R Z5703 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2082,Z6863,Z2082,Z2082⟩,⟨Z2853,(R (R Z7485 u64 64) u82 82),Z2853,Z2853⟩⟩,⟨⟨(R u80 Z602 80),(R Z4768 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1499,Z5807,Z1499,Z1499⟩,⟨(R u43 Z2251 43),(R (R Z7000 u64 64) u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3101 124),(R (R Z7659 u64 64) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z958 u23 23),Z4940,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u80 Z1661 80),(R Z6316 u82 82),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2506 113),(R Z7196 u82 82),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,Z7761,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u88 88),Z5367,(R (R (R Z1142 u70 70) u82 82) u88 88),(R (R (R Z1142 u70 70) u82 82) u88 88)⟩,⟨Z1972,(R Z6784 u82 82),Z1972,Z1972⟩,⟨Z2734,(R (R Z7427 u82 82) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z348,(R (R Z4546 u62 62) u126 126),Z348,Z348⟩,⟨Z1383,Z5733,Z1383,Z1383⟩,⟨Z2100,(R Z6910 u70 70),Z2100,Z2100⟩,⟨Z2883,(R Z7530 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4797 u8 8) u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1521,(R (R Z5852 u62 62) u126 126),Z1521,Z1521⟩,⟨(R u45 Z2310 45),(R (R Z7026 u64 64) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3236 u64 64),(R Z7679 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z993,(R (R Z5019 u62 62) u126 126),Z993,Z993⟩,⟨Z1756,Z6410,Z1756,Z1756⟩,⟨Z2522,(R Z7235 u88 88),Z2522,Z2522⟩,⟨Z3517,Z7784,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z4043 u8 8) u62 62) u126 126),Z175,Z175⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5413 u62 62) u126 126),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2018,Z6812,Z2018,Z2018⟩,⟨(R Z2786 u126 126),(R Z7445 u82 82),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4620,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1409,Z5757,Z1409,Z1409⟩,⟨Z2203,(R (R Z6943 u70 70) u82 82),Z2203,Z2203⟩,⟨(R u124 Z2975 124),(R (R Z7577 u64 64) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4858 u8 8),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1585,Z6010,Z1585,Z1585⟩,⟨Z2329,(R Z7080 u82 82),Z2329,Z2329⟩,⟨Z3298,Z7703,Z3298,Z3298⟩⟩,⟨⟨Z1009,Z5204,Z1009,Z1009⟩,⟨(R u107 Z1818 107),Z6528,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),Z7255,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,Z7820,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1078,Z5273,Z1078,Z1078⟩,⟨Z1875,(R Z6688 u64 64),Z1875,Z1875⟩,⟨(R Z2654 u60 60),(R Z7289 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4240,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1304 u90 90),(R (R Z5670 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2055,(R Z6847 u64 64),Z2055,Z2055⟩,⟨(R u87 Z2831 87),(R Z7469 u82 82),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z559,(R (R Z4730 u62 62) u126 126),Z559,Z559⟩,⟨(R u124 Z1458 124),(R (R Z5788 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2236 107),(R (R Z6978 u70 70) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3089 124),(R Z7646 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4894 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,Z6212,Z1626,Z1626⟩,⟨(R Z2457 u16 16),Z7161,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,(R Z7740 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,(R (R Z5305 u62 62) u126 126),Z1106,Z1106⟩,⟨(R u109 Z1924 109),Z6745,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z7414 u82 82),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4363 u62 62) u126 126),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u26 Z1321 26),Z5711,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2087,Z6872,Z2087,Z2087⟩,⟨(R Z2864 u64 64),(R Z7503 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4777 u8 8),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1506,Z5818,Z1506,Z1506⟩,⟨(R u107 Z2272 107),(R Z7004 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3105,(R Z7663 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z969 87),Z4947,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u80 Z1670 80),(R Z6330 u82 82),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2510 113),(R Z7200 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,Z7766,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),Z5376,(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨Z1986,(R Z6788 u82 82),Z1986,Z1986⟩,⟨Z2763,(R (R Z7432 u82 82) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u80 Z397 80),Z4560,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1389,Z5738,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6916 u64 64) u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2890 u88 88),(R Z7538 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4808 u8 8),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u78 Z1548 78),(R (R Z5862 u62 62) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2316 109),(R Z7038 u82 82),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3242,(R Z7683 u88 88),Z3242,Z3242⟩⟩,⟨⟨Z997,(R (R Z5027 u62 62) u126 126),Z997,Z997⟩,⟨Z1771,(R Z6448 u64 64),Z1771,Z1771⟩,⟨(R u49 Z2526 49),Z7239,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,(R Z7790 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z180,Z4064,Z180,Z180⟩,⟨Z1212,(R (R Z5471 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2023,(R Z6820 u88 88),Z2023,Z2023⟩,⟨Z2804,(R Z7449 u82 82),Z2804,Z2804⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4644 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1413,Z5764,Z1413,Z1413⟩,⟨(R u43 Z2213 43),(R Z6950 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3011 43),(R Z7596 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4864 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u87 Z1600 87),(R Z6034 u70 70),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2356 109),(R Z7109 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3314 u126 126),(R Z7711 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1025,(R (R Z5220 u62 62) u126 126),Z1025,Z1025⟩,⟨(R u107 Z1830 107),Z6548,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2588 49),Z7263,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3618,Z7834,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z7841 u64 64),(R u1 Z8 1)⟩,⟨(R Z1040 u88 88),Z5257,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1853,Z6596,Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z7272,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z185,Z4104,Z185,Z185⟩,⟨(R Z1223 u23 23),(R (R Z5497 u62 62) u126 126),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2041,(R Z6827 u88 88),Z2041,Z2041⟩,⟨Z2815,(R Z7454 u82 82),Z2815,Z2815⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4686 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1419,(R (R Z5772 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u43 Z2224 43),(R Z6963 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7618,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4872 u8 8),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1610,(R (R Z6054 u70 70) u88 88),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7116 u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3323,Z7724,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5280,Z1095,Z1095⟩,⟨Z1880,(R (R Z6716 u70 70) u82 82),Z1880,Z1880⟩,⟨(R u124 Z2665 124),(R Z7401 u82 82),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4276,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1310 26),Z5682,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2066,Z6853,Z2066,Z2066⟩,⟨Z2841,(R Z7476 u82 82),Z2841,Z2841⟩⟩,⟨⟨(R Z590 u16 16),(R Z4741 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1477,Z5795,Z1477,Z1477⟩,⟨(R u107 Z2241 107),(R Z6986 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3094 124),(R (R Z7651 u64 64) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4921,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1647 u64 64),(R (R Z6302 u82 82) u88 88),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u80 Z2480 80),(R Z7189 u82 82),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3384,(R Z7753 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3818,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1111,(R (R Z5325 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1943,Z6754,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z7419 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4506 u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1326 26),Z5718,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2092,(R (R Z6889 u70 70) u88 88),Z2092,Z2092⟩,⟨Z2869,(R (R Z7511 u64 64) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z634 45),(R Z4787 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1514,(R (R Z5830 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7014 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3150 109),(R (R Z7672 u64 64) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u87 Z981 87),Z4997,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6344 u82 82),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),Z7221,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,Z7774,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z149,Z3884,Z149,Z149⟩,⟨(R u87 Z1189 87),Z5382,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1994 u70 70),Z6796,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2776,(R Z7437 u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),Z4588,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R (R Z5748 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2177,(R (R Z6936 u70 70) u82 82),Z2177,Z2177⟩,⟨(R u113 Z2924 113),(R Z7566 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4844 u8 8),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1573,(R Z5972 u82 82),Z1573,Z1573⟩,⟨(R u109 Z2322 109),(R Z7069 u82 82),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,Z7689,Z3260,Z3260⟩⟩,⟨⟨Z1002,Z5050,Z1002,Z1002⟩,⟨Z1779,(R Z6476 u88 88),Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z7246,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,(R Z7802 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3660,(R Z7847 u64 64),(R u65 Z20 65)⟩,⟨(R Z1064 u23 23),Z5262,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1862,Z6610,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z7282 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z189,Z4120,Z189,Z189⟩,⟨(R u26 Z1255 26),(R (R Z5508 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2047,Z6833,Z2047,Z2047⟩,⟨(R u87 Z2820 87),(R Z7459 u82 82),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4703 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1430,(R (R Z5777 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u107 Z2228 107),(R (R Z6971 u70 70) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),(R Z7638 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4878 u8 8),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1614,(R Z6066 u70 70),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7139,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3328,Z7728,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1099,Z5287,Z1099,Z1099⟩,⟨Z1886,(R Z6724 u70 70),Z1886,Z1886⟩,⟨Z2670,(R Z7406 u82 82),Z2670,Z2670⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4306 u62 62) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u26 Z1314 26),(R (R Z5696 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2079,Z6858,Z2079,Z2079⟩,⟨Z2847,(R Z7481 u82 82),Z2847,Z2847⟩⟩,⟨⟨(R u80 Z596 80),(R Z4747 u8 8),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1494,(R (R Z5800 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u43 Z2246 43),(R Z6992 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3098 124),(R Z7655 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z906,Z4932,Z906,Z906⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6310 u82 82),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R Z7193 u82 82),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,(R Z7758 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1115,(R (R Z5361 u62 62) u126 126),Z1115,Z1115⟩,⟨Z1964,(R (R Z6781 u82 82) u88 88),Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R (R Z7424 u82 82) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4524,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1371,Z5724,Z1371,Z1371⟩,⟨Z2097,(R (R Z6905 u70 70) u88 88),Z2097,Z2097⟩,⟨Z2877,Z7525,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4791 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1518,(R (R Z5841 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u45 Z2307 45),(R Z7022 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3232 u64 64),(R Z7676 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z990,(R (R Z5010 u62 62) u126 126),Z990,Z990⟩,⟨Z1743,Z6364,Z1743,Z1743⟩,⟨(R u113 Z2519 113),(R Z7232 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3505,Z7779,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z172,Z3930,Z172,Z172⟩,⟨(R u87 Z1193 87),(R (R Z5406 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2012,Z6803,Z2012,Z2012⟩,⟨Z2783,(R Z7442 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R u26 Z462 26),Z4600,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1399,Z5754,Z1399,Z1399⟩,⟨Z2200,(R (R Z6940 u70 70) u82 82),Z2200,Z2200⟩,⟨(R u113 Z2937 113),(R Z7570 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4850 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1579,Z6000,Z1579,Z1579⟩,⟨(R u109 Z2326 109),(R Z7075 u82 82),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3295 124),(R Z7696 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1006,Z5198,Z1006,Z1006⟩,⟨Z1784,Z6504,Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z7251,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3589,(R Z7811 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1071 87),Z5267,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1869,Z6666,Z1869,Z1869⟩,⟨(R Z2650 u60 60),(R Z7286 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z193,Z4220,Z193,Z193⟩,⟨Z1296,(R (R Z5661 u62 62) u126 126),Z1296,Z1296⟩,⟨Z2051,Z6843,Z2051,Z2051⟩,⟨Z2827,(R Z7466 u82 82),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4715 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 Z1448 124),Z5782,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2233 107),(R (R Z6975 u70 70) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3082 124),(R (R Z7642 u64 64) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4885 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u87 Z1618 87),(R Z6174 u82 82),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7151 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3353,Z7735,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R (R Z5296 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1890,(R Z6736 u88 88),Z1890,Z1890⟩,⟨(R u124 Z2674 124),(R (R Z7411 u82 82) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z300,Z4356,Z300,Z300⟩,⟨(R u26 Z1318 26),(R (R Z5707 u62 62) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2083,Z6869,Z2083,Z2083⟩,⟨Z2856,(R Z7486 u82 82),Z2856,Z2856⟩⟩,⟨⟨(R u80 Z603 80),(R Z4773 u8 8),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1500,(R (R Z5809 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u107 Z2269 107),(R Z7001 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3102 124),(R Z7660 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z959 u23 23),Z4941,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u80 Z1663 80),(R Z6320 u82 82),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2507 113),(R Z7197 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,(R Z7762 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u88 88),Z5368,(R (R (R Z1144 u70 70) u82 82) u88 88),(R (R (R Z1144 u70 70) u82 82) u88 88)⟩,⟨Z1975,(R Z6785 u82 82),Z1975,Z1975⟩,⟨Z2750,(R (R Z7428 u82 82) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4548 u62 62) u126 126),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1385,Z5734,Z1385,Z1385⟩,⟨Z2101,(R Z6911 u70 70),Z2101,Z2101⟩,⟨Z2887,Z7531,Z2887,Z2887⟩⟩,⟨⟨(R u109 Z663 109),(R Z4798 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u26 Z1524 26),(R (R Z5855 u62 62) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2311 45),(R Z7032 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3238,(R Z7680 u88 88),Z3238,Z3238⟩⟩,⟨⟨Z994,Z5020,Z994,Z994⟩,⟨Z1768,Z6414,Z1768,Z1768⟩,⟨(R u49 Z2523 49),(R Z7236 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3519,(R Z7786 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z177,(R (R (R Z4044 u8 8) u62 62) u126 126),Z177,Z177⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5417 u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2020,Z6813,Z2020,Z2020⟩,⟨Z2787,(R Z7446 u82 82),Z2787,Z2787⟩⟩,⟨⟨Z489,Z4624,Z489,Z489⟩,⟨Z1410,(R (R Z5759 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2204,(R (R Z6944 u70 70) u82 82),Z2204,Z2204⟩,⟨(R u124 Z2986 124),(R Z7587 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4859 u8 8),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1588,Z6012,Z1588,Z1588⟩,⟨(R u45 Z2330 45),(R (R Z7081 u64 64) u82 82),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3299,(R Z7704 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z1013,(R (R Z5206 u62 62) u126 126),Z1013,Z1013⟩,⟨(R u107 Z1819 107),(R Z6530 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,(R Z7256 u64 64),Z2575,Z2575⟩,⟨Z3614,Z7821,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1082 87),(R (R Z5275 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1876,(R Z6700 u64 64),Z1876,Z1876⟩,⟨(R u124 Z2659 124),(R Z7291 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4246 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1305 u90 90),Z5671,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2057,Z6848,Z2057,Z2057⟩,⟨(R u87 Z2832 87),(R Z7471 u82 82),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z565,(R (R Z4732 u62 62) u126 126),Z565,Z565⟩,⟨(R u124 Z1459 124),Z5789,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2237 107),(R (R Z6979 u70 70) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3090 124),(R Z7647 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4896 u8 8) u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,(R Z6232 u64 64),Z1627,Z1627⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7162 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3375,Z7742,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,Z5306,Z1107,Z1107⟩,⟨(R u109 Z1925 109),Z6746,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z7415 u82 82),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R (R Z4364 u62 62) u126 126),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u26 Z1322 26),Z5712,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2088,(R Z6873 u64 64),Z2088,Z2088⟩,⟨(R Z2865 u64 64),(R Z7504 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 Z610 80),(R Z4779 u8 8),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1507,Z5819,Z1507,Z1507⟩,⟨(R u107 Z2273 107),(R Z7005 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3121 45),(R (R Z7666 u64 64) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z970,(R (R Z4950 u62 62) u126 126),Z970,Z970⟩,⟨(R Z1673 u88 88),(R Z6332 u82 82),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z7201 u64 64) u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,(R Z7768 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1185 87),Z5377,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1990,(R Z6790 u82 82),Z1990,Z1990⟩,⟨Z2764,(R (R (R Z7433 u64 64) u82 82) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4568,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1390,(R (R Z5741 u62 62) u126 126),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6932 u70 70) u82 82),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2891 u88 88),(R Z7545 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4809 u8 8),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1553 78),(R (R Z5864 u62 62) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2317 109),(R Z7041 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3244,(R (R Z7684 u64 64) u88 88),Z3244,Z3244⟩⟩,⟨⟨Z998,(R (R Z5034 u62 62) u126 126),Z998,Z998⟩,⟨Z1772,(R Z6454 u88 88),Z1772,Z1772⟩,⟨(R u49 Z2527 49),Z7240,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3545,(R Z7793 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z181,Z4080,Z181,Z181⟩,⟨Z1214,(R (R Z5479 u62 62) u126 126),Z1214,Z1214⟩,⟨Z2025,(R Z6821 u88 88),Z2025,Z2025⟩,⟨(R Z2809 u23 23),(R Z7450 u82 82),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),Z4648,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1414 26),(R (R Z5766 u62 62) u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2214 43),(R (R Z6959 u70 70) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3016 43),Z7601,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z776,(R (R (R Z4866 u8 8) u62 62) u126 126),Z776,Z776⟩,⟨Z1602,(R Z6036 u70 70),Z1602,Z1602⟩,⟨(R u109 Z2357 109),(R Z7111 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,Z7718,Z3318,Z3318⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),Z5247,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1833,Z6552,Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R Z7264 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3619,Z7835,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R Z7842 u64 64),(R u1 Z14 1)⟩,⟨(R (R Z1041 u82 82) u88 88),Z5258,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z1856,(R Z6598 u64 64),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z7278,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z186,Z4108,Z186,Z186⟩,⟨(R (R Z1224 u8 8) u23 23),(R (R Z5501 u62 62) u126 126),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2043,(R (R Z6828 u64 64) u88 88),Z2043,Z2043⟩,⟨(R u87 Z2817 87),(R Z7455 u82 82),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4688 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1424 26),Z5773,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2225 43),(R Z6967 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7621,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u80 Z808 80),(R (R (R Z4874 u8 8) u62 62) u126 126),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1611,(R (R Z6056 u70 70) u88 88),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7117 u64 64) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3324,Z7725,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,Z5281,Z1096,Z1096⟩,⟨Z1882,(R (R Z6719 u70 70) u88 88),Z1882,Z1882⟩,⟨Z2667,(R Z7402 u82 82),Z2667,Z2667⟩⟩,⟨⟨(R Z244 u70 70),Z4280,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1311 26),(R (R Z5685 u62 62) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2076,Z6854,Z2076,Z2076⟩,⟨Z2843,(R Z7477 u82 82),Z2843,Z2843⟩⟩,⟨⟨(R Z591 u16 16),(R Z4742 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1489,Z5796,Z1489,Z1489⟩,⟨Z2242,(R Z6988 u70 70),Z2242,Z2242⟩,⟨(R u124 Z3095 124),(R Z7652 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4927,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6304 u82 82) u88 88),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u80 Z2481 80),(R (R Z7190 u82 82) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3388,Z7754,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z1112,Z5353,Z1112,Z1112⟩,⟨Z1956,Z6758,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z7421 u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4508 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1327 26),Z5720,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2093,(R Z6898 u70 70),Z2093,Z2093⟩,⟨Z2871,Z7513,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4788 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1515,(R (R Z5833 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u45 Z2299 45),(R (R Z7015 u64 64) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),(R Z7673 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z982,(R (R Z5000 u62 62) u126 126),Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6346 u64 64) u82 82),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7226 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,(R Z7775 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z156,Z3885,Z156,Z156⟩,⟨(R u87 Z1190 87),(R (R Z5388 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1995 u70 70),Z6797,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2779,(R Z7438 u82 82),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z449 65),Z4590,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,Z5749,Z1395,Z1395⟩,⟨Z2178,(R (R Z6937 u70 70) u82 82),Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R Z7567 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (R Z4847 u8 8) u62 62) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1575,Z5976,Z1575,Z1575⟩,⟨(R u109 Z2323 109),(R (R Z7070 u82 82) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,Z7691,Z3261,Z3261⟩⟩,⟨⟨Z1003,(R (R Z5052 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1780,(R (R Z6492 u64 64) u88 88),Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R Z7247 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,Z7804,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R Z7850 u64 64),(R u65 Z21 65)⟩,⟨(R Z1065 u23 23),Z5263,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1864,Z6612,Z1864,Z1864⟩,⟨Z2626,Z7283,Z2626,Z2626⟩⟩,⟨⟨Z190,Z4196,Z190,Z190⟩,⟨Z1280,Z5653,Z1280,Z1280⟩,⟨Z2048,Z6837,Z2048,Z2048⟩,⟨Z2821,(R (R Z7460 u64 64) u82 82),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4704 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1444,Z5778,Z1444,Z1444⟩,⟨(R u107 Z2229 107),(R (R Z6972 u70 70) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3044 107),(R Z7639 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4879 u8 8),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u87 Z1615 87),(R Z6068 u70 70),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7140,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3339,(R Z7729 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,(R (R Z5290 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1887,(R Z6725 u70 70),Z1887,Z1887⟩,⟨(R u124 Z2671 124),(R Z7408 u82 82),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4308 u62 62) u126 126),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u26 Z1315 26),(R (R Z5700 u62 62) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2080,Z6860,Z2080,Z2080⟩,⟨Z2850,(R (R Z7482 u64 64) u82 82),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z597 80),(R (R (R Z4749 u8 8) u62 62) u126 126),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1497,Z5803,Z1497,Z1497⟩,⟨(R u43 Z2247 43),(R Z6997 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3099 124),(R Z7656 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z936,(R (R Z4935 u62 62) u126 126),Z936,Z936⟩,⟨Z1655,(R Z6312 u82 82),Z1655,Z1655⟩,⟨(R u49 Z2495 49),(R Z7194 u82 82),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3436,Z7759,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1120,Z5363,Z1120,Z1120⟩,⟨Z1965,(R Z6782 u82 82),Z1965,Z1965⟩,⟨(R u113 Z2725 113),(R (R Z7425 u82 82) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4536,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1381,(R (R Z5730 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2098,(R Z6906 u70 70),Z2098,Z2098⟩,⟨Z2878,Z7526,Z2878,Z2878⟩⟩,⟨⟨(R u109 Z657 109),(R Z4794 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1519,Z5843,Z1519,Z1519⟩,⟨(R u45 Z2308 45),(R Z7024 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3234 u64 64),(R (R Z7677 u64 64) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z991,Z5011,Z991,Z991⟩,⟨Z1754,Z6384,Z1754,Z1754⟩,⟨(R u113 Z2520 113),(R Z7233 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3506,(R Z7781 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z173,(R (R (R Z4041 u8 8) u62 62) u126 126),Z173,Z173⟩,⟨(R u87 Z1194 87),(R (R Z5410 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2015,(R Z6805 u64 64),Z2015,Z2015⟩,⟨(R Z2784 u126 126),(R (R Z7443 u64 64) u82 82),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4614 u62 62) u126 126),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1407,Z5755,Z1407,Z1407⟩,⟨Z2201,(R (R Z6941 u70 70) u82 82),Z2201,Z2201⟩,⟨Z2942,(R Z7574 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z748 u16 16),(R Z4854 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1582,Z6006,Z1582,Z1582⟩,⟨(R u109 Z2327 109),(R Z7076 u82 82),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3296 124),Z7697,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z1007,Z5201,Z1007,Z1007⟩,⟨(R u43 Z1789 43),Z6510,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z7253,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,(R Z7814 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1072 87),Z5269,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1870,Z6668,Z1870,Z1870⟩,⟨Z2651,Z7287,Z2651,Z2651⟩⟩,⟨⟨Z194,Z4224,Z194,Z194⟩,⟨(R Z1301 u90 90),Z5662,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2052,Z6845,Z2052,Z2052⟩,⟨(R u87 Z2828 87),(R (R Z7467 u64 64) u82 82),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4716 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1449 124),(R (R Z5784 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2234 107),(R (R Z6976 u70 70) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3083 124),(R Z7643 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u80 Z820 80),(R (R (R Z4887 u8 8) u62 62) u126 126),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1621,(R Z6176 u82 82),Z1621,Z1621⟩,⟨Z2435,Z7155,Z2435,Z2435⟩,⟨Z3357,Z7736,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,Z5298,Z1104,Z1104⟩,⟨(R u45 Z1892 45),Z6739,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2677,(R Z7412 u82 82),Z2677,Z2677⟩⟩,⟨⟨Z315,(R (R Z4361 u62 62) u126 126),Z315,Z315⟩,⟨(R u26 Z1319 26),Z5709,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2085,Z6870,Z2085,Z2085⟩,⟨Z2859,(R (R Z7488 u64 64) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z605,(R Z4775 u8 8),Z605,Z605⟩,⟨Z1501,(R (R Z5812 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u107 Z2270 107),(R Z7002 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3103 124),(R Z7661 u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u87 Z967 87),Z4942,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1664,(R Z6326 u82 82),Z1664,Z1664⟩,⟨(R u113 Z2508 113),(R Z7198 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,Z7763,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5371 u62 62) u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1981,(R Z6786 u82 82),Z1981,Z1981⟩,⟨Z2753,(R (R Z7429 u82 82) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z386,Z4552,Z386,Z386⟩,⟨Z1387,(R (R Z5736 u62 62) u126 126),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6913 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2888 u88 88),Z7532,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4804 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1530 26),Z5856,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2313 109),(R (R Z7033 u64 64) u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3239,(R (R Z7681 u64 64) u88 88),Z3239,Z3239⟩⟩,⟨⟨Z995,Z5021,Z995,Z995⟩,⟨Z1769,Z6442,Z1769,Z1769⟩,⟨(R u49 Z2524 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,Z7788,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z178,Z4056,Z178,Z178⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5452 u62 62) u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2021,(R Z6818 u88 88),Z2021,Z2021⟩,⟨Z2795,(R Z7447 u82 82),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z492 78),Z4632,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1411,Z5761,Z1411,Z1411⟩,⟨Z2206,(R (R (R Z6945 u64 64) u70 70) u82 82),Z2206,Z2206⟩,⟨(R (R Z2997 u90 90) u126 126),Z7588,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4861 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1591,(R Z6026 u64 64),Z1591,Z1591⟩,⟨(R u45 Z2331 45),Z7088,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3307 124),Z7706,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z1023,Z5207,Z1023,Z1023⟩,⟨(R u107 Z1827 107),(R Z6532 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),Z7257,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3615,(R Z7822 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1083 87),Z5276,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1877,(R Z6708 u64 64),Z1877,Z1877⟩,⟨(R u124 Z2662 124),(R Z7292 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4248 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1306,Z5672,Z1306,Z1306⟩,⟨Z2060,Z6849,Z2060,Z2060⟩,⟨(R u87 Z2833 87),(R Z7472 u82 82),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4734 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1460 u90 90),Z5791,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2238 107),(R (R Z6980 u70 70) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3091 124),(R Z7648 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4897 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,(R Z6296 u82 82),Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),Z7164,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3378,Z7743,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R (R Z5308 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u109 Z1930 109),(R Z6749 u82 82),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R Z7416 u82 82),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z329 87),Z4472,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u26 Z1323 26),Z5713,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2089,(R Z6877 u64 64),Z2089,Z2089⟩,⟨(R Z2866 u64 64),(R Z7506 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z615,(R Z4780 u8 8),Z615,Z615⟩,⟨Z1509,(R (R Z5821 u62 62) u126 126),Z1509,Z1509⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7006 u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3143 109),(R Z7667 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z971,(R (R Z4964 u62 62) u126 126),Z971,Z971⟩,⟨Z1678,(R Z6334 u82 82),Z1678,Z1678⟩,⟨(R u113 Z2512 113),Z7210,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,Z7769,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1186 87),Z5378,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1991 u70 70),(R Z6791 u82 82),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2770,(R Z7434 u82 82),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z4576,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5743,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6933 u70 70) u82 82),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2892 u88 88),Z7552,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z4811 u8 8) u62 62) u126 126),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u78 Z1559 78),(R (R Z5868 u62 62) u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2319 109),Z7051,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3246,(R (R Z7686 u64 64) u88 88),Z3246,Z3246⟩⟩,⟨⟨Z999,(R (R Z5040 u62 62) u126 126),Z999,Z999⟩,⟨Z1774,(R Z6456 u88 88),Z1774,Z1774⟩,⟨(R u49 Z2528 49),Z7242,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3546,(R Z7795 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z182,Z4084,Z182,Z182⟩,⟨Z1216,Z5484,Z1216,Z1216⟩,⟨Z2029,(R Z6822 u88 88),Z2029,Z2029⟩,⟨(R Z2810 u23 23),(R Z7451 u82 82),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4666 u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1415 26),Z5768,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2221 43),(R Z6960 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3018 43),(R Z7604 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4868 u8 8),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u87 Z1603 87),(R (R Z6042 u70 70) u82 82),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7112 u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3319,Z7721,Z3319,Z3319⟩⟩,⟨⟨(R (R Z1037 u82 82) u88 88),Z5248,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z1837,Z6556,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z7266,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3620,(R Z7836 u64 64),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,Z7843,(R u1 Z18 1)⟩,⟨Z1042,Z5260,Z1042,Z1042⟩,⟨Z1858,(R Z6600 u64 64),Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z7280,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z187,(R (R Z4114 u62 62) u126 126),Z187,Z187⟩,⟨(R (R Z1225 u8 8) u23 23),Z5502,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨Z2044,Z6830,Z2044,Z2044⟩,⟨Z2818,(R Z7456 u82 82),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4701 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1425 26),Z5774,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2226 107),(R Z6969 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),(R Z7633 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4875 u8 8),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u87 Z1612 87),(R Z6058 u70 70),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7127 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3325,(R Z7726 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z1097,(R (R Z5283 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1884,(R Z6721 u70 70),Z1884,Z1884⟩,⟨(R u124 Z2668 124),(R Z7404 u82 82),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4284,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1312 26),(R (R Z5691 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2077,(R Z6855 u64 64),Z2077,Z2077⟩,⟨Z2844,(R (R Z7478 u64 64) u82 82),Z2844,Z2844⟩⟩,⟨⟨(R u80 Z592 80),(R Z4744 u8 8),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1490,Z5797,Z1490,Z1490⟩,⟨(R u43 Z2243 43),(R Z6990 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3096 124),(R Z7653 u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u26 Z894 26),Z4928,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6306 u82 82),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2482,(R Z7191 u82 82),Z2482,Z2482⟩,⟨Z3432,Z7755,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1113,Z5356,Z1113,Z1113⟩,⟨Z1959,Z6762,Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R (R Z7422 u64 64) u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z341,Z4516,Z341,Z341⟩,⟨(R u26 Z1329 26),Z5721,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2094,(R (R Z6902 u70 70) u82 82),Z2094,Z2094⟩,⟨Z2872,Z7517,Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4789 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1516,(R (R Z5837 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u45 Z2300 45),(R Z7016 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3153 u126 126),(R Z7674 u88 88),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z986,Z5002,Z986,Z986⟩,⟨Z1731,(R (R Z6348 u64 64) u82 82),Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R Z7227 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,Z7776,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z161,Z3886,Z161,Z161⟩,⟨(R u87 Z1191 87),(R (R Z5395 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,Z6800,Z1996,Z1996⟩,⟨(R Z2781 u126 126),(R Z7439 u82 82),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z455,Z4592,Z455,Z455⟩,⟨Z1397,(R (R Z5752 u62 62) u126 126),Z1397,Z1397⟩,⟨Z2196,(R (R Z6938 u70 70) u82 82),Z2196,Z2196⟩,⟨(R u113 Z2930 113),(R Z7568 u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z724,(R Z4848 u8 8),Z724,Z724⟩,⟨Z1576,(R Z5984 u88 88),Z1576,Z1576⟩,⟨(R u109 Z2324 109),(R Z7071 u82 82),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3262,Z7693,Z3262,Z3262⟩⟩,⟨⟨Z1004,(R (R Z5056 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1781,Z6494,Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z7248,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3575,Z7806,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1068 u23 23),Z5264,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1866,(R Z6626 u64 64),Z1866,Z1866⟩,⟨Z2628,Z7284,Z2628,Z2628⟩⟩,⟨⟨Z191,Z4212,Z191,Z191⟩,⟨Z1292,Z5657,Z1292,Z1292⟩,⟨Z2049,Z6839,Z2049,Z2049⟩,⟨(R u87 Z2822 87),(R Z7462 u82 82),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4708,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1446 124),Z5779,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2230 107),(R (R Z6973 u70 70) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),(R Z7640 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R (R Z4881 u8 8) u62 62) u126 126),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u87 Z1616 87),(R Z6094 u70 70),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7144 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3351,(R Z7732 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,Z5293,Z1101,Z1101⟩,⟨Z1888,(R Z6733 u82 82),Z1888,Z1888⟩,⟨(R u124 Z2672 124),(R Z7409 u82 82),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z272 u14 14),Z4312,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1316 26),Z5701,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2081,(R Z6862 u64 64),Z2081,Z2081⟩,⟨Z2852,(R Z7484 u82 82),Z2852,Z2852⟩⟩,⟨⟨Z599,(R Z4750 u8 8),Z599,Z599⟩,⟨Z1498,(R (R Z5805 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u43 Z2249 43),(R Z6999 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3100 124),(R Z7657 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z957 u23 23),Z4936,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u80 Z1657 80),(R Z6314 u82 82),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2505 49),(R Z7195 u82 82),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,Z7760,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1130,Z5366,Z1130,Z1130⟩,⟨Z1970,(R Z6783 u82 82),Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R (R Z7426 u82 82) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4540,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1382,Z5731,Z1382,Z1382⟩,⟨Z2099,(R Z6907 u70 70),Z2099,Z2099⟩,⟨Z2880,Z7528,Z2880,Z2880⟩⟩,⟨⟨(R u109 Z659 109),(R Z4795 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1520 26),(R (R Z5845 u62 62) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2309 45),(R Z7025 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3235 u64 64),(R Z7678 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z992,Z5016,Z992,Z992⟩,⟨Z1755,(R Z6404 u88 88),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z7234 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3510,Z7782,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z174,(R (R (R Z4042 u8 8) u62 62) u126 126),Z174,Z174⟩,⟨(R (R u87 Z1195 87) u88 88),Z5411,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2017,Z6811,Z2017,Z2017⟩,⟨(R Z2785 u126 126),(R Z7444 u82 82),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4616 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1408,Z5756,Z1408,Z1408⟩,⟨Z2202,(R (R Z6942 u70 70) u82 82),Z2202,Z2202⟩,⟨Z2946,(R Z7576 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4857 u8 8) u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1584,Z6008,Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R Z7079 u82 82),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3297 124),Z7700,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z1008,Z5203,Z1008,Z1008⟩,⟨(R u107 Z1815 107),Z6526,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),Z7254,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3595,(R Z7817 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5272,Z1076,Z1076⟩,⟨Z1873,(R Z6672 u64 64),Z1873,Z1873⟩,⟨(R Z2653 u60 60),Z7288,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4236,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1302 u90 90),Z5667,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2054,Z6846,Z2054,Z2054⟩,⟨Z2830,(R Z7468 u82 82),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z558 107),Z4720,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 Z1457 124),Z5785,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2235 107),(R (R Z6977 u70 70) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3085 124),(R Z7645 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u80 Z828 80),(R (R (R Z4892 u8 8) u62 62) u126 126),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1625,Z6182,Z1625,Z1625⟩,⟨(R Z2456 u64 64),Z7158,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3372,Z7739,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R (R Z5301 u62 62) u126 126),Z1105,Z1105⟩,⟨(R u109 Z1918 109),Z6742,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R Z7413 u82 82),Z2681,Z2681⟩⟩,⟨⟨Z318,(R (R Z4362 u62 62) u126 126),Z318,Z318⟩,⟨(R u26 Z1320 26),Z5710,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2086,Z6871,Z2086,Z2086⟩,⟨(R Z2861 u64 64),(R Z7502 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4776 u8 8),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1503,(R (R Z5816 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7003 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3104 124),(R Z7662 u88 88),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u87 Z968 87),Z4945,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u80 Z1667 80),(R Z6328 u82 82),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u113 Z2509 113),(R Z7199 u82 82),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,Z7764,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1146 u70 70) u82 82),Z5372,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1983,(R Z6787 u82 82),Z1983,Z1983⟩,⟨Z2757,(R (R Z7430 u82 82) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u80 Z388 80),Z4556,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1388,Z5737,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6915 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2889 u88 88),Z7534,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4805 u8 8),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1547,(R (R Z5858 u62 62) u126 126),Z1547,Z1547⟩,⟨(R u109 Z2315 109),(R (R Z7036 u64 64) u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3241,(R Z7682 u88 88),Z3241,Z3241⟩⟩,⟨⟨Z996,Z5024,Z996,Z996⟩,⟨Z1770,(R Z6446 u64 64),Z1770,Z1770⟩,⟨(R u49 Z2525 49),Z7238,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3524,Z7789,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z179,Z4060,Z179,Z179⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5462 u62 62) u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2022,(R Z6819 u88 88),Z2022,Z2022⟩,⟨Z2801,(R Z7448 u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4642 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1412,Z5763,Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R (R Z6947 u70 70) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z7589,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z756 80),(R Z4863 u8 8),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1599,(R Z6028 u64 64),Z1599,Z1599⟩,⟨(R u45 Z2334 45),(R Z7108 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3308 124),Z7710,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z1024,Z5217,Z1024,Z1024⟩,⟨(R u107 Z1828 107),Z6540,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z7260,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3616,Z7833,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1084 87),Z5277,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1878,(R Z6712 u64 64),Z1878,Z1878⟩,⟨(R u124 Z2663 124),(R (R Z7399 u82 82) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4252,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1308 26),Z5675,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2061,Z6850,Z2061,Z2061⟩,⟨Z2834,(R (R Z7473 u64 64) u82 82),Z2834,Z2834⟩⟩,⟨⟨(R Z587 u16 16),(R Z4735 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,Z5792,Z1466,Z1466⟩,⟨(R u107 Z2239 107),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3092 124),(R Z7649 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4899 u8 8) u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1636,(R Z6298 u82 82),Z1636,Z1636⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7172 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3380,Z7746,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,Z5309,Z1109,Z1109⟩,⟨(R u109 Z1931 109),(R Z6752 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R Z7417 u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4476,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1324 26),(R (R Z5715 u62 62) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2090,(R (R Z6886 u70 70) u82 82),Z2090,Z2090⟩,⟨Z2867,(R Z7507 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4782 u8 8) u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1510,(R (R Z5826 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7008 u64 64) u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3145 109),(R Z7668 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u87 Z979 87),Z4991,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6336 u82 82),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R Z7215 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3491,Z7770,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨(R u87 Z1187 87),(R (R Z5380 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1992 u70 70),(R (R Z6792 u64 64) u82 82),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2772,(R Z7435 u82 82),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4582 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R (R Z5745 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2175,(R (R (R Z6934 u70 70) u82 82) u88 88),Z2175,Z2175⟩,⟨Z2893,(R Z7556 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4838 u8 8),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5871 u62 62) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2320 109),(R Z7052 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3255,(R (R Z7687 u64 64) u88 88),Z3255,Z3255⟩⟩,⟨⟨Z1000,(R (R Z5045 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1775,(R Z6458 u88 88),Z1775,Z1775⟩,⟨(R u49 Z2529 49),Z7243,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3550,(R Z7796 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z183,Z4088,Z183,Z183⟩,⟨Z1219,(R (R Z5486 u62 62) u126 126),Z1219,Z1219⟩,⟨Z2032,(R Z6823 u88 88),Z2032,Z2032⟩,⟨(R Z2811 u23 23),(R (R Z7452 u64 64) u82 82),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z512,(R (R Z4668 u62 62) u126 126),Z512,Z512⟩,⟨(R u26 Z1416 26),Z5769,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2222 43),(R Z6961 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7612,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4869 u8 8),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u87 Z1607 87),(R (R Z6044 u70 70) u82 82),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2360 109),(R Z7113 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3321,(R Z7722 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1038 u82 82) u88 88),Z5253,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1849,Z6562,Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z7270,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,Z7837,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31130 ok31130)
