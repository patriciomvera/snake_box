import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s30301 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 209815) (lf 12113434140684) (lf 3589)) (node (lf 10276865685341188) (lf 12526286298128) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 17071673) (lf 23118502956) (lf 17071673) (lf 17071673)) (node (lf 28625477) (lf 31733923948) (lf 28625477) (lf 28625477))) (node (node (lf 4758337233296296964) (lf 207221) (lf 12114506833940) (lf 4758337233296296964)) (node (lf 14642600491) (lf 7893826718952472) (lf 14642600491) (lf 14642600491)) (node (lf 54367883) (lf 17070110579758) (lf 54367883) (lf 54367883)) (node (lf 33349199) (lf 28366108720) (lf 33349199) (lf 33349199))) (node (node (lf 6581131785) (lf 33337176092) (lf 8315628480913444) (lf 6581131785)) (node (lf 8737021457) (lf 24460684316) (lf 8737021457) (lf 8737021457)) (node (lf 6128983214411523092) (lf 8741144315871304) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 127609) (lf 16248990390376) (lf 127609) (lf 127609))) (node (node (lf 9857679021583368) (lf 25812597824) (lf 16241447172144) (lf 9857679021583368)) (node (lf 16255308313) (lf 17063668127774) (lf 16255308313) (lf 16255308313)) (node (lf 114379) (lf 15349981412364) (lf 114379) (lf 114379)) (node (lf 216337) (lf 14311925772296) (lf 216337) (lf 216337)))) (node (node (node (lf 99979) (lf 221513) (lf 15961736378380) (lf 99979)) (node (lf 5299825684776764422) (lf 8739487532224528) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 100933) (lf 7261197895761964) (lf 100933) (lf 100933)) (node (lf 27577895) (lf 15349987703844) (lf 27577895) (lf 27577895))) (node (node (lf 11279883) (lf 221567) (lf 15965240741926) (lf 11279883)) (node (lf 14645746189) (lf 20434163736) (lf 14645746189) (lf 14645746189)) (node (lf 6020685853485732878) (lf 14180672904246) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 56881) (lf 14525357653042) (lf 56881) (lf 56881))) (node (node (lf 28093784719) (lf 51141672) (lf 11704606938150) (lf 28093784719)) (node (lf 25816291472) (lf 17070110579740) (lf 25816291472) (lf 25816291472)) (node (lf 6165082517612825622) (lf 8741145926484052) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 128755) (lf 6694669693491208) (lf 128755) (lf 128755))) (node (node (lf 49102491) (lf 15420862808142) (lf 32779565112) (lf 49102491)) (node (lf 33738815147) (lf 15416273426472) (lf 33738815147) (lf 33738815147)) (node (lf 24418845) (lf 15348102881294) (lf 24418845) (lf 24418845)) (node (lf 218397) (lf 8599298724896776) (lf 218397) (lf 218397)))) (node (node (node (lf 43324037) (lf 221525) (lf 16376747580430) (lf 43324037)) (node (lf 14103629321) (lf 12527360030744) (lf 14103629321) (lf 14103629321)) (node (lf 60661447) (lf 8739903607184428) (lf 60661447) (lf 60661447)) (node (lf 16267907625) (lf 15349988228134) (lf 16267907625) (lf 16267907625))) (node (node (lf 4829408839209325572) (lf 17068640497680) (lf 27959271480) (lf 4829408839209325572)) (node (lf 16241464264844) (lf 24441802780) (lf 16241464264844) (lf 16241464264844)) (node (lf 25469519) (lf 14181209775162) (lf 25469519) (lf 25469519)) (node (lf 32302643) (lf 31730751544) (lf 32302643) (lf 32302643))) (node (node (lf 40708755) (lf 26894700590) (lf 8177090283216934) (lf 40708755)) (node (lf 64317093) (lf 21239451678) (lf 64317093) (lf 64317093)) (node (lf 111193) (lf 15348101308424) (lf 111193) (lf 111193)) (node (lf 6885977045520137278) (lf 21510518792) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 5155429569463331854) (lf 8736188997316624) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740697631) (lf 17067426214952) (lf 8740697631) (lf 8740697631)) (node (lf 7931769028452512) (lf 14522128550932) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 202023) (lf 11703822603276) (lf 202023) (lf 202023)))) (node (node (node (lf 43848327) (lf 202083) (lf 8386956345506830) (lf 43848327)) (node (lf 5372024291182269986) (lf 17062862802968) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 31329718981) (lf 15418152481838) (lf 31329718981) (lf 31329718981)) (node (lf 65920747) (lf 29975148586) (lf 65920747) (lf 65920747))) (node (node (lf 4866635141830415366) (lf 21917400088) (lf 6203878945082404) (lf 4866635141830415366)) (node (lf 14910510607) (lf 14179318126620) (lf 14910510607) (lf 14910510607)) (node (lf 30253879953) (lf 14182015081536) (lf 30253879953) (lf 30253879953)) (node (lf 127733) (lf 32002333756) (lf 127733) (lf 127733))) (node (node (lf 14430743) (lf 26221254714) (lf 15965762910250) (lf 14430743)) (node (lf 24608853655) (lf 21239454750) (lf 24608853655) (lf 24608853655)) (node (lf 59093657) (lf 16383591111688) (lf 59093657) (lf 59093657)) (node (lf 206083) (lf 11700579357704) (lf 206083) (lf 206083))) (node (node (lf 30249665177) (lf 11839088906256) (lf 30249665177) (lf 30249665177)) (node (lf 17062194719) (lf 17070110579752) (lf 17062194719) (lf 17062194719)) (node (lf 117443) (lf 16247765915668) (lf 117443) (lf 117443)) (node (lf 197939) (lf 8174063136557068) (lf 197939) (lf 197939))))) (node (node (node (node (lf 9735) (lf 222127) (lf 8385994004389900) (lf 9735)) (node (lf 10280714512909316) (lf 19360406544) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17068593) (lf 7260510700989484) (lf 17068593) (lf 17068593)) (node (lf 26511909) (lf 14522132745252) (lf 26511909) (lf 26511909))) (node (node (lf 20573393541) (lf 215971) (lf 13076581085204) (lf 20573393541)) (node (lf 8199099917) (lf 8738526533284888) (lf 8199099917) (lf 8199099917)) (node (lf 10891856397) (lf 28487231534) (lf 10891856397) (lf 10891856397)) (node (lf 32139496654) (lf 15350796159024) (lf 32139496654) (lf 32139496654))) (node (node (lf 9573450028423176) (lf 26213899294) (lf 16239836557348) (lf 9573450028423176)) (node (lf 8737020433) (lf 17067426214940) (lf 8737020433) (lf 8737020433)) (node (lf 7755433910044820) (lf 15420836846668) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 31773241) (lf 16798746208360) (lf 31773241) (lf 31773241))) (node (node (lf 29167530633) (lf 14595415386184) (lf 8388197859500080) (lf 29167530633)) (node (lf 10985779033821208) (lf 8740314044999710) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 128723) (lf 16247763818508) (lf 128723) (lf 128723)) (node (lf 202005) (lf 16785836371976) (lf 202005) (lf 202005)))) (node (node (node (lf 68101) (lf 215373) (lf 6909212438330380) (lf 68101)) (node (lf 30913938566) (lf 17061789079568) (lf 30913938566) (lf 30913938566)) (node (lf 5840189336935760900) (lf 13217258045484) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64869095) (lf 15972892200996) (lf 64869095) (lf 64869095))) (node (node (lf 44899979) (lf 11841665259536) (lf 12254925841450) (lf 44899979)) (node (lf 31856089771) (lf 8740313239693336) (lf 31856089771) (lf 31856089771)) (node (lf 7825252091006094) (lf 15417623494710) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 28627505) (lf 15972895871026) (lf 28627505) (lf 28627505))) (node (node (lf 23798817421) (lf 42794024) (lf 7330466323521574) (lf 23798817421)) (node (lf 10770410849977362) (lf 28487231516) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 126681) (lf 58500668) (lf 126681) (lf 126681)) (node (lf 65918651) (lf 9776435043336) (lf 65918651) (lf 65918651))) (node (node (lf 8194897421) (lf 15421668114516) (lf 16380765699132) (lf 8194897421)) (node (lf 17205419660442) (lf 24979725352) (lf 17205419660442) (lf 17205419660442)) (node (lf 114271) (lf 28357195790) (lf 114271) (lf 114271)) (node (lf 215327) (lf 8383657542163468) (lf 215327) (lf 215327)))) (node (node (node (lf 51714693) (lf 210267) (lf 8385307078052878) (lf 51714693)) (node (lf 7661177353) (lf 20434139160) (lf 7661177353) (lf 7661177353)) (node (lf 14112034313) (lf 14591647590444) (lf 14112034313) (lf 14112034313)) (node (lf 33347194084) (lf 15972892725286) (lf 33347194084) (lf 33347194084))) (node (node (lf 11839114384516) (lf 13421544225816) (lf 27959271484) (lf 11839114384516)) (node (lf 14911036971) (lf 19943452) (lf 14911036971) (lf 14911036971)) (node (lf 21273161) (lf 8741142436823098) (lf 21273161) (lf 21273161)) (node (lf 125557) (lf 32804497464) (lf 125557) (lf 125557))) (node (node (lf 76309) (lf 33337176110) (lf 8174891796815914) (lf 76309)) (node (lf 64054436) (lf 6767240414255134) (lf 64054436) (lf 64054436)) (node (lf 23374361) (lf 29966233608) (lf 23374361) (lf 23374361)) (node (lf 65121) (lf 16376746007560) (lf 65121) (lf 65121))) (node (node (lf 7824008820896918) (lf 19339425808) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17062723127) (lf 15418957791272) (lf 17062723127) (lf 17062723127)) (node (lf 52837) (lf 14523739169812) (lf 52837) (lf 52837)) (node (lf 199979) (lf 14315162738700) (lf 199979) (lf 199979)))) (node (node (node (lf 52240007) (lf 199021) (lf 21513662484) (lf 52240007)) (node (lf 25144153739) (lf 6767239608948760) (lf 25144153739) (lf 25144153739)) (node (lf 31327621769) (lf 15418957791278) (lf 31327621769) (lf 31327621769)) (node (lf 61707947) (lf 14527771484202) (lf 61707947) (lf 61707947))) (node (node (lf 27824824975) (lf 24470383644) (lf 8174203796737060) (lf 27824824975)) (node (lf 14914706959) (lf 23118501916) (lf 14914706959) (lf 14914706959)) (node (lf 15421268398224) (lf 8741143242129472) (lf 15421268398224) (lf 15421268398224)) (node (lf 125669) (lf 15971288404030) (lf 125669) (lf 125669))) (node (node (lf 40185479) (lf 15419384053818) (lf 6909216464862250) (lf 40185479)) (node (lf 16930540709030) (lf 6768202486936606) (lf 16930540709030) (lf 16930540709030)) (node (lf 48733) (lf 15344344246284) (lf 48733) (lf 48733)) (node (lf 201993) (lf 7330049980126216) (lf 201993) (lf 201993))) (node (node (lf 15418974878872) (lf 15412515328016) (lf 15418974878872) (lf 15418974878872)) (node (lf 25954184863) (lf 28487231528) (lf 25954184863) (lf 25954184863)) (node (lf 118467) (lf 29973626916) (lf 118467) (lf 118467)) (node (lf 210231) (lf 11426238319628) (lf 210231) (lf 210231))))) (node (node (node (node (lf 75397) (lf 206149) (lf 8175025209238540) (lf 75397)) (node (lf 85543) (lf 8738525459543056) (lf 85543) (lf 85543)) (node (lf 50691248) (lf 12530063273004) (lf 50691248) (lf 50691248)) (node (lf 61196965) (lf 15348108648484) (lf 61196965) (lf 61196965))) (node (node (lf 13763258682500) (lf 201607) (lf 22053681188) (lf 13763258682500)) (node (lf 6588484109) (lf 13214573690904) (lf 6588484109) (lf 6588484109)) (node (lf 5984022775292528652) (lf 12806283359286) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62770382) (lf 16247773255728) (lf 62770382) (lf 62770382))) (node (node (lf 19499129481) (lf 26213914654) (lf 15964957603876) (lf 19499129481)) (node (lf 12866065) (lf 25802866716) (lf 12866065) (lf 12866065)) (node (lf 48729) (lf 28487231564) (lf 48729) (lf 48729)) (node (lf 17144231350488) (lf 11013942417416) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 14864921996424) (lf 27700010060) (lf 8390122004863024) (lf 14864921996424)) (node (lf 16525326907) (lf 17063669723166) (lf 16525326907) (lf 16525326907)) (node (lf 128667) (lf 15344344770574) (lf 128667) (lf 128667)) (node (lf 213273) (lf 16236078462984) (lf 213273) (lf 213273)))) (node (node (node (lf 5511685) (lf 213327) (lf 8598062311177228) (lf 5511685)) (node (lf 7661178405) (lf 7895887229528080) (lf 7661178405) (lf 7661178405)) (node (lf 15694935983236) (lf 13767013863468) (lf 15694935983236) (lf 15694935983236)) (node (lf 62770855) (lf 14522670142502) (lf 62770855) (lf 62770855))) (node (node (lf 7118946179815563) (lf 13425300239376) (lf 14316510158890) (lf 7118946179815563)) (node (lf 23801973389) (lf 17062864416792) (lf 23801973389) (lf 23801973389)) (node (lf 107089) (lf 13219137093690) (lf 107089) (lf 107089)) (node (lf 53841) (lf 55343160) (lf 53841) (lf 53841))) (node (node (lf 28093784713) (lf 15416291016748) (lf 15965226037286) (lf 28093784713)) (node (lf 49114803) (lf 11840967954462) (lf 49114803) (lf 49114803)) (node (lf 108183) (lf 14519709476872) (lf 108183) (lf 108183)) (node (lf 65661164) (lf 6906325683415048) (lf 65661164) (lf 65661164))) (node (node (lf 9998691925767188) (lf 17072537792608) (lf 16245742149692) (lf 9998691925767188)) (node (lf 8740166173) (lf 33317477416) (lf 8740166173) (lf 8740166173)) (node (lf 48671) (lf 15352397864974) (lf 48671) (lf 48671)) (node (lf 198949) (lf 6273007517968396) (lf 198949) (lf 198949)))) (node (node (node (lf 69127) (lf 207763) (lf 6697281838933006) (lf 69127)) (node (lf 14107828777) (lf 8736602387921944) (lf 14107828777) (lf 14107828777)) (node (lf 5911824443228325896) (lf 12806265531438) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 120427) (lf 16385209588774) (lf 120427) (lf 120427))) (node (node (lf 23122482308) (lf 13424765463576) (lf 32791128124) (lf 23122482308)) (node (lf 8468585999) (lf 33317474332) (lf 8468585999) (lf 8468585999)) (node (lf 21273105) (lf 8739493974675520) (lf 21273105) (lf 21273105)) (node (lf 25579378755668) (lf 29981968444) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 9716662896962052) (lf 26220206134) (lf 22832771114) (lf 9716662896962052)) (node (lf 8470687283) (lf 8737565265909790) (lf 8470687283) (lf 8470687283)) (node (lf 23368217) (lf 15349980363784) (lf 23368217) (lf 23368217)) (node (lf 62017) (lf 8314800089090056) (lf 62017) (lf 62017))) (node (node (lf 21650813585) (lf 17061789054992) (lf 21650813585) (lf 21650813585)) (node (lf 8471211567) (lf 15420031537192) (lf 8471211567) (lf 8471211567)) (node (lf 54887) (lf 14525349788692) (lf 54887) (lf 54887)) (node (lf 208171) (lf 16789063919628) (lf 208171) (lf 208171)))) (node (node (node (lf 3359904263) (lf 215409) (lf 16376749153300) (lf 3359904263)) (node (lf 16105367230114) (lf 7470927055968280) (lf 16105367230114) (lf 16105367230114)) (node (lf 8177095005538440) (lf 17069305270318) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12814616116631596) (lf 16247771682858) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 14177456430730) (lf 26222821404) (lf 7330053738222628) (lf 14177456430730)) (node (lf 90673) (lf 28476202012) (lf 90673) (lf 90673)) (node (lf 109267) (lf 14595394672712) (lf 109267) (lf 109267)) (node (lf 31780407) (lf 16385215880254) (lf 31780407) (lf 31780407))) (node (node (lf 48049799) (lf 13770118172736) (lf 8601364872617002) (lf 48049799)) (node (lf 8739122729) (lf 12803062133790) (lf 8739122729) (lf 8739122729)) (node (lf 63051) (lf 14522663326732) (lf 63051) (lf 63051)) (node (lf 203021) (lf 12112896221192) (lf 203021) (lf 203021))) (node (node (lf 20003) (lf 6415394811697168) (lf 20003) (lf 20003)) (node (lf 25819968670) (lf 12530044394540) (lf 25819968670) (lf 25819968670)) (node (lf 124611) (lf 29975199786) (lf 124611) (lf 124611)) (node (lf 202041) (lf 11701117277196) (lf 202041) (lf 202041))))) (node (node (node (node (lf 75399) (lf 211273) (lf 16786373242892) (lf 75399)) (node (lf 5298136284355380230) (lf 13213499949072) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 36419) (lf 8738529217639468) (lf 36419) (lf 36419)) (node (lf 64342725) (lf 29973573668) (lf 64342725) (lf 64342725))) (node (node (lf 71179) (lf 213375) (lf 11704633152550) (lf 71179)) (node (lf 14642600461) (lf 14176633788440) (lf 14642600461) (lf 14642600461)) (node (lf 106063) (lf 13768356040758) (lf 106063) (lf 106063)) (node (lf 29153841) (lf 28366630962) (lf 29153841) (lf 29153841))) (node (node (lf 21647138441) (lf 15419376713758) (lf 8177090014781476) (lf 21647138441)) (node (lf 50422444) (lf 28476217372) (lf 50422444) (lf 50422444)) (node (lf 42567) (lf 8740320487450702) (lf 42567) (lf 42567)) (node (lf 33484820696) (lf 6202088480577544) (lf 33484820696) (lf 33484820696))) (node (node (lf 15481371) (lf 33337176140) (lf 27938289720) (lf 15481371)) (node (lf 8471209515) (lf 13217241782312) (lf 8471209515) (lf 8471209515)) (node (lf 25475661) (lf 14522126978062) (lf 25475661) (lf 25475661)) (node (lf 211229) (lf 8176261622958088) (lf 211229) (lf 211229)))) (node (node (node (lf 18098693) (lf 211285) (lf 8600948529221644) (lf 18098693)) (node (lf 6587436553) (lf 15412523221008) (lf 6587436553) (lf 6587436553)) (node (lf 20746823) (lf 17065547175980) (lf 20746823) (lf 20746823)) (node (lf 119401) (lf 28363485222) (lf 119401) (lf 119401))) (node (node (lf 6047408653) (lf 14182422453264) (lf 23664293936) (lf 6047408653)) (node (lf 12117892221068) (lf 17063668104220) (lf 12117892221068) (lf 12117892221068)) (node (lf 10892384785) (lf 14181197191226) (lf 10892384785) (lf 10892384785)) (node (lf 12955422593949744) (lf 28371355704) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 75283) (lf 26217610284) (lf 15965226039334) (lf 75283)) (node (lf 63796915) (lf 13215362732062) (lf 63796915) (lf 63796915)) (node (lf 126663) (lf 14522125405192) (lf 126663) (lf 126663)) (node (lf 64084188) (lf 11428943645704) (lf 64084188) (lf 64084188))) (node (node (lf 10069194215795726) (lf 33328790648) (lf 16798721298492) (lf 10069194215795726)) (node (lf 21723960596508) (lf 17066889341992) (lf 21723960596508) (lf 21723960596508)) (node (lf 115297) (lf 16383592684558) (lf 115297) (lf 115297)) (node (lf 207141) (lf 8313701114325004) (lf 207141) (lf 207141)))) (node (node (node (lf 10231303) (lf 217441) (lf 14312731080718) (lf 10231303)) (node (lf 5335924988247820296) (lf 13764315336728) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 31327621831) (lf 24460684334) (lf 31327621831) (lf 31327621831)) (node (lf 62773995) (lf 14523744937002) (lf 62773995) (lf 62773995))) (node (node (lf 10611335695) (lf 14182424550424) (lf 16795511613520) (lf 10611335695)) (node (lf 6319525391) (lf 12804923349020) (lf 6319525391) (lf 6319525391)) (node (lf 25469457) (lf 17068231530560) (lf 25469457) (lf 25469457)) (node (lf 64349909) (lf 31197024316) (lf 64349909) (lf 64349909))) (node (node (lf 55915157) (lf 17068650459190) (lf 16790399774762) (lf 55915157)) (node (lf 5588619561984085014) (lf 13215362735134) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 65385173) (lf 15971274248200) (lf 65385173) (lf 65385173)) (node (lf 199555) (lf 7329775102217224) (lf 199555) (lf 199555))) (node (node (lf 30241275537) (lf 10877016751120) (lf 30241275537) (lf 30241275537)) (node (lf 17062196783) (lf 30089975848) (lf 17062196783) (lf 17062196783)) (node (lf 6381115388755739682) (lf 15352399437844) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 198961) (lf 11288799365132) (lf 198961) (lf 198961)))) (node (node (node (lf 9808654857) (lf 199029) (lf 11702191019028) (lf 9808654857)) (node (lf 88621) (lf 14588952206360) (lf 88621) (lf 88621)) (node (lf 104011) (lf 33317492782) (lf 104011) (lf 104011)) (node (lf 122479) (lf 14523746509872) (lf 122479) (lf 122479))) (node (node (lf 2285640201) (lf 28496930844) (lf 12116654317604) (lf 2285640201)) (node (lf 12869165) (lf 12806265531420) (lf 12869165) (lf 12869165)) (node (lf 109141) (lf 7895482428857416) (lf 109141) (lf 109141)) (node (lf 65400503) (lf 15972903735376) (lf 65400503) (lf 65400503))) (node (node (lf 9855475836790792) (lf 15418975371328) (lf 13080339183664) (lf 9855475836790792)) (node (lf 16255315497) (lf 7895064474849310) (lf 16255315497) (lf 16255315497)) (node (lf 113363) (lf 29967282188) (lf 113363) (lf 113363)) (node (lf 197903) (lf 12250336224264) (lf 197903) (lf 197903))) (node (node (lf 85667) (lf 7470925982226448) (lf 85667) (lf 85667)) (node (lf 8740698681) (lf 23105395756) (lf 8740698681) (lf 8740698681)) (node (lf 28627557) (lf 58540088) (lf 28627557) (lf 28627557)) (node (lf 199997) (lf 8315212942824460) (lf 199997) (lf 199997)))))) (node (node (node (node (node (lf 5637) (lf 211265) (lf 6908250365648908) (lf 5637)) (node (lf 10280714513697314) (lf 12801165253648) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8740172337) (lf 6767929488075820) (lf 8740172337) (lf 8740172337)) (node (lf 28625445) (lf 31985818707) (lf 28625445) (lf 28625445))) (node (node (lf 4758337233298133510) (lf 203659) (lf 12114507882516) (lf 4758337233298133510)) (node (lf 8199099941) (lf 8738251655375896) (lf 8199099941) (lf 8199099941)) (node (lf 16108059722890) (lf 27681922094) (lf 16108059722890) (lf 16108059722890)) (node (lf 33349167) (lf 29976721456) (lf 33349167) (lf 33349167))) (node (node (lf 10876099081) (lf 51182620) (lf 8385997225615396) (lf 10876099081)) (node (lf 17064495) (lf 24984450076) (lf 17064495) (lf 17064495)) (node (lf 6128982939130169364) (lf 15420039413832) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 31779433) (lf 16248993536104) (lf 31779433) (lf 31779433))) (node (node (lf 9857679021582344) (lf 26222853184) (lf 16378886649904) (lf 9857679021582344)) (node (lf 10981929802813464) (lf 21239470110) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 128735) (lf 15350786721804) (lf 128735) (lf 128735)) (node (lf 220433) (lf 15961199505416) (lf 220433) (lf 220433)))) (node (node (node (lf 83603) (lf 203083) (lf 16236615333900) (lf 83603)) (node (lf 31052353159) (lf 13763255767056) (lf 31052353159) (lf 31052353159)) (node (lf 11428729413) (lf 7472304129867820) (lf 11428729413) (lf 11428729413)) (node (lf 29150759) (lf 15350793013284) (lf 29150759) (lf 29150759))) (node (node (lf 37558923) (lf 13420736819216) (lf 16240118650918) (lf 37558923)) (node (lf 5408123594653062156) (lf 7473263518194712) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 6020685853485730830) (lf 7895892329801782) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29139505) (lf 15349991373874) (lf 29139505) (lf 29139505))) (node (node (lf 28097979023) (lf 26222821416) (lf 12116922753062) (lf 28097979023)) (node (lf 91699) (lf 27681922076) (lf 91699) (lf 91699)) (node (lf 111315) (lf 15421650026580) (lf 111315) (lf 111315)) (node (lf 128747) (lf 7327988395808776) (lf 128747) (lf 128747))) (node (node (lf 49100435) (lf 17070130262094) (lf 15968447265848) (lf 49100435)) (node (lf 13081846043802) (lf 17065547159592) (lf 13081846043802) (lf 13081846043802)) (node (lf 59095765) (lf 14523737596942) (lf 59095765) (lf 59095765)) (node (lf 220445) (lf 8389841758244872) (lf 220445) (lf 220445)))) (node (node (node (lf 51712645) (lf 210263) (lf 11289068849166) (lf 51712645)) (node (lf 7663276581) (lf 14588952197144) (lf 7663276581) (lf 7663276581)) (node (lf 102985) (lf 14179330726956) (lf 102985) (lf 102985)) (node (lf 6489412817325690920) (lf 14526159816742) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 4830535838627795972) (lf 21915302928) (lf 31180509240) (lf 4830535838627795972)) (node (lf 6589011495) (lf 24979722268) (lf 6589011495) (lf 6589011495)) (node (lf 13040393745) (lf 7895892866672698) (lf 13040393745) (lf 13040393745)) (node (lf 64349875) (lf 31733897272) (lf 64349875) (lf 64349875))) (node (node (lf 47000211) (lf 30107549742) (lf 12117460672554) (lf 47000211)) (node (lf 64317077) (lf 11840968480798) (lf 64317077) (lf 64317077)) (node (lf 25473621) (lf 14523736024072) (lf 25473621) (lf 25473621)) (node (lf 65145) (lf 14315161690120) (lf 65145) (lf 65145))) (node (node (lf 25677872783) (lf 10464720859152) (lf 25677872783) (lf 25677872783)) (node (lf 17062723131) (lf 24997557288) (lf 17062723131) (lf 17062723131)) (node (lf 15491736383648) (lf 14522665423892) (lf 15491736383648) (lf 15491736383648)) (node (lf 207143) (lf 21511565324) (lf 207143) (lf 207143)))) (node (node (node (lf 52236935) (lf 207203) (lf 8600948797657102) (lf 52236935)) (node (lf 5372023466279846922) (lf 20434145304) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31325522569) (lf 17067426214958) (lf 31325522569) (lf 31325522569)) (node (lf 62772939) (lf 14525355555882) (lf 62772939) (lf 62772939))) (node (node (lf 21378702987) (lf 26212367384) (lf 11429459545124) (lf 21378702987)) (node (lf 8468057615) (lf 14591636559900) (lf 8468057615) (lf 8468057615)) (node (lf 30119664840) (lf 7895893671979072) (lf 30119664840) (lf 30119664840)) (node (lf 65399525) (lf 32804497468) (lf 65399525) (lf 65399525))) (node (node (lf 14433815) (lf 14182433463354) (lf 16240641865770) (lf 14433815)) (node (lf 25683644055) (lf 6556821374921758) (lf 25683644055) (lf 25683644055)) (node (lf 65385161) (lf 16385201724424) (lf 65385161) (lf 65385161)) (node (lf 209815) (lf 11700580406280) (lf 209815) (lf 209815))) (node (node (lf 30249665169) (lf 19339431952) (lf 30249665169) (lf 30249665169)) (node (lf 17062190623) (lf 27681922088) (lf 17062190623) (lf 17062190623)) (node (lf 117411) (lf 16383594257428) (lf 117411) (lf 117411)) (node (lf 199987) (lf 8314800625960972) (lf 199987) (lf 199987))))) (node (node (node (node (lf 4650039322884967428) (lf 198981) (lf 8597100238495756) (lf 4650039322884967428)) (node (lf 45435525) (lf 8738250581634064) (lf 45435525) (lf 45435525)) (node (lf 11263474171670576) (lf 7471616935095340) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 62247653) (lf 15346766466084) (lf 62247653) (lf 62247653))) (node (node (lf 27017945737) (lf 217465) (lf 11429486808100) (lf 27017945737)) (node (lf 14645746219) (lf 12802256827416) (lf 14645746219) (lf 14645746219)) (node (lf 14651005453) (lf 17072526508078) (lf 14651005453) (lf 14651005453)) (node (lf 62772454) (lf 14527773057072) (lf 62772454) (lf 62772454))) (node (node (lf 9575653213215756) (lf 13425303909406) (lf 16789594468388) (lf 9575653213215756)) (node (lf 17064493) (lf 24997557276) (lf 17064493) (lf 17064493)) (node (lf 8600134121530516) (lf 27681922124) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6777679273082794040) (lf 16386969361516) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 11015690987656) (lf 14595423774792) (lf 8319478382252080) (lf 11015690987656)) (node (lf 95803) (lf 14589768542238) (lf 95803) (lf 95803)) (node (lf 108187) (lf 16385202773004) (lf 108187) (lf 108187)) (node (lf 205077) (lf 13074970474504) (lf 205077) (lf 205077)))) (node (node (node (lf 3412485) (lf 216397) (lf 7331424906542092) (lf 3412485)) (node (lf 15829951136902) (lf 19360421904) (lf 15829951136902) (lf 15829951136902)) (node (lf 28641168005) (lf 7472853885685804) (lf 28641168005) (lf 28641168005)) (node (lf 61198023) (lf 16247770109988) (lf 61198023) (lf 61198023))) (node (node (lf 53288587) (lf 13423421184016) (lf 22858985514) (lf 53288587)) (node (lf 23264578189) (lf 14588963235864) (lf 23264578189) (lf 23264578189)) (node (lf 8389164252632206) (lf 17066890948662) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 55889) (lf 16246163167282) (lf 55889) (lf 55889))) (node (node (lf 28093784717) (lf 51182632) (lf 8174891259944998) (lf 28093784717)) (node (lf 10774259678340642) (lf 17072526508060) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 111255) (lf 15343269451784) (lf 111255) (lf 111255)) (node (lf 65923821) (lf 7328125834763272) (lf 65923821) (lf 65923821))) (node (node (lf 8194894349) (lf 17070935568468) (lf 14319978842172) (lf 8194894349)) (node (lf 17205014647962) (lf 25786604584) (lf 17205014647962) (lf 17205014647962)) (node (lf 49759) (lf 29967808526) (lf 49759) (lf 49759)) (node (lf 217375) (lf 11015017211916) (lf 217375) (lf 217375)))) (node (node (node (lf 43330181) (lf 212315) (lf 11701385712654) (lf 43330181)) (node (lf 14107824677) (lf 10878088920088) (lf 14107824677) (lf 14107824677)) (node (lf 10890807817) (lf 8741140557774892) (lf 10890807817) (lf 10890807817)) (node (lf 31333140680) (lf 16246160021542) (lf 31333140680) (lf 31333140680))) (node (node (lf 19364385924) (lf 11841667356696) (lf 31180509244) (lf 19364385924)) (node (lf 8468586023) (lf 27669319708) (lf 8468586023) (lf 8468586023)) (node (lf 10891858449) (lf 15418160365626) (lf 10891858449) (lf 10891858449)) (node (lf 16271067733) (lf 28369779772) (lf 16271067733) (lf 16271067733))) (node (node (lf 11416121877) (lf 42794030) (lf 8315629286219818) (lf 11416121877)) (node (lf 64054420) (lf 11840976345118) (lf 64054420) (lf 64054420)) (node (lf 31769177) (lf 28355622920) (lf 31769177) (lf 31769177)) (node (lf 65089) (lf 11288263542792) (lf 65089) (lf 65089))) (node (node (lf 7824008820896910) (lf 12801165244432) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8740691487) (lf 17068231524392) (lf 8740691487) (lf 8740691487)) (node (lf 54885) (lf 28358766612) (lf 54885) (lf 54885)) (node (lf 203051) (lf 15964430192652) (lf 203051) (lf 203051)))) (node (node (node (lf 43855495) (lf 203117) (lf 21513664532) (lf 43855495)) (node (lf 31590275755) (lf 7048714587756568) (lf 31590275755) (lf 31590275755)) (node (lf 31329718921) (lf 17068231524398) (lf 31329718921) (lf 31329718921)) (node (lf 8812479994762410) (lf 15971283161130) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10877042234502) (lf 24445217820) (lf 8314941286140964) (lf 10877042234502)) (node (lf 5442533085787212814) (lf 24441805852) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 30119661712) (lf 15418965672000) (lf 30119661712) (lf 30119661712)) (node (lf 125653) (lf 15972899016766) (lf 125653) (lf 125653))) (node (node (lf 48050839) (lf 17068651507770) (lf 8598066337709098) (lf 48050839)) (node (lf 16930540709014) (lf 7049677465744414) (lf 16930540709014) (lf 16930540709014)) (node (lf 47691) (lf 29972568076) (lf 47691) (lf 47691)) (node (lf 206089) (lf 8174474916549640) (lf 206089) (lf 206089))) (node (node (lf 15418974878864) (lf 17061789061136) (lf 15418974878864) (lf 15418974878864)) (node (lf 25684700831) (lf 17072526508072) (lf 25684700831) (lf 25684700831)) (node (lf 124651) (lf 28363538470) (lf 124651) (lf 124651)) (node (lf 214327) (lf 11426239368204) (lf 214327) (lf 214327))))) (node (node (node (node (lf 83589) (lf 209221) (lf 18806239244) (lf 83589)) (node (lf 7394316839) (lf 12801183085584) (lf 7394316839) (lf 7394316839)) (node (lf 50691232) (lf 6768204365984812) (lf 50691232) (lf 50691232)) (node (lf 64346853) (lf 14523743364132) (lf 64346853) (lf 64346853))) (node (node (lf 13764332424324) (lf 213919) (lf 14315704852516) (lf 13764332424324)) (node (lf 14642600485) (lf 7895063669542936) (lf 14642600485) (lf 14642600485)) (node (lf 5984585725245949964) (lf 7894517940256822) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 32139496654) (lf 16383601597488) (lf 32139496654) (lf 32139496654))) (node (node (lf 21647138445) (lf 14182426123294) (lf 16239836559396) (lf 21647138445)) (node (lf 17064465) (lf 15420031537180) (lf 17064465) (lf 17064465)) (node (lf 45639) (lf 17072526508108) (lf 45639) (lf 45639)) (node (lf 33484826856) (lf 5779876012365832) (lf 33484826856) (lf 33484826856))) (node (node (lf 14864921995400) (lf 28496930892) (lf 15966836650034) (lf 14864921995400)) (node (lf 8202774059) (lf 23097530408) (lf 8202774059) (lf 8202774059)) (node (lf 8811378329097370) (lf 29972569102) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 214297) (lf 16373517940744) (lf 214297) (lf 214297)))) (node (node (node (lf 9705989) (lf 215375) (lf 8177086793555980) (lf 9705989)) (node (lf 5513169417) (lf 8740312165951504) (lf 5513169417) (lf 5513169417)) (node (lf 8036632260609156) (lf 14179318143020) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64868007) (lf 15347303863334) (lf 64868007) (lf 64868007))) (node (node (lf 72205) (lf 13216054804496) (lf 15965777612842) (lf 72205)) (node (lf 31856089765) (lf 11840967949340) (lf 31856089765) (lf 31856089765)) (node (lf 10892384841) (lf 7472855764734010) (lf 10892384841) (lf 10892384841)) (node (lf 53809) (lf 58488888) (lf 53809) (lf 53809))) (node (node (lf 28097979017) (lf 15416273438252) (lf 16240104992806) (lf 28097979017)) (node (lf 48064147) (lf 21218480158) (lf 48064147) (lf 48064147)) (node (lf 114375) (lf 29972566024) (lf 114375) (lf 114375)) (node (lf 65661148) (lf 7328538151626760) (lf 65661148) (lf 65661148))) (node (node (lf 9998691925767180) (lf 17072546181216) (lf 16383181627452) (lf 9998691925767180)) (node (lf 11122667829090332) (lf 33053736) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 115423) (lf 15971275821070) (lf 115423) (lf 115423)) (node (lf 199973) (lf 10189288777740) (lf 199973) (lf 199973)))) (node (node (node (lf 3936775) (lf 211297) (lf 19074674702) (lf 3936775)) (node (lf 14105727497) (lf 10878111464472) (lf 14105727497) (lf 14105727497)) (node (lf 5912387943877872648) (lf 13218583964718) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29153899) (lf 16795915839526) (lf 29153899) (lf 29153899))) (node (node (lf 23123270276) (lf 13425302336536) (lf 16381584137284) (lf 23123270276)) (node (lf 14914708015) (lf 33050652) (lf 14914708015) (lf 14914708015)) (node (lf 25469513) (lf 13769698218048) (lf 25469513) (lf 25469513)) (node (lf 25579782195284) (lf 28374507580) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 40184467) (lf 14182432414774) (lf 13491852308522) (lf 40184467)) (node (lf 7664854567) (lf 11840989452318) (lf 7664854567) (lf 7664854567)) (node (lf 31765017) (lf 14526151952392) (lf 31765017) (lf 31765017)) (node (lf 31769153) (lf 6203875186985992) (lf 31769153) (lf 31769153))) (node (node (lf 25946308249) (lf 19360397328) (lf 25946308249) (lf 25946308249)) (node (lf 8471211551) (lf 17069305270312) (lf 8471211551) (lf 8471211551)) (node (lf 58983) (lf 15349983509524) (lf 58983) (lf 58983)) (node (lf 211245) (lf 5851894561392652) (lf 211245) (lf 211245)))) (node (node (node (lf 5509489161) (lf 216433) (lf 6203876797598740) (lf 5509489161)) (node (lf 16103487915146) (lf 7893139524179992) (lf 16103487915146) (lf 16103487915146)) (node (lf 8177644761352328) (lf 26876612654) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248621) (lf 16383600024618) (lf 62248621) (lf 62248621))) (node (node (lf 14177456430726) (lf 26894700572) (lf 8174478674646052) (lf 14177456430726)) (node (lf 6589012521) (lf 30089960476) (lf 6589012521) (lf 6589012521)) (node (lf 108227) (lf 15420031539272) (lf 108227) (lf 108227)) (node (lf 33353271) (lf 16795922131006) (lf 33353271) (lf 33353271))) (node (node (lf 6414433838244998) (lf 26222827584) (lf 23638077488) (lf 6414433838244998)) (node (lf 8739122713) (lf 7894514719031326) (lf 8739122713) (lf 8739122713)) (node (lf 38427) (lf 15347297047564) (lf 38427) (lf 38427)) (node (lf 204045) (lf 12112897269768) (lf 204045) (lf 204045))) (node (node (lf 22051) (lf 6556132301101072) (lf 22051) (lf 22051)) (node (lf 25819966622) (lf 12804923350060) (lf 25819966622) (lf 25819966622)) (node (lf 100003) (lf 29976772656) (lf 100003) (lf 100003)) (node (lf 205113) (lf 6907838048785420) (lf 205113) (lf 205113))))) (node (node (node (node (lf 99975) (lf 213321) (lf 13075507345420) (lf 99975)) (node (lf 5299825684777029154) (lf 13763242659856) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 101059) (lf 12804941181996) (lf 101059) (lf 101059)) (node (lf 64342693) (lf 28362962980) (lf 64342693) (lf 64342693))) (node (node (lf 3938827) (lf 215423) (lf 22322114598) (lf 3938827)) (node (lf 8199096845) (lf 14588952221720) (lf 8199096845) (lf 8199096845)) (node (lf 14919441935) (lf 14592978753590) (lf 14919441935) (lf 14919441935)) (node (lf 56937) (lf 29977243698) (lf 56937) (lf 56937))) (node (node (lf 23794622089) (lf 17068644167710) (lf 8388196248887332) (lf 23794622089)) (node (lf 46487696) (lf 30089975836) (lf 46487696) (lf 46487696)) (node (lf 60999) (lf 14596210993230) (lf 60999) (lf 60999)) (node (lf 33484296408) (lf 6272457225279496) (lf 33484296408) (lf 33484296408))) (node (node (lf 15482395) (lf 51182668) (lf 31165806648) (lf 15482395)) (node (lf 5660817894048289818) (lf 13766999693352) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 25475613) (lf 15346760698894) (lf 25475613) (lf 25475613)) (node (lf 212253) (lf 8177086256685064) (lf 212253) (lf 212253)))) (node (node (node (lf 18106885) (lf 212309) (lf 11015017736206) (lf 18106885)) (node (lf 14105727527) (lf 17061790674960) (lf 14105727527) (lf 14105727527)) (node (lf 5876288089845695494) (lf 23118518316) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 31773257) (lf 29974097958) (lf 31773257) (lf 31773257))) (node (node (lf 10342375949) (lf 14590444349456) (lf 16378899782704) (lf 10342375949)) (node (lf 16241464267940) (lf 21239446556) (lf 16241464267940) (lf 16241464267940)) (node (lf 13040393801) (lf 14593515624506) (lf 13040393801) (lf 13040393801)) (node (lf 124531) (lf 29985120312) (lf 124531) (lf 124531))) (node (node (lf 13380115) (lf 24445217838) (lf 16240104994854) (lf 13380115)) (node (lf 32664022707) (lf 14177439076382) (lf 32664022707) (lf 32664022707)) (node (lf 102039) (lf 15346759126024) (lf 102039) (lf 102039)) (node (lf 33355375) (lf 11703821554696) (lf 33355375) (lf 33355375))) (node (node (lf 10069198377858070) (lf 33337179256) (lf 16386939738172) (lf 10069198377858070)) (node (lf 97855) (lf 24460684328) (lf 97855) (lf 97855)) (node (lf 12391577405141072) (lf 16385203297294) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 208165) (lf 8384069859026956) (lf 208165) (lf 208165)))) (node (node (node (lf 18632199) (lf 220075) (lf 15962004813838) (lf 18632199)) (node (lf 87595) (lf 20421038104) (lf 87595) (lf 87595)) (node (lf 31325523593) (lf 13219120837678) (lf 31325523593) (lf 31325523593)) (node (lf 65919723) (lf 28364533802) (lf 65919723) (lf 65919723))) (node (node (lf 10615529999) (lf 14594741413912) (lf 16248977021032) (lf 10615529999)) (node (lf 14910510631) (lf 13217241782300) (lf 14910510631) (lf 14910510631)) (node (lf 30253883081) (lf 25802872896) (lf 30253883081) (lf 30253883081)) (node (lf 125683) (lf 31730751548) (lf 125683) (lf 125683))) (node (node (lf 55913093) (lf 24470420534) (lf 13079533877290) (lf 55913093)) (node (lf 5588619561848556566) (lf 14177439079454) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 56994457) (lf 15972884860936) (lf 56994457) (lf 56994457)) (node (lf 201607) (lf 8174200038640648) (lf 201607) (lf 201607))) (node (node (lf 30249665183) (lf 6414432739015696) (lf 30249665183) (lf 30249665183)) (node (lf 17062196767) (lf 33317492776) (lf 17062196767) (lf 17062196767)) (node (lf 118501) (lf 15971277393940) (lf 118501) (lf 118501)) (node (lf 201009) (lf 11288800413708) (lf 201009) (lf 201009)))) (node (node (node (lf 4757210232804084740) (lf 200053) (lf 6696732888421396) (lf 4757210232804084740)) (node (lf 6588487205) (lf 15413589072920) (lf 6588487205) (lf 6588487205)) (node (lf 20748875) (lf 33069102) (lf 20748875) (lf 20748875)) (node (lf 33349227) (lf 15348380230704) (lf 33349227) (lf 33349227))) (node (node (lf 6581132813) (lf 28505319452) (lf 12116655366180) (lf 6581132813)) (node (lf 8737021481) (lf 14592978742300) (lf 8737021481) (lf 8737021481)) (node (lf 15725791765) (lf 7895894745720904) (lf 15725791765) (lf 15725791765)) (node (lf 64874167) (lf 16247781644368) (lf 64874167) (lf 64874167))) (node (node (lf 9857674860046344) (lf 15419385626688) (lf 13492657616944) (lf 9857674860046344)) (node (lf 16255315481) (lf 13765134815262) (lf 16255315481) (lf 16255315481)) (node (lf 113355) (lf 28356671500) (lf 113355) (lf 113355)) (node (lf 211217) (lf 7330599735944200) (lf 211217) (lf 211217))) (node (node (lf 87715) (lf 7893138450438160) (lf 87715) (lf 87715)) (node (lf 8740698673) (lf 14179318127660) (lf 8740698673) (lf 8740698673)) (node (lf 27576901) (lf 58540092) (lf 27576901) (lf 27576901)) (node (lf 203069) (lf 8385581687526412) (lf 203069) (lf 203069)))))) (node (node (node (node (node (lf 9733) (lf 213313) (lf 8174887770284044) (lf 9733)) (node (lf 5263725831013024772) (lf 15412515331088) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17070649) (lf 7049404466883628) (lf 17070649) (lf 17070649)) (node (lf 30722629) (lf 31999213678) (lf 30722629) (lf 30722629))) (node (node (lf 4758337233298133508) (lf 211321) (lf 8174888844025876) (lf 4758337233298133508)) (node (lf 6051088909) (lf 12527378918424) (lf 6051088909) (lf 6051088909)) (node (lf 10354461197) (lf 15421642156078) (lf 10354461197) (lf 10354461197)) (node (lf 29138479) (lf 15349990849584) (lf 29138479) (lf 29138479))) (node (node (lf 10884489741) (lf 11840967951902) (lf 22027464740) (lf 10884489741)) (node (lf 12869137) (lf 14181197181980) (lf 12869137) (lf 12869137)) (node (lf 32939281045) (lf 17069306867784) (lf 32939281045) (lf 32939281045)) (node (lf 31779385) (lf 16386429344872) (lf 31779385) (lf 31779385))) (node (node (lf 21649239689) (lf 26894702664) (lf 16791205083184) (lf 21649239689)) (node (lf 10985779033828392) (lf 7473264323501086) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 114331) (lf 15352397340684) (lf 114331) (lf 114331)) (node (lf 212243) (lf 16236078460936) (lf 212243) (lf 212243)))) (node (node (node (lf 99987) (lf 211277) (lf 16374054811660) (lf 99987)) (node (lf 24471487622) (lf 14175560046608) (lf 24471487622) (lf 24471487622)) (node (lf 5840188786643076100) (lf 7894516598079532) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27037223) (lf 15352403632164) (lf 27037223) (lf 27037223))) (node (node (lf 44898955) (lf 26210220048) (lf 16377557605414) (lf 44898955)) (node (lf 23801976485) (lf 14176646372376) (lf 23801976485) (lf 23801976485)) (node (lf 32132931215) (lf 14592989767734) (lf 32132931215) (lf 32132931215)) (node (lf 55913) (lf 14527773581362) (lf 55913) (lf 55913))) (node (node (lf 21647137417) (lf 30107549736) (lf 12116923801638) (lf 21647137417)) (node (lf 7933290003) (lf 15421642156060) (lf 7933290003) (lf 7933290003)) (node (lf 114393) (lf 17070917480532) (lf 114393) (lf 114393)) (node (lf 128699) (lf 8313150821636104) (lf 128699) (lf 128699))) (node (node (lf 49100427) (lf 27700034638) (lf 14319173532732) (lf 49100427)) (node (lf 17205419664554) (lf 23118501928) (lf 17205419664554) (lf 17205419664554)) (node (lf 115421) (lf 28357193742) (lf 115421) (lf 115421)) (node (lf 210207) (lf 6202226456402956) (lf 210207) (lf 210207)))) (node (node (node (lf 39131781) (lf 214359) (lf 11426507803662) (lf 39131781)) (node (lf 6587435529) (lf 15413589063704) (lf 6587435529) (lf 6587435529)) (node (lf 14112034373) (lf 7895890987624492) (lf 14112034373) (lf 14112034373)) (node (lf 33481412297) (lf 14527770435622) (lf 33481412297) (lf 33481412297))) (node (node (lf 4830535840238408708) (lf 26210270224) (lf 31717382200) (lf 4830535840238408708)) (node (lf 8468586027) (lf 25786601500) (lf 8468586027) (lf 8468586027)) (node (lf 21274129) (lf 8740317803096122) (lf 21274129) (lf 21274129)) (node (lf 64874163) (lf 31999188024) (lf 64874163) (lf 64874163))) (node (node (lf 47003283) (lf 30115938350) (lf 6908254392180778) (lf 47003283)) (node (lf 64309909) (lf 6415396690745374) (lf 64309909) (lf 64309909)) (node (lf 23374409) (lf 15348369744904) (lf 23374409) (lf 23374409)) (node (lf 33354337) (lf 15964429144072) (lf 33354337) (lf 33354337))) (node (node (lf 25677344399) (lf 19337852944) (lf 25677344399) (lf 25677344399)) (node (lf 8740695599) (lf 13769684058152) (lf 8740695599) (lf 8740695599)) (node (lf 15491736379552) (lf 14523470733332) (lf 15491736379552) (lf 15491736379552)) (node (lf 216361) (lf 21511567372) (lf 216361) (lf 216361)))) (node (node (node (lf 39657095) (lf 209251) (lf 11428946791444) (lf 39657095)) (node (lf 5372024290913567754) (lf 11840163174424) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31329723081) (lf 24997557294) (lf 31329723081) (lf 31329723081)) (node (lf 62772907) (lf 15349989276714) (lf 62772907) (lf 62772907))) (node (node (lf 27821153931) (lf 26213891100) (lf 11429460593700) (lf 27821153931)) (node (lf 14914706983) (lf 15416273426460) (lf 14914706983) (lf 14914706983)) (node (lf 28105609360) (lf 8740318608402496) (lf 28105609360) (lf 28105609360)) (node (lf 65399509) (lf 14526166108222) (lf 65399509) (lf 65399509))) (node (node (lf 40185491) (lf 14593536337978) (lf 16378081343530) (lf 40185491)) (node (lf 33201942183) (lf 6767927609027614) (lf 33201942183) (lf 33201942183)) (node (lf 56988313) (lf 15343538936844) (lf 56988313) (lf 56988313)) (node (lf 222127) (lf 6696731277808648) (lf 222127) (lf 222127))) (node (node (lf 13215790084240) (lf 19347296272) (lf 13215790084240) (lf 13215790084240)) (node (lf 25954186935) (lf 15421642156072) (lf 25954186935) (lf 25954186935)) (node (lf 120551) (lf 16795911120916) (lf 120551) (lf 120551)) (node (lf 202035) (lf 8385169370662924) (lf 202035) (lf 202035))))) (node (node (node (node (lf 69253) (lf 202053) (lf 12250872046604) (lf 69253)) (node (lf 60119717) (lf 12526305176592) (lf 60119717) (lf 60119717)) (node (lf 25954181793) (lf 7893829403307052) (lf 25954181793) (lf 25954181793)) (node (lf 64344805) (lf 14522669618212) (lf 64344805) (lf 64344805))) (node (node (lf 10464723799172) (lf 221561) (lf 11704364717092) (lf 10464723799172)) (node (lf 14641550861) (lf 7894513913724952) (lf 14641550861) (lf 14641550861)) (node (lf 14649952781) (lf 30097850414) (lf 14649952781) (lf 14649952781)) (node (lf 32139496654) (lf 15352406777904) (lf 32139496654) (lf 32139496654))) (node (node (lf 9575653213215752) (lf 13426109218846) (lf 13078728570916) (lf 9575653213215752)) (node (lf 12868113) (lf 15418957791260) (lf 12868113) (lf 12868113)) (node (lf 8599858840176788) (lf 15421642156108) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33485089513) (lf 16799286225004) (lf 33485089513) (lf 33485089513))) (node (node (lf 14864921996436) (lf 17069324955720) (lf 8389847126954032) (lf 14864921996436)) (node (lf 8471737907) (lf 8741138678726686) (lf 8471737907) (lf 8471737907)) (node (lf 128715) (lf 16797519636492) (lf 128715) (lf 128715)) (node (lf 208149) (lf 14311925774344) (lf 208149) (lf 208149)))) (node (node (node (lf 9703941) (lf 218445) (lf 8175849842965516) (lf 9703941)) (node (lf 15829951136902) (lf 7895474912664592) (lf 15829951136902) (lf 15829951136902)) (node (lf 15696547384002) (lf 7895066353897516) (lf 15696547384002) (lf 15696547384002)) (node (lf 61197991) (lf 16383598451748) (lf 61197991) (lf 61197991))) (node (node (lf 44906123) (lf 26210229264) (lf 22858987562) (lf 44906123)) (node (lf 31855040165) (lf 8741137873420312) (lf 31855040165) (lf 31855040165)) (node (lf 8389164252630158) (lf 7894518477127738) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 55857) (lf 16383602121778) (lf 55857) (lf 55857))) (node (node (lf 28097979021) (lf 23128217644) (lf 8385997494050854) (lf 28097979021)) (node (lf 10774259140674578) (lf 30097850396) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 108231) (lf 14518904167432) (lf 108231) (lf 108231)) (node (lf 64346845) (lf 11015016163336) (lf 64346845) (lf 64346845))) (node (node (lf 9996488740972556) (lf 28496952404) (lf 16244131530812) (lf 9996488740972556)) (node (lf 8740173341) (lf 27669322792) (lf 8740173341) (lf 8740173341)) (node (lf 48719) (lf 14525348215822) (lf 48719) (lf 48719)) (node (lf 218399) (lf 5991532539160588) (lf 218399) (lf 218399)))) (node (node (node (lf 51718789) (lf 217435) (lf 12113702576142) (lf 51718789)) (node (lf 14103628297) (lf 6062590089247768) (lf 14103628297) (lf 14103628297)) (node (lf 14112033289) (lf 15416281317420) (lf 14112033289) (lf 14112033289)) (node (lf 33347194056) (lf 16247770634278) (lf 33347194056) (lf 33347194056))) (node (node (lf 11839114384516) (lf 13423423281176) (lf 31717382204) (lf 11839114384516)) (node (lf 6589009423) (lf 28476198940) (lf 6589009423) (lf 6589009423)) (node (lf 25469517) (lf 17067427819578) (lf 25469517) (lf 25469517)) (node (lf 25579782202468) (lf 29980392508) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 9712814068605956) (lf 51182638) (lf 8385998030921770) (lf 9712814068605956)) (node (lf 64047252) (lf 7470927861274654) (lf 64047252) (lf 64047252)) (node (lf 25473561) (lf 29966235656) (lf 25473561) (lf 25473561)) (node (lf 33342017) (lf 7329637663262728) (lf 33342017) (lf 33342017))) (node (node (lf 7824008820894862) (lf 13213483677712) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17062723119) (lf 25802866728) (lf 17062723119) (lf 17062723119)) (node (lf 58981) (lf 29969379348) (lf 58981) (lf 58981)) (node (lf 204075) (lf 16239308101644) (lf 204075) (lf 204075)))) (node (node (node (lf 52252295) (lf 209261) (lf 15964432289812) (lf 52252295)) (node (lf 31590274699) (lf 11840171038744) (lf 31590274699) (lf 31590274699)) (node (lf 8177645701663940) (lf 25802866734) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 121453) (lf 15972893773866) (lf 121453) (lf 121453))) (node (node (lf 7258857692533894) (lf 26220194844) (lf 6204153822991396) (lf 7258857692533894)) (node (lf 5444222897855681574) (lf 24979725340) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 43603) (lf 17068233125952) (lf 43603) (lf 43603)) (node (lf 126583) (lf 16247776925758) (lf 126583) (lf 126583))) (node (node (lf 48049811) (lf 25007291450) (lf 8387372420466730) (lf 48049811)) (node (lf 16929599868054) (lf 7471889933956126) (lf 16929599868054) (lf 16929599868054)) (node (lf 63069) (lf 15346491738124) (lf 63069) (lf 63069)) (node (lf 208137) (lf 8315212405953544) (lf 208137) (lf 208137))) (node (node (lf 15418974875792) (lf 19360403472) (lf 15418974875792) (lf 15418974875792)) (node (lf 13219823971486) (lf 30097850408) (lf 13219823971486) (lf 13219823971486)) (node (lf 120515) (lf 29974151206) (lf 120515) (lf 120515)) (node (lf 198969) (lf 6204150601765900) (lf 198969) (lf 198969))))) (node (node (node (node (lf 99973) (lf 202055) (lf 15961736376332) (lf 99973)) (node (lf 7394315783) (lf 7894512839983120) (lf 7394315783) (lf 7394315783)) (node (lf 50684064) (lf 12804928074796) (lf 50684064) (lf 50684064)) (node (lf 62245573) (lf 15348377084964) (lf 62245573) (lf 62245573))) (node (node (lf 13764334260870) (lf 210303) (lf 15964972306468) (lf 13764334260870)) (node (lf 8200149517) (lf 8739488605966360) (lf 8200149517) (lf 8200149517)) (node (lf 5984586550283113484) (lf 8738942876680246) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 29153897) (lf 16385212210224) (lf 29153897) (lf 29153897))) (node (node (lf 23794622093) (lf 14590448019486) (lf 16377276037156) (lf 23794622093)) (node (lf 5478632320136138768) (lf 17069305270300) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 61017) (lf 30097850444) (lf 61017) (lf 61017)) (node (lf 33484826840) (lf 5850244757067784) (lf 33484826840) (lf 33484826840))) (node (node (lf 79387) (lf 28505319500) (lf 16791473516594) (lf 79387)) (node (lf 8202774043) (lf 12530044393512) (lf 8202774043) (lf 8202774043)) (node (lf 113245) (lf 14521858541582) (lf 113245) (lf 113245)) (node (lf 217369) (lf 7331424369671176) (lf 217369) (lf 217369)))) (node (node (node (lf 18094597) (lf 216399) (lf 8388193027661836) (lf 18094597)) (node (lf 14103629349) (lf 14587889494032) (lf 14103629349) (lf 14103629349)) (node (lf 15696546595972) (lf 14591636576300) (lf 15696546595972) (lf 15696546595972)) (node (lf 60657319) (lf 15348109172774) (lf 60657319) (lf 60657319))) (node (node (lf 3896777227) (lf 13426105548816) (lf 16240655521834) (lf 3896777227)) (node (lf 31856089741) (lf 12528165338140) (lf 31856089741) (lf 31856089741)) (node (lf 13040393805) (lf 8739493169369146) (lf 13040393805) (lf 13040393805)) (node (lf 27566641) (lf 28369779768) (lf 27566641) (lf 27566641))) (node (node (lf 28097987217) (lf 15419380383788) (lf 13078997006374) (lf 28097987217)) (node (lf 63794867) (lf 12528165343262) (lf 63794867) (lf 63794867)) (node (lf 126687) (lf 14521856968712) (lf 126687) (lf 126687)) (node (lf 65657052) (lf 8172963088050184) (lf 65657052) (lf 65657052))) (node (node (lf 9998691925764108) (lf 30107565152) (lf 16248963387452) (lf 9998691925764108)) (node (lf 21723960603692) (lf 12806265531432) (lf 21723960603692) (lf 21723960603692)) (node (lf 114383) (lf 15972886433806) (lf 114383) (lf 114383)) (node (lf 202021) (lf 6695219986180108) (lf 202021) (lf 202021)))) (node (node (node (lf 10228231) (lf 213345) (lf 13075775778830) (lf 10228231)) (node (lf 14107824649) (lf 11840162648088) (lf 14107824649) (lf 14107824649)) (node (lf 5912387943877871624) (lf 15417615608878) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 28628523) (lf 14523476500522) (lf 28628523) (lf 28628523))) (node (node (lf 73231) (lf 13426107645976) (lf 16245755795536) (lf 73231)) (node (lf 14911036943) (lf 23097530396) (lf 14911036943) (lf 14911036943)) (node (lf 13040390673) (lf 14594320930880) (lf 13040390673) (lf 13040390673)) (node (lf 65399539) (lf 29985120316) (lf 65399539) (lf 65399539))) (node (node (lf 55913107) (lf 14594749278262) (lf 14316489175082) (lf 55913107)) (node (lf 8470687271) (lf 12528165346334) (lf 8470687271) (lf 8470687271)) (node (lf 59093717) (lf 14527762571272) (lf 59093717) (lf 59093717)) (node (lf 49729) (lf 11425701448712) (lf 49729) (lf 49729))) (node (node (lf 30241275545) (lf 10877015178256) (lf 30241275545) (lf 30241275545)) (node (lf 17062196791) (lf 26876612648) (lf 17062196791) (lf 17062196791)) (node (lf 58987) (lf 14526155098132) (lf 58987) (lf 58987)) (node (lf 219437) (lf 5992632050796556) (lf 219437) (lf 219437)))) (node (node (node (lf 9804456457) (lf 218023) (lf 6204151675507732) (lf 9804456457)) (node (lf 8245948021818506) (lf 8737564460603416) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8177645701663880) (lf 28476217390) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62245549) (lf 16385210637354) (lf 62245549) (lf 62245549))) (node (node (lf 14177456166022) (lf 51157020) (lf 8315216164049956) (lf 14177456166022)) (node (lf 8737021485) (lf 33317477404) (lf 8737021485) (lf 8737021485)) (node (lf 124627) (lf 17069305272392) (lf 124627) (lf 124627)) (node (lf 65400563) (lf 15971289976900) (lf 65400563) (lf 65400563))) (node (node (lf 78361) (lf 14182435036224) (lf 15966568214576) (lf 78361)) (node (lf 16257413687) (lf 8738939655454750) (lf 16257413687) (lf 16257413687)) (node (lf 6237280849675981850) (lf 15348102357004) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 206093) (lf 7330462296989704) (lf 206093) (lf 206093))) (node (node (lf 26147) (lf 6767238535206928) (lf 26147) (lf 26147)) (node (lf 25684438174) (lf 13217241783340) (lf 25684438174) (lf 25684438174)) (node (lf 8530729332999330) (lf 28366684210) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 210235) (lf 7330050516997132) (lf 210235) (lf 210235))))) (node (node (node (node (lf 75403) (lf 214345) (lf 13487825778700) (lf 75403)) (node (lf 5299825134215644166) (lf 7261743893483536) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 102083) (lf 7050091661656108) (lf 102083) (lf 102083)) (node (lf 60132005) (lf 29973575716) (lf 60132005) (lf 60132005))) (node (node (lf 11278859) (lf 217471) (lf 22322116646) (lf 11278859)) (node (lf 14645746213) (lf 15413589088280) (lf 14645746213) (lf 14645746213)) (node (lf 6020685853485732934) (lf 24460695606) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29151793) (lf 28366633010) (lf 29151793) (lf 29151793))) (node (node (lf 28089589385) (lf 21918972958) (lf 8319476771639332) (lf 28089589385)) (node (lf 25816291472) (lf 33317492764) (lf 25816291472) (lf 25816291472)) (node (lf 36375) (lf 8741145121177678) (lf 36375) (lf 36375)) (node (lf 128635) (lf 9638995040264) (lf 128635) (lf 128635))) (node (node (lf 41760403) (lf 14596220692558) (lf 31703726136) (lf 41760403)) (node (lf 25684698795) (lf 23105394728) (lf 25684698795) (lf 25684698795)) (node (lf 24422989) (lf 14522663851022) (lf 24422989) (lf 24422989)) (node (lf 215325) (lf 8317823746088968) (lf 215325) (lf 215325)))) (node (node (node (lf 37032581) (lf 214357) (lf 6202639041701902) (lf 37032581)) (node (lf 7661178377) (lf 20411594776) (lf 7661178377) (lf 7661178377)) (node (lf 54366919) (lf 7473266202549292) (lf 54366919) (lf 54366919)) (node (lf 31773225) (lf 28363487270) (lf 31773225) (lf 31773225))) (node (node (lf 10346570253) (lf 14594739316752) (lf 41973816) (lf 10346570253)) (node (lf 16241464267916) (lf 23097004060) (lf 16241464267916) (lf 16241464267916)) (node (lf 21274185) (lf 24997566522) (lf 21274185) (lf 21274185)) (node (lf 32303731) (lf 31193878584) (lf 32303731) (lf 32303731))) (node (node (lf 13383187) (lf 26221245486) (lf 16377544472614) (lf 13383187)) (node (lf 8527424342803602) (lf 15414394376222) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 126615) (lf 14522662278152) (lf 126615) (lf 126615)) (node (lf 33355327) (lf 12253577372680) (lf 33355327) (lf 33355327))) (node (node (lf 10069198377858062) (lf 10464698314768) (lf 8177094309748804) (lf 10069198377858062)) (node (lf 8740697655) (lf 13219120837672) (lf 8740697655) (lf 8740697655)) (node (lf 30257029793) (lf 14521860114452) (lf 30257029793) (lf 30257029793)) (node (lf 197927) (lf 11291505739788) (lf 197927) (lf 197927)))) (node (node (node (lf 37556871) (lf 221537) (lf 16236883769358) (lf 37556871)) (node (lf 7931189803) (lf 14588952203288) (lf 7931189803) (lf 7931189803)) (node (lf 31327621829) (lf 14181197181998) (lf 31327621829) (lf 31327621829)) (node (lf 62248651) (lf 29975146538) (lf 62248651) (lf 62248651))) (node (node (lf 10615537167) (lf 15419375140888) (lf 16386415975528) (lf 10615537167)) (node (lf 8468059663) (lf 13766999693340) (lf 8468059663) (lf 8468059663)) (node (lf 28105872017) (lf 7895481355115584) (lf 28105872017) (lf 28105872017)) (node (lf 65399525) (lf 31733897276) (lf 65399525) (lf 65399525))) (node (node (lf 14588969297028) (lf 26220231734) (lf 13491852310570) (lf 14588969297028)) (node (lf 25683650215) (lf 15414394379294) (lf 25683650215) (lf 25683650215)) (node (lf 59093705) (lf 16246152157192) (lf 59093705) (lf 59093705)) (node (lf 201987) (lf 8314937528044552) (lf 201987) (lf 201987))) (node (node (lf 25946305169) (lf 8736601314180112) (lf 25946305169) (lf 25946305169)) (node (lf 8470158879) (lf 33069096) (lf 8470158879) (lf 8470158879)) (node (lf 120549) (lf 15972888006676) (lf 120549) (lf 120549)) (node (lf 203057) (lf 6696319497816076) (lf 203057) (lf 203057)))) (node (node (node (lf 4758336132710927364) (lf 202101) (lf 8385582761268244) (lf 4758336132710927364)) (node (lf 8200149547) (lf 17062862806040) (lf 8200149547) (lf 8200149547)) (node (lf 20747787) (lf 14596199980078) (lf 20747787) (lf 20747787)) (node (lf 33349223) (lf 28366106672) (lf 33349223) (lf 33349223))) (node (node (lf 6581132809) (lf 30107549724) (lf 7330466055086116) (lf 6581132809)) (node (lf 6589010449) (lf 15417615608860) (lf 6589010449) (lf 6589010449)) (node (lf 6128983214411523140) (lf 8740319682144328) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64868023) (lf 16383609986128) (lf 64868023) (lf 64868023))) (node (node (lf 9857679021583380) (lf 17068242825280) (lf 14317294483504) (lf 9857679021583380)) (node (lf 8739115545) (lf 14589757528094) (lf 8739115545) (lf 8739115545)) (node (lf 128733) (lf 29967284236) (lf 128733) (lf 128733)) (node (lf 213265) (lf 18269368328) (lf 213265) (lf 213265))) (node (node (lf 91811) (lf 8737563386861584) (lf 91811) (lf 91811)) (node (lf 17071677) (lf 15416273427500) (lf 17071677) (lf 17071677)) (node (lf 27576869) (lf 29980442686) (lf 27576869) (lf 27576869)) (node (lf 205117) (lf 8596687921632268) (lf 205117) (lf 205117)))))) (node (node (node (node (node (lf 5639) (lf 215361) (lf 8315625259687948) (lf 5639)) (node (lf 10280713976038404) (lf 17061789064208) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17070641) (lf 12530050165804) (lf 17070641) (lf 17070641)) (node (lf 30722597) (lf 32002359406) (lf 30722597) (lf 30722597))) (node (node (lf 20573393543) (lf 213369) (lf 8385995078131732) (lf 20573393543)) (node (lf 14641550885) (lf 7471889128649752) (lf 14641550885) (lf 14641550885)) (node (lf 14651005509) (lf 17070915889198) (lf 14651005509) (lf 14651005509)) (node (lf 17074789935) (lf 14526162438192) (lf 17074789935) (lf 17074789935))) (node (node (lf 10884489737) (lf 11840973985822) (lf 15964957601828) (lf 10884489737)) (node (lf 8737020457) (lf 15418152481820) (lf 8737020457) (lf 8737020457)) (node (lf 8600134121530564) (lf 14596199980108) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16271069753) (lf 16386432490600) (lf 16271069753) (lf 16271069753))) (node (node (lf 21649238665) (lf 14183106911304) (lf 8387373225773104) (lf 21649238665)) (node (lf 10985779033828376) (lf 7895889108576286) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 108235) (lf 15972885909516) (lf 108235) (lf 108235)) (node (lf 198933) (lf 16373517938696) (lf 198933) (lf 198933)))) (node (node (node (lf 6836920372497540) (lf 212301) (lf 16786373244940) (lf 6836920372497540)) (node (lf 30917873314) (lf 15412515346448) (lf 30917873314) (lf 30917873314)) (node (lf 5840189336398889988) (lf 8738941534502956) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62771943) (lf 15971281588260) (lf 62771943) (lf 62771943))) (node (node (lf 40705675) (lf 13421542128656) (lf 12117486886954) (lf 40705675)) (node (lf 23801976461) (lf 7895888303269912) (lf 23801976461) (lf 23801976461)) (node (lf 8389164252632262) (lf 8741141899952182) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 28627537) (lf 15971285258290) (lf 28627537) (lf 28627537))) (node (node (lf 23794621065) (lf 30115938344) (lf 6908253855309862) (lf 23794621065)) (node (lf 15450533427) (lf 17070915889180) (lf 15450533427) (lf 15450533427)) (node (lf 111303) (lf 17072528093280) (lf 111303) (lf 111303)) (node (lf 65922747) (lf 9776433994760) (lf 65922747) (lf 65922747))) (node (node (lf 12803069781130) (lf 15421659725908) (lf 16243326221372) (lf 12803069781130)) (node (lf 17205419664538) (lf 24441805864) (lf 17205419664538) (lf 17205419664538)) (node (lf 113365) (lf 29967806478) (lf 113365) (lf 113365)) (node (lf 213279) (lf 9776971914252) (lf 213279) (lf 213279)))) (node (node (node (lf 43326085) (lf 217431) (lf 6696457205206030) (lf 43326085)) (node (lf 14105727525) (lf 17062862796824) (lf 14105727525) (lf 14105727525)) (node (lf 9816541705) (lf 8740315924047916) (lf 9816541705) (lf 9816541705)) (node (lf 17073763371208) (lf 15971282112550) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 23257750155) (lf 26212317208) (lf 26348652604) (lf 23257750155)) (node (lf 6589011471) (lf 26862440476) (lf 6589011471) (lf 6589011471)) (node (lf 13040392777) (lf 14593526638650) (lf 13040392777) (lf 13040392777)) (node (lf 8813030826419378) (lf 32002333752) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7400970914441363) (lf 33328787502) (lf 7330466860392490) (lf 7400970914441363)) (node (lf 46745748) (lf 6556134180149278) (lf 46745748) (lf 46745748)) (node (lf 31765077) (lf 28355620872) (lf 31765077) (lf 31765077)) (node (lf 33354305) (lf 16239307053064) (lf 33354305) (lf 33354305))) (node (node (lf 7821947101064334) (lf 11839088900112) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8740695583) (lf 14182002491432) (lf 8740695583) (lf 8740695583)) (node (lf 15491735330976) (lf 15348104454164) (lf 15491735330976) (lf 15491735330976)) (node (lf 197931) (lf 13490529011724) (lf 197931) (lf 197931)))) (node (node (node (lf 43851399) (lf 209257) (lf 11703824700436) (lf 43851399)) (node (lf 5372024291182003210) (lf 6415395885439000) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 29180138121) (lf 14182002491438) (lf 29180138121) (lf 29180138121)) (node (lf 65918635) (lf 14526160865322) (lf 65918635) (lf 65918635))) (node (node (lf 27821153927) (lf 51138588) (lf 7329778860313636) (lf 27821153927)) (node (lf 14910508559) (lf 17065547159580) (lf 14910508559) (lf 14910508559)) (node (lf 30119664784) (lf 14594331945024) (lf 30119664784) (lf 30119664784)) (node (lf 64342741) (lf 15352410447934) (lf 64342741) (lf 64342741))) (node (node (lf 41759383) (lf 14594750326842) (lf 16790399776810) (lf 41759383)) (node (lf 13081309170838) (lf 12528184224798) (lf 13081309170838) (lf 13081309170838)) (node (lf 65385113) (lf 14519710525452) (lf 65385113) (lf 65385113)) (node (lf 198921) (lf 6907837511914504) (lf 198921) (lf 198921))) (node (node (lf 15414813339792) (lf 14175560028176) (lf 15414813339792) (lf 15414813339792)) (node (lf 25954186911) (lf 17070915889192) (lf 25954186911) (lf 25954186911)) (node (lf 124647) (lf 28363014180) (lf 124647) (lf 124647)) (node (lf 207155) (lf 6203875723856908) (lf 207155) (lf 207155))))) (node (node (node (node (lf 71301) (lf 204101) (lf 12250873095180) (lf 71301)) (node (lf 15691169481860) (lf 12801169978384) (lf 15691169481860) (lf 15691169481860)) (node (lf 25953919136) (lf 8738254339730476) (lf 25953919136) (lf 25953919136)) (node (lf 61196997) (lf 15347303339044) (lf 61196997) (lf 61196997))) (node (node (lf 7047339141565572) (lf 199555) (lf 22053679140) (lf 7047339141565572)) (node (lf 8200149541) (lf 8738938850148376) (lf 8200149541) (lf 8200149541)) (node (lf 5984586550283113540) (lf 33319088174) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772430) (lf 15972895346736) (lf 62772430) (lf 62772430))) (node (node (lf 9575653213214728) (lf 13770109259806) (lf 14315683870756) (lf 9575653213214728)) (node (lf 8737018385) (lf 17068231524380) (lf 8737018385) (lf 8737018385)) (node (lf 8600133718083732) (lf 17070915889228) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33484559065) (lf 5216926054750216) (lf 33484559065) (lf 33484559065))) (node (node (lf 14863981684872) (lf 26894728264) (lf 8600953361059888) (lf 14863981684872)) (node (lf 8471737899) (lf 15414402269214) (lf 8471737899) (lf 8471737899)) (node (lf 104091) (lf 14519711049742) (lf 104091) (lf 104091)) (node (lf 211225) (lf 15961199507464) (lf 211225) (lf 211225)))) (node (node (node (lf 18092549) (lf 210255) (lf 8316587332369420) (lf 18092549)) (node (lf 6587436581) (lf 8739899849088016) (lf 6587436581) (lf 6587436581)) (node (lf 14595424355460) (lf 8739491290320940) (lf 14595424355460) (lf 14595424355460)) (node (lf 62770887) (lf 16385209064484) (lf 62770887) (lf 62770887))) (node (node (lf 53302923) (lf 13424763366416) (lf 13491876431914) (lf 53302923)) (node (lf 31855040141) (lf 15413596962840) (lf 31855040141) (lf 31855040141)) (node (lf 8389164117101710) (lf 8738943413551162) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 28615217) (lf 16385212734514) (lf 28615217) (lf 28615217))) (node (node (lf 23798817417) (lf 15416273426467) (lf 22295900198) (lf 23798817417)) (node (lf 10774259677545490) (lf 33319088156) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 126675) (lf 15343537888264) (lf 126675) (lf 126675)) (node (lf 33618516188) (lf 5991532002289672) (lf 33618516188) (lf 33618516188))) (node (node (lf 9998687764228108) (lf 28505341012) (lf 15970863194172) (lf 9998687764228108)) (node (lf 8202770973) (lf 30089960488) (lf 8202770973) (lf 8202770973)) (node (lf 65119) (lf 15349981936654) (lf 65119) (lf 65119)) (node (lf 220447) (lf 6202638773266444) (lf 220447) (lf 220447)))) (node (node (node (lf 51726981) (lf 221531) (lf 7330463102296078) (lf 51726981)) (node (lf 7663276553) (lf 7469964983286808) (lf 7663276553) (lf 7663276553)) (node (lf 5912387943877872708) (lf 17065548771372) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33347193032) (lf 16383598976038) (lf 33347193032) (lf 33347193032))) (node (node (lf 23123270282) (lf 26212326424) (lf 31985818684) (lf 23123270282)) (node (lf 14911036967) (lf 30089957404) (lf 14911036967) (lf 14911036967)) (node (lf 13040392721) (lf 7895069038252096) (lf 13040392721) (lf 13040392721)) (node (lf 13096848487663700) (lf 28371355708) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 9716662896174084) (lf 13426115510326) (lf 8597104265027626) (lf 9716662896174084)) (node (lf 93751) (lf 7893140329486366) (lf 93751) (lf 93751)) (node (lf 31765065) (lf 14525346642952) (lf 31765065) (lf 31765065)) (node (lf 62049) (lf 8174062599686152) (lf 62049) (lf 62049))) (node (node (lf 7824008685366414) (lf 15412515321872) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062723103) (lf 26863505448) (lf 17062723103) (lf 17062723103)) (node (lf 51747) (lf 28358768660) (lf 51747) (lf 51747)) (node (lf 207147) (lf 16376747056140) (lf 207147) (lf 207147)))) (node (node (node (lf 70153) (lf 205711) (lf 16239310198804) (lf 70153)) (node (lf 12804953031818) (lf 7259820821862424) (lf 12804953031818) (lf 12804953031818)) (node (lf 7614145052117128) (lf 15420031537198) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28613165) (lf 16246161070122) (lf 28613165) (lf 28613165))) (node (node (lf 14175577117830) (lf 26221245468) (lf 11704338502692) (lf 14175577117830)) (node (lf 5444222897855679502) (lf 19946524) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 42515) (lf 14183076239432) (lf 42515) (lf 42515)) (node (lf 33354359) (lf 16383605267518) (lf 33354359) (lf 33354359))) (node (node (lf 48053911) (lf 26221280314) (lf 8319477576945706) (lf 48053911)) (node (lf 16930540702870) (lf 8738527338591262) (lf 16930540702870) (lf 16930540702870)) (node (lf 47643) (lf 15346760174604) (lf 47643) (lf 47643)) (node (lf 198925) (lf 8596687384761352) (lf 198925) (lf 198925))) (node (node (lf 18979) (lf 11839089432592) (lf 18979) (lf 18979)) (node (lf 13219823971486) (lf 33319088168) (lf 13219823971486) (lf 13219823971486)) (node (lf 120483) (lf 28364587050) (lf 120483) (lf 120483)) (node (lf 201017) (lf 11701116228620) (lf 201017) (lf 201017))))) (node (node (node (node (lf 71303) (lf 204103) (lf 16236615331852) (lf 71303)) (node (lf 13838868007) (lf 8738937776406544) (lf 13838868007) (lf 13838868007)) (node (lf 35395) (lf 7894104281216044) (lf 35395) (lf 35395)) (node (lf 62245541) (lf 28362960932) (lf 62245541) (lf 62245541))) (node (node (lf 13764334260868) (lf 211867) (lf 16239850215460) (lf 13764334260868)) (node (lf 14645748269) (lf 13764329508888) (lf 14645748269) (lf 14645748269)) (node (lf 5984586550283110412) (lf 13218600222774) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 56941) (lf 16797529073712) (lf 56941) (lf 56941))) (node (node (lf 28089589389) (lf 14594742986782) (lf 8316590553594916) (lf 28089589389)) (node (lf 25950509713) (lf 26876612636) (lf 25950509713) (lf 25950509713)) (node (lf 45591) (lf 33319088204) (lf 45591) (lf 45591)) (node (lf 17144231350488) (lf 5990982246471688) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 8141339) (lf 30115938380) (lf 8600953629495346) (lf 8141339)) (node (lf 16524801587) (lf 12804923349032) (lf 16524801587) (lf 16524801587)) (node (lf 25475669) (lf 15346492262414) (lf 25475669) (lf 25475669)) (node (lf 220441) (lf 7331836686534664) (lf 220441) (lf 220441)))) (node (node (node (lf 9710085) (lf 221519) (lf 8319473550413836) (lf 9710085)) (node (lf 7663276583) (lf 8741136799678480) (lf 7663276583) (lf 7663276583)) (node (lf 101959) (lf 15416273442860) (lf 101959) (lf 101959)) (node (lf 8671741968485542) (lf 14523743888422) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 3896777221) (lf 26210244624) (lf 16790411339818) (lf 3896777221)) (node (lf 31855037069) (lf 15414394371100) (lf 31855037069) (lf 31855037069)) (node (lf 21274189) (lf 13768892911674) (lf 21274189) (lf 21274189)) (node (lf 41521) (lf 29980392504) (lf 41521) (lf 41521))) (node (node (lf 7330463521249416) (lf 23128243244) (lf 14315952306214) (lf 7330463521249416)) (node (lf 49112723) (lf 12803044298782) (lf 49112723) (lf 49112723)) (node (lf 114327) (lf 15346490689544) (lf 114327) (lf 114327)) (node (lf 33618516188) (lf 11291504691208) (lf 33618516188) (lf 33618516188))) (node (node (lf 81439) (lf 30115953760) (lf 16386402865212) (lf 81439)) (node (lf 21723960603676) (lf 15417615608872) (lf 21723960603676) (lf 21723960603676)) (node (lf 114335) (lf 16247764342798) (lf 114335) (lf 114335)) (node (lf 204069) (lf 7328538688497676) (lf 204069) (lf 204069)))) (node (node (node (lf 18616839) (lf 215393) (lf 13075775780878) (lf 18616839)) (node (lf 5335924988247821320) (lf 12802238992408) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 31325523653) (lf 17066889341998) (lf 31325523653) (lf 31325523653)) (node (lf 29152811) (lf 15348110221354) (lf 29152811) (lf 29152811))) (node (node (lf 6316368399) (lf 26212341784) (lf 16383194750032) (lf 6316368399)) (node (lf 8468059687) (lf 12530044393500) (lf 8468059687) (lf 8468059687)) (node (lf 21271057) (lf 15418957797440) (lf 21271057) (lf 21271057)) (node (lf 65399539) (lf 31193878588) (lf 65399539) (lf 65399539))) (node (node (lf 40184453) (lf 15419383005238) (lf 15965762908202) (lf 40184453)) (node (lf 5588619561984091158) (lf 12803044301854) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 56994505) (lf 15352396292104) (lf 56994505) (lf 56994505)) (node (lf 197891) (lf 11425702497288) (lf 197891) (lf 197891))) (node (node (lf 25946308241) (lf 6062589015505936) (lf 25946308241) (lf 25946308241)) (node (lf 8471207455) (lf 27669338152) (lf 8471207455) (lf 8471207455)) (node (lf 58915) (lf 14527765717012) (lf 58915) (lf 58915)) (node (lf 216367) (lf 6203738284902412) (lf 216367) (lf 216367)))) (node (node (node (lf 9808650761) (lf 219505) (lf 11702189970452) (lf 9808650761)) (node (lf 16105366963338) (lf 11840184145944) (lf 16105366963338) (lf 16105366963338)) (node (lf 8177645701662856) (lf 30089975854) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31871060140) (lf 16795916888106) (lf 31871060140) (lf 31871060140))) (node (node (lf 74257) (lf 27700010012) (lf 8385584908751908) (lf 74257)) (node (lf 6589012497) (lf 33053724) (lf 6589012497) (lf 6589012497)) (node (lf 108179) (lf 26876614728) (lf 108179) (lf 108179)) (node (lf 65400551) (lf 16247778498628) (lf 65400551) (lf 65400551))) (node (node (lf 7656974857) (lf 14594751899712) (lf 16791205081136) (lf 7656974857)) (node (lf 7664849433) (lf 13215378997278) (lf 7664849433) (lf 7664849433)) (node (lf 114397) (lf 15348370793484) (lf 114397) (lf 114397)) (node (lf 208141) (lf 8174887233413128) (lf 208141) (lf 208141))) (node (node (lf 84643) (lf 11839097296912) (lf 84643) (lf 84643)) (node (lf 98881) (lf 13766999694380) (lf 98881) (lf 98881)) (node (lf 117349) (lf 55394360) (lf 117349) (lf 117349)) (node (lf 198973) (lf 8174475453420556) (lf 198973) (lf 198973))))) (node (node (node (node (lf 83595) (lf 216393) (lf 14312462645260) (lf 83595)) (node (lf 5299825683971458054) (lf 7895062595801104) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 104131) (lf 13217244938284) (lf 104131) (lf 104131)) (node (lf 118375) (lf 14525353983012) (lf 118375) (lf 118375))) (node (node (lf 19667467) (lf 219519) (lf 14315973287974) (lf 19667467)) (node (lf 14641547789) (lf 17062862821400) (lf 14641547789) (lf 14641547789)) (node (lf 6020121941324106766) (lf 7473267544726582) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 56913) (lf 29977245746) (lf 56913) (lf 56913))) (node (node (lf 23798817423) (lf 26213940254) (lf 8600951750447140) (lf 23798817423)) (node (lf 50422416) (lf 33069084) (lf 50422416) (lf 50422416)) (node (lf 60951) (lf 17070112174158) (lf 60951) (lf 60951)) (node (lf 33355323) (lf 9638996088840) (lf 33355323) (lf 33355323))) (node (node (lf 41760395) (lf 14596229081166) (lf 31972685880) (lf 41760395)) (node (lf 25684694683) (lf 14179318126632) (lf 25684694683) (lf 25684694683)) (node (lf 24422941) (lf 15347297571854) (lf 24422941) (lf 24422941)) (node (lf 217373) (lf 8388192490790920) (lf 217373) (lf 217373)))) (node (node (node (lf 39129733) (lf 217429) (lf 14315163262990) (lf 39129733)) (node (lf 14107824679) (lf 11840162641944) (lf 14107824679) (lf 14107824679)) (node (lf 60658375) (lf 7895478670761004) (lf 60658375) (lf 60658375)) (node (lf 27562537) (lf 29974100006) (lf 27562537) (lf 27562537))) (node (node (lf 10346576397) (lf 15419373043728) (lf 25543343160) (lf 10346576397)) (node (lf 16241060825228) (lf 12079132) (lf 16241060825228) (lf 16241060825228)) (node (lf 10892382737) (lf 7473268081597498) (lf 10892382737) (lf 10892382737)) (node (lf 30729779) (lf 31197024312) (lf 30729779) (lf 30729779))) (node (node (lf 4938833749578622995) (lf 26222821422) (lf 8387371883595814) (lf 4938833749578622995)) (node (lf 47008405) (lf 17063668109342) (lf 47008405) (lf 47008405)) (node (lf 8670640303869078) (lf 15347295998984) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33349183) (lf 21510516744) (lf 33349183) (lf 33349183))) (node (node (lf 10069198377856014) (lf 6062176698642448) (lf 8599306777960516) (lf 10069198377856014)) (node (lf 8740697647) (lf 15418152481832) (lf 8740697647) (lf 8740697647)) (node (lf 15491736383696) (lf 15346493835284) (lf 15491736383696) (lf 15491736383696)) (node (lf 200999) (lf 11428944694284) (lf 200999) (lf 200999)))) (node (node (node (lf 39654023) (lf 197987) (lf 16374323247118) (lf 39654023)) (node (lf 5370334616419582986) (lf 15413589069848) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 28104297097) (lf 14593515615278) (lf 28104297097) (lf 28104297097)) (node (lf 62248619) (lf 28364535850) (lf 62248619) (lf 62248619))) (node (node (lf 4865508142411944966) (lf 17068642594840) (lf 16386952846444) (lf 4865508142411944966)) (node (lf 14914706987) (lf 23105394716) (lf 14914706987) (lf 14914706987)) (node (lf 30253883025) (lf 8739906291539008) (lf 30253883025) (lf 30253883025)) (node (lf 65399509) (lf 31999188028) (lf 65399509) (lf 65399509))) (node (node (lf 8139287) (lf 13426116558906) (lf 14316489177130) (lf 8139287)) (node (lf 25683650199) (lf 17063668112414) (lf 25683650199) (lf 25683650199)) (node (lf 65389273) (lf 16247762769928) (lf 65389273) (lf 65389273)) (node (lf 203659) (lf 6274518809596936) (lf 203659) (lf 203659))) (node (node (lf 30241272465) (lf 10877037722640) (lf 30241272465) (lf 30241272465)) (node (lf 17062194735) (lf 15420836846632) (lf 17062194735) (lf 17062194735)) (node (lf 124645) (lf 16246155302932) (lf 124645) (lf 124645)) (node (lf 207153) (lf 7329638200133644) (lf 207153) (lf 207153)))) (node (node (node (lf 4758337232222555140) (lf 205173) (lf 8596688995374100) (lf 4758337232222555140)) (node (lf 6588487181) (lf 20434148376) (lf 6588487181) (lf 6588487181)) (node (lf 5948486421909898250) (lf 15420836846638) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 29150767) (lf 29976719408) (lf 29150767) (lf 29150767))) (node (node (lf 10884489743) (lf 30115938332) (lf 8174890991509540) (lf 10884489743)) (node (lf 12869161) (lf 17066889341980) (lf 12869161) (lf 12869161)) (node (lf 6128138514200037396) (lf 14595405686856) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17075645566134) (lf 16385220598864) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 5047131659050690568) (lf 17068653080640) (lf 15966568216624) (lf 5047131659050690568)) (node (lf 16257413657) (lf 15414394394654) (lf 16257413657) (lf 16257413657)) (node (lf 113307) (lf 14525347691532) (lf 113307) (lf 113307)) (node (lf 215313) (lf 13074970472456) (lf 215313) (lf 215313))) (node (node (lf 84517) (lf 11839110404112) (lf 84517) (lf 84517)) (node (lf 8740696625) (lf 17065547160620) (lf 8740696625) (lf 8740696625)) (node (lf 30726757) (lf 31197053032) (lf 30726757) (lf 30726757)) (node (lf 207165) (lf 12113433092108) (lf 207165) (lf 207165)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30d9f420a780d26198c22238a4527c09f363838bee2eda4227b4a47e7cb807220b83ee113845202880ce795814291da43a7ca86ba7bd827635f8016367a46a3ab64771a786ea7998c367d0829e034986630888e29149f027cd8e0e2fba47e1db9f2a1aea475908c3ee91e841e2ed8bba908647f0a783ee0f983ea7b49ef691e841e2ed8bba1138662138647b006801e1148bca139646f0a783ee1c5a43a7b484e21378bba91b643b1c79f191dbc29e03483ee1db801e00b841e2ed84511dbc76e023a43991ddef635fa4623678fc291ad11e43c643b7a18252065640b90287691dbde461ba9e660a780d26199f2e91a9f4227d8c0a7c09f1a1fca43a0d58c2e1db8ff63af90fa3698e023839f3691ccc5a324646b1ba9e660a79f020fb8c36107801e02386827919ef67c6835609d871a1a887f21948fc23ac8fee1d985421449f3a7b4a46732f84e5034c0d27c6646309d8651906c5ae9069ed1910c6827bd40d30a79eb2034a4627b486ea799a466791835691a829e9109f4230d83ee91bc01e107646b0fb9f2a90684e632f9f3a15095a9906c5ca171a419919c29e9109f4230da45f0fba45d918c29e7c080d27ca87f27aca4427d08c360f886ea79983ee16b871e918a4570d5813a1448766902c4be496e4463fb40d39109f429029f1a7ce80d27b4851632a9eb20f886ea7999f021a09ef609d86a61c986523f28ebe3e5925a13240d39109f429029f1a30d9eb20a783ee1079f3a0fb801e023809e1399e467cb8cca24685420349f3d902df1a9109f4230d829e0fb9aaa6aba4569029ed2144a463791a45f023841d915c29e9109f4290483ee6aa9aae9159ed2902ccbe13884e63968e561cfa409915c4da7ac829e90d9e5616c97e9910c6ea799829e0fb9f1a9159f3630898661079f2e02389f67918356910645b9118edd30ec8360278c3a21864570a7a4563529f39915cc2e33b8cb234d9f3d914c9f227d9f2e913c8360278c3a219644b20d809e30e886990de4367a1643b7919e660d5a43a7cb64474478f8d910df1a3029f029048e0a36990fa3af8ff61dc85421449f3a7b4a43f32f8ced90edf3a246854256f643708f86391bac29e0fb80961ba9f3a30b841d3f1d1223f146eb025829e7c083ee1ba9e4619f868a7c69ef67d083ea35f8bfe1078bb62ee8c227cd8e0e36690f23ac8f7a3f088ee7aca43619587161c99ed205284e990dc69e113642f0fa8012028865a1a7845523bc3ea11f86a623b64270949e851bac6ea7b480960a79f1a150986690948ef23b801219664270a783ee7cb891a107829e7c083ee2ed8bba3089f365ce847e7aca42311490d300b84e51bac13a14686ea7c64f0f0e183c90a7d0d27cb8c3a1599f3a7c68562791854a7b4841604e8caa13c86ea799829e7bd86826aa8f0d3bad0a23ba4f0f20d886221a8aae2d38a150a7c0620d5883604e83e61c982761328f8e3ac8f0e0a789f221a46eb32a83e619f868a7c09ef67d087262ff8d7e1328f8e3e58eb23af8fee43c8fca1da8d9a1ba8655434c562791854a7b4813a1599f3a32a83e67c684f2300891a9089ef61c984ca4348f8d908c06a20b867e1a09e667d0835627d818a214a41f3b8901b4419019434ceb24348ce1619c3ee0278c3a107525b0509e5604e9e4608a856204c808e06644db2069e85034d7f249685b61739ed279580d205484dd034ccca7cf8cd26ab84da5fca42290b9eb290785ca7ba9f2a1ce9ef690d980e90998760348d0e253986590dc6a67c064334418f69909c7d690981d590bccca33497f29088bca496a42b0338451909c23e7a164237cf9aae25598663439875430cebe4308bb1907deb249685e25fc8c9e166859e906de567cf815233284e5905c3e602c85b210e640f3bd81e744b8f49078c1e200b81e550ed43a26b8992903543b905a40e25b9439905c9a226299dd904df1a2029f01903d44a25e9435902c15e2c95f133848e067c464072928a4605381562c964030548cbe13b63ff3188cb234963fb43a903d327deb27ba85867b44c9b3278bb632663f72d989e22aa8a7d8eecb662af8b85230cb6a8ee48af23088ae29f63f33328d19743dd127438a7d6bfdafe6c08a7d8fbc73a19e8bd613b63eb1f99c41330ccc234463e71d58e533948e4e2fa48ef310843d238c8ee29388e18f8c8362828c3221a4cc33318cc22c963df2b2831d8f6caca0c863d744990758f4cb3e27f835e8f3d07a8f2d1123ce63c72cd835e2dd8f3644990a98f0c8f624863b72ae8b6626da3b62bd8b7d8efcc4e34563bb21e89598edc87a2d989b625463b379f9e721a99e797a9dea67b8847e7bb4d2333284ed347cd222f28d1d8ebc3028eacf4a44b8f1d1d2cace0c843273d690b644f43170c98a560c547471d28b221d163a7107801e13963a318989a28e7c176085639b2d8832e2b463973398cea2fa63930d083912b4c78e8e34a232768a222b48a018e3c2c60dd638b7cf9f3a34c9ee98e1c3e616f871e13063830f78409) (ReplayFast.packedGroup 6 0x1159e4615aa4ce7ce4fef16d8fed933c09e7a683de7c09f1a30184621018f624478f7a3e38e367ca9e86094a4ab206863d3fbcc463fb5f2f904876938dc6aa92b40077c0809e7a684567919f1a15a9f3a3018ca22f290d67b484f20f79f2e10480068e19f2a1fc871e38d63870fe86ba1135f2f7c68ca213c809e7a683de3d8911e3e3a38613287167cb63873da91063fd9f027c68bca13c83fa0509e56033845a1ae9f2a1fc871e1da5f2f328809e7a683de132871e92a9f29115cca24359ed213c809e7a683de019813a7cb9f3a32c9f1a7cf84563d8911e3e384ca131a3861c585b67ca9eb292ac6ba91b445713c9f020279e9a0f784121008bfa1189f361159eb17cbd0d60278166336857d3c3c23e3c35e672d18a15435d0d643fc54e7919f1a799835613c85527ce809e7a683de30180667c684123da91063fda4121dc50d70279e9a0f784f21549f3a301854e79180667c684129338f6a44190d60fe86867d09f2e43f63ef0fe86ba19ea3ee2f3802e11650ff0a1809e7a683de30180667c084123db90de43f82ba27ca4a97cbc09e7a68c06007809a7cb891a3388ca213b64cf0279e9a0f78c060199f021048f6a4418ff61c5873a7ca87f21da64cb05484e5931cb4e39964c33de8f8e92b4e7339c81d592fe4463d864bb00681d5408d0a240864b70279e9a14d9f1992cc46a7ac649314d850614e9e467b49f3a0528cbe92464af16b871e13084be2e8800e110649315384e9923cf6e43790fe366484f20b89f62134b9b16381422e6646f0fe8bca2f5845a00c867990edf3e7caa38732ba3858e0c3563ad5aab00b803a1168bce19e486b309809e7a6805201d806e7cb9e6620d8a0a21a4ebf0f78c0e1014eb704d81f60604bef3da91063fd87692e6c3de13d84bd1b0c13a0279e9a7ca83de1b0a43a12f46c33e58ebe3f286c27ac8f923ad8f7e3d8809e7a680667ca809e7a683de2e6a3822e484361aa9f012e6c09e7a684627c048af2ab8a7d1b0cf620279e9a0199f2a91b9f362e69ef6115cc5a0fc809e7a683de6aa9aae1048bee3038c127d09f2e3248c9638688ae1b080d61154b9b3d8809e7a680660f787321048b9a19586a27c0646f3d8809e7a680662fea3821259f01918c0da11563e3026a3e138de4921324e273898a5238d64430d2834601350db0f9871e1fda4553fbc3e63de8f8e10e800e1314fc32f58d153ecccb233b4eaf3ab80153cbc1f618a4ecb3de911e3ec86293acd1063fd4e730e19e850e2c38a075485320b8c0a27d8851034caae285409f0349eea0fb809e13c8e72107808e791852a7c64e7302784f20349eea30b9f3a14c85027919ed20238e6305281a1368d11e3f04bff0c08b9f3b28f2d027c09e7c0476f3988afa39c409f7c6a4427d080d27ba88062ff9e4691b809e2e58b9e3029f2e619855a7b490da04e84c63e38eb23fb8da2799867e1db4da37919f1a0d58771027e46e30b8bfe79180d27ba9f1a201a4427d0876e027a462156867e7b490da79983e604e83561dc8fee3fd8eb23af8f8e43e84c62eaa48e368409f2ff9e460349eea7c688069109f4202780967cb9e660d589f61dc8ff63af90fa92ace0a369476f9109ef61dba46202586951dbc3ea91b80d27ba9f1a201855a7b490da1db646f034a46d929cd5a7ce64a33138c95927cc4e324649b407a49743790fd2ffc0d27ba9f1a201808e91885567b490da0f98bfe799867e7bd876f1c9876e924d25a1da4bff023a4629109f421068bfe923c9f227d9f2e43dc83621a4bff0349eea7c68806023a46215b841a1559ed243690f6128846e7cd9eb2316a4427d09f3a2ff8caa0f983ee3248e0236990f23ac8f8e131814290a9e5543de4427d09f3a2ff8caa0f9808e0349eea354a38a7cd8c4e3248e0236990f243d8eb23ad8f8e3ed84c618a813207b8195918c0d27ba83ee1078c2230b9f363549f39910df1a91080d2918855a91b648b4488fb5921deb2920c44a113802e2f284ed91fc44e91ecc5a7cd64639108c360349eea0fb841e1a28682007808e7999f027bd9e460d588060faa47e1d98fee3aca47a3f09eb21a9a46191fc3ee1c584dd910cc360349eea0fb9ed20f990da910841e1a286820239e667c09ef67c69e4620187269156443034a46e7b49f1a91f8726910647f15b9e467c690da7b483e60349eea1a29e667c0880691550db7b480d27ba8c9e16390da0339e55436ded20349eea0fb8c9e16484523189f3d3b1cec643664774478f7991bdf3a3569ee93e0cebe3e0646b3e890cb2ec8ec6432645332d8cba2c9476f13c80d21db9ee9367cbea01384462fa804e37e82e21b7476f1db84c27918caa15b9f391dbc13a13f84bd1bacf7e0a7d1223e440d30a783ee034a4227b4876e7ca8d9e107801a11286ba7bd86ea1c99f191bac29e034a4227b4876e7ca83ee367841e00684523189f3e32b844a1ae9ef60239e4604e869e91f86ea799a4623f29f1a3af85123e584c91dbc0d291fa46e1db4d9f1ba9e66)) (q (ReplayFast.packedGroup 6 0x1eba4d1935e4d63d2650b2a68b560cd812e0dd6507170a305940c1d225464ff2788a15283c9e228364fb0cc875a0d864f73cd8f2193cc32e0af9ed20dd412f8ea82f904ac12a006812d93bcb4a39964eb3058c95939cb2a2d297425ce899e3fb5f2f0a589da7cb64e31988745937c6621d364db2b38319935d12e42964d33d28375930cb6e1f482de0e4433f0cf81c60e363ef2a489da8fb64b744b9129929c1f20d7649319886d5923c7d60b7a391921d74291fcb667cf64632d887820cd837590dc8aa41dd076906d12640d5f2b2b39f2941ed11241e63ef28082fa8e2d0764498f217d0d0764498f4d7cfcabe7c05f2f280907a4448f3a0d85f2b0e982ce0c64dbb36a8dba2fa5f1b42d8f593cdd1263cd5f032d28b857bac32e8e69ed30d89eb33d2912e3cc5e572d38ab228557272ac8e293fbca9a2dd440b01d84093f7cc6a3198a7d3e3ccca3454f7b0fc8c6a9184e372f78bca0308451327c08a068486b3688f611c3cc1632444db3068c91069cc1633b4007027886a7ac9f2e1c38f624478f8e3de9f027a683de3f79ed20019f2a38d9f19001c86a7ac9f2e1c38f624479f020279e9a0019eea1218fde7b484da7cf8c9e5c98f7a0f7857632c81a610e8c3e3454e732b18e29069c1a67959f020279e9a0019eea121886a7cb8fde32797261c3881215c81463d991223ed862a07b80a239c4fdf0698fde79541a721a9eb20699f2e1c38f624478f7a7c0809e7a680067ba84860fe83de1668b9602c9ed210e8c467cf8d220529e462048fed7cbc0067ba809e7a6851e7c64fef7c0809e7a680067ba84863fb486b0019eea21a80067baa4a631890d732c8d153fbc52207d870e3da86293f7c1a600183fa054a402348a3893dae48a3d941a77c0809e7a680067ba87160699f2a1ff9f1a1478bee1c3486b3509f3d1c3df020279e9a0019eea1218869069c7161ce9f020279e9a7c680067ba9ed213d8806121a419001c09e7a681a679180667d083de001871692d84023da91063fd9f2e7c640070fe9f1a3f79f4221a8f624478f7a8fb9ed20279e9a3fb9eb22e59e561c380067a1881a90d4fef0fe9f1a3f79f4221a8f624478f7a8fb9ed23fb9f3e1c386ba13390d53fbc70e7d08cae3fb9eb21338d367cd63ef7d0870e00183fa0279e9a0f784de138803a0548bd6332867a8fb9e567cf869e7ac85ce02c8431909c15a2c95aab0fe9aa9435df36318845a00c90d57d0c70e7c0809e7a684621259eb21339f355facc26399470f1c3a4b679181a7001a426067c19e00781a51c3c70e19897e93acceb23da57eb5fa87ee1c387167d09f1a906cbee21a64132b18a7d902cace0c75f437c083fa0279e9a118849691f9eb15fac70e7ca80067c09f1a1fc866260197ea1ef9851434cc6233290d211650ff32f84e11c3df2a0019f020fe809e7a690fe11884961c39eb27cd9ed291e9e5616e9f1a3f7871e5f95f3b3628e2943fdf2a00183fa43f9ed27c68fde1c7972d43fdf2a00183fa0279e9a43f84de138814a32f9e4614f9f3943fc0060fe972613784e2906802e2f284527ac470f0019f020fe809e7a684621389eb22f2870d3f7c09e9249e993c3cc1691c470f137802e11444cf0fe86ba316844d001c4ce7b484f21549f3a1539e4600182ea1c38f0e7d0470f0279e9a0f79f027c68c0601984123da91063fd8f664488fde0fea412382876a1c4870e1c584621a7a4853c3c4ce7b4868643f44db32b8fed133c4f27c69f020279e9a1339eb2118886a3d991223f780060ba84da16d8f0e7cf638732c857d3c3c80a1c48e023828e127d09f36306a49d1b0ce865d944db0279e9a7c08462930a4121369755133df020279e9a7c684f20fe83de13384967cd8c5a91ea3867959f2a05085ba90244cf00182ea13c886a3d88f6644791223e38fde3c383fa0279e9a0f786c211380320338bce318867a7959f3e1c5814232b85c2133643b32b85c205084c5435c09e0fe867a361869a7c4a48d3c3df021a786ba1c187f27ca40073c39eb200180ce4359ed213c9f1a1b0c6c221a8f624478f8e0fe84521128c621aea43991ecc5a90a46c37c083fa0279e9a125a47a11440073c39eb200190d67b49e561b085c27cf8c6234546c34359ed20508f0e7ac84f20279e9a0f79f1a93486c221a8f624478f8e1318cae7cf8c628e1486b0279e9a0f788691b0c4f20279e9a0f79f2a1c784be3e58f8e441911e3da86c21019e46301856a7ce64d37c0809e7a69f1a3c39eb24359ed213c83de1259f36316a3867caa40b1fc871e9024f0f4359ed213c9f020279e9a118a4c23c39e562e5c0b216c83de2e5843a2e48ba2101a4be1154b970f78f7a3df911e4488f623e484062e58455930c09e7a6846213c83de7ca86aa7c6a4c24478f6221ac4063af84023019f4221a9f393c3c4da3c39e853fed0de3fe648f0a183fa0279e9a19e8d763619f42303a48e3af64cf0f78bfa38484061c28f664488fdd115c14216c84c5001c4f24359ed20019eb2) (ReplayFast.packedGroup 6 0x4478ead3bcd11e3bc4bb342f8bb1422d0c62ec4aeb4278ae9411d09a2ba502b4248ae93c2d0962ba4a434238a413aed08a29048ff41188fd21dd02a21d427f3c2827d005ceba00565c7310843f0f8843d96fc2c60ddcb620dd65bb2a68b772d58b750e4c2ce0e44ad32d88ad196dcace97b485301c885190ec3e690e64cb0fda4c990ac3f290a64030fda4018fccc628fc4d230fd8d21216c836216486720d8865363c9ea363428f27b828d107c3ee107445b0fc8459137c3f61374b8b2d98b892e1cb662e14b832d98b812dfcb662df44530fc8451113c3f2113444b0fc8449287c9e22874a132788a11286c9e2286490720f8905217c836217486320d8861254cb6a2544b8f2d98b8d13bc3f613b44e30fd84e113ac3f613a44e70fd84e5255cb6a255494f2da894d256cb6a256495f2da895d7a6c09e7a65ef70019ef519ec3fa19e474b0b587490e6cb6e0e6438f2db838d0e4cb6e0e443972db8395923c7d6923647b0fca479908c54a908654b36e8e250e7cb6e0e7653b1dd93e9906c87e29f5f3f0dc8ae624f4fef0b08a9a2d583029478fed614c07a046584f0988129612cbce324433f2db833d611c8b629f58431bb82c28fb505b42d905960fc8728f088a260ee41a413582741d889d5cfd73e385502f40b8875601c3aa7c054d331c8cda35c53eb2d882be0dd512b2cf829693e503f3a58ea2627503b3918e422fa5013444903927fc9da0a5a4fa8f389fd3f2e5ca2054f474048f453d2d1063f24f27376984e3d294d2611984a2d98b4a2af8b7e2588f2627089b660f819e4fa86426108b4205d88f603986220879e323be88d2449a00a4138d4a24a4f27376983a3d2984e611984a96f98266148f262d0983d3c9cb667cf8abe97c8e3e2d78c7e53480f22a88b4a2d98b7e25883321ea86ee37982c29528f1e3c98f2a44b911243a909244a8efe40f8e8297188a622a8d420ec8a324fa8aea601821d611cf4a534984e3768b562cd8a9a96d8ab22b1984660e829603c89a631f8fee42b911240e8f2694e65b7376984e3d294d297c8a9a2cd8b561bb82c29528f2644490ae3fb899a60f5807242983d5a4cace9674f4b6138ace96f8dda6148e926128b662d29f3e2dfa55a0ef96924fa862296e983a03ba5a2609985295696922d99f3e0ef93ea2b38b4a2df89620cc98068e38f4a44ba5b597ce5a260165ef37c8e3197acdc238965e705d9f91940cb6e21e89ba94065e321188a9285cab628565df0598929976c9da27f65d705d8365974c2968fb65bf9648b4a959a5bd972cf3640265bf972989e3a8a5bd842e10a80283568bf65cf40e91123bf65cb3a5a5bd971d4d22d98b862df83ca25889c226f983a61080f2970c87222965bf9648b4a959984d96ec9622d889b660f984234081b223da55296c894196dcef6087817660f65b34178ef5613d8523a1984d1b4cb421b4572b5ca82fa622829279565a730b876d964e592969a5af3a5989996acace38a65a73aaa591968cdf2967cdc238a659b0fb8691965c8462276593964984995dc69295d8695964ce92614658f3d48fd61ac4ec300590a23b04a173758a15962cc162fa65870af82f9960c0e60c0657f4ff817661d580f4f88176603638f2d887c28e3657b27682922806577025841d95ccb621eea38d95bcf363be656b3a896913c1d0123c1505f44b905d959ce4a958cdc2399655f01f8119919ce4a93743070fda4650bcc30628b82f194fc7be94f655b2d297332d983aa5cc655728b8a2a1ac655305d897208550e743a90e5953ca5629e8e29952c2fa0c082920a580f2611983a034c9e22d38dd60346547109a245950ca925ca4a172788b4e28541c70b38b6e0e8838e0c8831a071a5417a9e25612a9ea5795cdc279565430a9973994fc4261ac4faf43a8fad94bc2960d8652b2788a15939c2f6931cb4205da3cb3c9a3ca0d7648f2db82de0d0839d1b4c1760d746cf1b38a7a1b4648b2cf82960afa3ed3e4cf929228629921cafa2bf874d7c0cb6e923574b2d997315d1c94a0785743045a3d95cfe3d6443573b044810e0135737276884627e4fd344b8fd15cccac22e1508744b9086290506b43a9069376cdda5d2572f375a4c55cac2960be56632d99f01376cdda3a19745285c2b2285557b198869552acc5a32553c33908e653d6cdf238a4ddb5d28b5e9218dc25cca52e5d08abe38a8df25ca957a0ed96620cb87c28e38f5a42d913e3d2912e4298dee37683c64f08e262d9a52a52aa4e62dfa50e5cb8e3e3a08d2e340973e26d973604a8c965ce819e03a8c1605d9e4994ec8a694dca3a0bd648794ba48594cc0ea0bd652f3a497498e4cb6e8e4652b5d2973294b83c294a652f5d28dc22b38e2a29a9f3e94ace925d0652729a8a7a8e4c7ce8e45e572789e55799c9e27994f5f4048f5d5ccd7323a59749948cb223994fd74448fd5947d0ae946d1123c9651737b8dea2fa65132d2a50f3928e6543ed10643e650b0b087a694264d32d583362dd90a644b82be))) (q (q (ReplayFast.packedGroup 6 0x9999831610c32e2ae8b7e61c89b605da60e620572b06c9eb1422c2be0cb8a920a58b4a2cf83c6986a57e61d835e43388463cc986207989b69b4837133ec3c64ff464b192988a33dce92624464b19288ff9c3908921dcd0233e8cf621d88fd499c90a40a508b9bd9895192d5669b18f26192a742192908a9cb525f1f28821422ce9253b96a63708df22cf8e2638a8a562b1a73e618983626990b6600464b2cf972a0eba50a539981a0a5864a193d842376464b62683ae4fd981a499925e3648e269bf982e02de7461ea8e3e0cc8de62d782c20a58b3e27682fa3c78f223f4a4b64218f368f586ae1ac8e820d7a5da192864e02d8c4a33d816e05a8c0a42266ff9cea6cb305876d942ce924ff94ee60889b20b0a5e242ba51a9d1a5415cacdc20f381ee94294e65a7981a9b2832e9cd8f52946a7465ca650b3a494ee389a6fe0a5a5099d2c9a6618650b60896a660da50a9d1c6ee37666ff392a50e1db98225a98afe305832e33b987632f899a1d4a5e21dda6fd9d0cdc20b78df21f486de3898e2a2b18c5a93a876d9cbd4e65a78dc20af82966268df23898e2a2958ac6616a73e60ba6463d4a51a9cb82f59cfc7ca1db86de30594a99cece4a0d087ce1d4a43e1db67378e39899086c60a086673333284e59cbc0f2376672b98d8945960c7029606727267a72361d8e8a61c671f5ff8e8a600671b05284e59c5cfd23c7585303098519c4c83e2c966ef06e8371222c88a38565e32cb8b75570ca4e25355673c9a6ee51f956657155bb364a50d559d56657395af3a195d1559c3b655983c64e38abe57495ba96895ad56ecb4a98689622a48de61f0a56656ca64638f8f527c6901244f8e8234d8d0257089b656e95be03aa5e19c3ce9e3a4989d9c2ce9e62367073138c1a2fa67031ee81ae0df66ff42981e696f66fb5728e9e57366f73a19899924ca5629487ca92466f31eb83799bbd5ca9bace9257466e70d0a4659b8c1e699166df309a6db32c8be99b5e4221d1666306ca66225066d306c98859b3c1b20dc66470cda6459b2c2c20af93e20eb96899b1e6c65388a9a62266c72a48a8653966c30398fed9afcc2a21866bb99590619adc9a223d81b20dc8f4e3d5904e41a892a34b89419acc32e8e366af0cb8375983c1b2983662706ca6259aac9fa981892d9a9cb3a8f0a60627e66a33cc81e6417a66b99a83719a7e55234c892997fc9da2d882c68e38f4e97f8f519a6cc32216669721e894d9a4cae224a668f23d90299a2cdea363668706c837990bc87290b41cf073804d9a0ce4a39b667f9358b75397ccda397467719d8d8d99eca7a0c866770b3832199be66e2806673976a66f8f590aa2dd666b28e893d999c7a60cda5bd998cae60dc665f21e89cd996cb4a99066573cd835d994ce4a39a651f947a3e998cc17698c664f0378211992c2c21bda54190dc8462cea43697666471ed93e9444c2be06c82f69469111066c146066638b8e28a0194dc8aa22989f694d66432ae8b8598fc92a98ed0563cf663741a8f5595ecd9295e66332d08f36413835e2b9892198bc08a064662b37d866a36365fb0d0839d41dc8aa41d89f90b6c2da97e51133d49066444662721c893d988c086217661f05181a1448c2e2448661b2af8b7d985c2be0cb8371984d0a60798371983c35e7acdeb20dc660b211a5da247a607415907d609cb3a211982697666032aa966160ec89e60e891d97fe3d63ae888e97665fb199828d97dcb4a2e265f3342894597bcae624f653f3758a0d93cca1e30e8699934ccda1db472f1cb90297cfcb420a5a5422119f3d422cec24224007001809e1a464cf2ae8b7d92bcc1e218648334a89398e2e38a0bd64572d18aaa2df642f23d89398facb3696e63d319886cd8f1c09a21863a72d38a0d7cfe38a9765f2f340893956dcc1e216512f0058ee13c9cf2656d4fef1bb8fed449c07e0218a11031c0c629f51230b6804d447c91e24e905e41251132d69f3d441cb6293c50ff2cf9f2d43ac3e292b50df125a4cd436c3f290b50d30f9a455433c9da8f44b572d5a3c5431c62e8e950bf379a53d42dca9a93450a316290d9427cb6e8fa440b3048409426c3f243f50970fda481424c3f643f44570f88455423c3f6434437b2d8837910cc3e210c465b0fa8659195c3ea195465f0fa865d194c3ea194443b0f88439110c3e211044370f88435131c3e613144bf0f984bd132c3e613244c30f984c1212c82e2124a072768a05101c3de10144130f7841124fcb5a24f4a032768a0127ec9da27e43832d883810dccb620dc437f2d8837d3a0cb5e3a049472d6894524ecb5a24e49432d68941103c3de10344030f784013d0d0b63d048774418875005d1060054f134418f113b4d1063b44fe34418fe13fcd1223fc4f674488f65415d0ea4154f0343a8f013e2d0ea3e24ebb4448eb93c2d1263c2427f449827d413d126413502b44b90293fad12e3fa500340090cd409d0024094ed74288ed53f9d0de3f94f174378f152ecd11e2ec4eaf) (ReplayFast.packedGroup 6 0x2da8b6e16285a273a9b769fbc15203381e99f9e7e675f9cfe1239c319facace38c67e79f99d1e1259c219f9c4861289c519f8dd0a72b85be74a568f1ec87c65a341272b18ace04967df03680ce25464cb32f855293254df53784c53b6d0263b667db04e858613167d72e3826620a67d3342898225067cf4ca932601359df26699dd9f2c96e25e99e5677c98226999dd934cab22d38dbe28348c72318c1e02188658f3ca028f386d10a0ca8a934414f0a0814e013625316a85ce89464d72898a3a2dda4d60dd4e173788c8238567c7800a1f614fa3019f0c4e213b814a16067bf0218c1e23188619eeccbe30b855a33b5e9f9eea20e874847a7a767bb9ee84621249eb59eedf06119a261068cb4e43d403f009803e06867b730a8c321db67b331e958d9ebcc7656364bb92e81958a4e2928b0a22213da2fd8a4e29213e851e879629387f85068a4600b802a22281085228bf600b9eba00a1479fc19ebc53614aa1fd9eac07e0495fbf7efa21e142a03d9e9c4f218d5fbf14485067ef5feb8af9fea14da1e19e8c69a9e7c28619e679b27d97cd8c9e79a8c99fe21439fb58c9c51a8c9679b811a226142a2c59e5e796144853687a67977fc85067f16793065857d00ec01e00e82b900cc01a00c82b960ac6923748ced56cc46a11da1f54f9d3e656c817660a678f0c381199e2c0829e1cc2e10767838d78d4a8d8666f2a1a66d9dfcf0642e53af2a193ad9dec176087677718b88219dcc3c259853974e5941f05f8172507676f60c8c918cbc29621d632b7e085067de53974e5817a581632714fa1dd535d4d63d36023109a135806ccca1384adf2b7a32e382a3252b7ce12381a3290dae01a384a0210d6c35a2b783699dacc5237f6767250a7632b58b759d7cbd22f68d199d6e6563d367573d381762d0a6559d4caa60be674f8e58e692becafa2bf8751290d06a290651f947a5410e5c3420e567472958a76239673f93287519cec7ce0e56737266817e2d5672f2a18b363d381e63cda3d6429835e97689122dd48772a18b3e26781762dd8b5642a8ae6413a3d624a8876280672b25289cd9c3c8f625066ff3a1955d9bdce8651c660b392874d7cbc99223d88727cb648326488f6920a60904bc2962a4832e04b66d326f8b899b2cd0e82066b73a194919aada363429911983d012381889d97fcaba2708b8d974ce06280573f2a3973e280657f2cf82c2974653b0cb93e92f5cbd633b650b9ca8381934cb3a211a6a904bc2c604ba5bd929c87244458a3628a4d2929a28614d9fd9934c4f6148851e7f864a7141850a80058a3628a1f67eb851287658a36289faa14aa1dd919c4f6149851e8b1629f141850e8c058a313f84fa7ed511b8c2a016144a29d443d10e44687c61ec96c5446d6aa1ed98a1443ca961ea87c25ab4a971ee87a21ef96e1224ce86665488b2a5a4650bfc9da2229072420a3d64218b9e44382fe2248e15442c2be04b93e9288c09a43d4a073a19509223ce86555488b2768a22281888e0bf8f1e2e790864468889223c88e22690864428e15444c0ea44464672a38aa655363ef23288b229f63cb3158c5229f6057264a4357c6d5522a69a41625c2be04b587b60c9039615cb3a24aa60628058433a1995160ccc1a9b2581f3038eb31018eb21dc58172db87e9604cdde3789419603c2c20be580b211a5d95cacdde37899515a6c01e13955671578305537c29e3ed54d73cd8365533c2be9918f52382a51a95053f31f087c65f853e32bf87ca91953af935a5e14dfc70203982f1483e06a39fa055482c99e05d8b55422ce8a4fe464b03c82f502de53a20840af5598f2619280ae53880b660598923a1913e62340b72d283b65a682be0f193f202d98562a880ea624a6b23d4a51a9d1830102dc32e2ae8b7e61a89b62d081769ad987902bcf2619283b60f1956602b908a3a180b644f94e902dc0b65a8913f2afa5a102dca920a58b4a2cf82be44f8cfa364a50e3d19832610a64661780b63d4513f0cb8a920a58b3e4fe8f463648a0241c81e64fa87c64f7508b2cf83b60f194ee4ff96a60a58cfa0cb82be422989e382a5423c88f3695f835d3d1cabe3d64cfb0af832e2a482962cfa38a280907242081e63d1a4a60dc40b7946a53102bcb3e0ed83c62d280ae533937e52682c653ba6b23d3904e8f580b653589ae2a294da05d884627e892e21dcd92934464f2a2a60902dc32e2ae8b7e53689b605da6b653740af2d28b3e0ed83c60a58cfa3a180ae5a293ae5a8864e959968e483920a2a480b502bca920a58b4a2cf832e0af80ae4f8972a60280ea603a3ca0bd40af0af832e2d78a920a58b3e2768de61f0a38e3d38f527c68f5e3cda3d69468eba44f835e280a5da0bd8832364a5fe02b8e6638e8aea3a0813e242887533ec3b65a98b4a33e98220af82962cf86f6992a3ee3c78d92079a50e99998355cac2be0cb8aba2df980e26d835e5ca981133ec2be2a482962d28b3e33e908a607984261780ea8e282f63648f1e94381e6)) (q (ReplayFast.packedGroup 6 0x3f39bf67419b560f483d616a831e49097393f3cb662db9d0e73d9be66e39b4209d86520f580620d581363f381ee9ffceea0605d0f2019b4e6e685aa0d5957d5e5ddc27439d2959cd77e2da8b0a2c18a6a29b8b6e59c979a5e397961a087561d397561f981ba34386da9fba80a6dd57972d99792292979a29a97955dfd77e95857973a28e2a5e565632d997925e68b062bb8e8a95897955dfd77a5df9df69ff682b759881274168271a086d99ffdd9a1d68b66786d59e3a695a55dfcb665df8e9a5e1577b2db977a2db9e1a59c87b65e65e1b2db87821e1968162dcb6e62d96b21ed98d977dcb6e1f85d5f02aa8416b7c5d21729b429fb9c696b4c5aa1679b5e9fb9c815e2c7ae1ec96ed357cc621144ba32da8b6e08d81e12e6cb662db825e0f54b971aa84351dfe3fe720455f2db879a1e5877e5b8400f2da9ad27868b6a347800d0f7c80e766400f13c83de6b48b96003805a1008f6291d8f663ed978a9118b9a1578d5a7854b9b17884f215d8572357a7fe2e6a83e2da8b662db9dc272880aa10c843a1a78ba213087161c79de21f787ee18a81ee083a8252e6cb6a2db9ade2db9df67709b7607e8b9a18a87161c9871e1fb9d5e77886ba1f767ffa0f9ce9357cb6a2db9b6e05181ea07880ce0899bda1619be12e5dad20f785e2003978a3578b9615c5b6f2da9b6e8ffa7fe6cf85866cd67ff163859a7195b6f73a858e6dd4b97a0f9cea6b19b6e13c9dee6dd8b96728807a2da8b669ff9e0e35aa8272739dfd9ffc0c204888d277f81fe9ff5def2da8b6e77b5df72daa3fd357dad2357855ea0f9b15357dad20f785e25e28d5e1605d0f2019d8d700cb6a2db80ba07a4d5f357a83e6b19b6f0929c0d357cb6a2d9a83e6b19e163548d5e7839dfe6c4c8d22744d4734c9abe2da8b6634c8d3a35189d22349e051ffc7f61ff9d65351cd4634c9df56b9ccae1315adf033814607a5ad335083df0038a6629a8a6e2929c020f79ad23d8a4766b985521539b126bf9b6e6b7a80a34b9b156dbc54e2da9b6e6b29d0e786cd1e6c55d0f02c85cea105b6f1538b6a2db815207881ea18b80a21f98d1e1a79b16311843d6b9c00e0f79ad23d8a44670084f22da8b6e6b99b02732a83e778a43a4279b5d6b9c00e6b48f629118b6a2db9aea18b881a0789ae63479c0d6b9c4f26b9a43a6b2856a34b9b6d6b9dae615a8d2e7385aeb2dba8361f943df00384f22da8b6e6ba9d0e72b83de3d8a476911a83e74aa43a6d0814607a80ce0289c6a16da84177bc2220785d0f6ba800e13c855e7435d2f030804d743dd0674b9d2230184063db8ffa0529d067439d223488d2e74a5d2f2029cfd743c7161da5c032c28b061dd9bc21d386625d3d74e7009d0e1f19775743dc022db9669700cb6e1ef87ba5a0574f2db96675d396661f097656f0dbc25e19c021f19b19700dbc22db966d6f0dbc21ec9b196f0dbc22db96816f0c7b61eb97653afc7a6632440b3479d290f7c3de2998a6a29b8a4a10284023af9d0e01b9d2e8f89b8d6c6cb6e6c1d7525d987b65995ad30f784f21028402101805a01b8bfa3038c067009bc215a9b066959ad2a099b195ded77a59b879e5e15bc36af9bc27869deea09ca0a2315c03781856a6c3509f08a81e1003d78a6b69c022dba846a099c2270e800e1fd909da09e8462daa826a0a8d1e717682729b8a4a094824e0c8a825a0adc3a7078b6a2db81e2a0e9b2ea0a85c2a0487e2501871e71068477078b6a2db87ee003862e0788d1e6cb9c5e063c5c2a0093c5003dc1e13c8b6a2d98b6e708a83e7178cae164800e0789b2e05094de07f89ce712400f1648cae13c8b6a2db81ee06394de18a800e0508fba6cb8f8207a80ce705a8433118439a0fcb6a347683b7078b6a2db81e26cba83216e909f710909ea0de8121f868332da8b6e5b0990606c9411a0bccae537682b2c28b062db909e1f98752443cb6e44354072da8b6e5ab98ba06c9405a09cb662db83d26f4680b2daa3f1905cb6a3328c4e3495c035e29ada157a8056c2c152348578b5e29aef156a8055ebc32e2cd835d5e2e80a6be9aee6b99c0213c8b6a2d98b6e5e287ee5eb83ce07b862e08c9aea15e9aca050858e537862a2e88cae3ee9b163e0a4168ff9add5ebdc02a029aee6be978a2da8b660ee97ae2739b095ebcb6a9ffa826261899e5eb68272da8b665ef89725ec578b2da8b662db83d20f58116098825e6bc9b0a6ba88065e4978e25d97896bbe80a6bba8232c18aee3995aef6be9a566b98b0a2c18a6e29286821a2831e6bc87566bb9ad20bb872652b681f0c783d1a06cb062bba80da05d0a697868132c28b06a0465e32a1a5e1a04c6621d5680f1a08e6da02c56ea01cb062bb8e69a00cb6a2db966606c97599ffcb6a2d993d24f3896a4f245571559cae1589ae5155c54a1559ae99fec58e537d4de18a5c036b5855615b85626f89c026f98d327039be69fe9bf66fc880620a97559fec58e1619b266f6a7f7318a4299fcc06610067ef2da8b6e9fb45a3) (ReplayFast.packedGroup 6 0x6d88d2e7265b631739b4e6c8c4626cb44437289d8e1189c5d102d8a60039b4273f9c6a11f9d1e10285ce16c9d2a9059cad102cb6a10298a66d09c6a02c9cfe0038ff21fb84f22c18aee311844290e9cae6c6c55a39a44433e58f9a3e08ffa110876a1a786aa1c5981674258a70038b6a2db81aa078862e5b49c6a73f847a6294bef29a8a6e1b7477f741877e2fb9d656c4c0ce1125ab72c18a6a2dba62a36386721fa58b708c88295b4cb6a2db96d26d081e290a8c5a7479cfe12a98a76a082326f956d35b096d26da8c5a11480c26d3849e69756d31289b4d5b0cb6a2db81e290a8c5a5b082326ff96cb1289bf15b0d6c26c49ab55b0c4a61279d7d5abdd0a2c28b0672b87521c796ab5aa855f15796ad5aacb6e1e496d21f199611e4cb6e63698b669487911e6cb6e5aa879a1ec87c61ef96d269496c95aacb6e5aa96ee157878a69496cd5aacb6a1e581ba67047935b096b21e496a95b0c79e1f098a55abcb6e5b098ca1e796ad5b0cb6e1e087865b056b72da8b6e18b9406a0c8d1e1ed96b63409dc21c79ce93afcb6e44396c23af98b16c4c4a21299a916b7dd0a75b846e12784a26b4cd827205a532c28b0693757bf5ef84aa1249c515efdab61259a6d5e5c0620d5a7fd5d6c6ba36053cf31692414f1da661cb9bfd3fce7e64f393c673f84621248ff14f3e7e67089c3211b849e705872e69b53c711784861229c761cb9a913fce7e671a872e6a04f6b0308451360c44e1128c5a0309ab5348c0c21124bef11b9c7d1dfdd06759849e1289a9a76c872f030827b3168451063c68aa08400f003818e1cb827a34897962da8b661df8d1e74a8d5a3a49e165d7855a6db477f2da975a360976509ec18e09e882a003818e1cb877e2fb82423fc800e063872e2c18aee3da83563ee9b8e35b9bb13fcc18e7418d6e76a4fbb1a28e651dfcb6a2db81ee1df81e2348db56a08868a3489b21063c18e09e8b6a2db862e20681e22fb9b261dfc77ea004bef2da8d1e2db81e24f693c64ea93ce5d681ba6dd472f063827a1fb800e05984f22da8b6e16085721cb81e2900815207a9c0207b87161ce8bee3ee862a3478d82703824235b9dfd360cb6a3604fbb02881ee1fb8fba3eda4323b48ff29fc9c3a69b876601580f603f83560ba9bd26df824200c86927128a0a2259c452fbc0a207b87ee7089d066a080669fc8f6e3dc8ffa3b5876603d80fe0d582ea6f99b8e09080321a49d1a2828896744472f003827a13c8b6a2fb97966948d1e1fb8b6a2d98b6e1cb8e9259e81ba5ef5a5313c8bee5e58b6a5d657972da8b6e5a097c606e97655d6cd0634097592fbc7ee6cb9b429fc8f663ed97962fb9b6aa0f8d3a6dd57972da862a3479b76360cd0a3604bef2da8b6607b82020829a5e6c49b611cbc72e74a418f09e87ee00384f22c28b0606387161d386625d39d9a5e583566e9867e7108bee9fc57972c18b0a063874e198974e76687521c5827a1fb800e13c8aee1d98ff690ca7f2710977b156a80d59dce8a567566b07c80a603d4fcf3f396821ee97753f3c7c61ef9669348c3563da43270c98e81063dbc209e8b6a2db818e348a77607893c6a009b5d348dbc22da8b6e3489b5e3f3877e59d96824ea8d0e18b9de2742a80a1669c813f3cb6a06b81ba9dd93cd348cb6a2db81e2054862e3489796778477f2da8b6e06d81ae59d418f09e8b6a2db877e18b81e2347818e6c68fce6cf85d273a4fcf16f85ba6dd418f2db8b6a0789cca6d7818e778477f09e87ee003816613c8b6a2db857a5de9a52732877e3f381eea0081e26d7477f2da8592161877e7785a532da9b1a16285961699c668ff9ce95decb6a7429cae6c685ae9f8a3fe71a4fcf732813a5378caea0f9de13daca6a2d98a4a569959e3a2a59e56847ff2c18aee1fcc682399472f7179b769fc8f6a3cb46671a995810f7ca6a29b86d6199866a367427b09e800e0598fce1cb8572499a5620f787fe74187f273f52672db873a1f8472fa0d9aea2c28b061d4977a1cb92666fe57975e585a66b757976b49d091cbdd0e6fe427b09ea5611cac72a1cb427b2c28b065df9d0e09e97961d3926669483dd74fcc0e35f8d99694cb6e69496c71e787921e196c5694cb6e69499221e096cd694cb6e1de878e5b843df0f79d09499cb6a09a823e5de8d1e7789dce6d789365d68d8334197c509ecd8229a8a6e09e86d5360dd3e2029d352d4cf62368865509ecb6e1f887166ba869e5df8fce00384f22d48a6a29b868e1a486da0a4a7ee74381eea119c3a6949b56019a7f204d8f623dc8da23ba865619481860608d8209e8b420d8a3e23cc92667686847a0da83b202880e73f68372c18aee1548e69743cb662db83d55e5cb6e1f94fcf3f3a8215dfdbf62029bf1043cb6629b8b6e29283d20f5810e0c756732c28b0629a8a6e2db874e1b687e5490c45200d8be93f3d6725df87160fb800e13c8b0a2c18a6a29b8b6e1a0868a1d5874e15284d21f9869e1b6a7eea0297962c28a6e0a38b662db8a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x157d7be1579c31168c5a23dc45a724595bd168ced603d458b1629d9a2029d6d162c7fa2009d65157da921269d7d155ced63dc44d72f28ced0f7c0628e042db234812109ccdb62fa418fa0ea82904bc6ee04b41433168459043c0c2116400f063814204385e200382726b785a6165858a0b69c767289c66128a41672442db1698456168427305098160f7a8222c28b062bb8271063c1420f78b0a2c18aee0639816a0882731a09b1a1d5418f003810e0f781421788b0a2c18aee6b78ebe1d3977a1d441430f79aee003810e09c855e13587721e68556178877e5b487925b087ee0f7841613c818e1fc849e72e8cae05084c63e68ffa1da871e1c99d6e1ae9d35063c3ee2c28b0203084520468bd20928162013818e0b647f369f8cae05084c63e68ffa1da871e1c99aa21ae9a891e6cb6a2c18aee8ff8e691e4c5aa1638556a028c6272e845212780c269f455776385561278ca51dcc00e043855e6fc84a212793c5157c3de29b8a6a1ff86d9135c3de2c18a6a29b8aee13587f21b644d7003810e29b8a4a135832203796ca4f1455778384a276344d70f78b062bb8fba09c83ba003810e178877e5b487ee0f784160fb84f22c28a6e29282da0c780de03084522f48c5a318804e04c84d615b85561289d8e34a9d85155cd4678344d713584a27839b0e6ee85aa07d83564e444d76e69af2018835607d877109cc00e0438272178a83a1df4273157869e0f7841a10583ee04385e200384f22db877e15587e26ba92661c584d2135876a3fd8f4a09c84464908db66ad42731148bd2316804e09c865274d84a2754455729a8a6e69486d6155866a75b84a21279dd66a88e364f3455f29a8a6e1b786da4999ae90f7c10e1788ff2003410f29a8a6e0f7855e1e49aea49986daa02810e73f9d8e1548d2e761410f0f787926ba855e29b8a6a49986daa0283f62db87e2135879a106854a1569d2a748886a11492426ad868a0439be521acc5a34a9d1d1e6c79a0f787926ba855e29b8a6a49986daa0283f62db87e2135800e3fc869271785527158db621a8c5a34a9c5121ac45249080c230697bd1e6c55e29b8a6a0f787926ba92661b683f62db87e213584d21c5869e00384f20ff84961248ff21a38692154854e1e697be6af9a8a6958c5a3068c0601992421048d762d4479b030807e1148bd2316804e7819b0e75482723018066194886a104479315783de0038a6a29b9a5229986de1559d6e71084961249dd61cb9aa1157c3de00384f22c28b062db87e61578a6632a85561c58752154854e3b187fa1e4876a1e68ff690c8d8270c9d866bc8c060198411360cd826cb8ba29fb9a6e11e9c15360c46212584923609b362e89a753b1dd6670e846212584923609c7d32add6e710846212584926b44a6715783de13c8b0a2c1854a15885661d485567669d6e732880a29a8a4a2998a6e6bf813a7768caa766a81a75187261da925a132455f0f7800e2c28b062bb9d063fc9d0a5ab855a155a80e1d345572db855e5aa978a1e44457318844d102d91e3a799190f7c00e2da8b6662983de6d59d0618b8d1e770840a73085c26dd440b2da8d1e7709d6613c854a154854e70e84561189c7d0f7d8a61fb800e13c840a0f79b423fc9cfea0f9d2a1559d1e12a9a82030844a3b19cae1568d2a74845570f7a83e74a800e3fc841a6299b4210287ee13c8a6a2928c5a11384520309a823b1855604d805607c87720d59b8e1a28e2a32447731dc81825adceea3ff4ec790e8f9a3fe876a1c7872674286ba73d43df10283f2629800e2da8b0a2c0862e347a8363b196b67639c5e10585620f7816278384aa6b180c211284520468bd201382a60b656b7629840a3b1800ea0d862e5d68c5a113a8120f79c1e11085c25ad940671087261339c290f7cc5a114803600b801a1138b6a34783f22c18b0210685663248cd636e92426ad83dd5d6d8a61028ec65d68566a015a5f2069be15d6cd367144ec7003a8362da8d1e18b83fe1108ce23b19a5e12584927368d82170a8125ad940677587265d69d51697cd3675f4ec70038b6a3478ce218b8c5a1138452a0480c23b1849272e85c25ad940675b87261339d353b1c62e69f85c25ad94066a887261339a89338dd8e12584927838ca71cb9ac5115cb6a2d984567619af23298c0601984123dd8ec633889162739d75115cb6a2d98496124845603084523169b0e78180663298c061048f763b18ce224589ce77c44572da8b666959abe0198ca630184123dd8ec633889162739aad110db4e6cb84961249b6a1cb9a5d102d8a60038b6a102862e3479b62115854a1109b7e6d39b226cd44570038b6a3479b6218b84f21159b7e6d39b3e32b9ba66cd84626b285626cb5ba71fb813a1318f9a3fe876a1c79b262069b5d6dfcb6a2d99b77a0c8d023a498fd115c7ee13c9b767289cea11085667858caa1158f9a3fe876a703871e2069de16d8db626db9b7672885b273a5b6f6db85ce16d9b3d6dbdb361709c656d8c54a1548442) (ReplayFast.packedGroup 6 0x277827d20cc83240b4a0b30c8a0960dcc4e1c347d71f5a6e5426c552426582b1549091605ca862cba6715d6c2ce5d64a132aa8a115efcac29dc578b2d2a6195dfce4a5cb577b0f0a6015d6c3a68e448af27888ad447c8f6447574f0d0838d086c0ea08656d30e882ce0c8833e5ce56cb370876d5b0cbd22f08c915abcaaa2d18a0d5aac83e2f6883a2f489be5aa48db20d883a2f48bc22ae89c232488d95aacd16253568f345895d2c8cb2239a568b3429673340929956fc83620e8aca23955679d1a3d9501dfbe7fa53f318b88294f1e6e241c53af0ffa32614ea7951cfc73e2c9530b9f08575496ce4a2c950ff1eda68525dc97625a898e4c349774c889764c24ea720d883a0458aca2374d473518ea6431ce9a4dd4d474bf8e8a4c14b032fa8ba22c08eaa3a493062fa925a4dd935e4818d4648f832e431a5e242981e64eb877620990fe20853af4faa5be47192ba4e4cace96850ff370876e206818e4e492de9598ec62be4d47481935e0128d460e983ae471918a0a590fd351cdc2209882a1f487ce19e8d4695d53932cba5e242981e699992ba44391c642d9299499c3362fb525b20da4d24dd4a6b0cc8a69443cace279883a37c82d629f50ff21d9335431c99a4cd4bef4eb83752c0cbea2fb8b013eec8369344ec71548ced2fbcba24d98bee4bd8ec60ee83a648c917e4db91fe00a804200d932e06581764a28d160758d0606b9f513b1d36e370876e47f8836934935200a804a46e82ba0a5869a33b85664a28d1649385fe341a10d2c0cbea2c08ebf4bd8bef3a5936d2c0cbea20a8bee2e89366012804200d88264db8dc23af8e2618b8d16133924e325928a2b18d06968a59e19e92ae949842648c81d62c0a0913afcdc233b876d2fbc82a2fa8ba24d98bee49a8d473708692338c5661db4bef13c8dc295d4ba33a78e864db4b0320f883a06a81ba25793412a5d2e621192ed240c1ca240895129bc8722d08aa22118296976982641c905e9204a132d18a11282ca0a2194a6b2a490fd24dc1529cc47ff02487f330a90f5174ce9260d455f037821d110c50a6be418f00385d22c28b0606387761d487fe2fb855e0fc8a6a29b86d619a8b026f087f2110893672e9c1e1248d461259a7e7368e3630593cd24dcb0a2c187761d49bc216ea83e24d80c21148c5a2a585061c78512501824e6b64a977599db21259c3924dc9361419a9a1249d6524dcb6a70e9c5e1c798ca34098b91fcc5d22c28b0606387761d49bc200387fe2fb8a6a29b86d62c08aee1df86821fc8b9a10747f302380821fc89362a584aa75985126bc4a9769585126a649376c3851276c47f369f9cda12a9cb9157cba26f087f290aa47a2ed841e15747ff2db910e3af8ec62a587ae64847f32da8b6e006801e07a45d30638936174818e1fc9aea20687fe3ee9b251ffc7fe6b585126fd47ff0039b266fc8ba26998dda12a847a6ffa47a6f647f32da8b6e6d781e208f9bf9174c5d2063800e1fca83e1ff85c224ddcca6979ae91ffdcea770851214185166c59c5e2d49e151fccb062d98aee3998dc2102c40a3a48e8664545d3063800e2d985d26008e925fe45d306a8b6a29a8a4aa0f85d21709b6e72e87f238c9cda3849882343989d1fccc5a1df84523769c1e030849269f45d373a85b272885d21df9c5e3388dd91dfcc5a308841e0068451174dd8e2da8a6a2db8a4a7838e32384988206e96a1063c00e063a8069328cbea0f84e21399a5200b801e052a7861749c427669b5e7789b0214d877e173844a720477fa0f9de22da97f63409801174c00ea018cbe06384e6007a786052a4ca2c090c61749b2e14d9ac9174e806a0f800e32f84e6052818e007a7862c090c61fc85d21df47f36c58536717477f0638b02003a80632f84e2139801e9e1814a00b9a522da8e7ea0c990624d877e5d3844a097826a1fc87fe71250c7a0fa4ca6d59dc24318e7e2daa83264189366fd826a76a50c717485c6770a80a71f4b030038b6e2c0968660093f21ed9a525f94b030038b6e43196a62c09a525a350c700387c61eb87ba60d9a526084ec72db8ebe2a5910e5b34b032db96a65a187be5a247e334399bd137c4de138801e2c0418f063881a0038631063e8061f8a422003818e4248cbe139802e052844a1f28ec51fcc7f275947e300386361f8800e431a8064248cbe1ce9829431e806427c3f630b8cbe43147e32db87e249996713eecb6a2db909d3b1c77e3c94d83052956535dc3fa0fd8755351cd46730850e76e4d47141853a7384d2b3358be932ac24e6144ca70308119306cbca1394b9b30b8e6d2d4c08e9e14b032ee841d299c09243d486b308a45d1ffc4921189a751fcdaf214d9c311dfdad66f485366fd458b316844d063c18e5df87ee2e6977e1fb858a1fc8b062bb877e1ff868639947ff1fb8b0a2c19df61a487560038b062bb8e6a374a43d1fccb0a2c19d0e097877e19f9df61d5a42259c479b0cd93e91e4cc221dc477f2d98a6e2db8a4aa074773020841d)) (q (ReplayFast.packedGroup 6 0x175609375e8e0a7845dd70cd82c61e98381149c52677557e728b8a3a22954cf2ada5294f1ca922cf94ce4f19c75333cf260f183c256a93de53280ae9158962375a50e6ff96ae5f98292210a6463d3a6325fc4b9711b8b9513accce13a60571f4882532dccbe32d8751805c02e114418301883560605feb04d81857f1c0b216684397efe1f2883847687145271499fbe14785228115fbf149a00e14da7c5149c53a14f85268005dd77ef9dd67eb85429f15dd714b9dd57efe2027f1852a8895d5333384e16c8d05e0799d51250c8f625c81b62508b1f96ca55129ddb22550421b26b8219074c1d22c783b22bd8afe2548a760e35fb723d897206c8b4205d832e0dc9cca3d38f564138f029a74bf30158bf2246889a2125f53392a50e2bf8d761db8ace38a8e2629e8dee60c9f520ee881a0678cee2f68cbe8f998a21e4867e0c75f5329e9f3f20a974318d97423255f372d38dbe9435f333a19801071c1c60ce96d1334ccd21395d7f0a59109751c2964415bfb3a499cd64bce9264b50f741781e675f4a273d59d4641a8a262514e176fe8f551e7c79e43d4b1f0ec8b1d37dca9e385467737d8675602ca8a6025aab1ae873a6aaa46e13b42ff2a882fd7c6caa294d5e672cfa3cd785c3c69f550772a29075783ca927cf5e072a4a38960fc96660f4a6f25b8a6d77fcdee77dcc8a3884a3728d8e8177ccab236f8f59778ceaa3a49431776cc623e3437f261837ea055ccb06c9cca250437f261837d775c5327ed5dcf3228e3176cce9267650bf1bb90bd76ace925585da33a49a3d0c0c0e60c05d9b26ca6c1763cdf21a48e2638a8c222958ac652a86d93fbc0f23fb43031bb83010dfd05e07981b20df837a28ea5ed240c9ba2405d87279a7116b5c3fa6b55d7f06ca66228e894575dc1ae0865d370cd9d3542dcb3242d5d6f3d581e641a90a69d8893d759c8f6754c1b299a5d473d581e641a90a69d95d3706ba6f174adf3688c84668a05d232208a7d747e3ca3245d1b294a679744c75e3c95c770a58a015b1c75e71d490b24291d9143c50e8564a0b211954d0a9c09a282428f0a9828d1e7c79e5b15d0f3759bfd742c4727575adb2d39ad973fc76271d5cf78fe90b173ac0ce1165ce330a8c262835cdb0b187ba95c8426963408b02282b9732d06e3d7837172bc97a21c81ba72b5cbb1eb98d972bc7ae342a509728c87297c5c9b0afa3ae0dc5c9302e804d720e5ca0d95c7f05d88464334347016840d0a3c3460a34ad72b5836571dcb4205f83656fddbf60de5c6b2fe8411719c4d21d550ff0cd90fd717c1720d95c5703381d56f0c8466f09c53259a42d712c8f698e8921711cc7a31d979d710c1b223da6a20d95c2b05da63e69d5bc36f09c2970ccf064205c2b2a38b3a27e5c2337ea419707c8f225742733748271705c9929655be72ae9be5241ccd22415c0f25ca3c1700e356246a03d265c99623da6256ffcaaa799487b2ae887a26d88dd6a0c0ea6a05bfb06b8f020865bf790382156fccb6223d81b225c9abe0dc8a323c28f4d6f9c9b62df5be323d91d96f6c79e1e399513e1cec23e15acb25b81ba6b25bd325b81ba0e0a6366b25bc341a907d6eed06a4115bb36ec995a1e799956ecc7821ed99d537fcbd22f88dfe6a85ba72f08bd2323568f2f4883a2f6883e5a35b9b1fa88256e3c0ba0755b7f03b9f31216e7b62165b772ee8bca3245b6f2348c996dae7a21a45b6305181d56d7cc7a8614bdf37e8df68e54bc72f18bde33b5b57112844e0358fdd449c8be44988612f5cbbe2f5492f32f84e9249c9262b5892d6b6cdd66b65b4f2948a561b65b4322ea4ad6cfc5522be5b3706b860a0855b2f2948a561b55b2702e81196c8d556211952d6c5db168625b1b30d85629175b1783782ee7a34c331ae8679299cc322995b0f0afa6cd629ca4a2c941cf36498a5072c1ca0735b036c087b61f198c16c0d9961eb99196bfcb6a21e88ad6bec7ae53f5af3239a65e2384a2330a8a21240c87a2405aef03081216bac956257887a2755adb6b6a4fd6b7c7ca19888221b3a6d61a35adb2aba4f16b5c3ee1a35ad306b83791cdc4ba1cd56c71e3878264850f75b190f65b85acb342a70d6b1c01a00781d56afc8f606c83726ade63624f4adb2b6a6916abe202614a2956a8c83a2798a7d6a4e7b2320a7ad6a2c70e30584d50a3c66e0a342cb80589f67d7428f0b2828d5b0ca46298831956fe2f68c289f684153e704596c256f50f71e093e523ac8ea2378c1e43d545b268899a25b9459476c9da2ce8f09474d1f247d804d042d1da474804d041c10600081096a0c99231d9a5d69fc69a1a38d8619e4b832ae89b62e04b1f26f8b822938a562548b1e0e3580b2ce980952ccc7a31d94b14f9c77a1e196cd490c3f249053cf0fc93cd385c6f238553974e593e569dcb429755a6f2a9a581699ca8a8155a5f2a2a435609ca8a6094ec732f8ec5695c4fe9f65a53260a7c962ec07e9e358a72cba66d614c4f68a7502f2229f19277c2c69c0427f) (ReplayFast.packedGroup 6 0x2e156336850e8468192221a3e68578c0298aa16e13c9f82856808e21a852e107a1668538bb6383901e833867e8548d7e36690f2440a476368902223ba13286b884a002805e8f39e761a7810d86bccda8f9a15e13c9f82856852e853890e86b501f21aa16601c901d98ac4f230d841e0239f81213c07221363e7143a11a13c9865064c50e8468cda13c8192859886a7e04193143a11a33681921a2876d064c19279d850e84684f2619a15e226805e8f98cda8339f82407d8668578c026c6a16e27d884e407a49698a8da58f9e14e14ba159064c50e84684f21e4a1660648d528534193143a11a13c80823369f82093a3e606466270bba15586be1ae8585f839899f8a7e085167e6663f846a12e145a1210d1cc0e226849a0d18f6e3dda4964008d9a2e98c8585ae16a143c53a143616b85a85068665b236c8a11a14da1596c8c512142a12105edb2205c817a58e663b8598512865662b383a155989e62685a85128666627150851a856661b3828e068615b23514817e4e84ad713c819d184c1b20cb817218482163bd8efa6c88f362b565cb03381dd3abe5ca6024baf2cf82961e0875a441427f20b8c0a2129016407a4963668bae35f827e3ab5e0b34c8d5278265f3390a62992bc5ee92b45eb1d885ea20565ef0a5a5d9975cdc62ca65cb41c905e714650b0f1a3b993fcb3e71d4a0f2af8b469158dca93f8a0e0ada50996fcae661565b337596ad799c2962a49e65965c292743658f0eda392295a525960c02e065435f2cf82960d76563364a51194de56e0d6652b2aea5270ed9661703cb4205d9c0d942db4238964f30efa47d939e3965b243a30b383a25d364df037a3dd071cace07164170efa415933cdee37aa3958d5c1ae8d554cf37294cd8d5c7c60de433f0b383a20cfa3565ce5c430cb817625c9c4192bc1720875ad31e59ad1926ccb633b40b70cb80b5904c94a347566f59b87ae1ec968159bd66e1f19785747cc2274748b729f88b60c846cf0fe83f21b361cf1728e7e5d95f332e9843d5ffe2c289c85b282d57fb5fea1ce1209d295fec3fe1269d292c7c8f62c7893d5fdd7f25a1969d5fccdd62d396ae1db8e6630a8e4633b56873a496a50b4e41e06240c70b480c50d1cc0e0d14ccf5fe8cce5a194c95fbcb4a2df56876009f320f093df3a58f25333d7fa3338f263a59801333c2ea7cc87ee0f183b602b93de5a195aa91582be5fb8cce5ff97f67cc95aa0ed96860cb82be0f193de2a880ea93997f15fdc2ea7cc87ee02b82923729bfd5fbd7ee26d97f67ed97f1333c2ea7cc9f521fb80ae0ed96862d18cce6005f533a88f257cce47e7cc97fd614cb4a5d256bb3258c9237ca41151ad46a91998528a1546b87da226140a1dd2cacab22d38c5119acd866458dc251a866a338866a5d7881a5fe87921df95e68fb8b2a84e847a7a050771f387d219e466b19a8b2a5fe907651ace2651a466b5ae866a3899916362ce12362466b41d869213396ba19a975e8dc928618d9f521dba38f60c9a658dcc49211ea1c97d4e3721189eae7d4a2798dcde9688a9f530998d3e5c95a673138cb22c0572789b846288756bb5ae97fa206a3ee57956bb5d7881a41d8e266d7991541dd07651acd8664550771a4975e19a869a0a48c724a292865b2a39637b8c8a63b972696a98de64294f603c9a652cacd8664584f2579875e63087ce1f2977e7d4a50e64696ba62a990a53d8b2a0cb829663ba38e05fa759361ce86646466b36199162f38bbe206975e3248c7a86186f219a98a9362ce0a8dc4d873618d8a2f38bbe38a8ac63258e25394c84641d4daf2fa8c92394867336b86729a254670eda739518c2ce0ea974d45ec4e61d5517745e9176920439b51a839a518917a45da4823a19465920cabe2d296ca3708dc6314439b3a49469053c14e0e6646f0eda47d90ec99a2dd47370cc875e1cd64372d2a56590bc0da1144c533998e2638a8c5240e42fb0b086f60be4dc73718c1638963ef85ea3ee847853a1418536862a1563609f858fbe42e83483567e1808e8fb642f025a3ef1078bba30ba18a1458542855a71a7e15d131d69d1134ac9e627a8b0e2c48d29307cc0a8fb48673078865906c90e2258849905cac22e363ff13c8ced8fbc9f6213a49a36961bf8fb8c9986bc25a06759d36748ea23a78e8667561ab86a8d3e355a1bd86ae1ae34ba1a98f9c02e00781218c9e172117a1397eae3269e585421459fa98f3cd7e196440f2fe840d8f0c462103580f1b9980d8ebc3b297f638b270a4cd8e0c3be5d2635708e833a0e3630b0f09749759d05e079832e7595c4b2d09bfe5ab82922109c4a0d641d326f81d16adc1ba1e5837a9359ab50a6c2760a65af376c9af22755db32b18abe27559d36748e963aa9a4d674ddb267462f75c68e865c7629f2cb8b322cd96317acc32e7ac97ad8a0c3ba4fc61f33b697d63a497dd3b6ce9e3a197d92fde77e08541072fd889a0418eda212610f12f86ea10d414f2b383220c680ba01f814d841c726))) (q (q (ReplayFast.packedGroup 6 0x4fc8b1d2adce164a5431b2ad82b20c6433f0eb82ce2b083220cfa415432c3ae20a503f0f88c4643250337a584728724e173a1928d333e17a83582ee7a04b1f37096ca371a57525fc7ce209497b38589dd24fc4628ba48ff36da5f120cc1b21899fb628e8b1d10bd04a24a442b20c8e8610a8b4a10b88326188aba990a38a23f8b7e4ff89b63a898863c997be53b910256b88a30af9fb510bc832380903e10a88a20ba926e10b48a310a8b4a49a8832380842a8c2915510bc42a10b8b4a10a974a49a442f10a8b4a10a8b8a20c8e8610aa60210b88325749892621829626f93fe6a088fd10bc87220c8a9e10a8b72454842e25e897e03a88a240c905e33381b6251893e34388f661d497b10b915221c88322a7842a44495d24ff8ea231d897a3c9889e0f19036980a3d66249876465c29660251133a1883110bc83210b919a20c842a4f7842a4ff89972d2a38110bd19645488322a7842a444829249a8ac24fb95d22d08176703983e41280de417831e265842d49ac832466ce8653b511320c842a444919a980926a53b949a3a383b63c9526b10aa60220c977a0eaa569466c97e465915221c88322a7926a4fb95d246698914fbc83210a93df3a397be3c9526b25f9196454887220c8a9e538947e466d82605d8e069a951134549112466919746594d9466c996418904e8f59c0e60295c5444d11246594ed444c42a980a4562d1897e45488323a391123c989968c2906298c947d454c42a210a5b24545113465896221c88322a7842a3a38f260ed83c6536969644493ed465c42a20c91960f09f51465d85210a515320c9d4621188ff846883320c88fe10a91520ed915740f8f25454c83210aa55a20c88fe40f842a2dc8cce20c88fe53a842a980988e2d2926a990985e45493fa25895ce18290be61c5153074988261c8a6e57348ff23f93de91b842920cd3f6465919a3c994e6455915220c54e710a8b4a942519b3a588fd465d1960ba81ee10aa47e5fc919928ccb420cb8b5e23d89726afa6ce7328a323d38e763c2519b0f287ee02b519723f8e963c994e6466919620c54e75ef84294fdd6a210a93f65fc988d535caa294c53f761c989e10a89f23a58f265ef80ae2d2a642617926a53a95ce2118a920cb829629b90ce620817626f93f949cc79675f43830af9e0d086c2be06b821a0e0526f5fc80ad49ac42a91580ae2e252632cfa52d2b4cb4205d832e5358ad1442dd7e2028c1d42fc29603a980a70ca77933dc32e06b9bf523fd27249b8833920842910bc2ce5a9442b20c842a96488fe0e983ba42fa6fa10b8cf60cb910a9c781ae498a5e242990ba0798f060de877620885e28e7a721498e59242f883210a88fe0eea72633d510b42f842a285a70a20c50bf20c8e9210a8dc296a8dea37b8a7296496ca371a54e97a93922b388fe0ee83a6285883249c926e62495d25a993fe6088c522fa82c62bd8cb261d9fb621d98860a4894e9028ebb23489d523fceba37088fd3aec8fe1db842a20aa5ea96aa54e3718dee5d0483310a926249a989a20c981a3ae88fe2b395ca37096ca967a5ea9538bd63718a7237b9a663148af67cf986e0e983ba5a793f60b1832e9ac9fb63d3987e3cd894e1b4908b2758292234a3dd3aed3de626483310a939223f45d3850849684544cf0b090bd10ac42a3c9a5ae10aa62910bd10a5a8442b1fb842a02b8dd61db84ce49c926e10b44cf3a487ee10a80ae498926a375876e10be5d623f442b174908a53982c26268de62d7926a49888261dd869e1fb88fe37096ca389a54e3718bd66998b2a622a6c6276a57613396861c5a392333969e5728d0661b8c1e0a5832e9aca14a6f4876a3d38f5210a842e3fea3d63ae980a20c56879e7867a1a68022107508b23f85d23768dc2389a66e1a786ee162a0223a4980133dd08a4ff45d360ba66260b85d25a187ee1f48cf602b882533dc9f233d582f17487ee606969e81580ae77c88fd174c5d2606982e572421b903821960bc7ee23f9df202b94e6622989a99a982e1ed882620a866a178a6c60af8b3e0a5a6ae3d38f523d5a3d694690e69688dc25b2a5ee0bd8ac63898cda6168c72341889635c45d399885d233dc8fe77c8cf5174c7ee27c80ae23f85d299bce9253b45d3209877699a85d20cd82be1e68bee3d3a3d699b8d923d68ac63a4a74999bcb2e2a19c769ba666b1f28825998ce92608538f0ee938d997cb360cba67e95c662b3aa8f25983c6e698a5067983906598ac2c27c3d12a93da5416fdc60a05d9bf5793df0e7b085c279363e7898848e89163cf8dc9ead86bc3724298a2e2dd6153892a09a16ca28575fc32e2a49d7d853ca9a0c0c2c20c06133010804a0d39d85697c0f20a59a5d846ce8661d5d473a198915fdc99e9b0510b5a98e8a5a751031fb80ae0ed97f543cc3c69b4501f03983367264c1f2cf9d4523bc32e442450f1808d0e25040fb0ba80f9064c71619e400b336850e98f9f82064800901cc072307419314584f221a810f352a195) (ReplayFast.packedGroup 6 0x2768b3a91f83b60f191ca065914e0cc829625c81761b49f6e3cc8b7a40a8e3a84c52272afa526464516f0bf80e2042872a2afa526488472b48692e61c58dca4bb89da46a91e20a58b3e0cc8abe4a1804a2f8867a00a82ba2d6804223d8b1e45a819625c81761b49f623cc872a70a8cda5b24b1f0eca47d038c10a0bf8836038a4d22d28b1e46a92ee45b916a8e291e229b92e145bc83693492ee2ce83362518e3e4c14b1f91f8b4a20da4d20cd836e2d987160f1a13238e8b1e45b91b245d8b42251516f23d83362d68b3a47689463d3a6464624b1f23d83362d691b645191c64768f4e43f49470af9bf1038c10a91f80e223ed2e60f1916d038d78a2588b4a20da4d20cd836e2d98e021c582fe2d6802a012804200d91ae9f382be2768a929b3a13247a8f4e3d48e3a2cf8cfa0a5a3d69468f0a97ba4a60bd88fa01780e11e0cf5e4508f5641a8d021ed8a36251410b2c78ea62af8782042a5a2468410b1e08ea62d992a648982fe20d802a012804200d910e934a4f204292aa457875a2cf9c424a847830bf8b1e4a992263a992ea1a787ee1c5a4f21f78b661c58b4a00d8042076804a0d387820bf89e62f48e96330918a06c968a83052eb0cd8b5a20da4d246d91c69998e3e3d39be246b52a72c792a64b1ce9647152a72f68be22f98bd22f08b024a3c3aa91f51733cd9cfd2c7cbe22f98bc22f68bd24a38b0237292a64b18b723a5920645c8b1d4b1ce964d752a72dc82c23a58b1d4a3ce9648991ee2eb9205489ce9648f51ef20da4d24d751d320d91d12c7d36e4ae82de2c751d3934935146cc83600a804a010803693491d145cc6e67c34dcb20d8dca5ab4b1f37c8b1d26ace4a26a4a132ac8dca28642ff0bf92ea3a5934926acb6e0d09d850bfc2fe39289aa4d1928e46c92c64a986f64c3933e284932236491724d08b6676191ee0d0a48a4894a1326a93464d28b4a284532394382fd4c3d77e0bf52c70bf88364f8a49294f82fe4a3802a01282ba6b7528f4d289aa4d197be284ce8a4d042ff4d289aa4d191724d097be46c8aa64a392a60b086f62d28de20128be219e92c600a8b5e1ea91ee28488ee48983b6980a6424cf82ba4c382fe36486954a3d28e45c93414a3d7be46c92c626a934647b926e4cf934a4f192260eda05549bc83696c517326a934a3a293452c7cb662af9aa1274e16a98f49ab26a8dc23d1934a3a4934126ac9aa48991ee4f78fba4cf802a2f8804a4a9867a37086960a482ba5ef934a4d0928e4c849ab4f78fba26a804a2f8867a00a8be637096ca6da86960ae83a620a85662c749ab4fb91722db802a00d8df244382de1f4926e46c86d62af8ac619193424c3811e03a89aa2749ef54fbd3de454c3ae81591514f7e5662d28ea54a5c3ae25f528f0cba72e9ac528737c926f2db82de6a84ea72f68be22f98bd22f08b0125dc9623a98975284c8360a48296284933d49ac32e9d5a6ad2c1cb122c18a7d466caee2bca3c92fdcbf62dd51571d79c5d2c8cafe2c84e173928e15433d9c234298d9421d87a39a4e179218e69361e2ea382a31d2a0c17e05c945521be032384a0710cfc25606743230c88e06382a2ea883852280a43230c8833e384a216148a0310cfe23e148a0710c8e31e384a2ed09fcc262fa416f208882a08c83866e3416b1f387d21dd83222a083b60e983860cf98aa4a198c24a2991a50295e653d8e3e2d78de60cc82c23a199165b28dc23718b2a64289da2cf8a9205a8e8233c8d0263f816e3cc908640a886e707416f0a586d263b416b44c9136946a3d63cd99164a292865b28dc23718b2a6428b3e0a5835e2a486d29768a0253582f605b816a038c0e209f433f0cf8d863a495ee53f89b22cda6c25d94d873a494112a0d0ce2a08e9e3614a832a090ce38599163a4991d385d0ce36fa4d220da7b62ca92963a492852a0d0ce2a0991a6448e16433991a2cb8a860c8941226c87d262c8b7642e8f0620a96ca37085e2371a54e57b91562bf838e63d81aa8e751574a692963148ac62b398e653f8fee5d94a833a48a82433e65a45590ce3a198e5455d0ce91fa52a63850cf4668322504915643398f65ef94fe2ad95ed466d0ce455a47e5ef8e860c8940e53e98f22ad95e9455e6026448e8691f990d433c7ce63296622af8e8663150cb79d9e7a1c99e812adc3322a8884605d82964334a8319a8829290dfce7ff84627eb43230c890ca290991a074a5266418aba2aa98e664498f629b95ed290d0ca2ad83ae97fa60207483221f4a47e9498a822d78e8662b98e263c990264382c237988727cb89da290432343283220eb94fe53da47e3a194f9432c3ae1f487ce45493f243283220eb842a3a794fa5d895ea1bba3ed454cdc25b293f23718bd6444d686440e59a95d50cb1f4833f3a498b10c8c33e3a483220cf8e173a7991d0cfc33e2adc66a432433f2ad83220b387d22db8ac237f833d2adcab60c8ce164a58e920b383ae3858ace0c89e164a14e170eb82ce93687ce1f481c62f8a79e)) (q (ReplayFast.packedGroup 6 0x3a881d9065d34648891ca0768e020bf896a077921e236914e05d802a010819627c8bda0128bd25ef91920ae8d1233041df3ab82965ef9191076c1de03881da1439215076c1ea0ca93060ca8b7a3a981da481a47e5ef8b4a94391ee0f191c63648cfa462432b3a98b4a0ca43730f1a5fd0cac8fa07a81da3a98abe0bf8b7e28c92ee0caa38227091aa47892e229b92e50cac1ea23e8ea60768abe2df896228c92ee2de8b6607782fe45a81b21f688320ca910e4a782c60dc92e528ccfba07648fb0768ea60bfa50a8c28dca23e917646d82be47d8a324ca48fb0768ea62af8b7e258a30a94282fe23e918e45291ea34082fe23d82be3a98b7a732832a1f648fb3a981da8ee8b7a07a82fe34688fa942a30a45182962a482be2cf832e2768b5a23d8d263d3a6b29ab915e3d18d9271d907239e9029349e3d656e8a010dcc8f62d683723d38f56476906a39da70d346cb3e3a981da8c28abe2df89622de82fe34688f67598176412892a336a651346d1ae56e8cf92dec1ea0768ea62d981de03882fe4af91de0cb97be4698dca4b38b3e2d2a50a84c916238e89464b049773d3a6b107ac1da3a9913e07a48330f2a47d1f6cb6620f89e62d2925907ac1ea3a592b91e3c32e0de41eb3a981da03881ea90d927907ac0362f4845a01081de07a878e1fb82fe2f8804a06e850e19e87da828a08e1a9a0a9143cea690d81d90c9c7c237983269ac41df4ba82fe25d81de20c917e4db91fe4cb850e4a2483307780e23a592de180cb4a26a41df25d81da3a98abe94980e24af8b7a20c91aa45a802a012804200d91e237292ee0ae829607786012ded16a0bf898a03892be00a804a01083aa46a8dca0ae91e24bb829606592e605d8b7a7db4cc30a59f7525dc1da25d8a2791f8ea525dc3b23a9496b48f8d0e48448330b3804200d81de5d346030bfa0769d781b659ca0e10f6c7769ab43bf31fa5c10e5c29660341db0e580e24b583da4d98b662b081da48d82ce0e8d80637f41db07683be0bf80e24b592920e88bda0108bd200d836e07a8d1a4c843db48080e24b583960f692360cb804200d82fe03892d607693320e592920f681ea48d8b3225d8b720e888f66ad92fe0eea07e4f989c50f6d75a18043a306a81ba0e892350e5c2fe4cc88f607680e24b591be0f6936625a92028fa90a6079905e20c929226192369f481aa0e587ce18049870af832e9bb483346f93320bf81da0f6936625a92028fa90a607988320eb92360af832e0dc81ba4a448330bf81da0f69366180d0c64bf43db48091be4cc88da4c68a6e49b9355076c0e24b582fe00a8042460860246f920207692fe26283da4cc819620c817648d9f024ac86e67e143db18081da0f280e24b583da2618aba2898b7b2de89a9289c83600a883a00d811a237498748091824cc817600a804206582fe180898a46f80364c6811e27293ad076c3da00d804226181da038a58e4b549870bf80e24b591820f6860246f920226192360af91b1261c34251943db0f682fe46081b64a443db010803607780e24b58a2648da48e4ac86020bf898633083da1f393763499291261d366480860246f82fe46089868fa90a64178cf29c39331349cd0e1efa0c1330e0824a48d0e4dd4a27460860246f93660bf898606c82be480832e984a3e9180c2fe330860248d91824d9898606c92020cb8a2634991b34dd8a324cc4d2728b8a3a75b837a39f9375289cb360cb898606c8a2643da1ad180d18233092360bf81b200d8042076929234983c24bf9202180832e6b48f563c0a5524cc4d274a482fe06c8bda2f49376349a6c9330c0e24b5804200d8cc24d981de5184cc34dd80e24b5975a3a692fd038cbda2f88be62f48bc22c082fe03891b24a18cc248d93763408bda2f48d1294983b62ae931a980935620da1a62119331330c0e246c92022f68be22f98bd22f08b02010804a0db87160d3928603891b20bf802a2798bd22d997be49b8b4a46f93560ae8cc24dd8296340a64683887820f191814c7c3c698051b34a180e20bf8ba25ef8e86481926e3a1802a01282ba2d291c64d7829646ca6426e9931e31da0d946cc2962a983b60f1923e4628cfa46c8e0a62553af03a9e454d2c3ba20a52ab93092a94d1d26e48b52333a292314d0e2ca8a6851e87b533f8afa28e147a1e14c8cd0a82053173a3936d4c3c8362d3a53d4bacb723a952ab0b38dfd4a1d28603892aa3a593754aacea24a152a721189fd407caa61c0901d4a3c33672b528703892274bf91d33a193051e0c1b238f898a1e051b30cd9b0d28fe4b628f8e8145bc42a4eb9fa92bae67e9ab410b04291fe2cf91d1038c0e23a9472b20da4d24c5410b2cd8b2e46c40e304282fe038872a2baa4f245a4aeb2ba928e4864aeb2d9910e4a787162d688360db833606c9dd63d7a4d22d291e284c92ee38e89da2cf8aea23d92e51cad7be038cabe04282fe038872a372916e949922d45bc2fe038810a1ca916e48988f600a8dca01282ba2d987162d68042) (ReplayFast.packedGroup 4 0x11f847a7bb41df07a81de7ef846e11fa1fd07ac1ea8f98486125a25507ae1c687084a287441df117846a24f41db2ef9849065cace0e9a675038c1ea0be81da2f68bd234481de0388e8648140e32d280e206581da0bf974a00a804a49b82ba180930646a92ee3408296838460300a926e01282ba2d2a50e6b78d923a192ba471935e1bda489143ce9648142fb07782fa47481d90bec1da3a782f90e8c17208542fb0388e4a06582fa4db8b4a5ef83c64818e6649b91c64628d9233e935d0bece8607641eb2e881d9038c0e207a81d9065c1da038819607ace864b7419707a83a2143819607686024bd87d647f91ba1bf832a4d482962a992ae37882c20be8f1e3f4928a1e286b2109924d180c1da07a83a214391ba065832a47f93520a587d64ab86f60b0834239287ce1d386464db8dde2a982fa3c78fd21ab87be4a2450f18081950e8c1962db81da38082ce14387da2b083a11f6c196143975a07a81da4c592f5143c19607a80e24b480e24b781da1438e8e4af450f2db8ac20ea8e024aa8afe8c241eb07a81950cacb4e26a41eb0768e0235181da3a280e24b781da3a2975a48191c64a589aa4cd918a2d3a32e4d74197076819648c923d065c19648681df))))) (ReplayFast.packedGroup 1 0x7ac1ea0be9ea6128849e7ad42fb07a9eaa89184a689841eb07a82fa11c84767c142fb07a9ee2120a2e907ac46e))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,16795505303560),(2,22859012653),(3,114349),(5,7154040715702963204),(12,28494080647),(14,28494080651),(15,45172365),(28,8262059592213),(34,14588969297037),(39,14315832778760),(43,7470928281763884),(45,10076016906877465),(49,4439367835569164935),(52,55939732),(56,105667),(62,4761189365385006084),(65,969825588630150713860),(66,33479034461),(67,31180511804),(73,17140310936708),(74,26883465353),(75,1533409089457764889),(80,31320526470),(83,1177662016856293062292118),(90,25954172462),(91,13286518887561),(94,17061789063693),(96,4830008073718340106),(99,114353),(100,16654587995195),(101,17137095488136),(102,11839114910340),(103,45162637),(104,30659676804),(105,31871062700),(113,8774262013637265),(114,3735817411837107844),(115,16849313243156),(116,30253334161),(118,65136361),(119,15966584522793),(120,27690344591),(121,211743),(122,15966584508457),(134,1317235756244677137),(156,16867739141282),(158,61165190),(159,4422058570851910818),(160,2093475991198667276),(163,49099411),(166,9714395154229764),(167,201515),(169,32935873173),(178,2253678528049456635916),(180,5857356555278881796),(182,8212340430670980),(188,19248976242696),(192,9857678891561489),(193,31854777994),(197,21515020424),(198,28630397590),(200,4403688127314588205),(201,4476813809827357),(202,28639590047),(207,28096676493),(209,4230178940406281),(214,19524392069132),(215,9998206727893516),(218,8175025213694988),(220,30251778705),(221,19662099985430),(222,19662099985422),(223,3418735867608593),(224,1533938094002944537),(226,6730611074864262),(227,11016497343630),(228,13078217176217),(229,5047133657292880409),(230,28491950096),(231,13078081645710),(232,4902734448928498190),(239,5911824444034404872),(246,19679414073878),(247,4830008420404043277),(256,20072003291652),(257,20079520534565),(258,65126446),(259,20080190573060),(260,20079520532996),(263,30646815364),(266,88108),(267,7425738431041672204),(268,10347922430381574),(269,10351222040580135),(270,10351220965264902),(271,10351222039006726),(272,7855743767434789),(274,47795846),(275,60386471),(276,60378758),(277,62745767),(278,30917873286),(303,10488934797694474),(304,10492234943715371),(305,10492233332577802),(306,10492234943190538),(307,10915890115400217),(309,31870273708),(310,33350341350),(311,25009673893),(312,31455795371),(313,31452124810),(314,17273598334602),(315,31455794826),(323,51151388),(329,16241461893165),(341,150281),(343,9579574526485004),(354,61172903),(360,5279627789579062276),(361,6059213305427981),(372,4185192351450550822),(378,5766898775356103197),(388,739295191544033458705),(402,5047132829430066196),(403,997784500822728020500),(404,21035958691346),(405,21043475934259),(406,21043474884114),(407,21043475932690),(409,6407479585951260),(410,7894587888943150),(412,33619830459),(413,17212682106551),(414,16655125669522),(432,31743016),(435,49901219),(436,9997656972077073),(442,153383),(451,33348244198),(458,17138044414024),(459,61165193),(461,5660817893910927901),(463,2309849960702910756523),(465,25550480554),(466,17135753573000),(475,125164),(476,30646815369),(479,31317905061),(480,10106652781723153),(483,19662099986958),(484,31317904009),(486,19662107328025),(487,12806291751487),(501,49114783),(504,2291113995375887548463),(508,31865277060),(511,31865277069),(530,11406618723912196),(531,11407790176242197),(532,22280833894933),(534,55677125),(535,28506688132),(536,30654171780),(537,16040144767620),(538,31317904013),(539,8600948530538508),(541,3418735590516753),(542,15489718126728),(546,15421656855129),(547,14588961925144),(548,15418159054906),(552,2784860963090961),(555,8670639898856598),(557,1163855207281271471420054),(560,16383207117454),(561,31328406153),(568,15970888681608),(570,3898583485611839620),(571,1587452352362983956),(575,124599),(576,27835835019),(577,27702154890),(578,3848347209169083053069),(585,11688643994617868),(587,16311525660298),(589,32123213455),(590,11759150178276422),(592,1984368699292531217),(593,1126911498020117295633),(595,16383207118022),(596,14321487285390),(597,16383207117966),(598,16383207115918),(599,16383071587470),(605,28604362407453),(606,1443724125808636433),(607,25953124511),(609,10068165572442649),(613,59060881),(628,16240656597037),(631,19661164658193),(638,11970670340647492),(639,850138489812765391385),(640,11970670340647444),(641,12527377607704),(642,2069859743371461167640),(643,65389269),(644,33476151444),(645,109209),(646,16796599290004),(647,16797136160916),(648,31865277077),(649,65373856),(653,13449173914914366),(655,14539889449663511),(656,3176386032232845836),(665,32939018893),(666,4087236386372121),(667,2996110820129305),(669,7472851212339736),(672,9912527895053),(677,7472512969771584),(685,1533938094405071377),(692,1389399799974607377),(693,37820973),(694,11689678545656332),(695,16798737560114),(698,896327513968417192470),(702,29712021162),(704,8530729333014690),(705,17281662946454),(711,33479278225),(712,120987),(714,8777706860020898),(724,31854774925),(725,1750498381620848652),(733,24202299093072),(735,30256771280),(736,15491464532640),(737,30256771232),(738,30256767136),(739,30255718560),(741,5299826304731077671),(742,17212678453413),(743,221977),(747,2995146320525849),(748,7011619336587609122),(753,62216355),(757,63822508),(759,8706852508228258),(763,1750392832935080982),(764,11407241090701833),(765,896327513966534466572),(767,15240887951174664),(774,31049471626),(775,2994940296313369),(780,8527768477060754),(782,52529829),(788,4494185913276007586),(806,65131208),(807,23124581002),(809,11496591528580),(810,12185801661065),(813,16318107055770),(819,11015016183833),(820,27291375242),(824,32795613861),(829,1443865344333330961),(830,4087232486191633),(839,122574),(840,47795849),(842,4295746193206367394),(855,62738054),(861,33603536538),(864,62215821),(865,8600953362370608),(866,16798722586681),(867,17212950832818),(871,586227236880787359408919684),(872,199475),(875,4223583046047725218),(878,8777776389260450),(881,65395429),(882,33479305923),(886,45111336),(893,13237654550507049),(901,31725287090),(905,65399016),(909,61689481),(916,1071787896534285455880),(919,33618507885),(920,23130348164),(924,33484826825),(928,13449173917031486),(937,114883),(940,1803695848566049308),(941,4829585862192536068),(942,16041757712521),(943,30115987552),(944,7298155903778819076),(945,31869461163),(946,5316502733550800912),(948,203529),(949,207625),(950,58782248),(954,207629),(956,199439),(960,217873),(961,221969),(962,7516303143849202714),(963,33348244135),(964,203541),(965,204565),(969,25814925356),(971,2805059747909703048717),(973,213789),(976,219933),(978,203571),(982,33484288183),(983,221983),(985,201509),(986,60378761),(990,52260007),(992,203559),(993,5316572067735800836),(994,217897),(995,62770347),(996,5388560327588728848),(1003,217903),(1004,32140282028),(1008,63823590),(1009,201523),(1010,10032021148561456),(1011,12528167706152),(1012,211767),(1013,215863),(1015,8142874722520726),(1016,203577),(1017,204601),(1018,211771),(1019,1750639125022396953),(1020,29976774697),(1022,204605),(1024,208745),(1028,215881),(1030,203589),(1031,2181820919266419214),(1032,207685),(1033,208709),(1035,8741145934869076),(1036,2996169743511343652),(1038,17279518606498),(1039,7335878853892539431),(1041,7642403933415576602),(1043,213837),(1045,217933),(1046,219981),(1047,211791),(1049,3092013497195602152516),(1050,217935),(1053,8527906587098770),(1054,215893),(1057,8319554378892450),(1058,4205250535002546197),(1059,16448427742887),(1060,31858448555),(1061,25012295335),(1062,16311526971047),(1063,8351982845512337),(1064,2220813917628941),(1069,1750216704517750297),(1071,785430489233037210129),(1072,7155734524663464994),(1074,6274522053375496),(1075,14182015098432),(1076,1155071743219214861),(1077,62773990),(1078,10782245783102983),(1079,3698764780427301),(1081,217969),(1082,2753863320959099885095),(1084,15491464528529),(1085,14538715573272081),(1086,203637),(1087,10071468409634321),(1088,32808985772),(1089,1659510221278818836),(1090,2995146723179033),(1092,8601647553539244),(1094,4401717386933198893),(1095,1016519721563463126084),(1096,6838365632402564),(1097,4115038294071675529),(1098,9998211568384537),(1099,4848197706489269252),(1103,65389239),(1108,17137102569105),(1109,5119330199421596689),(1115,16240926607500),(1116,14677183296715290),(1118,4511845644917355658),(1125,11968538019641881),(1126,16042700419222),(1147,33471396948),(1154,1750498175462418449),(1155,4294758270175584268),(1161,33337212992),(1168,16661580728487),(1175,25953136304),(1176,9998210889430041),(1177,1750392832942423574),(1178,1389292250501490705),(1179,59091651),(1180,1533514712098814489),(1187,2784589848002070),(1189,25953123985),(1193,435270907101345798175257),(1201,26212336152),(1218,8319617181244068),(1219,56732355),(1223,30254924433),(1231,3753199043803634218),(1232,4293630999095958058),(1234,25950237329),(1247,9859944751048721),(1251,3482841708711917584),(1252,65367705),(1253,12804945900557),(1264,64087772),(1267,16661581514919),(1272,29712807607),(1274,19662099985433),(1276,25949454481),(1281,7330053753970733),(1287,6554196609612301),(1294,27701354577),(1302,15420849431117),(1306,8315629300906029),(1322,31332602023),(1324,13764328215064),(1331,33477995161),(1332,12964166746284080),(1335,501162027321578617839626),(1369,8176613288129160),(1374,32798240404),(1388,6203733590430247),(1389,31328407749),(1391,4402421487757457456),(1392,16384415342282),(1432,59093152),(1433,12528167705640),(1434,4757210232670917124),(1435,12803045613096),(1437,15410240180252),(1441,4404043547412096684),(1443,54363790),(1444,65399961),(1446,31452124805),(1450,30253352593),(1451,32808217284),(1453,162573),(1454,2153197033565141429910),(1456,28361962132),(1457,9997661003594266),(1458,127724),(1460,3897947000169374865),(1481,3752846776486359593),(1482,15417622195808),(1483,128213),(1484,30256742041),(1485,6128983214411520585),(1486,3500503712831706249),(1487,1118157804029904973844),(1489,16452047937679),(1490,30256742553),(1494,25953123993),(1503,109243),(1506,65389264),(1509,7297980669517371914),(1515,9999031630833676),(1519,59081369),(1529,11547631627283976),(1530,33616677596),(1531,59093200),(1533,1750638916444369425),(1534,2143575159334315774473),(1535,4185333223974271023),(1538,23376050819604),(1539,9857680237408788),(1540,12526303899152),(1541,6677218756628),(1543,2109940623227243036),(1546,31858451115),(1548,119525),(1549,33348770537),(1550,261619953289292855430646852),(1552,15417622183990),(1553,2273154701721233337481),(1555,14389256466569),(1557,548792224456107534854156),(1561,51730597),(1576,12117487982637),(1577,8811240487490714),(1581,13286519414409),(1582,11083872014982),(1611,13218592620598),(1652,65126592),(1655,27701330513),(1684,30117241423),(1685,10492233734966797),(1687,960764735757178124825),(1691,9859944751049745),(1693,9997661133616145),(1695,12806293366930),(1698,33348244140),(1700,26875318812),(1706,25682597543),(1707,4257602202076471341),(1713,21244223109),(1714,22962928639519),(1717,83604),(1718,109204),(1719,25953136276),(1721,10492576929961482),(1722,8389301556027534),(1723,13766347526788),(1724,4493763424451371144),(1726,5356691682770456),(1727,16933634019990),(1728,15418152484383),(1729,12803045612584),(1730,32126883471),(1732,47795855),(1733,8314526829172761),(1734,32929827469),(1736,11704364718605),(1737,10464725373572),(1739,29175148210),(1741,9575653082669580),(1743,8353908739891885),(1744,31327619716),(1747,29173310630),(1749,15284770008231),(1751,15964425187369),(1752,10877042236038),(1754,16800081865892),(1755,33347183241),(1757,65132265),(1759,2143357926889411858961),(1766,13287871299742),(1772,7894518477127199),(1774,6039122466071680026),(1776,2183831177381321289),(1782,7893819194637855),(1785,30256766665),(1790,14594324342848),(1791,32808217236),(1792,3753900662279150140),(1795,11686650724760081),(1797,5912387944550011462),(1800,4169151857939541654),(1809,26875318860),(1810,1154336520415557232638476),(1812,22967089928777),(1813,11497396838026),(1815,5119330268141073425),(1817,8808967500543115),(1818,20080191621636),(1823,813190677333598021649),(1824,11300513693053964),(1828,3500503231390880388),(1830,1587239527471389704),(1832,11757088458169870),(1838,6764066701604383),(1842,1016014860589587770385),(1846,2127673134846066202),(1848,16317309628629),(1850,30917873295),(1853,181065),(1858,10351839844781577),(1859,59091604),(1860,13217241003549),(1862,33193800328),(1863,4475784073818229398),(1864,4439684908055109270),(1866,2143575159334322085929),(1867,3500680253165605508),(1869,19661701529105),(1871,25579782170149),(1876,33737496747),(1879,10351839440555529),(1881,7442766773364734481),(1885,4902736167184380433),(1887,2994939759442457),(1891,33484271282),(1894,3419213677212177),(1896,17070110589518),(1898,17062862832152),(1900,33477206672),(1907,17144227934409),(1910,62740135),(1912,25807602192),(1915,29968112265),(1916,65383095),(1917,8777846451187913),(1919,17143959498953),(1921,2092913033848825864),(1922,16386429344305),(1923,1533938094002418198),(1926,30081830940),(1939,4293417964945825288),(1941,65383060),(1945,2092666194026312209),(1958,14311925762056),(1959,8174203805159465),(1964,1748489366777371660),(1972,10104245042033684),(1978,1659615777616837140),(1984,25146769567),(1987,1533514919464677910),(1988,16785837707784),(1990,1551520861901215186039304),(1994,17137095488148),(1995,22969371630153),(1996,10352115392204294),(1997,65383099),(1998,17143962644659),(2000,174879),(2016,16240655538221),(2029,2784860963089425),(2033,10351221367918095),(2042,4830535838628321796),(2050,8174891000975405),(2053,60378763),(2054,32126884011),(2069,25952075935),(2084,16798746210920),(2113,1426727627850616030383118),(2114,4185543092987781149),(2115,482217311229871455751690),(2131,9858297366852113),(2132,3176526907431739439),(2154,32005791904),(2159,4476242227374957206),(2163,14914703399),(2172,65126440),(2196,3753198761812188687),(2208,25949450897),(2212,8174891812573229),(2215,55624285),(2237,17072536469534),(2242,30256759449),(2249,6203878411358757),(2250,3068228997557279244),(2261,10071464107324433),(2268,5851883828957705),(2272,30256738961),(2273,8425237270579340),(2274,30256763537),(2275,8531073871233186),(2277,8530935482505890),(2278,19662508932637),(2280,9575449339634190),(2281,32805857988),(2282,147225),(2283,30251761297),(2284,6274247175466504),(2285,30253355662),(2286,33479309472),(2287,62772457),(2288,10280716258265604),(2289,30654171797),(2290,8213862748890262),(2291,2996169743513440806),(2292,25550483110),(2293,213845),(2294,13834129845384),(2295,13833189533832),(2296,64326293),(2300,32132126375),(2301,16935246204054),(2302,217929),(2303,31871060013),(2304,31858448015),(2305,17209454042763),(2306,17131724417160),(2307,147217),(2308,62759567),(2309,30253593233),(2310,5840507096467247620),(2311,166669),(2312,23801450149),(2313,4511425704497862283),(2314,60378767),(2315,60395175),(2316,203557),(2317,65389243),(2318,24202299093069),(2319,31869458603),(2320,6838640511356036),(2321,199467),(2322,55675557),(2323,28506688165),(2324,8354875116201114),(2325,59091664),(2326,153357),(2327,30646815373),(2328,19662509981206),(2329,16240626391589),(2330,5390323470734230562),(2331,33479295647),(2332,33347192999),(2333,199463),(2334,61165199),(2335,65389216),(2336,33479296162),(2337,29712021170),(2341,204661),(2342,8354389776226458),(2343,33348768484),(2344,32139233480),(2346,25682068112),(2347,4902734380209021448),(2348,1921456566119264700936),(2350,10877042236042),(2351,153381),(2352,13287462878874),(2353,9892103855810577),(2354,31856088719),(2355,8777914221419170),(2356,65383108),(2357,1750639124755791386),(2358,17132664728724),(2359,13833189533705),(2360,25550483114),(2361,8777569684511394),(2362,31870799048),(2363,65661153),(2364,33479275153),(2365,146201),(2366,9998692604721684),(2367,11970669802961433),(2368,14252096437905),(2369,4293623424367744527),(2370,17141406466705),(2371,64075963),(2372,64078523),(2373,8777913827689634),(2374,215833),(2375,1750392832129249814),(2376,64075931),(2377,30255710879),(2381,18768477825036),(2382,19662099986969),(2384,9857472864203286),(2385,3176378599120854569),(2386,8777020206580898),(2387,65398935),(2389,10913279717174822),(2390,59063961),(2391,10465396724358),(2392,59078261),(2393,65386683),(2395,146193),(2396,19661164658202),(2397,16798200715426),(2398,11979542804607061),(2399,4087235848452633),(2400,19364384388),(2401,9857679023157780),(2402,4367839247170372770),(2403,30249678495),(2405,59091477),(2406,64054435),(2407,65400024),(2408,65384631),(2409,64080549),(2410,33484826777),(2413,33481125529),(2414,24202299088921),(2415,548792224456107522533388),(2417,10351428197436934),(2418,14178664390282),(2419,168721),(2420,6129160030162823700),(2423,5985748735685073482),(2424,47270111824),(2425,3752634020990827025),(2426,127720),(2427,6128138514196347417),(2429,59089056),(2430,13081841052814),(2431,30251761809),(2432,59091616),(2433,174925),(2434,25550480538),(2435,2995146326817305),(2437,19657938711054),(2438,31180518005),(2439,23123008132),(2440,28506688137),(2441,5992344015088137),(2443,11839786261130),(2444,7514824228755220497),(2445,171807),(2446,8174478137776653),(2448,30256763552),(2449,19670831480345),(2450,9859950664497689),(2451,9579570223389708),(2452,61978811),(2453,14678209252042764),(2454,59085472),(2455,1750498385116020253),(2457,38401764895),(2458,25953136288),(2464,32811104443),(2467,3811453721503374023194),(2469,16383207118025),(2470,32939020485),(2474,14596211007060),(2476,19670830431773),(2477,20432828440),(2478,11793090740758540),(2479,31862131332),(2483,10068163423644689),(2486,4367909821669803170),(2487,4422058708693517474),(2493,15412521910288),(2495,15413595652120),(2497,4422058708291650722),(2499,11759150178277902),(2501,159513),(2502,31452124813),(2506,16454074572943),(2507,5173551107811849236),(2509,1750498177610691604),(2511,4511845852283745423),(2512,33470901919),(2515,4512130080474487458),(2516,9859946764315668),(2518,10104240880494604),(2522,17075645567670),(2523,65131238),(2526,4902736442195976712),(2528,16248989589564),(2530,31854774921),(2532,4257496648969688196),(2534,4475038179293155349),(2535,16655125669525),(2537,46473261),(2538,13764335571590),(2541,117445),(2542,62215845),(2543,61180553),(2551,14321487269511),(2553,15972895377449),(2554,33484820633),(2556,20072003291661),(2557,62738063),(2558,501162027251140745240074),(2569,8672216411097750),(2571,524773859735926843908106),(2575,122591),(2576,10351839440555526)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30301,get4 s30301 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30301 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40c05a72a848672f851e2fe84063dc90220009c620fc89ea2798d3a2139ce673b8c629b74093735805a72a848672f851e0ff89e2376810215c889a1ff9ccd016c00271883f227a89e60519ce631884c269e805a32c8bea3058c2630a9cd673b9cce3838345016c2a61fb8002718814673984c269e84920169cbe0ff8e4e1008f6e3f98092041822e16241070ff8002718814673984c269e805a12482a672f8e4e10080923dba4963fe8fe61fb89ea27b9cd60419cce1559cee3839d3e0649cb1155c9e229941070009c620519ce61309a7a016849272f8e4e1008f723b59022737889a2fc8a326b89cd20419b3a02985550a9dcbe2028002718814673984c269e8c620fc89ea2798a5a2978a460a98cb22fa8c163098c2a7359cee38b9cce2398e0e22699a1155c60215542a72c48af239a422f1a787060ba82ee195414733c80027188b0e2968146257a47a08b414705180027188a5e29182a63da8c5a7358e321258e125f742a769e84925f18d0a5d9422f34d9cd5051c22e0a99cbe0009c6220281461688c5a3da9a7a1249756343978d168ca5e2919cd638c8e121f898d5051ccf22c38a5a051895d0a9ce7e731881a6f7422f39f9cc5040c05a12184023dc8ed60009c6234e8102739a7f66ce410302981fa03f406f22697a5014ce122048711000c00211889e20148f723b5806e3048c063038bfa7339cde73b9cd61ff88c66b89a7a01980aa04080fe03d88860bb82a66e1414708f9bdd01bc4620148f723b5806e73380761949ae221986a672c83fa1688f1e69e80aa08b81460009bde0e1a4b9168c6526b885a2217824a6f7485f6f7805221986a672c89ea1a789ee19e9cbe1c58f6e3fe885e72a88061478769217c05200088661a99cb227a869e27b867a72f87163db8ffa21745a3014806e73380766ce80b200088661a99cb227a869e27b867a72f87161949ae23dc8ed63db8ffa69e8b9216881fa6f79caa217c81a18e84f23ab45a311885a221780f52e4c46227889ee07b85a203d9b860ba8089219c86672f422f07b822e03f889673448676f786526b880523db8fe63d8a476000846220287060ba8dfe6e19ad60bb9a7a0928f1e6ce80b210c859a92a9ca9194dbde19483fe21989ee1a6807e2788e75219c3fe118865272f85362199cb21a19b860d5880a3ac48671088b162c489e227b8a5e29886461b687562199b8601f8b330ae830e6f7486727b829269f4653014806e73380763dc8ed63ba80021189a7a02a810203f9bde69e8896734810205980760ff89e272f8536194826a08f839a6ce88467fa465315c8dd9024c57e10a406f3dc8ed601b9ae219489e2024886669e88bf22fa621219c066000846227889ee02a810216880f66e182ea0ae410307c8101194c00211880860269a7a6e180aa0bb85a22cc81030809b3a6f7823e72a409301b9ae201984627348092021809a69e9b8602a820616840937349ae23dc8ed60248d62735409327888c62199a7a22180aa323406f3dd90023dc8ed611889e20248652734806e73588c62199a7a221805a02a8102180c602217c2ea195cdfe6e1465302489e26d09cd6299885e3109cee2218e0e321406f27887fe3539cdd014c05211889e2194400311889e20008f7e3d9806e194cc123019cce73787fe6b8a7f214d9cbd01bc0023df8f66014e3c2014805a01b9a7a6e1840f3a39bdd000dcc61aa846227886523688f62000a5c610f9cd62e4a3c201d805a73388c669e400311889e200080aa8f0840e69e8c1273588c6733465372f9cc61aa8a5e29884221b784622c58b1227a89ee1d4867a72c871a19486560049f313c7c07a27989ee0519c913abc80a1da4e8f27889ee39dc30e0ae4e4f14e85067374dff27889ee0224de36e882ee6a74ddf6e782ee6a54d9f29198a5168c46601682ee168a3c1351c4fa811451b351851a7f68516800451b150851a8a14d47803a296144a301330ccc266d4d272ed8bba3454d1b8248e12764404300d80420754d132a2973533dccf6268899a50f4cf750d89b26794cd32688cf5330cea268b47433458f8e8e1423f206823e18f4557016840215581011baccae16d9d5e1ba84c51cfc7421cf4c8f08180fd2e8e04a88a853e8dd4b530a182b90b2c2ca801494b252a31a352a321252cd2e34da31524fcea6010803625a893e075894a49f83b691f80e23a9883a20f8bda2f48d1625389b64a0893e4568b5246780ea00d802a047804225a81d6252927e0ed8bc24a48c8e2decc767a24b533a9894a5ef927d252ce964a643a318683a1064c70a1da869e0644107051822e252a5c9017c05e0414b3301596692bacb325fd4ac32a4a5ed28ccc0290649ab2a4a4fd213cc0a213496b5a380e124fd6aa0384907158886923ec56e2d4415f0578905236c15e33448331b38d9d193cb3a19347db37b8c5a9fa46ff2cd8ae91acc76271746773938675149c5261abc58210a46030bb8101130c0c235742ff32b85923e484c10bee20e381a215) (ReplayFast.packedGroup 6 0x52180aa6a39d8a0808146916818102ac9e21278de211b86ee69c86ba57d406f2918a620c789e27589a96377849e52e405f302800204e83ee020879213c806e159805a01789f602a80f6244809276f9da60519b6e3e58e0243e8da5024c9f601a800204e89e20d58092409884e221818a0608ee23b78f1291182a205182ea77e984e702418b56685fa578409304e8eee3c68fa23ad82a20519c0a6dc82ea02440f701a813a2149016409a4463bb8146062835676f40ab364806a740835602a82d221440ab2978a4624480aa745405f0fb806e016879215984f2302882e000813a0f9805e24480f67499d026e29d1632b867e2349cf293a872635f8c3e91a84c903dc79213c8d92000813a0f980f632b81463e581926e79da619f88d274ea4ea35f8c3e4304193000813a1e484f20518f9a3fe8f963f8808227a89ee07f867e6e59bae20188d26dba4ea3808c5a6e0846e06441ff000813a1cb81463e58f823e88cae16483e607f8ba635f9d3271b9d4a201846e23494de10e81ee028812107fd0c240f8c3e72288d293a40f70fb805a2978a4677e80ab38a9b6d017c3ee01b805a1e4856613c8082302806a000813a02a805e03d41471649ae503dc06a04e9bc66e2859232b84c63e58f9e4068eea212818622181ee07d812202e9b1d017c3ee01b805a1e4856613c8c0a01a800204e8b162c4867e1d5805e1c99cf2756859232b84c63e58f9e4068eea212818622181ee04a830e6fa405f13c8c0a364806a04e8b0e296805e22188d2212894e405902665ca4463bb84ca0618cae2629df9017ca5e291805d02ac3ee016856613c8c0a20b8c220f99b9e7409dbe19f859232b9d3a1318d7e3e5901a430884a30f8886325406f364822d017ce2a3264017246805d000cb122bc8e6a005800223e9c19005c06e0059caa72d80aa03d846e1cb9c6103dc06e27880aa2319cce72d9ae272f80027068a5e29881466e1835656689f673b868203d9cb1051c002706806e020840d03dc72e71886da19940ab0009c1a01b808227889ee2cc801672a9cb673584a26b89cbe2978a466e1835638c8e12568406f6b89a7a015801672a820201b87ee72f852a0009c1a27889ee2978a46051857a1059cb612780f61a2867e73b9cb202a9cd638b8e0e6f793d60ee82b902ac01672a849e0009c1a10683ee07f8e020169ce602a9c62316800270683ee0169ce60059caa12781fe3808d7e27a89e62788bea3288c969128886733882e302829a3b38fda03f870a028869e050429b0fa8da24368bb203f8ed63ef8cfe18a40f769e801672a9cb61279cbe6b88a622919b860c783560bb947902ac01672a80aa91d808502ac0aa0059caa12780027068ece3f680f61c282ee1a983466e141ff0059caa60da4727399c62021859e3b241470059caa376849e72d409308c9b2501bdcbe6b8806e6e183560059caa14a800270683ee72d88063c9857a56284a211b9cd67188c5a0518d42739406f0009c1a2c4868a2bc8e65005c002706806e1598b122bc8e6e72d801669e8002706806e1589ae20159cbe13c8a62291868a6e1831e0d582ee51e868211e84aa72c9c62735829a91e8f166ce8ee607c809101bc01669e80027068a62291806e1a29b866c69cbe6b8835672d831e0bb81fe51e406f0059cee01b82a50d1c67e72c406f0009c1a0259cee69e8a5a2978a46619841e7339cb63089cd638b88e638384aa01b42a772d80166e18a62291831e0059a7a0bb800270689e26199cce27d94ba07fc47a12a9c621df9cd5005c00270683ee2788a5e2919cb60058f1e6b882a66e181fe1dc87926198c2e30d9cd638b9cce7379cee38389f62469a1d07fc01602e8002706808208d811a0a996c208f9cc66e183ee3c79ae272d8b162c48a5e2989cbe1d4835607f868272c86d61a8871a57c41ff00081fe70642a700580ba08d98ba6f740170009c1a2c48af2005868a0a98b9a1dc42a70009c1a005868a07fcb122bc856639b40176ce9cb60009c1a02083ee2c58b0e27989e227b8a5e2989b8607f84f215885666b8816272f9cde04d80620d5804e02880c271883e208b86821b69cb21a9827656091d6005847e3b89cd606288c62469ccd08bcb122bc8e6d07fdb8672d800270689e22978a461dc87926198bb630d9cd67339cee38b89f638397ce11f8f6a71841073109fc5024c13606040871679d09016cc4e051405327d891a61a400372d83fe0009c620fc9cbe0169caa201851e121805231680863d98fb6041862a91e9b3a16a9ce6024814727a89e6305a6d9041dcaa041a47a6ce410707b81f607e81fe6b89a7a734807a03082d9021c05a72a848672f851e10084060218c0673740530169caa72f851e0ff8052024c57610a40530149bdd021c9e201d806673387fe6b840530249a7a278805202187f1014c09269e805a72a9cbe1479cd60ff9cce014810315c8429014c00271880c20169caa1219cbe1478bfa1018f6e3f9807a0928e8e6e18102221811e0ba8051)) (q (ReplayFast.packedGroup 6 0x4e814676581026e841471658b9504edc7a6e0810320180f70d5876502ac5e200480020fd8cca1a6806e0178166160829e31881de30f84f201989ee6c29a7e1a780aa03f8f623dca4763ba80f67f18eb671e83566e040f76d49b6620190dd02adc366de9b2a7048356166957d017c0120008cca0fd85e21a3869a8068662423806e0178093148852a70d406f27a89e69c1405f0778dd9004c05e0fe801213f84b6178816601b83460168d666ed406f02a8166024805e0fe801212d85e227a89e6278868201b841a15e8cb20168bea31880f60d580fa7849c8e11b959a27da44a77a40fb2918a5e38b84a25688e0e34640f72918a5e38b89e2771805276b9d9e38384a29e6409301783fa00484b6178816601b857a0168d6675e406701980626de40871289c2d017c01203e84fe12d85e20599b9274e83560179d4a021842a15c83ee0168d6a75340877528166755857a169405f03e9b920049d3a4289d420d5806213f813a12d85e2059805e0608ee20d184b61788086753805a0fb85722f1408790c808671a9c25021ccb227a89e60fb8c2e2fa8c6271b858611d957d017c1ee07d9b466fa83865d14053278a449004c0fa0048d42756401302a805213f813a12d89e21a0806e105805e0049b967629c7276481463e58f9e3e08eea02181826a3820a0248299004c05202a805e0049bc67278356161846e55f401301480aa1a084b62788d3a03d9ca672380120b440f713f805202a805e201859204e814634e8f963e0806e10584b627a89ee311846e0218436062a8421a781ee08280a219e87164349bb603d82da6eb405f1a084fe04e84b62789c7a76f9dc6758846e01786ea76b9a9600488c676740ab13f84b61788166040405303e805274e80aa0bf84fe04e9dbe7589c36051a4be03f42ff1a09dc502ac05212d89e235980aa76b80120a9e44a76740ab3648699017cd3a76f405303e80522019b9674c8806762835620184fe04e84b6178816627885920518f9e3ba8182082820201786829129a8e7649d720208091017c57256a405303e8052316805e02a9bc5017d0a20a987160bf805e34e9d4d0bfc9ea27b83e10a9c4b62c58b120bf90d21d58662164858e6c49b71014cb1603e84b62c480520a987161d586624348592163845a0339b710f8dd5a30c9ddd0a9c4fe04e805e75681463e78eea06082023da9a85017d0a213f813a12d89ea27889ee19e86ba75a9dde0518f963e7a4323ba80fe0608d3a70f820277486826a7a44a779805e772405303e89ea27b9b920a9867a01486ba1c79ba10a9c0fa6e48662113405304e84fe6f181463e5a43203e9b9212d89e26e580fe34e9b7a6ed86826f2805200488c66ea40fb13f813a12d8b162c4864603e87261d582fe6e583e26f185920518f963e082a634e9b826ed8c5a3da80510f8c0fa1c98b160598b1212d86461d582fe6e59ad61a584fe04e85e20f88c3e3138c626ed9b8212885861a9a10d0f8c29e0d1c57a10a42ff13f813a0d595860bf85fa17d81825ad87650bfc4fe04e84be4348f9e187979503ec0fa0ff86461a3429f27a89e69b740fb70d9d6219184fe12d85e205989ea2798a6229183ee03e829e0bf869676f8c363188bea3da8cb20c78dde15e94c90bfc58e76fa7f66d442a376b8d5276d429f0a7858671e429f75886462978a621b680fa71e829e1a984fe12d85e2059857a5f8429f1a983ee27a89e630b9dbe32c8bea30f82a23df8fc60a79a562ea865a09d9b9d03edd6213f813a16481463e58f8203e82a671e42d39129c850a9c46e1a98c4610d42a311b86a610d40fb04e84fe0518f9e33c82a210684160a98c5a03e42a70fb813a12d83e62788d2a1fc9b9e767806209d882e3b080a211442a313f8dda128849e76b87926a5429b9129d7107fc47671341933188be903fc066121840103ecd3a76b40ab34e9bb5014c8062988a460c780526b09a6216490d1014c4fe080849e52b82fe0bb9bc5004c05e308800227885e213f80120149aba24680aa107986a02589f669840ab0598579014c16600084fe178857a278841e37680961279b960149d8101bc4fe10a40130fb805a00084fe0178c0a01a882e04e8c220f989e227b806e02a9a8e6e59d627628202025867e32b814674c8f961c98d7e3d28ed2430865e30f8012325888603e82b902ac05e00084fe0fb805a01b813a02a80f608080fe19f9b9e6f1880606240ff01783ee016800201b84fe02a80f60808c0a01a882e04e8b162c48756064880676f9d3a05186ea35f8f9671e8f4a3b48c5a436a4ea22180fd064cc220fb89ea2798a5e298818a76f9d5a1c98d7e0648ca22fa8c5a1b69c9e1a99769064c18a0f984ca537a7fa3e585866dc90c27278c3e90a418b164a82d03dc0022c58b126b09a626a5859219f87566a187265d440ab0fb805a13f8c0a04e8c22127846e6b09a6269c814619f8c5a3e59a8632490fa35f8e02366406f36489f62918a620a4831e13f813a278869601b8356428959a) (ReplayFast.packedGroup 6 0xff83e6209862e4f684022d293da5cca6428ee94c60a697dd100c7765a097ba33495a50ffc62e0e4c3920fad3da3a493d10e4ceda0fa839218b84f21fb8e92492924e5f596ca370856615a8dc633997b2945a59e76ca192849a1b2979981d0faceda49492565f697de26c96ca37085663718ce61a68b2a5eea5160a497d296798162b188465ea43e75d98e920a8a47e5d743e391e86dd0f7c2d61d2a3da32642b30ac83150e4c9b226897b10e2ce86996829b04a8c9a0a6434b18b834a4f482fe91f93d50d2c62e3a493d90d1c5666da42ff3a193d90b6ce865a042d32f38fc10a9d66e6c142a31b097610a7cfce599429b5ea80ea2de41130ee81120c5414f0e982ce053839109de3d626a422f1f283ba20941ff0a5a4c695041df7208815070cfca1ac41bf13988da138834a2c941938ac8e068ab418b5aba3c66ff406b300806a2124183142851270d41472ed84d504ecb4a2e041333088c95032c0ca0e241073088c91040cac623740ff40b888a2a18a9255640fb7c59ec61cc9ef103dcd5a34ba17502cc1ae40740ab0cc9ed274d40a703aa779028c9a63fb40931eb8cd1021e38a0f2406f16c85c289e406715c98a210a406315d946a10a405b7b984828bf40172b38f59004c06201b85e205986ae005801220380a1004c0160048d426f140130168062019806e02184023db8ffa00580121c580f602840130048002005805a01b806201980861008cbe3dc8eea90084ee04c809207d8182028cd4276f40930058d426dc408701880163509c5901bc092018caf20188b1239a4063004a7ba000405b0048002018808601b805a117846e70b4087016845e11b9c2e016846e00580866e59d8a760835616780520299d71021c05a11b9d61018c05a11b853276084f20168472117846e70ba78a6a3405b016806214a9c79018c05a0189c960058d3272740630188012000806f1568429018c05a704848671c404f0fd89ea279804d016c05a0188c5a01b8086713406f121848e75e40630168f6a0189a6a1279c2d018c4861229a8d017dc361219d61016c05e3da805a6a5805a1279d61016c012000805e01b805a00583f60d5806280580a26b09aba6a384a26aca47a0149a5a6a985aa029c91a57740a327989ee0209d2d018c06e12784a608b835614a80621a09d3275e83ea09da47a0149b4a75c81360298eb620b912d01bc3f627a89e632f8c2e2fa405f316805e12784a675e405f316805e6ac84a26a3405f3168bb60048002020841e156805e78084a2760405f3168016782405b0168c5a6ed84a26e5405b3da9a621279b95013ccbe962401701380166e5404f0059d620178356203804e00480020fd85e224d81666c28582016801601984f21c580a201b80b21d980aa3fd40b311781fd01bc06e70484023db8ffa2038765028cc620a7869901be7f603e405f028835601b80b2013801200085e205980fe160805d03fc3f6016869a0a78c6203edc121239c8d02cc52a01380660059b4a3ad8ee202ae4329fc9c2d01bc01633c804e019852a00480020fd80aa11784023d98fb63dc8eea3d8a4763bc806e6d240ab14a85e20599b2a3ad8ee23e080aa713847604140ab01686ad028c016758406f04d81f616680b27f18eb60618f2e10c81be0708c4a8e688f625ba63624e404f0059d62005804e75a9b96004800217889e214a83561fd806e24d8f266d2881e07d938e02b406f0fd8cca0289d7a27a89e61068bea3189c7211d859655f404f00480020fd8cca028801675e9b96758852a0d5804e1568d52760404f33283f627a89e624da01a56a9b4a1ce859a1a59c7230d8191005c0120008cca0fd8a5e298806e00584f214a8936028804e80684e61ce802e04c9b9e6d49dae74e8d5e01884a20fa827671e86da16680b204186a649d8f85013c012000806e00584f22c58b1201386821d3a019028c9ea2798c4e3088be9013ca5e2988012000801613c852a01384221b785e2291881238a9dc6765882238286aa64a404f1a59c7a8068662423401701b80120008cca0fd89ea27980163188bea1068c36115957a806401701b80120008cca0fd89ea27980162fa841a30880fe376401701b80120008c4e03e87160059c7a6e09c8e04e83560188ffe3ba8eb66cc89361568145005c0fa3138c3e01b842a03f801200083f627989ee1568416134804e02880aa02e81020a689e20d59dae76d9a96377820200582a5040ca46298831e297957e51e8596378873a1b695821a99b920bb9a8502ac7160a682a204083563fd8ffe55f8f823ba859610f80aa1a7873a07740fb31380fe01b80120008a5e2989b0a806855a062829a0a8835655f859a6d980fa1a086da077429b6ed8d526ef41df560957e1a9859a6d1418b72381473549c9503fc46e1289c8d02add966e883de6d6406f004800233283f6178816601784f21a6858201b829e30f8c6207780aa1a380120008716198873a05180fe70d9b7a7049c3e0d586aa56041473d88f6e91d8ffa))) (q (q (ReplayFast.packedGroup 6 0x43ca50a97d89621a8884e1cf81ba714843e41b8f5e26187e11a8e6aa3408d0663e460306b86026cd461f63e885e1ee993d0a6c7ba33441bb5c59912202a63606e40f7132861e0eda47e1d584ca18783b691f8b4a990884e1d9a5f625880ae03d839a03a829a326812a7a28e8631f97cd10fce86643429b21387660e680ea05d9a4a6448c76182821e3bf901294697e669b829903dc0ae0eda47e074873e23d8b5a347833297d8b4210f80f638f8d027149c066ee40f723d8b5a25899123429c527e79c06418906a096904641380f62b6443f0ed817e10f461f1328b4a1a8870654396da65f87f66f9839a659861e62f47071a884ca2d280ae1c1949e55190f20e6809253c47071a884ca2d280ae1fd839a1c1874e6f9872a48a922e920472b5e289621cd8e3e1eda6463d48f563d790123c091421d293121caa4811d2caa203aa77a3598d4228d88a51c1cb4a1cf9be61d2839a02b80926448e861c1484f67f8e8667e47f72d2a50a43c873f1cf9a311a8c4ca2d280ae1a8950e5b682be7ed839a94287576628e8666346a31328b4a1a8949e1d9955694287560e646a324c80e21a884ca02b8b421fd839a2138e3e214894648aa4811fdc0ae1328b4a0f1a50a97f88661f8a6463d38f361fd843d219d71667f82be4a399111d3c0e21d3485f5c28cd263e485338f89461f8484f22897151f8ce865c446a30cb83325b644cb1b584ca1a8954d132c4ca392884e0d087ce1d487e220486a91f8c4ca21387ce39283421d487e22049a41213c0ae213865a21486c22a686a6266a65d214c4ca213884a1aa484f5c387e2690884e69199469ac8f523f5990a13397c9213c4ca212c7ca19448135b288223718ec5203daea273480b644898668d44cb13286d71b59649132c4ca1958811132c8121a8881220280ae13291529d0839a1b08aea3a497d1132c81220280ae13286c219687a620344cb194a5a21dd8ac63a484c9204c80a6618812691a74265187aa454954e0e680ae05d96ca3718dc24d4934e268884a339a5169678ac676c99f603a812a001484b10a819e1d7861a7e2a036206a001204d70e20499466918e3e0c98d06642482f257881f2bd8b1a399481355380ae691a6463d590e637096ca9688e263368ac66428c725f299f634185fe2648d71203c99a0a243030c0a716133480b1aa88071f89a411fdc3325b147f33cea51a4df47e33a19a451d2c74a5c4476722395511d5c78243f474f4cea4811d2ce865c5473f3a19a351cdd9fe18799111cbc6f273647131f488210d6c35a1c2e56e087470767e861e64346eb3a1964d1b5ce9259446cf0458c951b2c33245546c33a499491abc3ce20a46ab3a78e9269246a73a499111a8ce9255546671e88735195ce9266341bb06e9ca1191c656191465f25780e1196ce925c546573a69bf9194cdc295383a1191ceaa673462b05c83590e8cdf29688dc25b28e261b78ac637194a906cc56a18d40af02b9a1a3a49a2102bc64666a9a222d280ae0e6a50a18a40af19596fa194953602b99e258c861e63a40af194953619596fa19182be6888b4a4ca93262ae9be699097ee58c9a0e258832e06ca6ce34090f61e09cca3bd8e8665d8ae20e89a1e994a50e0c980ae36a99362f79dce8e5465768886566878abe9498e9666a46573a19a21194d7be66a86473a59a2118ace86687461f26b81ae75d8603903a61517dc5f6180a2221509fc1180c53a14fa04117de06e88e85368da45d3057873d0efcaa203c83bd16acdba1db4583392a50e2bf875513dd33e160850613d4583160a21d169c24a20a45a38b285aa825459b7d79e320bb9ffd165ce4a1d540733818071160d33e13ea1f913de2be13da2f915cc83a20f894e038452f10a946a15c858213e852e87a45838808516876457351aa46614e9aad12fc4be10a44eb13a8e69155ce4a7544533999a6b254545235a6841d0f6c2be26a907220881e60f6451b2ce8d11011cb4e3908db2399402700980460ae9ad5140d90a1f19a45135df4294e44d31d78a69132d9fe5c59a222638289131d11a131a04e13fa2cd131c52a13e9ff912fc51a12f84c613f8d45131c4be8b1852a7fc44bf14b85321409fe112dc59a89044875318e8a530443f4fc842910ec6ca1ae8d8e4f344371b392b510cca2a3a0441b9458e29105c9922118925103cb4e287440732ca3bd100ce9e5c843ff1f198c50f9ce8a57943df3a2960d0e4c84626398150e2cc5a3da83dd0d2c34a174a1350d2c34a861846284a434b11a847e847428b0af8a9a1bf413b18b8392209828a1f4862e04e93aa5efa47e525838a59f413b18b813a4f697be91f94c60e297dd04ec8260a287ca04e8e8691f978104ec34a0cd83e68d58f561e08f0291f8e865f097b65ef813a26894c275d97a50a2c4020ff83e6209862e0d28e860a28b4a8c2a6422e2a3ba258967e53097a625e97710a2ce863418b4a5cc8b869908b8a8ee812a29594c25e9977203a9e920b48456904a3b20e3828a41d4403) (ReplayFast.packedGroup 6 0x738a51677d8be90f5c95203843631b986fa5db40ab3a583d618a80aa0d889965c8947664787963349a2d0d8ce9618a80aa5c88362558462b18a83d602a87ee2d2a55a1ac8e96666956251d991e1d682962a48cc2199863a06d9be668f46b33a583d602aa55a55886ea1f5995518ac3d6074a3ae18a463b02a8b3e1fb999a5588cc24a99a0918ac3d602a87ee9568e965588cc268f8a6e682461f2d6a68d184cafe948460f1d3869114cc32e0cc96dd0f5c0aa0e5c7ee674436715ca5150d8c2960d841df14f9f89070d9525f6842664640ab02a81c20e58e965a48dea37b913e90da4f22cf81de462873e50991863d3a4e63cd842a2a08365077c626077439791f87ee0f28dc244fa4363a58531070c0aa3a5a43644f8b1e95681c2187435b73e9b56891434705d9a290a3ce960e540ab3aa83462cf835a3a58dc21fb991a5c7860e665875a0a3a54e07b80aa0f58292936460f4db936a3708ace1fb93921f98e2a959876e371a5162bf8cb50d6c3463a58dc22b387ee4da991a4db8606071947238a8dee37aa4e610a863a1d88172067a0010d1c3463a583590d1c3463a583963aa971e49c86fa5f643973aa99190d1c3460e58e960d68b3e2a48eaa654999696889fe2b19a062119a2917adc228e543973a58eaa557a60e6654347392834235d83463a587d63aa99510d6ceaa55743473a586723708eaa646936e557878a0e586e668aa51a1cd900e68185ea2b1842a77fa4e5087ccea31441df2d28dc290d969297a8dee077875a39998324b792da40e41df5a48dea956a43644f879e1fb87de37081de10a96ca0d1a2f1077cdc2953a55a90d913e1e7978a2588b3e05c835a0cc86ca0778f323cf81e63c0821e037a40a0a4860e5b3a4621848a2e65089b664e9c7e64c460f2cf9eea1b896810d6c7f65b88f4e0cb8f361ac41c32d2862637081c21d68546399876e3908359070d13e3708b4a2af862607096ca3998cea390835a18a860e4ae92b6314462b0cc912a69d9541183cf3a946839647191c2314435b339a4361839515070d13e5e28962189842a05c81c254282960d680e65dd41c310aa4361898b3e18a95160cc877a07086e2531462b0a5839693d8629183ccea90d8dc25e289622af92de4b6997a8e5a51642f8e22322996d0d8d10a1fe832e2cf83623cea51a2a49106200a5850a3c28e5a48dea37b939266594724da936e654875a071a4e61de971e10aa39a079900618397d90a3d69237a8dee4e48ace90d828e4da936e65487e2939a39a68a832e10a91723d3461f509941a983938514cd78a2588b4a2cf89f22768b1e27089be1e788060cc861e2d88bae550950a29d954a14c88f63d38f0a4138e3a397891d187d4a65c1861e5b34807545910a5b847f75b8a39a64847e351c936a4db96d25c7467339286711d9c2f6081835d1d5c9a22a280ee31f88469dea5ce22a474f95e868d1d2ca7e3f7a42d18ac54618a84291cfd41a8e693bd0b8c2e2448a44271943972a483951cdc2c21b99e0d199c17694da3a1183c60e199472b505877a5084707181862650346eb1b9a56295f46d70a598151b3e0d686389f686846c3826a5068a146ab2bd8cd515de07a83a85b2839442f25c842d14bc57614b46a754086e252f46a3355a2f9199c6e2205455f0a48356157a409196e272352a275187c2c21b99e0e7c396d50d9c3321d68365132c8164028f3613245471d88429021c08699044cb69d80ad10fc43e1328e9669244cb3a8843f03d99ca3a199cd0efc43e25443a36b2a636261414f0ef80f22ff904103dc14e03d97be1b5414f03d814e132975a1968b725d680ae0e886aa1b0a5ea2b3a56637096ca96785020b18af69538cda29c839a05d899e10b86a6187840606b894e4229eb1140c3ba14043a30b587ca0e886a9132c0f6053975a5ef970e151839a13280ad195c8122be454703d83ba5ef8806140cace5b2a59e4fca5ea0518dc61b39d19132d90a1408cd10abc3a681541130ab8111053c0f605397be1959985053c0f613283a602b8332151839a26897be1998e3e3a18e92690934e4d4a05605399461dd816a3798d061828e8244e90e65b294d297a46672688176691935e4d686aa0539f2a065816a0a480de182870a1b4454703d84ca15197be3a18e924549a41151c4ca03d97be69191521aa44cb13280f615197be1a8454703d85465ef8665151c0ae151839a13280f63a480925ef99091a8ce926614667196970d151c0f60ee84ca15193926e645475ef8e923a19a41132d98e132839a02b97160249911132c0f60ee97be02b9912691899a1aa93924fc994a62484bb05f875e33784ba17c85463e98faa3fa905a2b6866503dc0f659480f613291f247da4821ba443f06a81e698541bb006a58103dc0f6132a58e13280ae2d281ba527955610f839a53c86031f18cd110bc1762d088f6759842d10fe50a3a1955106ec4ca03d80ae06e839a10f97163a1a4365c4443f2688176180991290d843d06ecb4a0f1a5fe)) (q (ReplayFast.packedGroup 6 0x8db4a0f25e9b6e28345b35ff8d4a8b185b282e4a838ce8d4a8cd4a6f34d8d4a8dd4a67093807a6bb4a635c9a331297c9d63229af1296e13a7a084668484a375038e9e5024a3325ea3be2824a1f317895126bc9ae33d4a1b286a3ce8974a1b28684668dca209286de961189ef9283ca0e34ba22689d84667c84a0f89ea22a1199f25282e7823558d628da497b25ea36634ba36125ecd3e355a37511ac97a11aa336118a221251e20a119a25d244d3ca5e780ea52d45cf251a26d171c5ce8d685ce24445af16b8a0916ec25208345af16ea08a16ba09516ec5c616ea241282e0ae89a85b28ad446b11a8979002c25200249ff27fa2227a584aa88249ff27f84921259f1d27fe3361269ef927ce36e8b085c282d446b11f846a88249ef113844a2ed801a10749eb8129fd616d9fe1279c06e270c97208f8729245c5ce8d889168114913244a04526dc81a077499f886a34e14fc53e80d499709a81dd263c44a113802e306490f243a275261dec67c985c2794472b1caa13925cc98625ca27a16ba2c9261e2b68d485b689a497b89ca1ca125a25d25cc5ca16fa241245c9128d6490f7f5853e872457f15f916d173dc02245890e80e406f01ba27a89085c2822406f173806e16da0bd173e2ca173a095251e366173a0b10f4c3d285c49271199ee5237cd4a8bf4667199a001231c47e8b948bb7869589174d2063a691e10c2c3120c28a7d0f9d5ea0f995ed163d5a259d95a5161c2564fc44ef05785d213b41fb3a195ed027c1fa027448f123845e11da221123e1ca123a27115ecd5a35ba361139cc2292744b73568d668da420f0028429082c02e1394203080a096161a089080c58e12d41fb083820280f41530208ca502fc0be046830a20a40130049af5032c152032409f78f820a02741f707e9e3e07d9e5112fc57a12f41fb07e82027d348b70809f25048cdba9458e322938c6d031c12204a8ace03144a7129847289c48a711b9ef9228c49e89745a31689f1e127a335168c4a61289ef9164c5a2164858e82f448b1229e96129a221122c48e1229f1d227d032122845e7ab488f223a30234ba305223cd5a350a37506fd09239281bd222c54a3328521153ccca15346773c38c5a0fc8c1632f909a490858a36e8675153c54e9c648675cba449217c25a06c485722e8c39213c8d2213481726c8815214cc2e1598771205c99a205484f09989d5205c9a650d480b4e2947a03a958d201c07a6c9464313c8641200da5267c899268447fb264944d1fdd99665487a264647e754e8a0a54947e357b8d0a59147df58f884658b479f5c1971621196f513be42613b47977d59f8e27d9fa11e2c08666c99a229b99bd002c00a86641df86681de848477b3fc87491d8e22a812850a8b2475b9148ced1d3d75e18293d11cfcc7e7a247373418d02633472b86785b685647074489afd1b9c48e84846677b981f2826465f32080ee12b46276f09066714460709c876d021cea202145eb2cf8735151c03262e44cb3758189091c2469ca406b24680690f2cb3e2b0421f2b288b505bcdbe2ca40af054816d02acbd61db40a703797f9021c0aa021843e28580ae5df821e91589622d180863759d0e5ab8292210854698c8efa0299be613286060f240a73a580a50b8ce9655840af28585ea5df821e98082e202180ae0ec94221ca9382514875a1b98b421c188164028f36965a4f902bd77e02180ae181c75a3a5999917ac2e20218e9665545473a59a2d0f2c1760878aaa2d18b7e25883c9132ce9668f40a70219a0a558862626880a50b8c08602a843e3a5821e2aa930e2788b4a2d98086132875a1518dd674388fe0ad96ae4dc999a19882e29a044cb13280af3a58a16087808674382925c89a2e2d0956202b991d132ce9602185ea1329a2d17ac0861d687d666644cb2d080863a5821e6478a165588aaa2d28dd61f59d0e5ab999a0a4884293e8f3e3c090561818b7e59889620ec9476199a77a70381aa03a9a3e8ed9a090b8e6be39282e217a43cb3759c490e5cb6a37e9d210d8c83a20f865d087c0860e5414f8cfa2a2170a0a502bc79644140870d88a0e0d8913e0d884ca02a80861cf8b4a2afa43602b875a15192ca4b396ca370821d02be4f20e68e966528ad202b40870d8978a2d2a47e13280aa1fb83ca02189be1cf978a2588e96652955667f9a360b186e62a8814e5f4473f3a597150d8c0aa13283611accce694543633aa836277c86b10d8c7ee1ac8b4e28583d21b29bda95987de0d8a17d1b2ce965c746b33a59a451a9c0e679f43630d886a5132c0aa1b286b2283913e90da55a0e68e96652955666386261de84c91cdcb4202b46b33a586b11badcf622744cb0cc875a1b984c91b8c856286463b0ca86391b2ce962c786b302a8eaa47b9a464da862a6658a1668a8b42795829293e8f364028f3a9468f323f4875a2ac955e9689952603877a1b9a55620582f211c97d918ece4a0d08d7618acb6e2d383422789e56934809a36f8ab219ca6829afa452) (ReplayFast.packedGroup 6 0xd9c00a1238ce608384a201b813630b83ee16c80826c98eba0d99691123c20e128813610a85a212345b3083846e22e45af0218e963aa9659023e04a34fa03d01bc06e0238481123c586082408f02381361e4800e00288fa020806e674859e62d9b2602f882a0c385ae0049d01120c4828c18d368bf44833508d668db419b0168481023c08e01b99d2167819a20a824216d408f01b813615e859e023819a35088b6812419b01b848e102408f002808e15b8199129c26220a44831299ead11cdf6680e89f6813446f12085b1081c20611b8471081e24a231a109027c09e7b9a002081a2f9161c48e27a84fe16145a3023a61d01bc5a201b465b9bf955901bc06e1024607159863516dc60616d459f0808409161e242167a2c915ec58615e45bb16e860734f8d6e8c145bb8be85b7350a365168c9c210241833588d3e8db400300081826bd422720382262bd8b1a5fa40ab36a80a9089ccee32e880d04dc136168806616d822614245b71688136142848e142860a0fa45a304d89e6142d75e3a49765117e222810850a8b041371688136350845d16bc70e32688d68f245ab6c89f89168c5a211a45a72be8e65168ca1a04d884e34f8a61164ce9e76a45873a48e9e51d457b9bd946d12de32684840bb02e84a30808209117c45e892422708082261ca448f892a28616da30511dc48e89295b28bf43e70f9889e892420f08389c2082428f2689a29083c06e082c28e296413789ea22a118a33d031c2260824063308810e162400b083800a04d85ba018888e1288476308a4a226e80c68fc84bd126c5a60684273006808209e81f104dc00a083827212f9dda223406304d800a0839dda018448b16486c109cc20e15e8135082c0ce0e19b6107cc5a28bfa2e612a9ee5068c48a87d9ee6126a2fd04dc00a22340c71618869017c77a0179d01002c20e0029dda031410f316827a0368ae9031c10e76d9dba0838a6e316827a16280da03580c5043c20e0029dda29b820e162827a03580da3168d2e2b09dbe031d8325ae406b316a76d014cbb62ee820a114400b08380c601484c27c8800a8da96ca2a084aa87c400b0149db676e820e002857e316810604c8ac609c845609e8df20358749014c5aa01a800a15f820e0318c629fd845611480da03584f212da83e0148a0a09a810d01ac20e002857e031863e318a7f6115845203680d616a84f212da83e014803600684c20fc876e30d86823458d1e40e8cc6068a7de27588e66cb881a043405304c860622180526d49af6767806a04d81f2015891a16b44b7083800a15f80c6318845203580da11584c26a69a9612d860730896b916ac20e002857e0318c62114803600683f216a841d172c12638c45c71dc8bb63da40c70318a6d16acbba18142730fc8c5a308a47a0d88106421903a1aa85a9031c20e91e8362002857e3088c5a0fc876e421903a1aa827100bc0c6005400b2c3820e0028caa2998f6a3488aca0b58c6a3198b0639a8aee00b400b00289fe5b2a1f115ecc6206e8451116e5b61f6845908fdec67c985be08f402f2bc8fdd002c57a241820e002842a18b827a006802e9e4400b002a7a515ec63e096825228341a30688e6907dc1f619944b73529f1d08fdf1608f9e8111dc57a1a8a301080c202854430b7419d020c2420f0838476128c4b6237a30111dd6ca083888e313a76d11ce272128a25d11bc47611ba335031ce1a38780c5117c45e87d40c761180c5016c05a11d84727c745b389288a27ab45af90781850c2c30a85c4483120847222944837b9847a8b9445f118845e8b943e7227892687d42471dc8c361db420f1d085ca15285ba18b876e171820e120884e3708a6e2a0865a87c824611f85b20f9a041120c76e2c485c616e85ca18b87421db854a0838dc2234848220683e625c824616b43e728d83e605d98f2139ce8663d44832b484e612045cb1d085c61db8dc230d842a083863609a9f8222285221728a6d234dfd6809847a78f474316e8742171876e18b89d62c788d211a8b111d0c42a08385c62658635171c76e243820e171897a1d08c4e28245c71db85c6243cdc228c8a0a172cbca04145c710a820e245899e243857e17285c62e849171db85ba206891604e893630d897a370a49e865a13a11fa17924de12284e846285e491716e881a1db820e24d986630d868a24587720c58cce5508e9254e493708389b616e45cb2368d1e3e3893628745c78738e7e17285c663d49b726d8429120c4821964a5b6368e926344a0f8648d5686645bb1db8dc2674448386584827a0420f083854e283825a25e420f283825216e862e08345bb283824e09485ba1588a5a22e45bb16e8a0f1db8b121db86361588dc22838d2692784692c7ca1a2c4cdc287c48bb22e80865e48e925e64b0f6c6876d2bfe26e8cc847e8d74aeb03596b9283ca0e29b4ae31f68adb38c8aa32b18129171c46a286884e9ef85c629845b316c865929bca6e2a84ad38668d2e8674ac376e8d2e7704aa38da8d2e)))) (q (q (q (ReplayFast.packedGroup 6 0x3a19575030d9a63a199a102fce8654540bb31f9e6902bc1b6635408f2a482960bd407b59796121ed957101ac7b61ec96b1017c736433404f240870500bc02e03980ee54a402f51080f24e0401358a80f2523400b15480523b14003000801200b823618f804e000801200b82360178f6a31a8d22130800a932a47a102807a02387d2060806a8d2408f0789c56055894d01ec04e000801200b8236017800a87c80ce348808e3da885291e89ce27588ce01e8395023c2de0b59ac6046407b76b9c361259d6100bc02e674804e000a47a97a406b8d985be8af402f00b8002013a47a080804e004800290a8c669fd9b1200b800a932a47a96d8e3227f8ac6142806a18d83ea15a89d608f89122028176023406b18b814500bc04e00080120028566051a429004c04e000800a02b801201aa42a2f48e36033827a6c499d222e802e96d8066900807a08c80b901edf0204d83d101ae42a31980ce09e8126674401390a9b12033882a08c98ba01a8c6631a8bb623e80821dc81526bb80be0c4830a0038012708402f08888060fc8f1e01e9dee03082d600ba5b5030c22220187da73a40af0138002033827a02b81f222e40af02b804e00080ce002a42a6c4827a3198366389871238c8e56396a40607540af01380029fd882a09085b901ac82202b882a0318065017cf6a31980c209e845a2b64003013805e01a84c20d880c209e8e360028852000863615480ba87c840a04389f2125814d01ac04e01780c23da827a3188481017c0da000804e002806a15e815a06c800a00080da013806a15e805e87c415b07d8636057a1f1036c00a013800297a8c5a305827a1628c9600680360369df22b1815a1018ce608988e9057c56627f40bb0fc8dc6952a5162b8405f07d88fa0684003002804e000805e096824e02e815e23e81be080c9fe87c41bf002804e0178002096824e02ea5ea057c3f23168c1609e8c963c380da040816e1ff405f000800a36088fa013896a0b4848a082850a102849a3168c1609e858a32580d637c8ac601741371b9a195000c1360c38362013800a00099d222e8dc618c820a1548566339814e05689f2125810f043a229056c3f231681433258ac6080400304d830e013800a18b842a0008f0e87c840a050909e426898e27f825e99a414327c814e12a849626185c61d8810f82185c2877400304d862e0c38362013800a00083f232f86760c188da05681bd000c04e04d862e057800a371842a0508002098810e97a426370e8442730415f1dfa5e9050c13618b804e0028146113413704d99d2002830e013a5ea37183620fc8c5a3258ac60808ce632fa5a2050413720a88220c3804e00282720f5836232f9aaa04da7ba87c86929f989fe3968e563da82623488c6a319895a1b1815e13b805e2c58d9d0f5c00a0d88cbe2089aaa97a81370fc8c5a305870e04d8ced09cc8220d8804e0fc800a1228066102850a30b82721078ce697a8dc2316858a40e8439050c066107801a05084810d9c1f287c41bf3718e269458e5a06f8e310c3c04e31890d600241379458dba04d42d30fc8cb23188d260b48be9048c12247e420f20587fa33d42072b1a59d080cdba10641bf3958d9d04dd03a363a395016d9de200404f016a5ea0028406013405b013800a60d99d287c813601681be62d800a013983687c813611d8c2e0168082107855a16741bf002804e60da1f204d847630b805a020841e15688fa674857a167a72a6c9882a0c38afe08189a226c963504dd9d232c813618b8146345413787c983618d856611a412302192f102ec83a20f83d501bccbe06f404f013848204d806e002a4ca0d8804e32f83f6048909e02e846a87c413701b800a93283620138cbe0fd80ba102806e002a4ca154804e0898182173412301b800a93283620138cbe0fd99d202ecdc602e40cb778942a3a59471027cc2e02740bb0488e25027ccbe148404f01b800a9ee804e02e809e03284a616e41331f284e102ec0ca013800a02e806e15488ba16e826212d40cb013800a02e806e1548eba16e40bb0028c1690f806d013c13202783e602e800a01b8cbe0fd85ba01385ba0028c1620a82420d8a5163708e2a29388ca20b89c5013c00a3608c1632f83f60fa81f627589ce76c8c8a22c8b6a013823a29f80ca208413302783e622e40bb02783e687c409f002806e32f8552069406f01ba5ea002813601b809e21480ba30b83ee1e48ce620a813209885b904cceba15ca51696796922a8409f01ba5ea04c809e02e846e20a85ba0908202142409f04c800a04d806e0838ce600288fa30b83ee11b83ea027885676c8a5e967823b37a8b01083c00a04d88fa02e806e30b842a1078586025882a3708822953816a90283cd04cc00a04d80ba01b8c2e159841e6198dc2025a4d203d813218d826a1b34133159814604c819b2b1810229ca59d049c082172405b016819a89240bb01ba5ea002848e339813608384a201b8c2e0fb836616c808202e823a0498dc215c8419) (ReplayFast.packedGroup 6 0x26c828a54c431b06882920b082074e487ea08142c30a480b607b81a22dc83ce098cdc25b2869a181882906cc1b202d81ee0688b721fa8dc220983ce96a820637aa79e389831a6da882260c822f0d0a575081cace370a5ea5b2a59e1a68696208983237a85665a141b302d80f60688b7208b82960c68e9226c820660581be06c422f4e48e9252942271bc85fa109865d040c2963d38f523cda51a1d940b702d8b72040857907dc6621f2a3d2938860e9088821040c0b607d80f62a18e92040822e0c48b7210281a23a78402997899a68b410306884020cb8e9e558991e0a5800a0c4a5729cb9a2d020c41e374a5a5002c6621f2a3d2938925e0028e1501fc08201f869902dc1a207d80b6089832e95993e297a983237086125b280f62a18e92040941a5158cee0b1899a32d87761bf42273a493bd02dc50207d80f6089884a0cb8e9204080b609882c63a48a86370a5ea5b2861220798321018cee32d87761bf8962260899a2699a169a599ed098ca8654282969cd9939089c1f603d850221281a23a494a65b382c25c1899a94786ee5a042030fe83ee18341f7080822207d80f62a181a22dc8e925b892da0cba5ea5b28dc2040881e02aa38e08982621409515098c1a25b88206648a65e6324227258898226999829a5996d081cdc206896e23d686522b1877665b89a60a242030cc8b7206f80b710a80f62dc8e923a78202040857a18ba282164829668ba72e02d41033a481022b3a282462918608941033a48b7204082624e141030098e9203d8a8618b88221dd82062b183520a5a53a0a282be0f68f4e3d48962364a3d69468e2a0f282f629c884203781010d4d1c6089e5ea5b2a59e60c86b1081c62e20887763a480f62cd82060a5a53a0a2a72e26999ed081c62e20887763a48a86089952e97aa5e29358c7229d86e9080c0f606897224ef923a06ca2825c194a626686d5071c0aa5a141b348fa5ea60c96ca5a98ce61e7a51608141a3068819608041a306c81a23a48196021930208c41b33a4819602199ce07181963a4808626c8b362a18b7642e8f0606c82ce2dc98da1828002157887666d41c706c8e9206580864c193020719431068ce920688196021996108ecbd22f68d1615c41a3065808608e81a208e831b370821d0c3c84617f842689342af744800108ec1962dc8002744819606c8b72674a5ea5b2969260c8ce637b8239087c3fa96641cf9938315065c21e05a81960c381ee0ab81b20e982ce2db8b720c680f60738d220d8863604e8366158831200084260d083527df43670d281da6fb9bce1189bd50d8c36206c41cf07b975a0e982ce0c5a3da0a48c9a0d8863604e83420d2844e2f39b6a26c81cd0d8c3a620a41db0768c99087c1b20e98825076c1da9da821d0d4c356832430f0658b720c385790d0c68a338430f06c975a06583a64fc8b720c38221065c2ae06c975a0e98ace065882a96796ca3708dea2149b690abc2ae06c43133a48e9e655430f06f8429088ce9208841f73a4942506cc1b207d82032dc99d106cc1b20c381f65b28cea0c4864618e9df20804313021832a2dc82960c48ac6968992e0b0899a94786ee22e432b3a499b50c4ce9266d8392669430f07d8b7267481b207d86320c387d60218f262dc8dc2082992e22e876e17984261bb8146113a24506cc1f602181b10c3c1f60218f260c3875e0218e92658430f2dc800107dcb7207d412707b81250c2cb3a394414f259814d0b8ca8a70542d344988bd03bc96603b427b07b89ad09cc6221d5423f0e2858908cc32a18a42233a79999080cdc20118b4e2ac930e6da83ee31441f708882320008e9e3a4820208f81f6098860a26c827a1f38342392875209c88125f7427b2cd827a6559d9a5f7427b2cd89b296e90aa4138f3618296ca336827209e8ae60cc835224a997909ed6ca37197ba494925605d816e0d780f509ccb3696e90ba3c190ae946a14e039a77a64e426315e918a46196ca3718ce609c41f70808e923a780022a68b3610a85f21d7827a26c81f696e81aa42e8f0692b80e65e1977e1f3a5fa03d8a5629e8296967826109ec57a5098dc25b2a54e1f38342392a5fa32da73d08fce923a78b369d0871215e85e226ca5ba42e97de3c1823d080ce922cd840a9d0820109cd45605ba51603da59e0a58ac60e49445098c87668b423f039a77a68b42333a7929645483ae0008e92666875e4fc989d088c2322cd85923a48dc297a96ca47091c653f82224e1881e31c98321018cda26c816e03d8a8697890b24398d72342954a5509aea05d81aa2fd42334a5915216442272669541088d4fe1829385080d8b25049d9a5d941f72cd817226c8bf507cc7ce20841bf1d7800106dce925bb41b33a49521068ce9e4be4183649808657e406b1e18069057c6ca5b9415b0ad8aae1b8415726a80f5054c60a250414f2118a8a21c862503bc8462ce80ed04de69a56d8e25049c2ea0398809043c2e254740ef21c911d036d65e3a5961d033c60263540c7)) (q (ReplayFast.packedGroup 6 0x2f7a39606e829a3648a020d581f210886ba18383ea15b85d61c983690a6c40a0a684221ae8ade0faa1050a6cb3e2a381f20fa83569748d8506ec2d62cf8c5a31586da0a681ba3998d921a18a020d583ea326a4de08441bb06e8b050a6d19a06ecaca326410728580f60908b3e00080fe1db8d9228082920d5810607c81ba31883ea25241bb0fa845290a81ba7d241f315ea1f20faa64e07a41070b581062f28dfa316a8264c241cf090832e15e80020db80fe003882a04e882617887761fa840a12d81ae0f9878e28582d63d38f5603da3d63c08a8e2cf812e2808d929868e0a1db870e3269bee2b2a3c904bc2920d581cd03fc1f25df800a04b829a0db975a963863a03f824210280b687c9a4e0c0994d0a6c12e5df80f607c800a0a697be2d2a5129948d9233682ea55c94a25c081762688a920a5a5be79942eb002977e07c812e0a6a51236497be03d862a0ba8cfa18042eb12283d657f836257a429b090840a0b08666158412f5df80f607c800a0fe857a51d94165efa58e0c793824ee812e4f541f30a6977e00280f607ca58e9448d920ba849a03181564208b9e9928e865b3449b33e82be12681fa27786763d442eb0fe867a17984d605541f313b977e3a780f60a682ea00282420f3984207c87ce1bda57e364838913bd77e3a780f60a682ea002813a209897e1c087761568b4a990812a1a983fa75f86790a6c4ee0a683b65d683e50a6c392002829a5ef848a28181f63a186250a6c00a090829a0b044ef5df8e9e0e4800a04e897e15697be2d2a642326885a04a84ed156c24210282c25ca855a610439315e97be0e444ef52c8e8613b43130c4994d195c7b619545871619afa545421b1ec95720cd821a8d540b312283fa3a180b1180d56253e953e52886024e0467b3a193bd086c336086878258a9be659046779469a6e0f546673a486650a6ce9e3a18299199ce861809a25198d6ca33a8dc2087a5ea2d2a4822f480e26f98c95197c56618f465b60c94a90a6d95268a829a64645e70c785e5024d65e647999a0249a2d02cc0b2569465750487ae50944db40ea74d0fac3ea1d3410713681061a6463f4f09b69055cd92375815518ed55a528819652346334e881a251b462b158965d189d5420a694fd0d0c8261f3a05620a8dc25b2826297a821e0d08cea3399b6a050cbce2f88141181d3a602d947117edf3677c87e9157d7b221197a1115c6ee03c842604a9eaa42584566c49e4d07cc1f21ab431f15793b21ef831d179d41a4ef87ba50442871a682861a445cf3a4956d172cb3e0a589aa7818a3e41c408f039808d0d6c5fe0d645c72519ef9170c7021bb941516fcdee2b19dcd16ec2961fc835d16dc7f61ea87b262a40b357b957659780b258545b32b1962d168c2be3d4a51a023457379f8572834459f00c8119161d4a653f8cd2550457300ca55d04ec13a20a456368b9476655829a647455f1f0831d156c32e1cb45233a19a05142cce68e5a51677d42c30b0a2f513bca766df952d138d4263a19421130c222129422737d91163e2822512dc2be69ba3aa0dd44ab1cf9969129c89266444a33a1952d126ce8658041ff1b481fe123c29274380f5122e6b652344833a4939d11dd99a3a4999111bce8658543df58583de584446b57b8426580445b1ed87aa55a444b11095d61ec9601110c4421e887be585444357687aa57b443b3a4899a58f441b5228e92524440325489562208f8d0fed3a60fcce864e843eb17f862250243e716486590f5d5a23a195a50f4d4c23a194c50e5d3ba503945e0e894510e4ce864e1438b9439b3e1db437f5698e92567436721f888227243632a483010d4c2fe4f540d7113844a3de8c6600c80d68fd431f50087c64ed431b26696390b1d7d602d95a1090c2425978e9259542433a78e8659641f73a194a5010c04225a410325a824208e40b706881020b182c202d80f62a18b362dc89b297890a642a81e68f581f60c489de10242c7040822204080b603d831a2dc840a74d81e642982c50c6c1a204082c10b1c9b297842c33a4840108be5aa933876d06ce5aa3899832945410303d80b606c82c20a488760408ace08b832e2a18672370a5ea9599392087a54e466831a1dd89b22d58bee05c82c610a92a2939431b195a5650b0c10206c80b607b8b720c7410302d822e03d82c221d8b7206880b607b83ce06c80f6370a5ea5b2882a098881e184983210188263b18776165837e0408b5254c9ac66ba422f06880b607b81b20c680f62dc822e0c7cace19c8dc297aa566087869a953919a0c787923ae823a939431b02d81ee03d81a22dc83ce098822f0a488763a49705081d392370969237a9b6a37ba54e0878696902867a1e4804a93941030cb8a860af81024fa41b306881b2370a5ea4e4821e5a4820660c87ea37a88229e7822e6da41b303d8a8606c832e02d831a4828351040c1020a243532dc81a202d81ee0f380f6370a5ea5b28262209881e10187761fa837e9689d8e2938b526b1895e) (ReplayFast.packedGroup 6 0x3d808e10682be3a4961610e926504ac0064fc83ae8a08e9e003812d028cdd60878b4e5b2a4d22ac8cea20d8c51003c00e5df80b5003ce9204a800618b94920038e9e5979f36002a29e02895a504bd48e55c961257a963a0c690b504ae282001412711696021e99575041e3d63cd835e24283c903fc32e9d6a539035c99231f9a5d028d60203580a216c40d758095ee524846a1bb8359031d91a6819a2a07097da21185fe8934093589959e57e95e60c39635013c5a294e402f056804d001c02e0248dc25b2a5ea0d0a7420878cea3398006159881a1a4869a0e281429e74007024802e0d083a65b28ce633a8dc2207821e9d0a5ea91b882205a8386101896a203816e945a59e1628ac604a80b200180c60faa09e894a311031c196106837e039807502cc27a083409300b866200b96ca3398cea370881e087a5ea010840608b816e94583ce38a813a0988a4e2b19db219680329ea894e50ea13e860847a7a1408f173957501dc482181402f02c8b4a5ef807603f800e023a5260ed8a462948a562aa8aba20a813a209a5f6815a1be03d802604a802e05a80c636d8dd202481060a59e7e7a29e5a11f80d679c410757f845658a4093541956246f952a10984da3418c7e7d18c627ad408f02c8b4a03f80420418192206808e0118dd6743972e5ab82b61db881e18480c60aa8e469ed8832154856a06281626f981e1023c0fe01d80b25ef8b4a049812e14c80f6180808e02496be5b787b25c8409302487b60ff412701d80fe13893ba1958125064c04202c8b4a03f88221fa88fe0648aaa9158dd6743972e5ab82b6087876e9ed8bde8e5818a0d99b422c19be61b18d1e31b419303f807602c97be2d288221dd812604b853203d8602023c29602396be5c0967e18289a205d86d20398709023c29694e82be3d4926a946808e5ed412f584965e122821a57a412702c8b4a5ef80760fe93ba4e0a53a3d3a3d6055876e33a83965149be6062944246580f5041c0b22d297be01d80fe20a813a209a6426e6802e04a8c9a79f9e8a11f849679c9e6e1ae854a43284a902cc07603f80b218c82420689a4e6648e3e1028d0604187b21c487d20b7a05687c83a60f980e60498d9237585ca03d412723f93624d9876e2f7a396159856a68986de1a6817611198ba790410701d80b209081a210280fe0c481060e983e6693831237999921ea8e3e3418e8244d8fd6133a1f1041c07602c82420689a4e37980fe66487aa38f800220a813a20985e219a84263418e8244c913644ea3d63f58fae13385de17683e606a872628582ce1ad80f60e38a2e2cf833a2c886121598db641d860d02cc07615e82420b0840a02c83ce28580b61999a4d02cc0b20b0857a10281ae03f80760908532010800220a882617887760de8f4e3d58f5e3cda3d63c091420418d92375815603d80b60f98b3e693999204b8a0238f8d0610c410720a882604e857a23f8076003821e1db85662f7a3961a4869a1af86ba0a4834a1b48c9a3159a2622b80b502cc07603f82420b0831211d9b9a0f38a1602d9a4e38f8326341840901fd3aa4e283da4de40770418b4a5ef80fe003807e94983b62918a522958aaa2ae882a04e8826815a5f686f80f605a80b20318d920498076281822612841272cf839260485c20a58c7a5cf40c7197876d02cc12a0fea6b60499a921c09f0501fc1062d297be02c80c619e81f60b68702039819206e807717880e61c08aa603f84f203d81ce2cf82964df8f223caa3d63e2815628083ca1db8e06365855215984ae12c863e183869a01d84121a78b523d8807e91da4467be90ea7b041932d297be1c080e606481bb2aaa4563759d0e8e982b69ed82d26d09f127c14193039870203d82964df8f228f581561889ee2840807e1674107102824215e81060f980b20b081a203fa1f20fa870203981ba06481ce2d38dd61db86121599ada18f82b61f482de7bf9b260e741cf03d829615c881a7bf8546844419302c82c209081a2102a1f20fa81060f9870215e80e606e80fe2248332000800e1dd85b61c787a21ec84360b7936e07380f62788dd61db85522f7828e064a1be8aa41cf0d185b906ec7127b89842348a545041c0b20b08242068800e0e982ce20a813a209a05619a98421bc84266d7823e71c81d902cc1ce0418b4a5ef836e03f80b207c83d20a882a62a9a53a06b81ba3d38e0a384a3d633e815603d876e9159d0e0ad96ae33aa3c66d09be6078a0c507cc1065ef80fe0db80b207381f20cb8aa60af9a6e1c080e63c89c9a3cd81ae07f84e507cce8616141cf04180fe0fe84e20e48aa619581ba1c082fd06edd7e12388ed041c0fe0db81ce0f38a163a7889209080f62cf8a8e15e8002010840a6c081ae74d8f4e3d5a3d63c08fae0808106178881a87c855a0b581ba3648e06382876e82aa3462f783e106ecb3e2a38a0227e82920d582160848896037a3de14841070f38a1603d8a8e0908b3e080840a01080fe3a7889215e800220887ea23f8106))) (q (q (ReplayFast.packedGroup 6 0x2040bb150a212875847a7a840ab14e80aa7c284627ae40ab1248466899408f023853a792849280b408f7899fa611e9fb1020c0aa0ee82b204480825ef8002040876e02383168f880b9023c3ba02a97be03782b2044934a0208c9a162a76e2b2808e31580e102ec00610a956602e85f639880c5040c3ba02a97be03783160ac80820018a220519a8a559844e02e9e9d037c00610aa66a034c24206f84c1020c1120018081023c08e034a3727a584627ab40d3001842a034849211e9fa61509a8a87540d3001842a03485361509a8a7a840d3789846278a408f001842a171808e03780d278e40e309688e9037c00610a808e0349fb21199fd1034c00610a85366a2a211031c0c688e85068b740c714e851687940bb02980b631f8c7a68040ab4d2824e0ee800610a80aa091804902ac02a0018bc62f5814602a8cba09f881d02ad34a0018bc6214826690583ba2098236045824e02a8c2602e982a1ce869102ec02a184934a08d824e05882865ce40ab001842a3ec8ec6255805a50140a76a48c7e58a408f14e85427ec406b01a9cba5bb408b87b85367fd404b01381dd010d45a0108982262944d010d45a51289b2684403b14da1e500cc0260018dc297a96ca02a8c1644496ca97a8c16001842a33b8cbe00c803a140819e18d98a100ec02a37080321a696ca97a8c160018cee32f858219b861232d821e05b842a02298a2206802d00cc02a37096ca97a8c160018cee32f85821848cb60108e4a087816e03d80b6336a54e1e4886619fa40a00c8e9258f40332dc80061e480021dd8b2e2a1842a2668b7642990aa079904e106804a00e8ae69778031012cb7210693ea023404300187ce926403700a876e3718b4a2af8c5100acea649b802a00d8e864cd4037029933100acbc22f480a62f98be22f68b0200a8102021922500ac0e22d29be600a8bda0128bc200d800610a90f25ef8cee337811e0ae8b2299480420eda4c224f823a6c591a2258918e12e91a5029cea602980e226f9789029c0c602980ba4b191a902ec0c603480ba037810314391e1037c29220d80860a58a124bb40d3452808645a40bb03180a6038883600a804a2f48bc200d811a03491e247386fa03982f294690ae0378dca21e82ba4798c9602e40df3af810a2a689b22dd40d300d802a029811a0318bda2f88be62f48bc202192460398b0203180a6038883600a804a372887a0ae92e22a59e61031c04291b8ea5029ca2601083aa0e98ebe06885d1028d9ae0219635018c0a674aa4b27a640270098b7201880b64e48241018ca160094057001819d013c04e14e85367e6404f7de854284b40332dc8002001842a10380b603d80a21064027002800610a8b72000804e0159df29d086529688dc25b2a5ea03d87762918a4a2938ac620790921018b2e023841a0af802600ca44e1e480626d3867e00e882a028825625399de96e8bee429833641795da5819aca58240a31318076166809313e9f5a27d9fe501dc52a144a0ea27da28900ec0061e4881a2418796144a15683382ee79d4033001842a0a1869a02280662069b228ca40272dc96ca97a84063718dc22078026001842a0f38076098a57600e803298b867e0759b2220389b27e440570138b72090404f002800610a8b7202d81be77c822100bdb228ca85a9003c44a11095f1001c00618b802e20887764fc83ae8a08092037800e0159df203d96ca97a88fe9688cea33993ce1018ac604d80a204aa53a75f804e3d3a3d60f2855e12780f211e98de6818d0689640a355794be53d87e617f8d068c34057001802e4fc83ae18b88228a08092037800e04080a217e871603d85ea5b2a5ea0098cea339858a1018dae16f81360318b5e034805604ad67a5bf80d65bc40570248296276800618b802e208877638081ee13c87ee0cba53a30783da0138f4e1da80fe8f58ff63ff80560f290fa3ba8c0a3668d7a0418f0a04f8185034d50252f94f61f98426341a27d00bc0de00380d264597d600380de0348092001a282556862e20887764fc83ae5c6a53a3d3a3d6055876e68983a268e8f5e4508f5294682be0cb8b624d8936604a994e0028bde693999238f8d060418e8210f8a2a6b6802e0a4864a680412b94e8f523f584ce69340d3001862e20887764fc83ae8a0809203782c20f9840a87c8aa604a85fe31e870210f88ee8ba82920348c9904ac3da3829d7d028c00618b93f220883ae1fa4093037800e001862e024812a37096ca97a9152028a282208821e58d8cea3398c7255b80f652291fe58387761e6a5163d38f52967a3d6404a51a2b1962614689927c680f25674093037800e001862e47f91fa04a9f3697a8672939800a03d8c8a56d8c5a024412b09080df00183c64fc400f001862e2dc800e3a7a2824fc88220eb877604a80b637580a2087853216482c24fa8a9a0a282be6b68f4e3d489620a482b60aa8f3694697ae0bd8166037826e04081ca2609da104ac00618b88221dd93f20eba2822dc800e04a80a2) (ReplayFast.packedGroup 6 0x47cc268ff411b349807d045c11681c8e0a80a4117381886d02ee04a7f2851e80440ab362a336381a34100ec03a7fb408f02380aa02e4113602a60610540bf02f8005042c01e1324103668808658a40fb185861a50a81a24e640f726689a250a4023008842903cc4f2155401b0068429039c4f20ab40d303c8429001c00610a405313c805102fc4f204c40b713c898d00fc4f200f40a713c8145027c4f20cf409313c81a501fc4f23ec407b13c909101dc4f26a2407313c879101bc4f2440403313c8c9d00acce610a402733a8429008ce423958019007e7b637396ad006ccea00a400f001800e30da45e1dc868a0068026008801e2069f8678882ee7d5401f007806e0038dc21a08075008c01e01b800e370868201d80060038c36006881a37087721a283160f9801f009801a001800e30da45e1dc8dc21a297be2d2801e2069f867889f569908c9a0bb80a67e5401f2d297be01c802601b8006003801a0638dd603d8c361078022007a45e1dc8dc21a0868a10a88261d183b60d3807a122875e00c407b01f9e3678b9e1e79087260a5846e01e407f004800610a807e145809e0a58091027df726b3875901fdfde0bb9f5901cc02601b801a001800e30da45e1dc8dc21a0868a0009f8a7f8a01e8099f6678f97be20682ee1d1a0361cc8031009c06e00680060038c361dc8dc21a2842a00980025ef8b4a01c881a9909e82835a17a32682ee029a63901cd7be001800e37580f630d87723708682364842a1d1801201c807e05c84e229a83924e0407f1d193960fe848a03980f9009c06e006800600386821a2842a144802601f875e0d5a0ce20683c61d1941d01fc07e00997be0038dc2004848a024c3d603983f901fc026001842a144854201b801a0038c361dc8dc21a0868a79d9ec27979eda20683b60d59eca1d1807a38480927b54027001842a144806e006800e30d877237086821a2802679d9e5e7af881a0d59eca1d1871a0f74027001842a144806e006800e37086821a2802601fa6268334027001842a144806e0038c361dc8dc21a2809e0c5a0ce8558356523948a51e86f20099481027c06e006800e370868201fc81a01dc746025406f001800e30d841e007806e2d280760c1a65101cc3d605c835101bc01a90880060038c36107801e1dc86821a2842a000807e01b85420c18e1620683168629e8e8378072851406f001800e01f801a908818e1a0809e206a60a9218e162c5806d027c0060038c3691787721a283167e19e227d59f7e01cc47a01c407f00184dd01dc92e13a40730038dd603d8dc21a2858e0a58101006c07220a800e370801a0ed8095006c072001800e30d841e917807620a8dd603d801a1dc8dc21a28d9202583c20049a8a01f81ea051845101fc00610a82a20f583d201f85ee05c8599025c006034842901dc072001800e30da45e13784bd01cc0060038c36107801e1dc8dc21a0868a6b789ee01c8b2299481122d29b7607aa1f101cc00610a800e30d841e00788220c18dd63708682165868a6b789ee1f3882a03d8022006877236480720f080120b981d601d81ea0f583d201f82a20a585ee15d40772c28b163268aba7474073001800e3708c361a29ade27b877287c9a8a07a400f001986610a876e30b88fa10791020078096103800e20880f601d873a24b400f001800e004863500cc0be544400f001876e30b842a61988fa1078096007809e24b840e03d810a000800e390911200991020458119003c76e30b8006440809e10a986623e841e025801e24b840e03d810a045881a1dca4ee0008fb200c811a02d80264448bce1c3800e8169f6a8149e42818889a01c411b001842a090875e1294117206800619481c500cc81a103800610a8512045a0f683fa0fa83b8e7e382803202d81be66540335968032597411710380f6001842a1448356045a2b27b7a2d68b882ee39f965a585949200983a6049411727da2d27b3a2a68b682ee3828e7e5979492081a5e9027c006619876e30b841e025840e23e842a39280f6027810a20685a5027c006027876d044ce4a0019179042c6ce1e58512857a0ce27da16d01dc4c601d95be11c84fe83c89f68ae40936dd8ced01dc07602482c9040d4be02d9e56121402b00a850903cc02a08b40ef00a81b1038c02a94540df00aa481031c02a314408300a816d004c372031808234780124c783c691fa5f6216825a09980de91f8c9a001842a86ea1a67a49f9e226817e71199e9037cc9a34da19634d8c9a001842a7e58d2e14da63a86da7ba84a40a752c952a31f94c1020c3c603840130f180e203b837203780c60f18082347a47e97d8c9a029826603c8d063a180127d140f307e95e903bc0de55f8d060dc958e4c780f60f1800610a959233780ee56580e326fa5f5037c3724c780f602094922a480c656985e20f1800610a962e03c8c7e58f87de2ce899233788aa40d901241390e22478d7223c8cf21f889be5708b8d031c3c620a408302097be140a1f1020c502)) (q (ReplayFast.packedGroup 6 0x25b999e66e881e940401b005808606881b5005c086007801600686463a48ab236fa4d22d393029ed80c5006c01600d808600799c62d394ce021803600780166718122546801a007803a934a3c6795403b9eda4d1006c03e006977e6ec401b2d09e560a48dbe2ac80fe05f876e0118019005c01e370808600e8036014951a048803e00780d2005818202199d697aa54e016829225d817e2cf832e995405b90280721a6405300f803a00d8086007899a2a18e925488dc2005992e997820900ec03a00fc036021832a028403b0a5832e2d88036021801e00e8f4e9cb8f368f5810667581220d7980a26a8e3e05f999e364995a2b1876e19c801900ec2960cb8b62021801e94e877600e8f368f58106498835e60289aa38e872239e817e36499624c099a6399876e2b1a4867ce801900ee53a2a48b3e00d808642aa43a67587c663440370078dc200e83ee00d403b0078b4a2afa5a2370a51218f401f01799d201880866768b4a01a810e0078cda1db8e6a3648e4a657803a00f805a01499bd016c08607489be5baa456991843e09d8f4d00ec05e01a810e01880866748b4a0078cda39a8e4a65783321db8d9266c9e66016401f017806202199da007806600e817666c4067017806a04399d201880862d2a38a030805266f81d226f96ea9158b7e10f8a4e0a599b2264980a193907223c83bd014c932017806a043806202199d22d2a38a66c878a10fa6020ec96ea0e898d5007c05e01a810e67480620218b4a676805210fa602915807a007803e8e283b226f99b203096ea66f8b427cb832e9ae401f018805e021806600799bd019c06a01899d20178086676810e014843e915896201d806666c407b96599d1007c06a01899d20178086676810e014843e0078b4a6f984c9019cb4202188f624a904a41780ae9c340532d280860a58a9201e81026f9a38a66f805266c803a23d98560198d920cca4ee392995d01ec296021811266c4077018808601799da34198d501ac05e018808667699d295696ea2d2a38200e80ce66c4063036805f3a18ea25888e8638099d23a8805e31d99a63308b4a6f999c223da38a50c8e063848d6234d8d4a10b8b4205d96ee24aa55a4129052548905e946907a24e89aa28e843e965a751017ce863a88e026748b4a018a38a5888cc26f9943267098da0178151019c2962768b421b49e663cc8d921878e3a93b40633a18e023308ea258899d22d280c2264806201999ce216884601aa4ee392996201d807a00fa3820ec89be54896ee8df8e0a0e0407b3a18ea2380962233080c201999ce09c979901dcb8a5d289be5488ab650c406b3a88e8601999ce38080c23308846674885a018899201a803e26f8c9a8de406b3a18e023308ea203080666738d92146907e8fe82e228e905641c81e6264830a21196222d099d22d2817603a828224895223368ae65cca6525bb996201a8375019ce0204299d1018ce023a880c23a196223308b426748b4a670806210fa60291589ca8e083b254896ee0e898d9018c87223d8a9e26488460538d2e60e405b375843d014d42e26299bd010c0b2010854214e9fb9010c53e886403f50c803b00e80ca00e803e3a59166037403f00e8e963a1942d00ec01200e80065b2876e3648dd60e683f215e8b4a9948e864e084d2508403b5ef857a00bd6ca004c00e001803a014802e01f8042004803e34f940609aa7a5014c012010806500ecc1630b8042004800600e8d36046803d010c05201d882200b80622078cbe016805201d83ae0ed801200180920458e2601ea4ca0298f8e010880e483407b59781a2693405b00b80520eb8cbe004800601e817a9eea3fe3058c26016407b01d8811014c0520018b4a04c806332f811e001405300b80520f38cbe0fd801200180a69eea3fe3058c26018808a3e3807a03b817901ec006020a009018ccbe001a3fe3098c169ee80a6004a4ca0498dc6016817a3e3880e010a06a34da065016c0aa04585360be8e0a384a23d014ccbe00b8012001806230b8c163098c2a01e8052022a4ca097826a04980aa045811a10088e214d805a04f408b0c8800501eccbe37180638ff8005014ccbe00b8c2a3098c1630b8bbe0018126022a4ca097826a01e80522388402943805a2d380620b1408b20880be1a4873a6da408334d80b901dc0061f3807900bc00600b8cbe8ff8c269ee800620986921ce807900fc03e1d8402f0038006004802d00fc08a14485067f2401300180122b5824a0938829004c8fa360800600f801220a809e01d814100fc01200180a62b5885e094870e04a8d6204d40130018ad600f8dc6020812601f87fe004800204e885e094822a255800604d819a016413b001882a02784f634f8d6e04e414313d8d628a4413f88c8d3688d413b4d08506881412b04aa19502ce22e81785368d34043258804223080b104de1628648506849412b98ea1667e5850623ea12900ec45e00e851204a4133943807904bc0060048ad504ac5067f0412732e881e) (ReplayFast.packedGroup 3 0x5c5ae0068e920059621006d61a005c01e370803600681220078016034801602180360068122007803a00a8026038802239c999d008c036021801a00781220058022671803e54680d622e403b5b2801d008cab29348b4e795803a02688621db8022399401700d80860068122005815e00780e66568232671803e05f8cde2d0804620787d60148f42416841624a999e2b988f666ea5022b580fa01782ce97a805a22e864260c806e19f858a290405f021835e546405300d801a021801e00f8cde01199d643b8e2631c98d217c8d0635c40470058036006815e021803e26480f6))))) (q (ReplayFast.packedGroup 2 0xa801e0018002094825a274854e86a400300a801e001800200680264a5804a0978009007c822008801214b814a006873a00180321a3400b002801d00ac0120018b4a39a80f2004800e04b857d009c0069e9800e01580230048525007c57e00180b6023829e013881a010401b00b8095) (ReplayFast.packedGroup 1 0x60008035001c016000c00e0048026)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3527:=zb 21 0 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3603:=zb 29 4 (by decide)
  intro h16 h56 h64 h78 h84 h87 h90 h92 h94 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30301 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 5 (by decide)),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨(R Z904 u26 26),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u64 Z1632 64),(R (R (zp true [21,22,62] [] 0 0 (by decide)) u87 87) u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z165,(zb 57 4 (by decide)),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z165⟩,⟨Z1099,(zp true [11,26,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2795 56),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z365,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(zp false [17,23,53] [] 0 0 (by decide)),Z365⟩,⟨Z1209,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),Z1209,Z1209⟩,⟨Z2178,(zp true [35,47,59] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3052,(zp false [51,53] [40] 1 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R Z590 u16 16)⟩,⟨Z1433,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1433,Z1433⟩,⟨bk109.2.1.1.2.1,(zp false [5,30] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3395,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 5 (by decide)),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z962,(zp true [7,35,59] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1731,(zp true [21,31,38] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 5 (by decide)),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk1.2.2.1.2.2.2⟩,⟨Z1115,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1115,Z1115⟩,⟨Z2020,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z2020,Z2020⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [24,30] [40] 1 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z388,(R (R (zp true [19,22] [32] 0 1 (by decide)) u84 84) u87 87),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z388⟩,⟨(R (R Z1253 u84 84) u120 120),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u43 Z2225 43),(zp true [41,47,59] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [3,5,30] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [38,47] [32] 0 1 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk109.1.1.1.1.1⟩,⟨Z1507,(R (zp true [19,21,47] [] 0 0 (by decide)) u84 84),Z1507,Z1507⟩,⟨bk45.2.1.2.1.1,(zp false [6,23] [46] 0 1 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3456,(zp false [3,39,57] [] 0 0 (by decide)),Z3456,Z3456⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 41 5 (by decide)),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.2⟩,⟨Z999,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,38,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2648,(zp false [18,30] [46] 0 1 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z268,(zp true [7,59] [32] 0 1 (by decide)),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z268⟩,⟨(R Z1147 u94 94),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u56 Z2057 56),(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk49.2.2.2.2.2.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(zp false [18,39,51] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨(R u90 Z1342 90),(R (R (zp true [14,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2242,(zp false [3,23] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z3237,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z750,(zp true [7,11,59] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1575,(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),Z1575,Z1575⟩,⟨Z2483,(zp false [9,18] [40] 1 0 (by decide)),Z2483,Z2483⟩,⟨Z3501,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 48 2 (by decide)),(zp false [6,30,54] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1064,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z1064,Z1064⟩,⟨Z1877,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1877,Z1877⟩,⟨bk113.2.2.2.1.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z323,(R (zp true [11,62] [16] 1 0 (by decide)) u127 127),(zp false [17,18,23] [] 0 0 (by decide)),Z323⟩,⟨Z1164,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2093,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),Z2093,Z2093⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.2.2⟩,⟨Z1400,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z1400,Z1400⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,54] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3325,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z822,(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),Z822,Z822⟩,⟨Z1591,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z1591,Z1591⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,53] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3553,(zp false [5,17,51] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 11 (by decide)),(zp false [5,23,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R Z908 u26 26),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u87 87) u127 127),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u64 Z1643 64),(zp true [21,26,38] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,18] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z178,(m.conC 8 (by decide)),(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z178⟩,⟨Z1103,(zp true [11,28,59] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1956,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u87 87) u127 127),Z1956,Z1956⟩,⟨(R (R Z2834 u120 120) u127 127),(zp false [23,33] [46] 0 1 (by decide)),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R Z374 u16 16),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R Z374 u16 16)⟩,⟨Z1215,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨Z2203,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z2203,Z2203⟩,⟨(R u64 Z3070 64),(zp false [51,57] [40] 1 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z609,(zp true [35,41] [16] 1 0 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),Z609⟩,⟨(R Z1439 u26 26),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk109.1.2.2.1.1,(zp false [5,53] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3415,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,(zb 37 2 (by decide)),(zp false [5,30,33] [] 0 0 (by decide)),Z35⟩,⟨(R (R Z985 u84 84) u87 87),(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1756,(R (zp true [21,31,62] [] 0 0 (by decide)) u127 127),Z1756,Z1756⟩,⟨bk113.2.1.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,21] [16] 1 0 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.2⟩,⟨Z1125,(zp true [11,41,59] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z2044,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z2044,Z2044⟩,⟨(R u56 Z2853 56),(zp false [24,51] [46] 0 1 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z393,(R (R (zp true [19,62] [16] 1 0 (by decide)) u84 84) u127 127),(zp false [18,23,39] [] 0 0 (by decide)),Z393⟩,⟨(R Z1275 u26 26),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.2.1.1.1.1,(R (zp false [29] [40,46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z679,(zp true [41,47] [32] 0 1 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z679⟩,⟨(R Z1516 u94 94),(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2382,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2382,Z2382⟩,⟨Z3463,(zp false [5,6,54] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 44 0 (by decide)),(zp false [6,18,54] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1003,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),Z1003,Z1003⟩,⟨Z1847,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),Z1847,Z1847⟩,⟨(R (R Z2676 u84 84) u120 120),(zp false [18,51] [46] 0 1 (by decide)),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [11,14] [32] 0 1 (by decide)),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R Z294 u78 78)⟩,⟨Z1152,(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84) u102 102),Z1152,Z1152⟩,⟨(R u56 Z2061 56),(zp true [28,47,59] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2946,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z459,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),(zp false [20,23,51] [] 0 0 (by decide)),Z459⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [14,21,31] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z773,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z773,Z773⟩,⟨Z1579,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1579,Z1579⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,24] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3519,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 53 0 (by decide)),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.2.1.1.2.2.1⟩,⟨Z1076,(zp true [11,21,31] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1882,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1882,Z1882⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z335,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(zp false [17,18,51] [] 0 0 (by decide)),Z335⟩,⟨Z1168,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u127 127),Z1168,Z1168⟩,⟨(R Z2100 u120 120),(zp true [31,47,59] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u126 (R u90 Z2990 90) 126),(zp false [30,51] [40] 1 0 (by decide)),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [28,47] [32] 0 1 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨(R Z1408 u92 92),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.1.2.2.2.2.2,(zp false [5,9] [46] 0 1 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3353,(zp false [3,20,39] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R Z826 u78 78),(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1604,(R (R (zp true [19,41,62] [] 0 0 (by decide)) u84 84) u127 127),Z1604,Z1604⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3572,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 4 (by decide)),(zp false [5,24,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z936,(zp true [7,28,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(m.conC 1 (by decide)),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z190 u84 84)⟩,⟨Z1107,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z1107,Z1107⟩,⟨Z1965,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1965,Z1965⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(zp false [23,53] [46] 0 1 (by decide)),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z380,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z380⟩,⟨(R u56 Z1220 56),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u127 127),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u102 102) u127 127),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R Z3099 u128 128),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(zp false [23,53,54] [] 0 0 (by decide)),(R Z616 u92 92)⟩,⟨Z1470,(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),Z1470,Z1470⟩,⟨bk109.2.1.2.1.1,(zp false [6,9] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3433,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 38 1 (by decide)),(zp false [5,30,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z991,(zp true [7,41,47] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R Z1780 u102 102),(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z244,(zp true [7,28] [32] 0 1 (by decide)),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z244⟩,⟨Z1133,(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),Z1133,Z1133⟩,⟨Z2049,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z397,(zp true [21,47] [16] 1 0 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z397⟩,⟨(R u90 Z1281 90),(R (zp true [14,19,21] [] 0 0 (by decide)) u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.1.2.2.1.1,(zp false [3,9] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(zp false [3,9,33] [] 0 0 (by decide)),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(zp true [47,59] [16] 1 0 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z694 u16 16)⟩,⟨Z1533,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u87 87),Z1533,Z1533⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,39] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3488,(zp false [5,9,24] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,(m.conC 4 (by decide)),(zp false [6,24,30] [] 0 0 (by decide)),Z88⟩,⟨Z1007,(zp true [11,14,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1859,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1859,Z1859⟩,⟨Z2681,(zp false [18,54] [46] 0 1 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [11,26] [32] 0 1 (by decide)),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z298 u78 78) u102 102)⟩,⟨Z1156,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),Z1156,Z1156⟩,⟨(R u56 Z2065 56),(zp true [31,35,59] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z485 u26 26),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z485 u26 26)⟩,⟨Z1361,(zp true [14,21,59] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,30] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 (R u56 Z3282 56) 64),(zp false [3,17,53] [] 0 0 (by decide)),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨Z808,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1583,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1583,Z1583⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,30] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3525,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z146,(zb 55 2 (by decide)),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z146⟩,⟨(R Z1090 u87 87),(zp true [11,21,41] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1886,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1886,Z1886⟩,⟨(R Z2759 u62 62),(zp false [20,53] [46] 0 1 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(zp false [17,20,39] [] 0 0 (by decide)),(R Z350 u87 87)⟩,⟨Z1201,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,35] [32] 0 1 (by decide)),(zp false [20,54,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1418,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1418,Z1418⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3375,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,21,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3583,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 0 (by decide)),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨Z957,(R (zp true [7,31,62] [] 0 0 (by decide)) u127 127),Z957,Z957⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [21,28,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z194,(zb 62 1 (by decide)),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z194⟩,⟨Z1111,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z1111,Z1111⟩,⟨Z1996,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1996,Z1996⟩,⟨(R u56 Z2844 56),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z384,(zp true [14,47] [32] 0 1 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),Z384⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨bk43.1.2.2.1.2.1,(zp true [38,41,59] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [3,5,23] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk45.1.1.1.1.2.1⟩,⟨Z1477,(R (zp true [19,21,31] [] 0 0 (by decide)) u84 84),Z1477,Z1477⟩,⟨bk45.2.2.1.1.1,(zp false [6,18] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3451,(zp false [3,33,51] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 0 (by decide)),(zp false [5,51,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z995,(R (zp true [7,47,62] [] 0 0 (by decide)) u127 127),Z995,Z995⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2628,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z261,(zp true [7,38] [32] 0 1 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z261⟩,⟨(R Z1142 u94 94),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2053,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),Z2053,Z2053⟩,⟨(R u56 Z2863 56),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z406,(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z406⟩,⟨(R u90 Z1287 90),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,18] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [59,62] [16] 1 0 (by decide)) u127 127),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R Z746 u16 16)⟩,⟨(R (R Z1545 u26 26) u62 62),(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨Z2435,(zp false [6,54] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨Z3495,(zp false [5,9,53] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 3 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨Z1015,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z1015,Z1015⟩,⟨Z1869,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u87 87) u127 127),Z1869,Z1869⟩,⟨bk113.2.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z309,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z309⟩,⟨Z1160,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨(R u56 Z2069 56),(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 Z2978 126),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u90 Z501 90),(zp true [26,59] [32] 0 1 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R u90 Z501 90)⟩,⟨Z1385,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1385,Z1385⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,51] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3318,(zp false [3,18,39] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z812,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z812,Z812⟩,⟨Z1587,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u102 102),Z1587,Z1587⟩,⟨(R u49 Z2505 49),(zp false [9,39] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z161,(zb 57 0 (by decide)),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z161⟩,⟨Z1095,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z1095,Z1095⟩,⟨Z1890,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u102 102),Z1890,Z1890⟩,⟨Z2787,(zp false [23,24] [40] 1 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z354,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z354⟩,⟨(R u56 Z1205 56),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2155,(zp true [35,38,47] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.2.1.2.1,(zp false [39,51] [46] 0 1 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z586 u16 16),(zp true [31,47] [16] 1 0 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R Z586 u16 16)⟩,⟨Z1422,(zp true [14,35,47] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3382,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,21,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1626,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u87 87) u102 102),Z1626,Z1626⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3599,(zp false [5,20,53] [] 0 0 (by decide)),Z3599,Z3599⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 31 0 (by decide)),(zp false [5,23,33] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R Z905 u26 26),(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1636,(zp true [21,26,31] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,54] [40] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z166,(m.conC 2 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z166⟩,⟨Z1100,(zp true [11,26,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R Z1939 u102 102),(R (R (zp true [22,38,62] [] 0 0 (by decide)) u87 87) u127 127),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2796 56),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z366,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),(zp false [17,23,54] [] 0 0 (by decide)),Z366⟩,⟨(R u56 Z1210 56),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2179,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z2179,Z2179⟩,⟨(R u64 Z3063 64),(zp false [51,53] [46] 0 1 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R Z591 u16 16)⟩,⟨(R Z1434 u26 26),(R (R (zp true [14,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,33] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3399,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 36 2 (by decide)),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨Z982,(R (zp true [7,35,62] [] 0 0 (by decide)) u127 127),Z982,Z982⟩,⟨Z1742,(zp true [21,31,41] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,33] [46] 0 1 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [7,11] [32] 0 1 (by decide)),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.1.2⟩,⟨Z1119,(zp true [11,38,41] [] 0 0 (by decide)),Z1119,Z1119⟩,⟨Z2021,(zp true [26,41,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2850 56),(zp false [24,30] [46] 0 1 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z389,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z389⟩,⟨Z1254,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u78 78) u127 127),Z1254,Z1254⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [3,5,39] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [38,59] [32] 0 1 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),bk109.1.1.1.2.2.2⟩,⟨(R Z1513 u94 94),(R (zp true [19,21,59] [] 0 0 (by decide)) u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.2.2.1.1.1,(zp false [6,24] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3458,(zp false [3,51,54] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 0 (by decide)),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z1000,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨Z1837,(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),Z1837,Z1837⟩,⟨Z2652,(zp false [18,33] [40] 1 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z270,(R (zp true [7,62] [16] 1 0 (by decide)) u127 127),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z270⟩,⟨Z1149,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z1149,Z1149⟩,⟨Z2058,(zp true [28,41,47] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1343 90),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,24] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 (R u56 Z3269 56) 64),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨Z758,(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),Z758,Z758⟩,⟨Z1576,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u127 127),Z1576,Z1576⟩,⟨(R Z2484 u128 128),(zp false [9,20] [40] 1 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3505,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 48 4 (by decide)),(zp false [6,51,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1065,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u84 84) u127 127),Z1065,Z1065⟩,⟨Z1879,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1879,Z1879⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z328,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z328⟩,⟨Z1165,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨(R (R Z2096 u102 102) u120 120),(zp true [31,41,47] [] 0 0 (by decide)),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u90 Z2987 90),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,38] [32] 0 1 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk43.1.1.1.2.2.1⟩,⟨Z1403,(zp true [14,26,28] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,54] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3328,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z823,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z823,Z823⟩,⟨Z1592,(R (R (zp true [19,38,62] [] 0 0 (by decide)) u84 84) u127 127),Z1592,Z1592⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,54] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3555,(zp false [5,17,53] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 0 (by decide)),(zp false [5,23,57] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u90 Z926 90),(zp true [7,26,59] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1646 u16 16),(zp true [21,26,41] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.2.1.1,(zp false [17,18] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z185,(zb 59 3 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z185⟩,⟨Z1104,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z1104,Z1104⟩,⟨Z1959,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1959,Z1959⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(zp false [23,39] [40] 1 0 (by decide)),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z377 u16 16),(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R Z377 u16 16)⟩,⟨(R u56 Z1216 56),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u127 127),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2204,(R (R (zp true [37,38,62] [] 0 0 (by decide)) u102 102) u127 127),Z2204,Z2204⟩,⟨Z3076,(zp false [53,54] [46] 0 1 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z612 u92 92),(zp true [35,41] [32] 0 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),(R Z612 u92 92)⟩,⟨Z1466,(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),Z1466,Z1466⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3417,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 37 3 (by decide)),(zp false [5,30,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Z986 u84 84),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1772,(zp true [21,35,41] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,21] [32] 0 1 (by decide)),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.2.2.2.1.1⟩,⟨Z1127,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1127,Z1127⟩,⟨Z2046,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),Z2046,Z2046⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [24,53] [40] 1 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z394,(R (R (zp true [19,62] [32] 0 1 (by decide)) u84 84) u127 127),(zp false [18,23,51] [] 0 0 (by decide)),Z394⟩,⟨(R Z1276 u26 26),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,5] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u126 Z3189 126),(zp false [3,6,39] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z688,(zp true [41,59] [32] 0 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z688⟩,⟨(R Z1517 u94 94),(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3464,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 44 1 (by decide)),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z1004,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1004,Z1004⟩,⟨Z1850,(zp true [21,47,59] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [18,53] [40] 1 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [11,21] [16] 1 0 (by decide)),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z295 u78 78) u102 102)⟩,⟨Z1153,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1153,Z1153⟩,⟨Z2062,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z2062,Z2062⟩,⟨Z2960,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨Z472,(R (R (zp true [22,62] [16] 1 0 (by decide)) u87 87) u127 127),(zp false [20,23,53] [] 0 0 (by decide)),Z472⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 (R u56 Z3273 56) 64),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z774,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z774,Z774⟩,⟨Z1580,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1580,Z1580⟩,⟨bk49.1.1.1.2.1,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3521,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 53 2 (by decide)),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.2.1.1.1.2.1⟩,⟨Z1077,(zp true [11,21,35] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1883,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1883,Z1883⟩,⟨Z2731,(zp false [20,51] [40] 1 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),(zp false [17,18,53] [] 0 0 (by decide)),(R Z347 u87 87)⟩,⟨Z1169,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1169,Z1169⟩,⟨(R (R Z2101 u102 102) u120 120),(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u126 (R u90 Z2991 90) 126),(zp false [30,51] [46] 0 1 (by decide)),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [28,59] [32] 0 1 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨(R Z1409 u92 92),(zp true [14,28,35] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3357,(zp false [3,20,51] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R Z827 u78 78),(R (zp true [7,19,59] [] 0 0 (by decide)) u84 84),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1610,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1610,Z1610⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3575,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 5 (by decide)),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.1.1.1⟩,⟨Z941,(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),Z941,Z941⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(zp true [21,28,31] [] 0 0 (by decide)),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z191 u84 84),(m.conC 7 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R Z191 u84 84)⟩,⟨Z1108,(zp true [11,35,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1966,(zp true [26,31,47] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R (R Z2839 u87 87) u127 127),(zp false [23,54] [40] 1 0 (by decide)),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z381,(zp true [14,38] [32] 0 1 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z381⟩,⟨(R u56 Z1221 56),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [3,5,17] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R Z617 u92 92)⟩,⟨Z1471,(R (R (zp true [19,21,22] [] 0 0 (by decide)) u84 84) u87 87),Z1471,Z1471⟩,⟨(R u109 Z2328 109),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3434,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 38 2 (by decide)),(zp false [5,39,51] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z992,(zp true [7,41,59] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1781,(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z247,(zp true [7,31] [16] 1 0 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z247⟩,⟨Z1134,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1134,Z1134⟩,⟨Z2050,(zp true [28,35,41] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z398,(zp true [21,47] [32] 0 0 (by decide)),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z398⟩,⟨(R u90 Z1283 90),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(zp false [3,9,39] [] 0 0 (by decide)),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(zp true [47,59] [32] 0 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z695 u16 16)⟩,⟨(R Z1540 u26 26),(R (R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87) u127 127),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,51] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3489,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 47 0 (by decide)),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk1.2.1.2.1.2.2⟩,⟨Z1008,(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),Z1008,Z1008⟩,⟨Z1862,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1862,Z1862⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,57] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),(R (R Z299 u78 78) u102 102)⟩,⟨Z1157,(R (R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84) u127 127),Z1157,Z1157⟩,⟨(R u56 Z2066 56),(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [26,38] [32] 0 1 (by decide)),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R u90 Z488 90)⟩,⟨Z1362,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),Z1362,Z1362⟩,⟨bk43.2.2.1.1.1,(zp false [3,33] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u64 Z3283 64),(zp false [3,18,23] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z809,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u78 78) u127 127),Z809,Z809⟩,⟨Z1584,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1584,Z1584⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,30] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3527,(zp false [5,17,18] [] 0 0 (by decide)),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z158,(zb 55 3 (by decide)),(zp false [9,18,23] [] 0 0 (by decide)),Z158⟩,⟨(R Z1091 u87 87),(zp true [11,21,47] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1887,(R (R (zp true [22,35,62] [] 0 0 (by decide)) u87 87) u127 127),Z1887,Z1887⟩,⟨(R u126 Z2769 126),(zp false [20,54] [40] 1 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [17,20,51] [] 0 0 (by decide)),(R Z351 u87 87)⟩,⟨Z1202,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1202,Z1202⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.2.2.1,(zp false [30,57] [40] 1 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z559,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z559⟩,⟨Z1419,(zp true [14,31,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk45.1.2.1.2.1,(zp false [5,20] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3376,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,21,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨bk113.1.1.1.1.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3585,(zp false [5,20,33] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 35 1 (by decide)),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨Z958,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z958,Z958⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 62 2 (by decide)),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.2.2.1.2.1.2⟩,⟨Z1112,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1112,Z1112⟩,⟨Z2006,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z2006,Z2006⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z385,(zp true [14,59] [32] 0 1 (by decide)),(zp false [17,39,54] [] 0 0 (by decide)),Z385⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [3,5,24] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [37,62] [32] 0 1 (by decide)) u102 102) u127 127),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk45.1.1.1.2.2.1⟩,⟨Z1490,(R (zp true [19,21,35] [] 0 0 (by decide)) u84 84),Z1490,Z1490⟩,⟨bk45.2.1.2.2.2.2,(zp false [6,18] [46] 0 1 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3452,(zp false [3,39,51] [] 0 0 (by decide)),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 1 (by decide)),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.1⟩,⟨Z996,(R (zp true [7,59,62] [] 0 0 (by decide)) u127 127),Z996,Z996⟩,⟨Z1807,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1807,Z1807⟩,⟨(R u56 Z2645 56),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z262,(zp true [7,41] [16] 1 0 (by decide)),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z262⟩,⟨(R Z1143 u94 94),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2054,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z2054,Z2054⟩,⟨Z2893,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),Z2893,Z2893⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [22,26] [32] 0 0 (by decide)) u87 87),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨Z1293,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1293,Z1293⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,18] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3213 64),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R Z747 u16 16)⟩,⟨Z1572,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u127 127),Z1572,Z1572⟩,⟨(R Z2457 u16 16),(zp false [6,54] [46] 0 1 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3496,(zp false [5,9,54] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(m.conC 10 (by decide)),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.2⟩,⟨Z1042,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u84 84) u102 102),Z1042,Z1042⟩,⟨Z1873,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1873,Z1873⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z310,(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z310⟩,⟨Z1161,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2080,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z2080,Z2080⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [26,62] [16] 1 0 (by decide)) u127 127),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u90 Z505 90)⟩,⟨Z1386,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z1386,Z1386⟩,⟨bk107.2.1.2.1.1,(zp false [3,51] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3320,(zp false [3,18,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z813,(zp true [7,14,26] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1588,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u84 84) u102 102),Z1588,Z1588⟩,⟨bk113.1.1.1.2.1,(zp false [9,51] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3546,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z162,(zb 57 1 (by decide)),(zp false [9,20,30] [] 0 0 (by decide)),Z162⟩,⟨Z1096,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1096,Z1096⟩,⟨bk45.1.1.2.2.1,(R (R (R (zp true [22,37,62] [] 0 0 (by decide)) u87 87) u102 102) u127 127),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u56 Z2789 56),(zp false [23,24] [46] 0 1 (by decide)),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z356,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z356⟩,⟨Z1206,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨Z2175,(zp true [35,41,47] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.1.2.2.2,(zp false [39,53] [46] 0 1 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z587 u16 16),(zp true [31,47] [32] 0 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z587 u16 16)⟩,⟨Z1423,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1423,Z1423⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3392,(zp false [3,24,39] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,21,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1627,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1627,Z1627⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3601,(zp false [5,20,54] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 31 1 (by decide)),(zp false [5,23,51] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z906,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z906,Z906⟩,⟨(R u64 Z1638 64),(zp true [21,26,35] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z167,(zb 59 0 (by decide)),(zp false [9,23,51] [] 0 0 (by decide)),Z167⟩,⟨Z1101,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z1101,Z1101⟩,⟨Z1950,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1950,Z1950⟩,⟨(R u56 Z2797 56),(zp false [23,30] [46] 0 1 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z369,(zp true [14,21] [16] 0 0 (by decide)),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z369⟩,⟨(R u56 Z1211 56),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2201,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),Z2201,Z2201⟩,⟨(R u64 Z3065 64),(zp false [51,54] [40] 1 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z596,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z596⟩,⟨(R Z1435 u26 26),(zp true [14,38,41] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk109.2.1.1.1.2,(zp false [5,39] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3403,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z3403,Z3403⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 0 (by decide)),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨(R (R Z983 u84 84) u87 87),(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1754,(zp true [21,31,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.1.1.1.1,(zp false [17,39] [46] 0 1 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.2⟩,⟨Z1122,(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),Z1122,Z1122⟩,⟨Z2032,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z2032,Z2032⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [24,39] [40] 1 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z390,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z390⟩,⟨Z1266,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1266,Z1266⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [3,5,53] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk109.1.1.1.2.2.1⟩,⟨(R Z1514 u94 94),(R (R (zp true [19,21,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3460,(zp false [5,6,23] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 42 2 (by decide)),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.1⟩,⟨Z1001,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1840,(zp true [21,41,47] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2662,(zp false [18,39] [40] 1 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z272,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z272⟩,⟨Z1150,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84),Z1150,Z1150⟩,⟨(R u56 Z2059 56),(zp true [28,41,59] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(zp false [20,23,33] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨(R u90 Z1353 90),(zp true [14,21,26] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,24] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3270 64),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z767,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z767,Z767⟩,⟨Z1577,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1577,Z1577⟩,⟨(R Z2485 u128 128),(zp false [9,23] [40] 1 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3512,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 5 (by decide)),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.1.1⟩,⟨Z1067,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1067,Z1067⟩,⟨Z1880,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u127 127),Z1880,Z1880⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z330,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z330⟩,⟨Z1166,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨(R (R Z2098 u102 102) u120 120),(zp true [31,41,59] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u90 Z2988 90),(zp false [30,33] [40] 1 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [28,41] [16] 1 0 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.1.1⟩,⟨Z1404,(zp true [14,26,31] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,6] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3339,(zp false [3,20,30] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R Z824 u78 78),(R (R (zp true [7,19,37] [] 0 0 (by decide)) u84 84) u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1599,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1599,Z1599⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,57] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3557,(zp false [5,17,54] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 2 (by decide)),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨(R u90 Z927 90),(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1659,(zp true [21,26,47] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z188 u84 84),(zb 59 5 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z188 u84 84)⟩,⟨Z1105,(zp true [11,31,47] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1962,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u127 127),Z1962,Z1962⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [23,39] [46] 0 1 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z378 u16 16)⟩,⟨(R u56 Z1217 56),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2205,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z2205,Z2205⟩,⟨Z3080,(zp false [53,57] [46] 0 1 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R Z614 u92 92),(zp true [35,59] [32] 0 1 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),(R Z614 u92 92)⟩,⟨Z1467,(zp true [14,47,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.1.2.1.2.1,(zp false [5,57] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3420,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 37 4 (by decide)),(zp false [5,30,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R Z988 u87 87),(zp true [7,38,47] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1778 u102 102),(zp true [21,35,47] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.1.2.1.1,(zp false [17,54] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.2.1.2.2.2.2⟩,⟨Z1128,(zp true [11,47,59] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z2047,(zp true [28,31,47] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [24,54] [40] 1 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z395,(R (zp true [21,37] [16] 1 0 (by decide)) u102 102),(zp false [18,23,54] [] 0 0 (by decide)),Z395⟩,⟨(R Z1278 u26 26),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,6] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u126 Z3201 126),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z692 u16 16)⟩,⟨Z1522,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z1522,Z1522⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,30] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3465,(zp false [5,9,20] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 3 (by decide)),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z1005,(zp true [11,14,21] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1853,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1853,Z1853⟩,⟨(R (R Z2679 u84 84) u120 120),(zp false [18,53] [46] 0 1 (by decide)),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R Z296 u102 102),(zp true [11,21] [32] 0 1 (by decide)),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R Z296 u102 102)⟩,⟨Z1154,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z1154,Z1154⟩,⟨(R u56 Z2063 56),(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (zp true [22,62] [32] 0 1 (by decide)) u87 87) u127 127),(zp false [20,23,54] [] 0 0 (by decide)),(R Z480 u26 26)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [14,21,41] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 Z3274 64),(zp false [3,17,39] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z775,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨Z1581,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u127 127),Z1581,Z1581⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3522,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z3522,Z3522⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 53 5 (by decide)),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk65.2.1.1.1.2.2⟩,⟨Z1088,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z1088,Z1088⟩,⟨Z1884,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u127 127),Z1884,Z1884⟩,⟨Z2734,(zp false [20,51] [46] 0 1 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z348,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(zp false [17,20,23] [] 0 0 (by decide)),Z348⟩,⟨Z1170,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1170,Z1170⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2999,(zp false [30,53] [46] 0 1 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [28,62] [16] 1 0 (by decide)) u127 127),(zp false [20,33,54] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨(R Z1410 u92 92),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.2.1.1.1.1,(zp false [5,17] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3359,(zp false [3,20,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R Z829 u78 78),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1619 u87 87),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3581,(zp false [5,20,23] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 34 2 (by decide)),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z953,(zp true [7,31,47] [] 0 0 (by decide)),Z953,Z953⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.1,(zp false [17,24] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 62 0 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R Z192 u84 84)⟩,⟨Z1109,(zp true [11,35,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1967,(zp true [26,31,59] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u56 Z2841 56),(zp false [23,54] [46] 0 1 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z382,(zp true [14,41] [16] 1 0 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z382⟩,⟨Z1222,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1222,Z1222⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u127 127),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [3,5,18] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z618,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z618⟩,⟨Z1472,(R (zp true [19,21,26] [] 0 0 (by decide)) u84 84),Z1472,Z1472⟩,⟨Z2329,(zp false [6,17] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3436,(zp false [3,30,39] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 38 3 (by decide)),(zp false [5,39,54] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z993,(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),Z993,Z993⟩,⟨(R Z1782 u102 102),(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z249,(zp true [7,31] [32] 0 1 (by decide)),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z249⟩,⟨Z1137,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1137,Z1137⟩,⟨Z2051,(zp true [28,35,59] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u56 Z2859 56),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z399,(zp true [21,47] [32] 0 1 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z399⟩,⟨(R u90 Z1284 90),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,17] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(zp false [3,9,51] [] 0 0 (by decide)),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R Z697 u16 16)⟩,⟨(R (R Z1541 u26 26) u62 62),(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,51] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3491,(zp false [5,9,30] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 47 1 (by decide)),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.1⟩,⟨Z1009,(R (zp true [11,19,21] [] 0 0 (by decide)) u84 84),Z1009,Z1009⟩,⟨Z1863,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1863,Z1863⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z300,(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z300⟩,⟨Z1158,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z1158,Z1158⟩,⟨Z2067,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z2067,Z2067⟩,⟨(R u126 Z2973 126),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u90 Z495 90),(zp true [26,41] [32] 0 1 (by decide)),(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),(R u90 Z495 90)⟩,⟨Z1365,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1365,Z1365⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z810,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z810,Z810⟩,⟨Z1585,(R (R (zp true [19,35,62] [] 0 0 (by decide)) u84 84) u127 127),Z1585,Z1585⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,33] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3533,(zp false [5,17,20] [] 0 0 (by decide)),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z159,(m.conC 9 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),Z159⟩,⟨Z1093,(zp true [11,21,59] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1888,(R (R (zp true [22,37,41] [] 0 0 (by decide)) u87 87) u102 102),Z1888,Z1888⟩,⟨(R u126 Z2778 126),(zp false [20,54] [46] 0 1 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(zp false [17,20,53] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨Z1203,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1203,Z1203⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.1.1,(zp false [33,51] [40] 1 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z565,(zp true [31,38] [32] 0 1 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z565⟩,⟨Z1420,(zp true [14,31,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨(R u45 Z2312 45),(zp false [5,23] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3378,(zp false [3,23,39] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,21,31] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2521 113),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,(zp false [5,20,39] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 2 (by decide)),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨Z959,(zp true [7,35,38] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [21,31,35] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 3 (by decide)),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk1.2.2.1.1.2.2⟩,⟨Z1113,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1113,Z1113⟩,⟨Z2017,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z2017,Z2017⟩,⟨(R u56 Z2847 56),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z386,(R (zp true [14,62] [16] 1 0 (by decide)) u127 127),(zp false [17,51,53] [] 0 0 (by decide)),Z386⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨bk43.1.2.1.2.2.1,(zp true [38,47,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3105,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [38,41] [16] 1 0 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk109.1.1.1.2.1⟩,⟨Z1503,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u84 84) u102 102),Z1503,Z1503⟩,⟨bk45.2.1.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3454,(zp false [3,39,53] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 41 2 (by decide)),(zp false [6,9,23] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z997,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z997,Z997⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,38,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2646 56),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z263,(zp true [7,41] [32] 0 1 (by decide)),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),Z263⟩,⟨(R Z1145 u94 94),(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u56 Z2055 56),(R (R (zp true [28,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.1⟩,⟨Z1306,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1306,Z1306⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,20] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3215 64),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),(zp false [33,39,51] [] 0 0 (by decide)),(R Z748 u16 16)⟩,⟨Z1573,(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),Z1573,Z1573⟩,⟨Z2476,(zp false [9,17] [40] 1 0 (by decide)),Z2476,Z2476⟩,⟨Z3498,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 47 5 (by decide)),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z1044,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1044,Z1044⟩,⟨Z1875,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z1875,Z1875⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z320,(zp true [11,47] [32] 0 1 (by decide)),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z320⟩,⟨Z1162,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z2082,(zp true [31,38,47] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u126 Z2983 126),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z507 u78 78)⟩,⟨Z1397,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,53] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3321,(zp false [3,18,53] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z820,(zp true [7,14,59] [] 0 0 (by decide)),Z820,Z820⟩,⟨Z1589,(R (R (R (zp true [19,37,62] [] 0 0 (by decide)) u84 84) u102 102) u127 127),Z1589,Z1589⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,51] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3547,(zp false [5,17,30] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z163,(zb 57 2 (by decide)),(zp false [9,20,54] [] 0 0 (by decide)),Z163⟩,⟨Z1097,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1097,Z1097⟩,⟨bk45.1.2.1.1.1,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R u56 Z2792 56),(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z359,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(zp false [17,23,39] [] 0 0 (by decide)),Z359⟩,⟨Z1207,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z2176,(zp true [35,41,59] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.1.2.2.1,(zp false [39,54] [40] 1 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z588 u16 16),(zp true [31,59] [16] 1 0 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z588 u16 16)⟩,⟨Z1430,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1430,Z1430⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3393,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,21,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u64 Z1629 64),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3602,(zp false [5,20,57] [] 0 0 (by decide)),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 31 2 (by decide)),(zp false [5,23,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R Z907 u26 26),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u64 Z1640 64),(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z172,(zb 59 1 (by decide)),(zp false [9,23,54] [] 0 0 (by decide)),Z172⟩,⟨Z1102,(zp true [11,28,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1955,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1955,Z1955⟩,⟨Z2807,(zp false [23,33] [40] 1 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z372,(zp true [14,21] [32] 0 0 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z372⟩,⟨Z1212,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1212,Z1212⟩,⟨Z2202,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),Z2202,Z2202⟩,⟨Z3067,(zp false [51,54] [46] 0 1 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z602,(zp true [35,38] [32] 0 1 (by decide)),(zp false [23,33,54] [] 0 0 (by decide)),Z602⟩,⟨(R Z1436 u26 26),(zp true [14,41,47] [] 0 0 (by decide)),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,51] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3412,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 37 1 (by decide)),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (zp true [7,37,47] [] 0 0 (by decide)) u102 102),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1755,(zp true [21,31,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [7,14] [32] 0 1 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.1⟩,⟨Z1124,(zp true [11,41,47] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z2043,(zp true [26,47,59] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u56 Z2852 56),(zp false [24,51] [40] 1 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z391,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(zp false [18,23,33] [] 0 0 (by decide)),Z391⟩,⟨Z1267,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1267,Z1267⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z665 u78 78),(zp true [41,47] [16] 1 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R Z665 u78 78)⟩,⟨(R Z1515 u94 94),(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3462,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 42 3 (by decide)),(zp false [6,18,30] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z1002,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨Z1841,(zp true [21,41,59] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R Z2675 u120 120),(zp false [18,51] [40] 1 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z276,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z276⟩,⟨Z1151,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1151,Z1151⟩,⟨Z2060,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),Z2060,Z2060⟩,⟨Z2942,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨Z455,(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),(zp false [20,23,39] [] 0 0 (by decide)),Z455⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(zp true [14,21,28] [] 0 0 (by decide)),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3271 64),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z772,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨Z1578,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1578,Z1578⟩,⟨(R Z2486 u128 128),(zp false [9,23] [46] 0 1 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3517,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 51 5 (by decide)),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.1.2⟩,⟨Z1068,(zp true [11,21,26] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1881,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1881,Z1881⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z333,(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),(zp false [17,18,39] [] 0 0 (by decide)),Z333⟩,⟨Z1167,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨(R (R Z2099 u102 102) u120 120),(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u126 Z2989 126),(zp false [30,39] [46] 0 1 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,41] [32] 0 1 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.1⟩,⟨(R Z1407 u92 92),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.2.1.1.1,(zp false [5,9] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3351,(zp false [3,20,33] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R Z825 u78 78),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1601,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1601,Z1601⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3560,(zp false [5,18,23] [] 0 0 (by decide)),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 3 (by decide)),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨(R Z932 u84 84),(R (zp true [7,28,37] [] 0 0 (by decide)) u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1672 u92 92) u94 94),(zp true [21,26,59] [] 0 0 (by decide)),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z189,(m.conC 0 (by decide)),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z189⟩,⟨Z1106,(zp true [11,31,59] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1964,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u87 87) u127 127),Z1964,Z1964⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(zp false [23,51] [46] 0 1 (by decide)),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z379 u16 16)⟩,⟨Z1218,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1218,Z1218⟩,⟨Z2206,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z2206,Z2206⟩,⟨Z3092,(zp false [3,5,9] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),(zp false [23,51,57] [] 0 0 (by decide)),(R Z615 u92 92)⟩,⟨Z1468,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1468,Z1468⟩,⟨bk109.1.2.1.1.2,(zp false [6,9] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3432,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 0 (by decide)),(zp false [5,30,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z990,(zp true [7,38,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R Z1779 u102 102),(zp true [21,35,59] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.1.1.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,26] [32] 0 1 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.1⟩,⟨Z1131,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1131,Z1131⟩,⟨Z2048,(zp true [28,31,59] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u56 Z2856 56),(zp false [24,54] [46] 0 1 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z396,(zp true [21,47] [16] 0 0 (by decide)),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z396⟩,⟨(R Z1279 u26 26),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,6] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R u126 Z3205 126) u128 128),(zp false [3,9,20] [] 0 0 (by decide)),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R Z693 u16 16)⟩,⟨Z1527,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),Z1527,Z1527⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [6,30] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3467,(zp false [5,9,23] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 44 5 (by decide)),(zp false [6,23,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1006,(zp true [11,14,41] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1858,(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),Z1858,Z1858⟩,⟨(R (R Z2680 u84 84) u120 120),(zp false [18,54] [40] 1 0 (by decide)),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z297 u78 78) u102 102)⟩,⟨Z1155,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1155,Z1155⟩,⟨Z2064,(zp true [31,35,47] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R Z2970 u26 26),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),(zp true [26,31] [32] 0 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R Z484 u26 26)⟩,⟨Z1360,(zp true [14,21,47] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,30] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 (R u56 Z3281 56) 64),(zp false [3,17,51] [] 0 0 (by decide)),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨Z776,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨Z1582,(R (R (zp true [19,35,37] [] 0 0 (by decide)) u84 84) u102 102),Z1582,Z1582⟩,⟨bk49.1.1.1.1.1,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3524,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,(m.conC 3 (by decide)),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z141⟩,⟨(R Z1089 u87 87),(zp true [11,21,38] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1885,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1885,Z1885⟩,⟨(R u56 Z2750 56),(zp false [20,53] [40] 1 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z349 u87 87)⟩,⟨Z1173,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87) u102 102),Z1173,Z1173⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk43.2.2.2.2.1.2,(zp false [30,54] [40] 1 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),(zp false [20,51,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨(R Z1411 u92 92),(zp true [14,28,59] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,18] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3372,(zp false [3,20,57] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1621 u127 127),(R (R (zp true [19,59,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3582,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 34 3 (by decide)),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.1⟩,⟨Z954,(zp true [7,31,59] [] 0 0 (by decide)),Z954,Z954⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,28,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z193 u84 84),(m.conC 6 (by decide)),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R Z193 u84 84)⟩,⟨Z1110,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z1110,Z1110⟩,⟨Z1969,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1969,Z1969⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [23,57] [46] 0 1 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z383,(zp true [14,41] [32] 0 1 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),Z383⟩,⟨Z1241,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127),Z1241,Z1241⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u127 127),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3102 u92 92),(zp false [3,5,20] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(zp false [24,51,57] [] 0 0 (by decide)),bk45.1.1.1.1.1⟩,⟨Z1473,(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),Z1473,Z1473⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3439,(zp false [3,33,39] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 5 (by decide)),(zp false [5,51,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z994,(zp true [7,47,59] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1784,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),Z1784,Z1784⟩,⟨Z2626,(zp false [18,24] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z258,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z258⟩,⟨Z1140,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨(R u56 Z2052 56),(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z402,(R (zp true [21,62] [16] 1 0 (by decide)) u127 127),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z402⟩,⟨(R u90 Z1286 90),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z724,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z724⟩,⟨(R (R Z1542 u26 26) u62 62),(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,53] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3493,(zp false [5,9,39] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 47 2 (by decide)),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.1⟩,⟨Z1014,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),Z1014,Z1014⟩,⟨Z1866,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1866,Z1866⟩,⟨bk49.2.2.1.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z308,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z308⟩,⟨Z1159,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨(R u56 Z2068 56),(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u90 Z2976 90),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 Z499 90),(zp true [26,47] [32] 0 1 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R u90 Z499 90)⟩,⟨Z1383,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1383,Z1383⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3317,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z811,(zp true [7,14,21] [] 0 0 (by decide)),Z811,Z811⟩,⟨Z1586,(R (R (zp true [19,37,38] [] 0 0 (by decide)) u84 84) u102 102),Z1586,Z1586⟩,⟨bk49.1.2.1.1.1,(zp false [9,39] [40] 1 0 (by decide)),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩,⟨Z3540,(zp false [5,17,23] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z160,(zb 55 4 (by decide)),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z160⟩,⟨(R Z1094 u87 87),(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1889,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u102 102),Z1889,Z1889⟩,⟨(R (R Z2783 u102 102) u120 120),(zp false [20,57] [40] 1 0 (by decide)),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z353,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(zp false [17,20,54] [] 0 0 (by decide)),Z353⟩,⟨Z1204,(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87) u127 127),Z1204,Z1204⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [35,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.1.2.2,(zp false [33,53] [46] 0 1 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z579,(zp true [31,41] [32] 0 1 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z579⟩,⟨Z1421,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1421,Z1421⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,24] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3380,(zp false [3,23,51] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1625,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1625,Z1625⟩,⟨Z2522,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z2522,Z2522⟩,⟨Z3598,(zp false [5,20,51] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 35 3 (by decide)),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z960,(zp true [7,35,47] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2575,(zp false [17,30] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 62 4 (by decide)),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk1.2.2.1.2.1.1⟩,⟨Z1114,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z1114,Z1114⟩,⟨Z2018,(zp true [26,38,41] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z387,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(zp false [17,51,57] [] 0 0 (by decide)),Z387⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102) u127 127),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [38,41] [32] 0 1 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk109.1.1.1.1.2⟩,⟨Z1506,(R (zp true [19,21,38] [] 0 0 (by decide)) u84 84),Z1506,Z1506⟩,⟨bk45.2.1.2.1.2.2,(zp false [6,20] [46] 0 1 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3455,(zp false [3,39,54] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 3 (by decide)),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.1⟩,⟨Z998,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,38,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2647 56),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z267,(zp true [7,47] [32] 0 1 (by decide)),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z267⟩,⟨(R Z1146 u94 94),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2056,(zp true [28,38,41] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨bk49.2.2.2.1.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z429,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(zp false [18,33,54] [] 0 0 (by decide)),Z429⟩,⟨(R u90 Z1341 90),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2241 107),(zp false [3,20] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3220 64),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [7,11,21] [] 0 0 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),(R Z749 u16 16)⟩,⟨Z1574,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1574,Z1574⟩,⟨(R Z2482 u128 128),(zp false [9,17] [46] 0 1 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3500,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 48 0 (by decide)),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨Z1063,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1063,Z1063⟩,⟨Z1876,(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),Z1876,Z1876⟩,⟨bk113.2.2.1.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z321,(zp true [11,59] [32] 0 1 (by decide)),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z321⟩,⟨Z1163,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z1163,Z1163⟩,⟨Z2084,(zp true [31,38,59] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R u126 Z2984 126),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [28,31] [32] 0 1 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.1⟩,⟨Z1398,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1398,Z1398⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,53] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3322,(zp false [3,20,24] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z821,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z821,Z821⟩,⟨Z1590,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1590,Z1590⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3550,(zp false [5,17,39] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,(zb 57 3 (by decide)),(zp false [9,20,57] [] 0 0 (by decide)),Z164⟩,⟨Z1098,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z1098,Z1098⟩,⟨Z1913,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1913,Z1913⟩,⟨(R u56 Z2794 56),(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z363,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(zp false [17,23,51] [] 0 0 (by decide)),Z363⟩,⟨(R u56 Z1208 56),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2177,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z2177,Z2177⟩,⟨(R Z3047 u127 127),(zp false [39,54] [46] 0 1 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z589,(zp true [31,59] [32] 0 1 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z589⟩,⟨Z1432,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1432,Z1432⟩,⟨bk109.1.2.2.1.2,(zp false [5,30] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3394,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z3394,Z3394⟩⟩,⟨⟨Z883,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),Z883,Z883⟩,⟨Z1630,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1630,Z1630⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3603,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Z3603,Z3603⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
