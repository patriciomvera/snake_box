import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s36928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 12416589991) (lf 900806793335734302) (lf 12416589991) (lf 12416589991)) (node (lf 7181295691) (lf 936839991085285384) (lf 7181295691) (lf 7181295691)) (node (lf 7584194661) (lf 1062939679261163556) (lf 7584194661) (lf 7584194661))) (node (node (lf 110511187370119) (lf 878304192119652376) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071953479747289230) (lf 8855355991966666555450) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728707) (lf 1153012773467504652) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 1153049059365027882) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268876947) (lf 1080971125435793466) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058732695576) (lf 116007604027400) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1810643) (lf 765690006005432334) (lf 1810643) (lf 1810643)) (node (lf 9445854496202495295672) (lf 17181573180) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550627475) (lf 7600878297068635340824) (lf 12550627475) (lf 12550627475)) (node (lf 140750441808032) (lf 116012436815920) (lf 140750441808032) (lf 140750441808032)) (node (lf 16443613413) (lf 801737501433020464) (lf 16443613413) (lf 16443613413)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 1044936280432230564) (lf 7600896327959819272246) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12249124504285601103884) (lf 882780298319200264) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856929871) (lf 936845490656772134) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13624270987) (lf 1116999920173121560) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 8855337980866691924032) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974937) (lf 792710504392294412) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 1098975073886765104) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 105559559266368) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 1044951121422778380) (lf 16711622809) (lf 16711622809)) (node (lf 761941) (lf 936856484162600974) (lf 761941) (lf 761941)) (node (lf 17249034487) (lf 140751448604740) (lf 17249034487) (lf 17249034487))) (node (node (lf 34636696838159) (lf 864774697781821464) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907840344261) (lf 129749620514876) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 101165807681592) (lf 15503777959) (lf 15503777959)) (lf 3506477))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 4093992997) (lf 8855337975369133785142) (lf 4093992997) (lf 4093992997)) (node (lf 130306960629901) (lf 6051171644292049518604) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943823) (lf 6567833617236861780010) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301854223) (lf 837769597188259894) (lf 5301854223) (lf 5301854223)) (node (lf 12416491669) (lf 918844281589432392) (lf 12416491669) (lf 12416491669)) (node (lf 2023623) (lf 1044912086343712780) (lf 2023623) (lf 2023623)) (node (lf 8121147495) (lf 882803388063383602) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 109964249792584) (lf 1253401) (lf 1253401)) (node (lf 102816283967642) (lf 116010289201200) (lf 102816283967642) (lf 102816283967642)) (node (lf 942187) (lf 1153014973027663892) (lf 942187) (lf 942187)) (lf 3252619)) (node (node (lf 303139) (lf 8855364980474223640600) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 1099008065611399276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145191) (lf 129756332032108) (lf 16175145191) (lf 16175145191)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 11068316686594471133196) (lf 7379562422871689527354) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 936862535504150670) (lf 140748226920460) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 141303419363565) (lf 93462649602090) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 149536802717704) (lf 1116992774085738550) (lf 149536802717704) (lf 149536802717704)) (node (lf 93696104703966975552176150) (lf 8855392030659290234956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885013) (lf 9003074034455920082956) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164312) (lf 1062963873617641528) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7969714099905612644488) (lf 1117009268907638868) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356260921) (lf 140751649685542) (lf 35738356260921) (lf 35738356260921)) (node (lf 8929278100447367282850) (lf 140748495519780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195157)) (node (node (lf 1324114368157466630) (lf 7379535385880762466334) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 110514274869385) (lf 765699906710355976) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 1153014974101405732) (lf 7315742763) (lf 7315742763)) (lf 3424585)))) (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 15637880999) (lf 918821191845249054) (lf 15637880999) (lf 15637880999)) (node (lf 15772262603) (lf 936842190108573704) (lf 15772262603) (lf 15772262603)) (node (lf 7584194637) (lf 114360215650340) (lf 7584194637) (lf 7584194637))) (node (node (lf 13490004101) (lf 927831143637172248) (lf 13490004101) (lf 13490004101)) (node (lf 1450033) (lf 8855364999165921312826) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 765688906493804556) (lf 64327135043605) (lf 64327135043605)) (node (lf 8892402629997261095088) (lf 1153055656434892842) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268876933) (lf 1116999922454822970) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 140751649439752) (lf 16711622839) (lf 16711622839)) (node (lf 1728715) (lf 936845489046159374) (lf 1728715) (lf 1728715)) (node (lf 1007675) (lf 140753058463804) (lf 1007675) (lf 1007675))) (node (node (lf 10403094669) (lf 9150404799263056248856) (lf 10403094669) (lf 10403094669)) (node (lf 581699) (lf 1098994319367241776) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 882802294725836848) (lf 16443547813) (lf 16443547813)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 1044936280432214152) (lf 9150422830154240180278) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 130305886871749) (lf 1071931485487333384) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648379043718709326) (lf 882796790993616934) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 1155085) (lf 878307491057238046) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 8855355995265201438784) (lf 16308953267) (lf 16308953267)) (node (lf 679959) (lf 8707655913298387664908) (lf 679959) (lf 679959)) (node (lf 8121131109) (lf 936856486444302384) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080563207) (lf 1080969471201927232) (lf 2080563207) (lf 2080563207)) (node (lf 16711622809) (lf 116008006680590) (lf 16711622809) (lf 16711622809)) (node (lf 1810637) (lf 1098992667818098702) (lf 1810637) (lf 1810637)) (node (lf 17181917422) (lf 140753059315816) (lf 17181917422) (lf 17181917422))) (node (node (lf 10551960982613777367054) (lf 7600959361861928157208) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377247941) (lf 17181597756) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 107762877497404) (lf 66527500755017) (lf 66527500755017)) (lf 3277107))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (node (lf 7315365931) (lf 918834385984782390) (lf 7315365931) (lf 7315365931)) (node (lf 8707854109071898132620) (lf 8707502790911056789516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 7231916403891613597738) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 878307492667850806) (lf 13892706443) (lf 13892706443)) (node (lf 101167016476820) (lf 927851480844189768) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777753) (lf 140746884087820) (lf 1777753) (lf 1777753)) (node (lf 2040055) (lf 140749434224690) (lf 2040055) (lf 2040055))) (node (node (lf 10330428896601853558792) (lf 954875282128011340) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126002723126591642) (lf 129756533358700) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990885) (lf 882786895388966932) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 1351843) (lf 9150539907251877609496) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 6493884492663606050824) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803301) (lf 140753058922600) (lf 136905372803301) (lf 136905372803301)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 11879669927) (lf 864793389479493690) (lf 11879669927) (lf 11879669927)) (node (lf 114912858317001) (lf 738667308729532428) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074417) (lf 1062942977796046890) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 900822184887795747) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685277846) (lf 9150666036628746534988) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711884953) (lf 828750301896310798) (lf 16711884953) (lf 16711884953)) (node (lf 13872496542763149099064) (lf 107756703432764) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7969822190145161560200) (lf 1117024662070427760) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11806208975238779568176) (lf 116009885728810) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 114360350670886) (lf 7047258181) (lf 7047258181)) (lf 3326229)) (node (node (lf 1368199) (lf 8855274911780210950174) (lf 1368199) (lf 1368199)) (node (lf 114912455598217) (lf 114359947821064) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 8560081973902582349860) (lf 15906726091) (lf 15906726091)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 15637815461) (lf 8855392005370522796062) (lf 15637815461) (lf 15637815461)) (node (lf 8634004080183119200394) (lf 936845488643506184) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057823949) (lf 1071971071530221604) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2885787659) (lf 89620398997528) (lf 2885787659) (lf 2885787659)) (node (lf 7583834161) (lf 9150539925943575281722) (lf 7583834161) (lf 7583834161)) (node (lf 134704738771141) (lf 8560054939110678544396) (lf 134704738771141) (lf 134704738771141)) (node (lf 1990771) (lf 8707691961886615994416) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235077) (lf 918839888039215168) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 950352989259120652) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 882783596854083598) (lf 1663131) (lf 1663131)) (node (lf 16846315707) (lf 1099009158747635772) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832279693) (lf 7600896311467144855576) (lf 14832279693) (lf 14832279693)) (node (lf 1613893) (lf 140751649783858) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1071953479075741744) (lf 7449944167) (lf 7449944167)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3228009) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 7822284278442500816950) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 936856483759947784) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090831) (lf 1071947978161750054) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5167489029) (lf 927848736225869854) (lf 5167489029) (lf 5167489029)) (node (lf 133603213598867) (lf 8855365002464456196160) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038938879508502) (lf 801717703512834060) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114419) (lf 1062963873080770608) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893319) (lf 918844288233209928) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 950356288330924052) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401457348696) (lf 792721505279934484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249018049) (lf 140753864622196) (lf 17249018049) (lf 17249018049))) (node (node (lf 87971601793166) (lf 9150485864056349065240) (lf 87971601793166) (lf 87971601793166)) (node (lf 8412634141899923931268) (lf 140751649931332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820872) (lf 130852622024764) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211577))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 7315267621) (lf 8855364996966898057270) (lf 7315267621) (lf 7315267621)) (node (lf 12322920488879339946054) (lf 666609714691473420) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856946225) (lf 9002803834970951778346) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13892837519) (lf 918841538581725238) (lf 13892837519) (lf 13892837519)) (node (lf 134152767963284) (lf 8855392028460266979400) (lf 134152767963284) (lf 134152767963284)) (node (lf 5973385241) (lf 1153029266142167052) (lf 5973385241) (lf 5973385241)) (node (lf 16577880247) (lf 1062963873214988338) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560971784) (lf 1117004870861127756) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 532541) (lf 116012436717604) (lf 532541) (lf 532541)) (node (lf 1990887) (lf 140747420958740) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 1351717) (lf 6863008537417445982238) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8707493781512778776584) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 6494019616045590200356) (lf 16712016101) (lf 16712016101)) (lf 3260741))) (node (node (node (lf 1122313) (lf 878288798956634136) (lf 1122313) (lf 1122313)) (node (lf 16040468647) (lf 7600959380553625829434) (lf 16040468647) (lf 16040468647)) (node (lf 114912791199944) (lf 8560027917512914272268) (lf 114912791199944) (lf 114912791199944)) (node (lf 141303419347177) (lf 1044928579018145834) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 927848738104918074) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9150666037728258162766) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 1062937482520002574) (lf 761883) (lf 761883)) (node (lf 141303956283609) (lf 114362363183164) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3959676955) (lf 7526983234382605828120) (lf 3959676955) (lf 3959676955)) (node (lf 1441187618913452080) (lf 1044951123436044330) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 93469226270762) (lf 7315693605) (lf 7315693605)) (lf 3490073)) (node (node (lf 15503515783) (lf 7600923336363444011038) (lf 15503515783) (lf 15503515783)) (node (lf 7969930299079227113608) (lf 6272631650169745866760) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 801730897652367396) (lf 16040943787) (lf 16040943787)) (lf 3539277)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 12416589961) (lf 9150666011339979096094) (lf 12416589961) (lf 12416589961)) (node (lf 12249124504285601153092) (lf 936846588155150344) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131957302051020) (lf 9003074047650059616292) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10403029131) (lf 1080971123154092056) (lf 10403029131) (lf 10403029131)) (node (lf 16174817457) (lf 7527172407557188288576) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834406036) (lf 1153014972490792972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 114361020940336) (lf 16443662515) (lf 16443662515))) (node (node (lf 1745045) (lf 954868685058244672) (lf 1745045) (lf 1745045)) (node (lf 12953526425) (lf 950360685840629772) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 1071934784022216718) (lf 6510321749) (lf 6510321749)) (node (lf 1711434936395595836) (lf 129756331606078) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 120957017735308) (lf 9150422813661565763608) (lf 120957017735308) (lf 120957017735308)) (node (lf 97926681079912863791333380) (lf 140751649833016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 97867272798258) (lf 6912794663) (lf 6912794663)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (node (lf 3288686629) (lf 7527172402059630149686) (lf 3288686629) (lf 3288686629)) (node (lf 130306155323533) (lf 1098992667415445512) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 1153029267886997542) (lf 16175194343) (lf 16175194343))) (node (node (lf 112159649513604) (lf 1080953531370700830) (lf 112159649513604) (lf 112159649513604)) (node (lf 16443187379) (lf 9150539929242110165056) (lf 16443187379) (lf 16443187379)) (node (lf 1777815) (lf 8707691942095406694412) (lf 1777815) (lf 1777815)) (node (lf 16443547861) (lf 1153049059767681072) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 954873085252239432) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550600218) (lf 1062965520469164052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193520556818520) (lf 747678906030800916) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162371) (lf 1153055660864077932) (lf 3162371) (lf 3162371))) (node (node (lf 12953329823) (lf 8855355973274968883224) (lf 12953329823) (lf 12953329823)) (node (lf 5302198343) (lf 1062977069569114216) (lf 5302198343) (lf 5302198343)) (node (lf 13282196226605860044872) (lf 17181179966) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3391803))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 4093943821) (lf 9150539923744552026166) (lf 4093943821) (lf 4093943821)) (node (lf 131405666967755) (lf 792721504743063564) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657386792662171696) (lf 1153019372550635562) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3288457225) (lf 100066497658934) (lf 3288457225) (lf 3288457225)) (node (lf 65424767508531) (lf 9150666034429723279432) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120901705) (lf 1098992667683880972) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 1044936275599523896) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 1117005970372755534) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576148511) (lf 950356289538883622) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925315) (lf 792723705108496420) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 15369281669) (lf 819742000042917918) (lf 15369281669) (lf 15369281669)) (node (lf 12101532535098123534404) (lf 936826796945555464) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16712016073) (lf 936842191987621924) (lf 16712016073) (lf 16712016073)) (lf 3293511))) (node (node (node (lf 4899020805) (lf 878301993096364056) (lf 4899020805) (lf 4899020805)) (node (lf 16040419471) (lf 9150485882748046737466) (lf 16040419471) (lf 16040419471)) (node (lf 131955422757064) (lf 6272640659568023879692) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419347121) (lf 1044949474168602666) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981044251920580612) (lf 102261024309283) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023577) (lf 950336496316022792) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007691) (lf 936838891976294414) (lf 1007691) (lf 1007691)) (node (lf 9445854497302812360888) (lf 140750642249788) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1532059) (lf 6863008534118911098904) (lf 1532059) (lf 1532059)) (node (lf 141300197630113) (lf 950357389721616432) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906709733) (lf 1044928582776586282) (lf 15906709733) (lf 15906709733)) (lf 3473695)) (node (node (lf 11879637157) (lf 9150449838557864919070) (lf 11879637157) (lf 11879637157)) (node (lf 8560262142083443753096) (lf 936838891573641224) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 90164114718756) (lf 1941613) (lf 1941613)) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 8855337962174994251806) (lf 11879637129) (lf 11879637129)) (node (lf 5302214667) (lf 1153012773199069192) (lf 5302214667) (lf 5302214667)) (node (lf 7584194661) (lf 1071946878650122276) (lf 7584194661) (lf 7584194661))) (node (node (lf 13490004103) (lf 878307490654584856) (lf 13490004103) (lf 13490004103)) (node (lf 130853696258190) (lf 9150503897146556252218) (lf 130853696258190) (lf 130853696258190)) (node (lf 1990867) (lf 6494019602851450667020) (lf 1990867) (lf 1990867)) (node (lf 141303419117745) (lf 8781713122063677227050) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220755) (lf 1116994970222805027) (lf 1220755) (lf 1220755)) (node (lf 12953526455) (lf 116012436488200) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 936842190511226894) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 1062977062656868412) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 7822239225953552613400) (lf 12550627467) (lf 12550627467)) (node (lf 1153027619828400288) (lf 1044951123838697520) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15906676933) (lf 828759099197292592) (lf 15906676933) (lf 15906676933)) (lf 3260709))) (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 1044931881714614408) (lf 7822257256844736544822) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082885) (lf 114358336585736) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897103) (lf 801731997163995174) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11476885643) (lf 819744752982736926) (lf 11476885643) (lf 11476885643)) (node (lf 11289920815357025861650) (lf 9150485886046581620800) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 729111) (lf 7231916387398939181068) (lf 729111) (lf 729111)) (node (lf 8121131123) (lf 140749300006960) (lf 8121131123) (lf 8121131123))) (node (node (lf 1677910023) (lf 107215269396544) (lf 1677910023) (lf 1677910023)) (node (lf 12953526425) (lf 1062965519932293132) (lf 12953526425) (lf 12953526425)) (node (lf 761933) (lf 1044949472289554446) (lf 761933) (lf 761933)) (node (lf 17249034479) (lf 1153051260133146692) (lf 17249034479) (lf 17249034479))) (node (node (lf 10551960965571011592206) (lf 8855301930079440338968) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 129756532932668) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266164902) (lf 1062950677867495480) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 2885984269) (lf 9150485880549023481910) (lf 2885984269) (lf 2885984269)) (node (lf 8707854109071898132676) (lf 6272532573176966791180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958123) (lf 6789194546121779052586) (lf 1958123) (lf 1958123))) (node (node (lf 9961593097067773902854) (lf 837769590745808950) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16443187365) (lf 8855355999663247949896) (lf 16443187365) (lf 16443187365)) (node (lf 1630359) (lf 1062926485121630220) (lf 1630359) (lf 1630359)) (node (lf 8121147447) (lf 114361155158066) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301641) (lf 1080973874818842696) (lf 31337759301641) (lf 31337759301641)) (node (lf 137451504287914) (lf 14161281084) (lf 137451504287914) (lf 137451504287914)) (node (lf 106994141370981130044981282) (lf 792714902304587796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260675)) (node (node (lf 319523) (lf 9150512885654113337368) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 140753327775852) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 130855843659886) (lf 136904835915977) (lf 136904835915977)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 11068532859376584917004) (lf 7527136375461634375738) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 1071971074416656526) (lf 6272631652368769122316) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192107217) (lf 882798990016872490) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 149536802701320) (lf 1116999922186387510) (lf 149536802701320) (lf 149536802701320)) (node (lf 93696104730989123407757334) (lf 9150539935839179931724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 1153051256375050252) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466164280) (lf 8707908139066776682552) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7969822190145161576596) (lf 131952334995552) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356260913) (lf 950356289807319082) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876069) (lf 765703206855852070) (lf 1876069) (lf 1876069)) (lf 3227925)) (node (node (lf 10847144912192639614982) (lf 7527109338470707314718) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614601) (lf 792721504474628104) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 6789194542823244169252) (lf 7449960491) (lf 7449960491)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637733513) (lf 8855355976573503766558) (lf 15637733513) (lf 15637733513)) (node (lf 13758980235) (lf 8707628889501600137224) (lf 13758980235) (lf 13758980235)) (node (lf 893029) (lf 936856485638996004) (lf 893029) (lf 893029))) (node (node (lf 13490135177) (lf 927848735823216664) (lf 13490135177) (lf 13490135177)) (node (lf 532529) (lf 9150512904345811009594) (lf 532529) (lf 532529)) (node (lf 102762974726248130400632900) (lf 765688906628022284) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107209818288) (lf 801737494722134064) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253525) (lf 900825489529700416) (lf 1253525) (lf 1253525)) (node (lf 12953526455) (lf 950337596096102412) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 936846588557803534) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 1071986461069115452) (lf 2056435) (lf 2056435))) (node (node (lf 10805747853) (lf 7084387477402337886232) (lf 10805747853) (lf 10805747853)) (node (lf 1614019) (lf 140751649767472) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 114361021759536) (lf 15369543845) (lf 15369543845)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 7379562420672666271798) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1098953083654209544) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648379043718676558) (lf 114360349851686) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 106507) (lf 900809546275553310) (lf 106507) (lf 106507)) (node (lf 12550824083) (lf 9150503900445091135552) (lf 12550824083) (lf 12550824083)) (node (lf 974919) (lf 8781442889593360089100) (lf 974919) (lf 974919)) (node (lf 8121131093) (lf 8707746005082144538672) (lf 8121131093) (lf 8121131093))) (node (node (lf 3691241495) (lf 1080971125838446656) (lf 3691241495) (lf 3691241495)) (node (lf 1531963) (lf 1062965520066510862) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 140751448162318) (lf 794719) (lf 794719)) (node (lf 17181884654) (lf 1071986467645800556) (lf 17181884654) (lf 17181884654))) (node (node (lf 86441664369572064459407374) (lf 7822320290746845429784) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747289221) (lf 129756532932670) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642341) (lf 13959954492) (lf 66528037642341) (lf 66528037642341)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (node (lf 7315218445) (lf 8855355989767643299894) (lf 7315218445) (lf 7315218445)) (node (lf 8707854107422429315212) (lf 1152999579327774732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958095) (lf 936845490925207594) (lf 1958095) (lf 1958095))) (node (node (lf 10671480967) (lf 900827140072210486) (lf 10671480967) (lf 10671480967)) (node (lf 134152768077988) (lf 8855365006862502707272) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510288981) (lf 114358605037580) (lf 6510288981) (lf 6510288981)) (node (lf 16712130791) (lf 1062947375842574386) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 954875284275494988) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575931) (lf 950352990869733412) (lf 4362575931) (lf 4362575931)) (node (lf 1876163) (lf 114359141892116) (lf 1876163) (lf 1876163)) (lf 3326211)) (node (node (lf 1368227) (lf 1080947480969609240) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 630578718649188360) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388489) (lf 140753327358060) (lf 132506789388489) (lf 132506789388489)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 11879669903) (lf 8855301948771138011194) (lf 11879669903) (lf 11879669903)) (node (lf 132505178595533) (lf 738667308863750156) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363537) (lf 1071950177185005610) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013707411) (lf 900822190994817082) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8855392031758801862734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117012018828214424) (lf 87970460172302) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 141303956300021) (lf 127550328651836) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1269787) (lf 6862900447727854010392) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702584) (lf 116009885745194) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 792727003643379754) (lf 7047258149) (lf 7047258149)) (lf 3375385)) (node (node (lf 1892519) (lf 9150422816960100646942) (lf 1892519) (lf 1892519)) (node (lf 128106595131529) (lf 1062937482117349384) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 8707655926492527198244) (lf 15906726059) (lf 15906726059)) (lf 3440973)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 12416491657) (lf 9150539910550412492830) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 8707655911099364409352) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 140751448342564) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2885804043) (lf 83569326710808) (lf 2885804043) (lf 2885804043)) (node (lf 1581233) (lf 1080966172667281466) (lf 1581233) (lf 1581233)) (node (lf 134704470204565) (lf 8707628891700623392780) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 1153022671488221232) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295441557) (lf 918841539252813888) (lf 14295441557) (lf 14295441557)) (node (lf 16711622839) (lf 792710505801580556) (lf 16711622839) (lf 16711622839)) (node (lf 2056347) (lf 114358739238926) (lf 2056347) (lf 2056347)) (node (lf 16846250171) (lf 140753461166140) (lf 16846250171) (lf 16846250171))) (node (node (lf 87971266199692) (lf 7822257240352062128152) (lf 87971266199692) (lf 87971266199692)) (node (lf 46734412161093) (lf 116010825252920) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 1098975076840013872) (lf 7047274567) (lf 7047274567)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3260777) (lf 1409392645) (lf 1409392645)) (node (lf 15772115115) (lf 864791190456238134) (lf 15772115115) (lf 15772115115)) (node (lf 114912724033677) (lf 1044949471886901256) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194347) (lf 1098969576328626214) (lf 16175194347) (lf 16175194347))) (node (node (lf 630797) (lf 954870333990141982) (lf 630797) (lf 630797)) (node (lf 8929061901273685835922) (lf 9150512907644345892928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777875) (lf 936846588423585804) (lf 1777875) (lf 1777875)) (node (lf 16443662549) (lf 1071971072335527984) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282175639) (lf 927851479636181027) (lf 12282175639) (lf 12282175639)) (node (lf 34638576115755) (lf 116008409333780) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457348696) (lf 87970862825492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17248952513) (lf 9003074085033454960744) (lf 17248952513) (lf 17248952513))) (node (node (lf 87971601760398) (lf 7600977376260437671960) (lf 87971601760398) (lf 87971601760398)) (node (lf 8412670170696942895236) (lf 129756533751916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196226605860044900) (lf 134151156957244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3277113))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 4094042125) (lf 9150512902146787754038) (lf 4094042125) (lf 4094042125)) (node (lf 12322848423038629232654) (lf 8707529812508821061644) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856913457) (lf 1153018273038991402) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 927828394254614662) (lf 927848737836482614) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499191) (lf 9150539933640156676168) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1044949472155336716) (lf 6510288969) (lf 6510288969)) (node (lf 2023655) (lf 101159230996536) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929301) (lf 954876383787122766) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244535) (lf 1062965521542905892) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892547) (lf 1062963871201722388) (lf 1892547) (lf 1892547)) (lf 3293449)) (node (node (lf 1315106069256880132) (lf 7084369466302363254814) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259987013) (lf 1152998479547695112) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 6789167521225479897124) (lf 15638241481) (lf 15638241481)) (lf 3293509))) (node (node (node (lf 1677795335) (lf 819738698689306648) (lf 1677795335) (lf 1677795335)) (node (lf 16040468623) (lf 7822320309438543102010) (lf 16040468623) (lf 16040468623)) (node (lf 1080978823360118984) (lf 8707601870102859120652) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057856721) (lf 1062942977796063274) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46730922074131) (lf 954865381221548067) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558553) (lf 1080980466318442580) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 140748226936846) (lf 680011) (lf 680011)) (node (lf 141303956283577) (lf 1044942872669356092) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1302683) (lf 7822131139562495524888) (lf 1302683) (lf 1302683)) (node (lf 106115288670369) (lf 1062965521945559082) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852564549) (lf 93469226287146) (lf 7852564549) (lf 7852564549)) (lf 3359007)) (node (node (lf 12282290311) (lf 7822284265248361283614) (lf 12282290311) (lf 12282290311)) (node (lf 8560226109437932765320) (lf 6493992579054663139336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 828752495416639524) (lf 16846250155) (lf 16846250155)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 15637881009) (lf 7084387493895012302902) (lf 15637881009) (lf 15637881009)) (node (lf 12249052438445024641036) (lf 828737102253850632) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 130307833233612) (lf 1153051257985663012) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11476770955) (lf 1116976278524944408) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 7600959383852160712768) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 6567833600744187363340) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846348531) (lf 1044931877553012784) (lf 16846348531) (lf 16846348531))) (node (node (lf 14295408773) (lf 954870336271843392) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 116007872462860) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 140747018305550) (lf 6510321741) (lf 6510321741)) (node (lf 1711434936395464764) (lf 1044949475913433156) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 120956615032972) (lf 7379562404179991855128) (lf 120956615032972) (lf 120956615032972)) (node (lf 97926681115941660810297348) (lf 116011630624828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 114361155977266) (lf 16040927463) (lf 16040927463)) (lf 3260715))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (node (lf 4094042155) (lf 7600959378354602573878) (lf 4094042155) (lf 4094042155)) (node (lf 130306960629957) (lf 140751448113160) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194319) (lf 1153049059096592422) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 1080971123556745246) (lf 1171471) (lf 1171471)) (node (lf 12013838485) (lf 1080969471202164800) (lf 12013838485) (lf 12013838485)) (node (lf 1728711) (lf 76969975185420) (lf 1728711) (lf 1728711)) (node (lf 1117027414004498644) (lf 9003074054247129382960) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12282224791) (lf 109957605818403) (lf 12282224791) (lf 12282224791)) (node (lf 94905178115550791936065562) (lf 140751649538068) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 843877) (lf 6494019607249497178132) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 106113677910169) (lf 9150503878454858579992) (lf 106113677910169) (lf 106113677910169)) (node (lf 6912860231) (lf 1099005866588143720) (lf 6912860231) (lf 6912860231)) (node (lf 13282196226605860028488) (lf 114362363936836) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3211583))) (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (node (lf 7315365925) (lf 1080963973644025910) (lf 7315365925) (lf 7315365925)) (node (lf 131405666967695) (lf 87970325954572) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657386792662138928) (lf 828755793951522858) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288440841) (lf 107214598307894) (lf 3288440841) (lf 3288440841)) (node (lf 34638441930791) (lf 7822347340931912024140) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973286937) (lf 140751448145932) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 1062950674377441336) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 101715631349897) (lf 116561319559252) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732417495893935570974) (lf 116009617293350) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1925283) (lf 90170691387428) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 1368103) (lf 8855256897381701435422) (lf 1368103) (lf 1368103)) (node (lf 12101460469257547055112) (lf 9002650693891923230728) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9150666052579048063176) (lf 8560054952304818077732) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342663))) (node (node (node (lf 4899151881) (lf 837753097467224088) (lf 4899151881) (lf 4899151881)) (node (lf 16040386703) (lf 7600977394952135344186) (lf 16040386703) (lf 16040386703)) (node (lf 696403) (lf 6494001588452941152268) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 1062963872678117418) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1243039678052057092) (lf 102265520914490) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1405158271937331224) (lf 950350789967396872) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 614427) (lf 8707601871202370748430) (lf 614427) (lf 614427)) (node (lf 9445854497302812229816) (lf 127557308317756) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10671579283) (lf 7084369463003828371480) (lf 10671579283) (lf 10671579283)) (node (lf 106115221553312) (lf 950360688256548912) (lf 106115221553312) (lf 106115221553312)) (node (lf 16443580645) (lf 1062942981286101034) (lf 16443580645) (lf 16443580645)) (lf 3490079)) (node (node (lf 12416508069) (lf 7527172388865490616350) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 8707601867903835865096) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 882795691481989156) (lf 7584194667) (lf 7584194667)) (lf 3539279))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 15637815463) (lf 9150485867354883948574) (lf 15637815463) (lf 15637815463)) (node (lf 99740291179273090748661770) (lf 6494019600652427411464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194637) (lf 1098968476816998436) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268778629) (lf 900827138058944536) (lf 10268778629) (lf 10268778629)) (node (lf 130853696225422) (lf 7822347331036307374138) (lf 130853696225422) (lf 130853696225422)) (node (lf 1728659) (lf 6567806579146423091212) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014928) (lf 9003074050948594499626) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295408787) (lf 1116994973108994106) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 1044951121154342920) (lf 1515703) (lf 1515703)) (node (lf 2056413) (lf 8707628892800135020558) (lf 2056413) (lf 2056413)) (node (lf 1007731) (lf 1071984262045827132) (lf 1007731) (lf 1007731))) (node (node (lf 10805797013) (lf 819738701508034584) (lf 10805797013) (lf 10805797013)) (node (lf 1597507) (lf 1062965522348212272) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 96767761154096) (lf 15906676901) (lf 15906676901)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 1044936279761125512) (lf 837769592691966006) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130306155323595) (lf 1044909887320457224) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648379043718709350) (lf 828753594928267302) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 13624500363) (lf 878301993499017246) (lf 13624500363) (lf 13624500363)) (node (lf 12550856883) (lf 7822338327135587500096) (lf 12550856883) (lf 12550856883)) (node (lf 680007) (lf 936845488911941644) (lf 680007) (lf 680007)) (node (lf 66528306159701) (lf 1062946276330946608) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691192343) (lf 1080969471201902627) (lf 3691192343) (lf 3691192343)) (node (lf 16711688377) (lf 1098994316951322636) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 1062963870799069198) (lf 14832804045) (lf 14832804045)) (node (lf 140754267586798) (lf 1062977069367787624) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 10551960982613777399830) (lf 9150449835259330035736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 130856044576828) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 1098979474886524984) (lf 1908841) (lf 1908841)) (lf 3195187))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 7315218469) (lf 7600977392753112088630) (lf 7315218469) (lf 7315218469)) (node (lf 8117504253868195217548) (lf 639588116927201292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 792726996932493354) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671480971) (lf 878304194132918326) (lf 10671480971) (lf 10671480971)) (node (lf 16443187349) (lf 9150503904843137646664) (lf 16443187349) (lf 16443187349)) (node (lf 2023575) (lf 1071933684510588940) (lf 2023575) (lf 2023575)) (node (lf 7986798647) (lf 1044932977064640562) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759285257) (lf 1117002671837872200) (lf 31337759285257) (lf 31337759285257)) (node (lf 137451504287898) (lf 107762877620292) (lf 137451504287898) (lf 137451504287898)) (node (lf 1892581) (lf 8707655917696434176020) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 352291) (lf 954846690329395224) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 140753864646772) (lf 15503794375) (lf 15503794375)) (node (lf 16712016103) (lf 134154378543220) (lf 16712016103) (lf 16712016103)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865974057385996) (lf 7600923351756606799930) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1071971074416623758) (lf 6493992581253686394892) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192107185) (lf 114360618287146) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 864793393975787578) (lf 1204243) (lf 1204243)) (node (lf 828762948696850582) (lf 1080976068271931468) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16711885001) (lf 1153052355886694412) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 8781713129760258621496) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969822186296669536392) (lf 131954482479200) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356228145) (lf 950357389318963242) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 792724804620124198) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 10847144912192639614982) (lf 7822257243650597011486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311039013061) (lf 87970057519112) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 792723698397610020) (lf 16040960235) (lf 16040960235)) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 12416589989) (lf 9150503881753393463326) (lf 12416589989) (lf 12416589989)) (node (lf 15772278987) (lf 1153014972222357512) (lf 15772278987) (lf 15772278987)) (node (lf 893005) (lf 1044949473765949476) (lf 893005) (lf 893005))) (node (node (lf 900803497552822404) (lf 954870333587488792) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583834161) (lf 954865382027067450) (lf 7583834161) (lf 7583834161)) (node (lf 102762089264516544363790356) (lf 7231889365801174908940) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464106941382832) (lf 828759092486406192) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295441557) (lf 900827140743299136) (lf 14295441557) (lf 14295441557)) (node (lf 106115288719513) (lf 950349690724188172) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 828740400788733966) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 1099008059235991612) (lf 2056427) (lf 2056427))) (node (node (lf 14832378005) (lf 7379535382582227583000) (lf 14832378005) (lf 14832378005)) (node (lf 1630403) (lf 116010422599730) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 1044931881311469616) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 7181131819) (lf 7527136373262611120182) (lf 7181131819) (lf 7181131819)) (node (lf 130305886871693) (lf 140746615652360) (lf 130305886871693) (lf 130305886871693)) (node (lf 1648378493627318350) (lf 1044926379994873894) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 5167489035) (lf 900827138461597726) (lf 5167489035) (lf 5167489035)) (node (lf 16308986035) (lf 7822347334334842257472) (lf 16308986035) (lf 16308986035)) (node (lf 581655) (lf 9002803818478277361676) (lf 581655) (lf 581655)) (node (lf 7852564565) (lf 1153029268558086192) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893331) (lf 1116998271643877440) (lf 10268893331) (lf 10268893331)) (node (lf 34638710399027) (lf 950350790772703252) (lf 34638710399027) (lf 34638710399027)) (node (lf 778319) (lf 9003056021156922195982) (lf 778319) (lf 778319)) (node (lf 16779231470) (lf 140753327751276) (lf 16779231470) (lf 16779231470))) (node (node (lf 88521357582479) (lf 900803494800850968) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670172896167502018) (lf 116012436979780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454227529) (lf 127554087092284) (lf 62129454227529) (lf 62129454227529)) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3342709) (lf 11074183301) (lf 11074183301)) (node (lf 4094042149) (lf 9150503894947532996662) (lf 4094042149) (lf 4094042149)) (node (lf 8707854109071898083468) (lf 6272559594774731063308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 8560081977201117233194) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955783) (lf 918834384642424867) (lf 113810124955783) (lf 113810124955783)) (node (lf 134152768077972) (lf 9150512912042392404040) (lf 134152768077972) (lf 134152768077972)) (node (lf 5973385289) (lf 936856484028383244) (lf 5973385289) (lf 5973385289)) (node (lf 16712130743) (lf 140749434241074) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988180) (lf 112163273048140) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575931) (lf 950356289404665892) (lf 4362575931) (lf 4362575931)) (node (lf 1876131) (lf 1044916484390223892) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 1400995) (lf 1116976278525444120) (lf 1400995) (lf 1400995)) (node (lf 15503777927) (lf 7231754255613330292744) (lf 15503777927) (lf 15503777927)) (node (lf 16175145189) (lf 747687702123823140) (lf 16175145189) (lf 16175145189)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 16040468651) (lf 9150449853951027707962) (lf 16040468651) (lf 16040468651)) (node (lf 132505178595529) (lf 7231862344203410636812) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363505) (lf 1098971775351881770) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013756563) (lf 900827140340645946) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685179542) (lf 9150539936938691559502) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 761931) (lf 87970460188686) (lf 761931) (lf 761931)) (node (lf 136905775554793) (lf 129749620342844) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2080595987) (lf 7084261376612771282968) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047702576) (lf 950367284923760682) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 801734202898137130) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 12282290311) (lf 7379562407478526738462) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035209) (lf 1098966279136378888) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 9002803831672416895012) (lf 16846282987) (lf 16846282987)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 15637880997) (lf 1080950779504492574) (lf 15637880997) (lf 15637880997)) (node (lf 59928551710789) (lf 1153018270757289992) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051044) (lf 8707908128071660404772) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5033287691) (lf 107212585041944) (lf 5033287691) (lf 5033287691)) (node (lf 1974449) (lf 1116994970223116346) (lf 1974449) (lf 1974449)) (node (lf 9003002018649834406084) (lf 8781415867995595816972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 96761184485424) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220741) (lf 927847087293972544) (lf 1220741) (lf 1220741)) (node (lf 136901614297241) (lf 950356287794053132) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126020867216195738) (lf 1044913185855340558) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 7852630077) (lf 140753863868476) (lf 7852630077) (lf 7852630077))) (node (node (lf 990879889287708812) (lf 837753100017549336) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 55531042086981) (lf 116012436881464) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 140749300826160) (lf 7047274535) (lf 7047274535)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 8855301946572114755638) (lf 15771984011) (lf 15771984011)) (node (lf 130306960662733) (lf 1062963870396416008) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194343) (lf 140748628918310) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758472331) (lf 86867861331998) (lf 13758472331) (lf 13758472331)) (node (lf 12416606373) (lf 954868680561950784) (lf 12416606373) (lf 12416606373)) (node (lf 1777863) (lf 828739301277106188) (lf 1777863) (lf 1777863)) (node (lf 16712114405) (lf 140751448440880) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 927851485340483656) (lf 10671546515) (lf 10671546515)) (node (lf 67623924949035) (lf 950367283447365652) (lf 67623924949035) (lf 67623924949035)) (node (lf 1585320401457348696) (lf 1062937482922655764) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956250817) (lf 1153051262549065832) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 87421510402190) (lf 7822338305145354944536) (lf 87421510402190) (lf 87421510402190)) (node (lf 8412670172895966150788) (lf 130856045379694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960349040712) (lf 17181179964) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309881))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 7315365937) (lf 954863183003811894) (lf 7315365937) (lf 7315365937)) (node (lf 12322920488879339945998) (lf 738678309214519308) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722695729) (lf 801734196187250730) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1006739465) (lf 954863187500105782) (lf 1006739465) (lf 1006739465)) (node (lf 34638441930803) (lf 1080973869248675912) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120967257) (lf 1062963870664851468) (lf 8120967257) (lf 8120967257)) (node (lf 2023607) (lf 882806686598266936) (lf 2023607) (lf 2023607))) (node (node (lf 88520954929289) (lf 113262784675918) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356244511) (lf 140751649669156) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892515) (lf 1153051256911921172) (lf 1892515) (lf 1892515)) (lf 3326217)) (node (node (lf 1351813) (lf 7379517371482252951582) (lf 1351813) (lf 1351813)) (node (lf 57729259986953) (lf 6272532570977943535624) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712081641) (lf 765702100633337892) (lf 16712081641) (lf 16712081641)) (lf 3342661))) (node (node (node (lf 4899020807) (lf 819744752580083736) (lf 4899020807) (lf 4899020807)) (node (lf 11476983951) (lf 900822186498523194) (lf 11476983951) (lf 11476983951)) (node (lf 131955422773452) (lf 8781388846397831544844) (lf 131955422773452) (lf 131955422773452)) (node (lf 132507057856689) (lf 140748897370154) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46730922074117) (lf 954865386523361338) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524816023607) (lf 1117009263874277460) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007699) (lf 6272631653468280750094) (lf 1007699) (lf 1007699)) (node (lf 141303956185273) (lf 1062957271447273532) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269907) (lf 711652310450946072) (lf 1269907) (lf 1269907)) (node (lf 141300197695665) (lf 1098994318964588586) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564517) (lf 882798996190953514) (lf 7852564517) (lf 7852564517)) (lf 3408159)) (node (node (lf 15503646887) (lf 864777996316704798) (lf 15503646887) (lf 15503646887)) (node (lf 8560262138234951729288) (lf 738665109706276872) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 936849888569131044) (lf 15772246187) (lf 15772246187)) (lf 3408207)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 15637815433) (lf 7379535399074901999670) (lf 15637815433) (lf 15637815433)) (node (lf 12249124496039062568972) (lf 936849886690082824) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131957302001868) (lf 765703200144965670) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 13624254603) (lf 1116982327987077144) (lf 13624254603) (lf 13624254603)) (node (lf 11289668611578869858322) (lf 7822320312737077985344) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9003002017000365523092) (lf 6789194529629104635916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 1062946276330930224) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 105559559241763) (lf 1237015) (lf 1237015)) (node (lf 1515673) (lf 950367282910494732) (lf 1515673) (lf 1515673)) (node (lf 794717) (lf 114358739255310) (lf 794717) (lf 794717)) (node (lf 1711434935858593852) (lf 1062963874422947908) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 120957017686156) (lf 7527136356769936703512) (lf 120957017686156) (lf 120957017686156)) (node (lf 97926681115943859833552900) (lf 14161674300) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 140749435043890) (lf 15638257831) (lf 15638257831)) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 3288686605) (lf 7822320307239519846454) (lf 3288686605) (lf 3288686605)) (node (lf 121509793800333) (lf 8707908112678497615880) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974511) (lf 9003074048749571244070) (lf 1974511) (lf 1974511))) (node (node (lf 2080497675) (lf 1116999920575774750) (lf 2080497675) (lf 2080497675)) (node (lf 16443138213) (lf 1116998268757999680) (lf 16443138213) (lf 16443138213)) (node (lf 2023635) (lf 882782497342455820) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 1153051258790969392) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 109962102308936) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 116009483894820) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 765693304540315668) (lf 876647) (lf 876647)) (lf 3195139)) (node (node (lf 12953329817) (lf 7822347312344609701912) (lf 12953329817) (lf 12953329817)) (node (lf 5302181895) (lf 140753059340392) (lf 5302181895) (lf 5302181895)) (node (lf 136905372803303) (lf 140750643003460) (lf 136905372803303) (lf 136905372803303)) (lf 3244351))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 7315169293) (lf 1116992771199860790) (lf 7315169293) (lf 7315169293)) (node (lf 131405532717199) (lf 114359947853836) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657386792527921200) (lf 8707691958588081111082) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 149534520999944) (lf 1080963977066709046) (lf 149534520999944) (lf 149534520999944)) (node (lf 34638307680295) (lf 8855365009061525962828) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901657) (lf 8707908114877520871436) (lf 8120901657) (lf 8120901657)) (node (lf 66528440295481) (lf 140749836877880) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 119309428072601) (lf 1080980471888609364) (lf 119309428072601) (lf 119309428072601)) (node (lf 1432179870104240182) (lf 1062965521677123622) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1990851) (lf 114360216453156) (lf 1990851) (lf 1990851)) (lf 3522833)) (node (node (lf 1324087979878400006) (lf 9150404802561591132190) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 12101532535098123534344) (lf 666607515668217864) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1925227) (lf 8707628904894762926116) (lf 1925227) (lf 1925227)) (lf 3375433))) (node (node (node (lf 9740205143286557491204) (lf 837759151089598488) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96768433111182) (lf 7822338323837052616762) (lf 96768433111182) (lf 96768433111182)) (node (lf 679955) (lf 747674507984289804) (lf 679955) (lf 679955)) (node (lf 141303419314385) (lf 140751448391722) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1243039678253408260) (lf 107214866743354) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1405189058732695606) (lf 950352988990685192) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1007643) (lf 1153011674090078222) (lf 1007643) (lf 1007643)) (node (lf 9187586568371679461560) (lf 129756331606076) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10671579275) (lf 7379517368183718068248) (lf 10671579275) (lf 10671579275)) (node (lf 140750441873584) (lf 116010288382000) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638241477) (lf 1098971778305130538) (lf 15638241477) (lf 15638241477)) (lf 3522847)) (node (node (lf 11208532105) (lf 7600959365160463040542) (lf 11208532105) (lf 11208532105)) (node (lf 5302231115) (lf 1153011673687425032) (lf 5302231115) (lf 5302231115)) (node (lf 7584194667) (lf 114360215633956) (lf 7584194667) (lf 7584194667)) (lf 3375445))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 12416508041) (lf 7822338308443889827870) (lf 12416508041) (lf 12416508041)) (node (lf 13893214411) (lf 765686707470549000) (lf 13893214411) (lf 13893214411)) (node (lf 925805) (lf 140748494700580) (lf 925805) (lf 925805))) (node (node (lf 110511187370117) (lf 918841536568459288) (lf 110511187370117) (lf 110511187370117)) (node (lf 130853293572238) (lf 927843784262795322) (lf 130853293572238) (lf 130853293572238)) (node (lf 1744981) (lf 6789167508031340363788) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 1153051258388316202) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14295408787) (lf 1116994970222878778) (lf 14295408787) (lf 14295408787)) (node (lf 12416639129) (lf 1062965519663857672) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 792711603769704462) (lf 1810587) (lf 1810587)) (node (lf 1007723) (lf 1099005860212703292) (lf 1007723) (lf 1007723))) (node (node (lf 10805797005) (lf 8855256894083166552088) (lf 10805797005) (lf 10805797005)) (node (lf 565315) (lf 1071953475720077360) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 96767761170480) (lf 16443547845) (lf 16443547845)) (lf 3326245))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936280432230536) (lf 8855274924974350483510) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 114912724082829) (lf 1062924286098374664) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143666995278) (lf 91263626346534) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7453250302387237781643) (lf 878304192522305566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 918839883542921280) (lf 12282388627) (lf 12282388627)) (node (lf 974931) (lf 8560081960708442816524) (lf 974931) (lf 974931)) (node (lf 7852679253) (lf 140749300023344) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080563219) (lf 1080969474624847936) (lf 2080563219) (lf 2080563219)) (node (lf 136902151184537) (lf 140751649472524) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810645) (lf 1071971070053826574) (lf 1810645) (lf 1810645)) (node (lf 17181917430) (lf 1071984268622545000) (lf 17181917430) (lf 17181917430))) (node (node (lf 10551960982613777399822) (lf 7527172385566955733016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 134154579509308) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642343) (lf 10737926204) (lf 66528037642343) (lf 66528037642343)) (lf 3227955))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 4093992973) (lf 7822338321638029361206) (lf 4093992973) (lf 4093992973)) (node (lf 8707800064226900869260) (lf 936826797213990924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 792726997066711082) (lf 1958119) (lf 1958119))) (node (node (lf 113810124955787) (lf 864791194952532022) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443023509) (lf 7822347338732888768584) (lf 16443023509) (lf 16443023509)) (node (lf 1108004269683425430) (lf 1098955282677465100) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16712130803) (lf 1062947375842558002) (lf 16712130803) (lf 16712130803))) (node (node (lf 48932092846101) (lf 927853686511222860) (lf 48932092846101) (lf 48932092846101)) (node (lf 137451504222362) (lf 14161674400) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925349) (lf 1153018271562596372) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 417827) (lf 8855392002071987912728) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 6272523563778688778248) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 17181573280) (lf 15638257865) (lf 15638257865)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865974057336844) (lf 7822284280641524072506) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 1071970524325265550) (lf 6789140486433576091660) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419363561) (lf 1044928579018129450) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422724115) (lf 878307492936286266) (lf 3422724115) (lf 3422724115)) (node (lf 1107986675685277862) (lf 1117004865827766348) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14564270233) (lf 792721504877281294) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543862660726840) (lf 1153051259327840312) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822190145161576584) (lf 136352529055840) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738222010417) (lf 950360687853895722) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852597349) (lf 91270203015206) (lf 7852597349) (lf 7852597349)) (lf 3293461)) (node (node (lf 1499303) (lf 837756398552432670) (lf 1499303) (lf 1499303)) (node (lf 128107132035269) (lf 882793497022201864) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 936845490522554404) (lf 16846266603) (lf 16846266603)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 954849988864278558) (lf 11879620745) (lf 11879620745)) (node (lf 13893197963) (lf 792708305234821128) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873101) (lf 1062963872275464228) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1138699) (lf 83569326448664) (lf 1138699) (lf 1138699)) (node (lf 925745) (lf 8855392020763685584954) (lf 925745) (lf 925745)) (node (lf 102762974726248130400632852) (lf 936842190377009164) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818463007429755056) (lf 936849889374437424) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10268876933) (lf 918839882200645667) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184567) (lf 950350790235832332) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056395) (lf 78069486813198) (lf 2056395) (lf 2056395)) (node (lf 2056379) (lf 140753326932028) (lf 2056379) (lf 2056379))) (node (node (lf 14832377997) (lf 7527109335172172431384) (lf 14832377997) (lf 14832377997)) (node (lf 1663171) (lf 1062965522482430002) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1062946279820984368) (lf 1892455) (lf 1892455)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 7600923349557583544374) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510062301381) (lf 114358336602120) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194347) (lf 1062940778772791334) (lf 16175194347) (lf 16175194347))) (node (node (lf 106501) (lf 918841536971112478) (lf 106501) (lf 106501)) (node (lf 102816619585683) (lf 927847082797678656) (lf 102816619585683) (lf 102816619585683)) (node (lf 974871) (lf 1153018271025725452) (lf 974871) (lf 974871)) (node (lf 13724918087124272316500) (lf 1044949474571255856) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10671562903) (lf 1116999922857476160) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399019) (lf 950352989795991572) (lf 34638710399019) (lf 34638710399019)) (node (lf 778271) (lf 765699907515662356) (lf 778271) (lf 778271)) (node (lf 17249018097) (lf 140753461969006) (lf 17249018097) (lf 17249018097))) (node (node (lf 87971601793174) (lf 8855337958876459368472) (lf 87971601793174) (lf 87971601793174)) (node (lf 7822338331541218279556) (lf 1062965523690389572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 129753110380604) (lf 66528037642313) (lf 66528037642313)) (lf 3178809))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 3288637453) (lf 7822347328837284118582) (lf 3288637453) (lf 3288637453)) (node (lf 1695823) (lf 6493920523659648335884) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 8707655929791062081578) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 918834384642531382) (lf 13892706439) (lf 13892706439)) (node (lf 134152365310100) (lf 954873078608461896) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120901717) (lf 8707745985290935238668) (lf 8120901717) (lf 8120901717)) (node (lf 2023667) (lf 936856486578520114) (lf 2023667) (lf 2023667))) (node (node (lf 10330573028832560988168) (lf 1080976073842098252) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499771) (lf 116009483075620) (lf 499771) (lf 499771)) (node (lf 1925351) (lf 1062930883168141332) (lf 1925351) (lf 1925351)) (lf 3178761)) (node (node (lf 1466531) (lf 9150666008041444212760) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 936825697433911304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 936839992964333604) (lf 136904835899593) (lf 136904835899593)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 13087014947) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879637135) (lf 7527172404258653405242) (lf 11879637135) (lf 11879637135)) (node (lf 132505178579145) (lf 936838891842076684) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 140748897353770) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 918841538850160698) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 1080977167783559246) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007709) (lf 114359947870222) (lf 1007709) (lf 1007709)) (node (lf 141303956283625) (lf 17180377148) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2080595979) (lf 7379409281792660979736) (lf 2080595979) (lf 2080595979)) (node (lf 1441187619047669808) (lf 116012436766762) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 828755800662409258) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 15503646887) (lf 7527136360068471586846) (lf 15503646887) (lf 15503646887)) (node (lf 8560262142083443769540) (lf 140748226887688) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 1153018272636338212) (lf 16040943819) (lf 16040943819)) (lf 3490125)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 15637717129) (lf 1116979577060327454) (lf 15637717129) (lf 15637717129)) (node (lf 59928551661581) (lf 801715504489578504) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152652) (lf 8781713118765142343716) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9597722763) (lf 1080953530968047640) (lf 9597722763) (lf 9597722763)) (node (lf 16174817457) (lf 9150666026733141884986) (lf 16174817457) (lf 16174817457)) (node (lf 8117540287063797563540) (lf 9002776796880513089548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 882802288551755824) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408773) (lf 927848738507571264) (lf 14295408773) (lf 14295408773)) (node (lf 1581241) (lf 950357387305697292) (lf 1581241) (lf 1581241)) (node (lf 1810525) (lf 1062927584633257998) (lf 1810525) (lf 1810525)) (node (lf 1711434936395595868) (lf 114362363183166) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 120957017735316) (lf 8855274908481676066840) (lf 120957017735316) (lf 120957017735316)) (node (lf 46734412128261) (lf 1062965522885083192) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 97867272781874) (lf 7449927719) (lf 7449927719)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 9150449851752004452406) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510062301325) (lf 1071971069651173384) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192058063) (lf 936856485773213734) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13758472325) (lf 107212987695134) (lf 13758472325) (lf 13758472325)) (node (lf 12416606357) (lf 8855392024062220468288) (lf 12416606357) (lf 12416606357)) (node (lf 2023641) (lf 936849886958518284) (lf 2023641) (lf 2023641)) (node (lf 16712114389) (lf 8707908134668730171440) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159251) (lf 927851487487967304) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 1044951121959649300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556818524) (lf 738671706776043540) (lf 193520556818524) (lf 193520556818524)) (node (lf 141303889133760) (lf 1153055660595642472) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 10805829785) (lf 918817893310365720) (lf 10805829785) (lf 10805829785)) (node (lf 1630279) (lf 17181597904) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 13959954494) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 7315267597) (lf 8855392018564662329398) (lf 7315267597) (lf 7315267597)) (node (lf 12322920488879339913230) (lf 765699906978791436) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 8707664936990316838954) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3288457229) (lf 954870335600754742) (lf 3288457229) (lf 3288457229)) (node (lf 31339772796967) (lf 1117002666804510792) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 1071971069919608844) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 114361557811256) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349911) (lf 1080977173353726030) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356211743) (lf 950352991003951142) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 765702107344224292) (lf 1990891) (lf 1990891)) (lf 3293455)) (node (node (lf 1876133) (lf 7527091324072197799966) (lf 1876133) (lf 1876133)) (node (lf 57729259970569) (lf 639585917903945736) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 765702100767555620) (lf 16175145161) (lf 16175145161)) (lf 3211591))) (node (node (node (lf 1677795333) (lf 819738699561877528) (lf 1677795333) (lf 1677795333)) (node (lf 16040419495) (lf 8855337977568157040698) (lf 16040419495) (lf 16040419495)) (node (lf 131955422773448) (lf 1153011673955860492) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419347153) (lf 936856486041649194) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1243006692703223812) (lf 954870335869190202) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279136281) (lf 1117024657037197408) (lf 66524279136281) (lf 66524279136281)) (node (lf 679963) (lf 738668408241160206) (lf 679963) (lf 679963)) (node (lf 141303956054201) (lf 1071964470836232252) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269899) (lf 8855148807692109463576) (lf 1269899) (lf 1269899)) (node (lf 141300197695649) (lf 140751649718314) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778560549) (lf 114360619106346) (lf 6778560549) (lf 6778560549)) (lf 3440927)) (node (node (lf 15503515783) (lf 8855301933377975222302) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769480) (lf 7231862342004387381256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 8707691955289546227748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440975)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 828759099600830600) (lf 7527109351664846848054) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12249124504285601153036) (lf 74770951929864) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 792724797909237798) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 1116976278525206552) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357227327522) (lf 900825485033406528) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 729159) (lf 792710504258076684) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 1071953475719888944) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910035) (lf 105564055797824) (lf 1677910035) (lf 1677910035)) (node (lf 2039993) (lf 116012436520972) (lf 2039993) (lf 2039993)) (node (lf 6241820749) (lf 140747018321934) (lf 6241820749) (lf 6241820749)) (node (lf 1711431637323710524) (lf 1098992671441977412) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1302559) (lf 7822284261949826400280) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 127557509644348) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 101165807665208) (lf 16577781927) (lf 16577781927)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 7315267627) (lf 900819987475267638) (lf 7315267627) (lf 7315267627)) (node (lf 130305886822541) (lf 1153051256106614792) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194319) (lf 1153051258119880742) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080497671) (lf 837769590141796387) (lf 2080497671) (lf 2080497671)) (node (lf 16443138197) (lf 9150666030031676768320) (lf 16443138197) (lf 16443138197)) (node (lf 1728663) (lf 114358605021196) (lf 1728663) (lf 1728663)) (node (lf 8121147507) (lf 1153055656837546032) (lf 8121147507) (lf 8121147507))) (node (node (lf 6715326495144419672198) (lf 109957605818435) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001260109995) (lf 116009886548010) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 8707628896098669903892) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 105563922088088) (lf 927825092565123096) (lf 105563922088088) (lf 105563922088088)) (node (lf 6912794631) (lf 1071986467847127148) (lf 6912794631) (lf 6912794631)) (node (lf 132506789404873) (lf 127557308776552) (lf 132506789404873) (lf 132506789404873)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 7315365901) (lf 9150666024534118629430) (lf 7315365901) (lf 7315365901)) (node (lf 1071971074416656582) (lf 1062937482385784844) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192107241) (lf 1153022671085568042) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 149536802717708) (lf 1080971125167358006) (lf 149536802717708) (lf 149536802717708)) (node (lf 93696104730989123407855638) (lf 954875277631717452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368585) (lf 1153049057351761932) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 1044949475108126776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6789122479188201341064) (lf 1117009266760155220) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 1098994318696153126) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 1062939682751217700) (lf 1597603) (lf 1597603)) (lf 3178773)) (node (node (lf 1324114369164140578) (lf 7084387480700872769566) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12101532535098123517960) (lf 936830095480487944) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449976939) (lf 8781415881189735350308) (lf 7449976939) (lf 7449976939)) (lf 3408201))) (node (node (node (lf 10268778631) (lf 837753098071392280) (lf 10268778631) (lf 10268778631)) (node (lf 130853696258214) (lf 918836585008037946) (lf 130853696258214) (lf 130853696258214)) (node (lf 1745107) (lf 936839991353720844) (lf 1745107) (lf 1745107)) (node (lf 141303419314353) (lf 8707908131370195288106) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268876947) (lf 1080966176089964602) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058262908952) (lf 950356287525617672) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 104576584825608356753915930) (lf 747675607495917582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445854497302006923448) (lf 130855843250236) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12550660251) (lf 7527091320773662916632) (lf 12550660251) (lf 12550660251)) (node (lf 140750441873568) (lf 950367285326413872) (lf 140750441873568) (lf 140750441873568)) (node (lf 15638241445) (lf 140748898172970) (lf 15638241445) (lf 15638241445)) (lf 3178789)) (node (node (lf 15637733541) (lf 7822320294045380313118) (lf 15637733541) (lf 15637733541)) (node (lf 7181279307) (lf 747672308961034248) (lf 7181279307) (lf 7181279307)) (node (lf 893035) (lf 1044925280483246116) (lf 893035) (lf 893035)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p36928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a41378c0917b20ccc049822f0f32213c3d3829e8f13000c5fc826d0f1100a60148b0318693fae1968c229607000c5818bf88f13091460441d38382074a014c029185e20c460c800317f207046118241181209ac1348bd91802016416e81e50f1221743bf81d2800f0794003822e8f771eec6084fe9813608da7bcc2db0b2e3de27f3c0a30a293f962f38fc89fc713140b24fe189d21ebe36486fc83bf07043d787b310ba20f43c4878303be077429d800103a53f7e03384c69fbb1d9441e87829faf1b347dac4e50bb21bf27bcc1c103bd30c629e81e49063000c5fc8831186a2c0e12d8c2290633de4581817910612c0e7bc800317f20cfc7eb4831960620c47e48c31179d1f4e40987d29863000c5fc8259184520c67ec85eb1062000c5fc81c104d209b41358c01186e2f642cb80591f6a185c2b18583186200f40e981e11fb73ef43bf4fd980062fe47ebcc090482308a7e4c42d088214527e3c3c507ed3eae21585149f4f16542db4f79839e000c5fc8c2304b2090412d8bcf181230d45efc09b1f4d21361e38026876b0e1c244839a805316040018bf9005200f401c803518622f7c5e7838b09260ed2418cc1100062fe43ddc24d18451e8e26f84c68e9b013c7bc47018e9a213237cc6f9096e1c023a2c84f10611cfe2f286148e7b060c0c080268e77178c61b47398e72002a30ec18106890fe60e182d7053d0d6e39e800a800b161430a400387f230447e483f9182207246118253047609545e78c09186a026c2f5823706563f5c6188003070e001461c82c705860af45ef8c1d18320d9c0e380e70c3a300413a8c2f17b20b5414e87a50f521cfc3a287bb0e860d6c05e80bf001518760e382d7053a1e9439f878b1fb230ba002cc2307f2304412a8c35047630242f581c904a62f3c04d823706563f5c6188003000a30740fd8215056a0b0460083f318322f7c0e18fab1f8d0016581809b0bd6072411b832b0092001439d87890f46187460c833f067a0aac6178fd9180207a4013838f0a2a110430d4fd983860b6c0ef81dd0b2e016461b827917b13f5632985b28c3b071c3498fd5053d00162f58fd7186215cc30e40038006001401d8bdf058e0aec1608c39183230742b9869305461e8c39d861d905a185461d864d0cc219c461b8c330dbe18727ebc43f0c353f5616a8c2e9fa717cc28a4fd19f76186a7e7c5e70c353f361c583b5887e0ed27e5c3870ae612241ce4429887610a428a4fc78d26039c7e34fc98b0a30d412a8c229f8f03ec151875f1f8b21743d14fc38a1e11227e0c38b07693efe03684c69f7b21743c447418e821e32415c5430e9a20aa7ddc5e70bd214527d8c13d05d91e5e42f879687f307e41fc4f9f8f461cec3af80fa87f3308c61783f918723e7c1968fb09f731d143d44fb782f20d127cfcc01041a307461782db07f230e40e18f9f17be084415e8c3318321654073829d0f4a1cfc3c581de9f6b19e461d4fb38f4621743d74fb1857a30621fccc0107f2083460e82db185d3ebe1c580510b160ec27d6c5570c293eae243848918623ea61c580510b160eca7d3c5eb046d0fe660081c31f3e2f7c1068c1d042230cc2b386df0b2a0fe4243848918620e2c028858b07660f442db8fa710590fe66008211186616541068c1d0dbe159c3508f9f17be2c0c7d48c31071601442c583f90b6616dc32683d107660ec4292849909c230ec5f483790e6d0fe60e1882d105e1cec39f87890ec20fe40008faa9f5308446198595041a307436f856703863e7c5ef803b1f5219342d9882d105e1cec39f87890ec20fe47d5c00901f53ea67cf8bdf007608446198595041a307436f81c31f4e0e1c2b387cd105a0e742d984130c0a186461a47678386077a3a4c7490ecd3e9e39d878903bd1e5642e87949f4b17ac30a4f9f841a30747cf8c350b0a07e410882bb058e30046198c23183230e40e1859505ae1a4c61d86790c2a17ac604833103be0a7c7d1c78b1f43217c3d24f9f9f3e2f3c0c58be89f3f097c611444d89721bf2223c44d0a06111a7cecf6f03353e6e26f8f998a4e12627cbc5f5014a08da413c741104e150a30ec5910b65186630c85470c393e560e2805903c13e4e43687729f2315f42ed4f8f8e1e29aa7c6ca1901822bc27c5c0570b2a07827c4c227043e15fc2ed4f8782ee3e1605285149f071a642bd86ba9f030dbc7bfc85510ae1f123f1c8470fc51a6e26385150d361c342b04f7d86923dee38987110ac105f60be802687f316540f143f387f212d41f94f798716124c2c383b49eef0e2c219858b02320ed27bac5ef0bda14527b9c40d0a2a17b42334f7189ce05927b7c17502ee009a7b6c8170b7721943ff45b98b7614ec2dc4f6b82fa029a7b4c865102d3d9e1fe841a9ecb103c2334f63898e1c8428a4f61863a044c0b24f5f8786101c23484609ebb1c3c3944f5b880e110a1a1c6d502d31c3c3968279068d057e0b484b902bd0d061a1851306813d662c885e30c4d3d5e09a817b03693d562bd85da9ea705fc0d74f51898212dc7a7c08b07e93d3626e82f70dc93d2e0db8f429e830d5c7a04f49898a12dc045810b1e8f0c740b24f458a56132c28c85349e8705cc0d74f418256069279fc51b08353cf629584d70a713cee28d8c6d8a5614c626b853097ef026404e8514979b2fdc01a802f17992fde636802b17ed) (ReplayFast.packedGroup 6 0x3d0285bc4e9216d438e0dc8f428f4f11fc3d34fcb80763f2a7ebc3131fad0eb61c583ac87670e2c1d9469f89061a7a077c48501dd127623f849c892f11fc24b449b88fe126a208c38f08210ebe1c583ae87630e2c1d843cf871a0f3a11bc1cd046d2fe60018bf88567073c15950e1837240027fec6cf1ff92f7e0e68bde9f2f07347cb50df8e1a1c2c31a8c31201e1be224cc4e10a4e11fc08c8498a1bb0f1426350db8c0a3cb286cc1a309f6114a24cc6b70931435e26b85318a56053c8208530a1ab11fc29386a102321262869c12505c543461e184c6a19f1b2486150cd89122e22865c8690fdf207c3f750c98f9621a27f5c3b91ece0f6c7f587e8a18f1b2439790c2a08b0c840999044a18b1b2419086fb0dfe1ac461850c38e1e1c9a29ac52b0a6941e61839078a18314bc09081a4a17f3dfc1b450bd81e2409a3f0c8570fc142ee82081488edf1dbc42b87c506d542e631e8728a16f1b3418a86fea16b0c8437c50b38d861b9a858c1510fb9123623d848ca14f429c1b8506d8a5e41b2857c3b907b942b60e482caa1571b2437d47478016204c3a350478a5e411a854c1210299201623d80f1091d1fce1e190328f97207c402475d8f961d720a8c86d0fe505260a884a30291429e0a690a5a07e1f1224ac47f09291e6e23f879aa1472084850c7c906e121164238844a0fb12e426286fa8f770a943dd4bd997b20592581c52f16051eee18387ba90c741f4431483186aa04841b588311fd9427e7f787c2a1131c3c844434382fe0d0c84c507f89ba41fa833d0670dc94276078814aa1371ae42b05039823640e284cc13b212f05fc0da5095898613041745093852e0df2847c6d5211d42462038514a11f1e34846c70f210b4214396508b8a22112a844c1792011421e5bd8514a10b18f439b5083816e066a840c589059141fe0a687710dc941f6432885285cf0a941a0826905cb0b9426282e6a0f71ccc1bf504fa09e1b8283cc10d0266138c0b150778a0a141c1a2507588f61aac2475073869a0daa838c0f120df05e40cb504d82660c1c826506d834a20c41b7506b854a0c1c16650698c9e1c5a833c5bb10a530e629584d50a3a30e27cdc47f1f354196071828906f51ee643287b8a0c711ec1c9848aa0c300fc05c47ab90da1eaa82fc8530dc93fd62938ff4a04b190c7f9480790da201c2584ff38d9e1b4c2b0477386ae1dcc8124f9988fe3e623b9c773069a3fca3e4c7cb0f911fe642387f8a0bb01ec0a7505b8632057a82cc5af0dcd40060b99000a0af120c28a505580f6001a829cbf7004d41460628026a09f12ac1ee504d8216058a825c4ad0295412603d814a8a67134c2995015898a3d4a40ec7c10f8e21b440f8773103a40540d250478a62048441081a50efb1f2c3be5045854a1b3417447ad90ae1eb2821c14d2083206481fc8570edd40f63028f38a0771b2c3638560a07304140134b039606069281bc86510c61c7281ac7c10f8e21b440f8773103a069427885349e9704bc7a550338c76117a818c1af0a261c9a801d0030ee540be386870b0ac13ff6241870b0d3d1dee3bd8ffd06d940b6387872ca05311fc814502b876e131a814c5250931409e23f8498892b0e7c24a502582563fb2811c51d0a56205429b4da18af218526c3cda106ce361a810c47f0929407e40f881ca03b179432f81e4a03704847f650198c7a1caa80bc3c7098d30c62e48c30a02b128c29a50138c86191c2b050118be2191c807c6b10d6a1582806c2a50681402e384834d0e3540261528344a00f18bc31a8560a00b13a40b1500390da2052800c13b035d1db6268847b0ed93ffe7a2836b103a3ff640f87c69ff71b3409d82a506120ba27fcc10b032d3fde1c086f306f53fd608681969fe721b43e0836a81ff042407f80269fe330dc38d4fef90ca218a7f6c52f06aa05c40d24feb90ca1f7a400c85710013fa623d84cb091e1ffe7b68f448edb123c0a687ff10ca1db27ecc70f0d921cc43934f69825e058a61cc71b0a6a30de7b4886298631b242de85610e1a30763178724983304cc0b14c01854a0ba25ecc07101c1216640e881f10b12c0e1b588318ee621b43e047bb82661b5417447a9825e3d4a3d3c4df0a4e125a3cdc525073e125a2d0c2f909ba053a2cfc5a10b3e131a3c6c70f0f131b54393400780062fe400387ba8ee3216439dc81f0ee107962bc8616805307347f44007985e20c460c8feb106230640148c390d26000c5fc8c2f038207946048007180209bc39d8bd9012608bc3cc884f0f4e0a7c16a82011839001e0f28c09106230640148c390d26000c5fc8c2f03820b7414f87a9107a1e3c3cd878917b209cc61b85e30b2e001a3c4c09300b230c411741e5906230640148c390d26000c5fc8c2f038209ac134826d17b2300461b82dd00b2165c14f8fa303c900a60018bf90f1200a42b185710ad630d461986751f4a3f623c4c5dd0f1a30dc3c48c350f4b160433286148f1b20c460c8c2f1fd6000c5fc81c10e76300429e8831183230bc16e85e3181209ac5ec805903ca1e2c42f87a50a820a7a39dc26904e21cec6044029985e20c460c80290f1a0b746008271186e16441028c328f1b30bc4188c1900062fe40e08b03186e09b41388273181230045ec833300b2024c1178799109e1e340ee4b038a7e30bc4188c1900062fe40e085971802)) (q (ReplayFast.packedGroup 6 0xe3c28a522f8462009a916c5890d7548ae31e8f5ca45343bc42c8f44a44f0e442225225a0063d12911c5d10df148863558770a43f192c395521d8b3640ba90dc4c503694866323902ea42f3d141ac8171102a3e4c8724c01897212dc600521583ce0882909c089004d174e2e385d30ac148463a5800aa41f07a410f520d8b02482e2f28560a41321647a650ab8e6242aa903c64b0509481640587d30731480e2e983a107dd47f600791fca4031c3c1a251ff8e76053a8fec529016a3e728c2c0c1230a11528fdc5d90dfd47e606e81a3015205ac0cd51f784660d1a8fac0c101b947ce06081a2a3e314a428a51ef903240fc40a87ab024a05340a780f100e20b34113829b03b60b828f6c29306f93f962048529088a110c0c38fe49a8f3ab42448d468c8b175437c46418c8a19042b051eb8b060ec28f4c08b0761479e1e784c6a3cb0304896511d8916447421051e38e121efa8c7d18f03454786205844aa3bf1df442d51dd9ede009c05a8194a3b7407c29a51d9863a057a8ebc0c119dd47563f486e4a3a745d40cd51d189820fda8e7c3c308bd473627c841ea3971fa43f090eaa2d318148b48418a393407c29b51c780fe04c48cc51c5896e13140b051c380960eba8e0c4c502c546fe05b8026a37b012c2c383b2a3770ee47bb51b989d2175419486fea16b175485a51b7836a46d606280cb004d44862358407224146ce2948f6f032d46c61dc915a9eb711ac7ad51af8e5e1b2437f51ad83d201ba8d5d0030a6946a620591a78bf2112a8d2c6c90e49468e22b80d90cb5468625a84c302c9467e2e88560a33b192c233512b8fc21fa4895519b880e119a8ccc4e9065205928cbc58b1f8146561648f8305a1464e2628166a3231fe440d518f895a114a8bfc10b22fd463613b8231043e0754013518b86b205c48725189897a14528c3c45708aa12b48c2c4fb0345460e1e18474a24b44947b851818bca185a8bfc32102bd45f60318220a2f713042335179a0ce123a8bbc7470b4e202a8bac04b076143268648716a2e740fc89c5171812e02e28b7c4c5035d45b61dc80c122721f841ee504b87be0f74244904aa2d7107c8b4c4f90e2d0b161628196a2cf0514247512589ca130c26283f5224a1bf289bc4db0d4212741c883df226e0f6a8b2c4ad029d458e0f786d70b45458636a872ca2bf017c046515d8242456e060883ca02f1fe43bc406780ce405a8acc439017120163508804a2af137c08c879aa2ab12bc372515389821bfa8a8c30521e9453e022803f088d453636882a90d3d452e1188346a2932fdc05c51478ac218c6206863108bd451619f8514a2870104046514189fa1c5a89fc57b1eaa44f62a886baa277192c23142a7826e0a9a898c0b5226144e63bb87f71079217642e85148ee344bc3b88f4ca26f12b489ac6df029d42f635090bc88bb3dd422e8410a1670bdc85951338726447a892c6a1224944c62058444a25f049417b814ea25b0ee4229512b8d56413e2d7904ea253160437e51278b021852892c3910915448e2048514908304f442051218c7e118a88fc5190d563db67a28f6d091544763f68802a23712342dd88170a69446608c86baa22f04d401351158c0a1962889c4e50bb2444661883f4a21f01c41ed510d8b4a1bf2153c2a701dd442e2c383b0a213101c22f505f81760ee422b476d89a21aac290848f0eda16ec257905ea20f13ec22951058a321aac881c5351eda123a880c13501dd43fe24e8faf05a143f63a3880aa1f70f5440350f98afa0ec287bc1e7050943d60f382ec9f6307b47d850eba1d61b827f4c7e91fd243a41c886a1093943ce0f38226a1e317c411b50ef8d563d3286cc14f207e4362876c8590a7143ae25583d8a1d316bc37450d9903214e2862c1a3206b3e4c40a85389fd31f843f485af07b212ac3734f7787fa11427b0c1e7054a0b92618c4c10df921b60f382e490cb109428a485f83ae07547e0485d8816009a42bc6a10e2d21560208045092d213e03284c6908f1a84078849a908304dc013483d8a5a436241cc4e9218920de2959034903b14ac40e48298e5e30c2412c5191fd1208e0248f768fe711b43f9481f8bce1852409c4e31ec1069e29781a683bb070c0ee45398a5614e2150c1c705410a7e0e3829e8547071c151429d838e0a720f0c1c303c108be0e2822e87330e1c1cc439b870e0e6a1cec3870739114e2968452891f11ec247448b88f6122a29bc52b0a6d06ae29781aa834714bc0d141a98a5e06a222bc52d08ad1146296845088ab14b422a44ff903e13fa3f2c81f0fc91d8e42787629013217c404435b90be0d6a3e7c85f0f9d1d8642f87608f03217c3c047ed908e1fb23cfc8470f3d1d6e423875a8963215c25847e990ae21523edc8650fb51f9e43287e88f3b21943ce47bf90da1f9a3dbc86d0f6d1d2e3df874a90231efc420480f8f7e20da3eac7bf0fa90f0640983c08eaf204c3ab475390261d4a3d9c83d0f651d9641e87648a8721742a1473990ba1ce2406c85d1071150e4118542901720a42a14809904a150a27fc81109fd1f9e40684fe8fb7203c27f44b1901612c23ecc809096110163f3840487831f641e047d78fae0f023a5c7db0781002e3a5800a8e871d0c00550e78b2a078e0e181e28a6714ac29950e58256069629781a4892b137c29284949e9b1b0c7a64f418a5e) (q (ReplayFast.packedGroup 6 0x12a43df40a188fe149c28a80a108b93da60db8f68a7370b4416486990d754e6621093771e894e5e1c585270232125a9cac3fd22594e4e240838d09d21b242634d879b0e0d841b18d82a72339ec758823b1df94e3e26b84d112b54e360548192a7171834303894e9e67176c9768f32a7131aac79c53878a4e4bfa79bc6ab1e6d4e1619386c90e624c6a9c1c38b25fd432635590c8a1570c9c27490aaa703042c0c94f279e4a3abc3288f26a6ff144c0cb52eda5da259297bc38b071a139c1fa52f5a5ee4bd29bec1d11da2096c761537b89ce0e2c1c685d71e9d4de6240838d26df1b549b752ff89c64bfa9bbc7ed10354dd62938496a6e7138424b537189d212041c686cd26df04cc2635225a44a06929b6c13b05d94dae17c92b883df0b940f681ef0e7a3dec1a251a58e5e4692864c5212192123a249c4930765467e2e2919e8bdb166c2f685608e3f0a3c9b447198e3213bc38f53698c0e1962882c4d522094d9e81a81a8a6cb13bc27e9046a6c70ecc2215361a69e0dea9afc00d26bb005c05c4fcd8096160c7e6535b85760d129acc2690b454d5e0e781cd06913e2e0e18f8aa6ab3f6c0e95353906e0dba9a8c1cd046e1564013534f83160b429a6c20305d93f767ee80f6a68b4d140e9534ba1463d129a4c17121814a6e94d81d2a68f1d843a853458ea61e129a1c06300be0a029a0cfdb265d4cfe2698a9ca67b042c0df533b80ae4cb299cc693053d4cde16d8766a66b015c0f153338ca64cc62c885b4a65f016499641dd80b20772996c59703c14cae04b80d2a6530c1490a532780b24c962ca81e0a6470784990c5b5263f203c3c9531d80be034a98dc4e90dfd4c66165849305914c5e2c2861aa62b0fa47d75313837a064a988c0c1206a069a987c0d121314c362628726a61718dc1e4845ea6131494203846b0c220ea422140c7818e3daa1f5c3eb0afa01141d9511189ca444288ec4cd22394c1e2698538a39713642d791caa60b327c6f2825d1d394c0e2e886fc87f31a4c1fc4ee1808a15f41f583b09dbf3b8474786551dbd4c062f585850c2d4bfe0868496a5fb199430b52c389aa4b0c29c52fb908a206a961d2c310354be697c8ea31bde096465752f9a5f2381c1278cc8a5f309341298c7698e331c46ff8cc1049e3a6a638d2f9194e093463852f984b2094c6f452f7a5ee37f41218cbea5ef091c1208c6ea5eb399464782591bb14bce16892dd81d60aca768ced125ba32241228c68a5bb092c96e4ed1998638041218e689d873b0c12382591bb93b0e649824118e532ce7618cb304be3b42978c24b1df94bbe18b91eca5db259c2d789409ceb0cc473a52eba4b222f2974c29925cf0c5c1be4e719ce20ccc1968e669ce33bac1988e70a5cb1d7441052e384da1ca2970cc570482315296fcdfd197e093c74c52dd84ba375296dc0d72356068a96cc3331afd4b5e04292d580fe009a951c1b925454b4e26a8534a5a31154967c4ed0a694b3628d8534a597135c03d8539208244ba964c04d00a2125a963c52720414b1630f8f5ca1db05e40cd50bd8fd240fc85e507f89aa43b482c479b89be12543cd86a101e241fa0e3c1c3038e0b82961c8450cb1498e9318816a583149c83752bf8b8218e434652bd8ef21fe43bb852f01820ee425884f308a54aee3258f5ca57313740a652b782f2066285ec4dd1e9a42f40a6507f8d8641fa828cfbd0ebd045e09a819d1e8605cc0d881170272414295ac5d707ed4ace0f585a2a56318f43958729096e1b4c2828497204e161c81752af88ee11d4956c4df0f354aae26f83f6a553153c2ed52a78e660e02952c0470096125a951c17303314a862bc82229fa708dc7cb8fd282fb04d40d981b1027205f294fcff30e5506762938f43026a05cc25c81390362065424b80970096009a0c9c1930a0e067294ec7090e35409639390250e514a3e38b80b3239948e694790e287ff107c21083ff24720e6a94dc80f0f0d4a660b992978a52065a94acd811b0a0cc46b552938eea462a948c50f08854a3e25c84c307e94a3691290e4a51709e40da5103a00631b2880c519220505ee0bd9100a5131b94431871e826b04d47a1528782e6065a942c75310694a0e22d8474a5030ff422a527f8a1e1ca288bc139222d45be283850522de1c9a833c6ab20cd49f606881b0a0cf419c245511d8a3e0e4c88e527b846e09e4386872ca4f3183438e5273a4e649ec93c8e4504b2320a93dc239049e093464452798482090c64f5273a4e6379463282471ba149ce9398c6304a6375293bc23904a2093473452758482091474e5273847a08ec63452719d4232b41238e50a4db1354936526f80f6435a936c4cf09ba2712935c51f091d49a628c848ea4cf132c26884cd135949964e484d715e9498e3f3841ea4c309041268e52a4bf410c79d525d824a053292dc3930919496637288590a69495e0598cc2a4ab13743f4903f0dce12bc0a65179899e1aac2909178a0ff049483f525390561e1a928c357025620dc1b5524f82f24802926c2e50576087a1d3c3a7022e1e9a925c6ab0dc9437e364872721be1caa924c30b23d9491e007808ca48b187c39450f3852643ca921c7d500151ec63e787b0a483027c0134405904e101291fc0d108cd48f614991eea477181420f52398a861f3291bc5eb000948d636a9018a46718fc2358462a463) (ReplayFast.packedGroup 6 0x201c3f483b70dc216947a743a58fb20e944d14ba18a364fb21d2c7d913ee2aec36c87371e76206440a8f93174228d4495892708261b5484483a514d61efc55b852702321cac393830521fe190c323870b21350e9679d8819102a3e4c5d08a351256249c36a908914d61efc55b81190f4e1cac39383a524312e8681f87e909aa0bdc9148f4d231642a455b86a114d603c47cc84b721851f665d087d91ce6285282dc1bd0216416a739c4d5117622e40de85230826042c18c931302be00fc7b98a110d563db47398a02861b1b54099830d037a41840af506594ae3db452047d9837a042c18c815f23821f640999061a69a0dea3ecc10b262606f418c815f007e14bc20993fd20ca25944b18a5b15261b0c09581710e120d647b98af308f6133c37487750fb206ac1db80bb276e418423c81970182140c2308aee9ee7042c7b946e99fde16ec29184cf0d56122c91e86e89edb0e4c7b6506589aa042c98981bd0632057c03880a90a4614d4410875d20c93dce27193bf1fea05847b74ba1974225dc7b989db142a13742918535102e3fbc84489e90e120c0c2918413282a28442938119280e1a84a0754159fde148c355940e9ee728544bb85230826137429a9229103228443f4852702323d343508317280d2e867b989cb282a04845d0541f8c965076396850f08c7118c23383c308f12e868448a930e1205c429785230826186430680b3069e330c6d7871d1e1e2e845d1818f030e2184434837909fe3e4c1fd81a303ce145405d872305095056a0a89caa83703c408c917915e5505652d82f70d86048426e941b282a2a4c8c583590eee1fa43d686e505be1a8414d83170599506e07881190eda2bcaa0ac1790e1e0d141568a5b02f21c3c1a2829b068e104ca0a847f0a4e3e14a0cc19b282f1c3c0bc847f0a4e14542fa841101724a9432584b72059505617b86c3024213744b1896515e61aac91093ad1e9a01c456a88510f560c5c17081db052608cc2e98226a49b14547ba924c9f0b1c3c7c28346a82701ec89b54118c1a1c62a05c34f1b5d493632584109ee73dcc26a85230a6a205c40c85bb207e502c078811920ea271c090814b00e20c0c14981e72499502ea0584130a46135429a8817060642244cb87bf138e149ca03940d8d424a3a3dfc52309aa14d423d911f0d561efaa05c30308265034a05540f8c1a1c5aa06c527280e1a84a045407a80e409aa05c52309aa14d440a8f93280204848448a8f02e2068c05d80c10526079c9038aeaa813148c26a94058a6a4a3c40b47bf902e3fbc40a852f0a4605c438487bf247b105438b4f738a46135429a8819207e3dcc0788119220a271c52b82f721513dce18b852309aa14d440b87e7102a3e4c91e8f73112e22644c394052316265a7b9c52709aa14d440c87e9082604847b982f71e9a42f4350940789be43fa7b9c4d50a6a205c3f388151f26237c46e81210a4e104ca028a2702e2068c05d80c1052629443258285050607ac0f48f7321fe11e435c86b308c617d42b04f738a4e11fc26f87a7074e0f0c81385871ede1acc7b98560a80b149c23f841302f21c3c927819b068e145415680a901360fec2fa84111e7e0e4424e84970d7212dca01c641205948f629184d50a6a20643f49401138e295c36182f71e9a42cc35085a52479500629184d50a6a205c9ffc6ab251f3fbc3f385230c1a4a3a9fec1790e1e0d1c0de810b063247041bd826d20594fee0f38293240d4fe67d7849ca7ef072416453f589c64ed2879c30b21e54fce04481d5043d4fc69d58049007e08a29f7c12101e205148fc539989124e629f6c3d708414fae05980dca7d3075c1685041a152410463653e783da089a9f2c28d06dd4f8e84f8718a7c3427c1b653df87fa03040d193dda02e114a9edc34b106147360b8835520d913be27791cca74b05c41aa834b27494f662e085cd205d4f5e31e82849d9737ac93a8e4e9ce7042c9db4d059a2e33ec1208d049caf395c7398ecb06623bb272bd3d71cd20cb472b53d786660cbc76353d59cba1b7c74253d3871a120426353d1a7a23ae43398ebca7a319f433b8eb6a79f09c4396510ba70e138c88593b4a79b0aac9e453cb995a122462753c9825a03ba8e0c4b723814f1e098806ea78b14142898194a787073c0e582eaa7833a5c75084891a854efe08593870a4e138c9da858707624a940c9506182ee042c18e906102bd423684690c2a77b05d40e782b30aba3dba374c47b0a3e1f6a371c6e309421ba28f1c17123c5432626790c8a7771b54099831121e93d9616882c90d320aca452c0c91ec9228e45188a5004d0586098808102c14ee60bc8ff8a76f022c8ec53b5821a3e629d9c52702f24ec608c8196a75f0d2c1468368a75b148c1c99066a75708c405c53a98a3e496a9d3c13901d2009a93dc09f24f51dc626e8770a267134c899505989a6416241cc72f107143a626990e8a62f17ac98b5275847249d2932d26d24c9447e265911ea1671374859512f89ba44ba3a5c3890e951f5e1c487d687830e241e044938b0e124a063c40f018d30061818c00a26314a4898511b8996146488d4ffd855a3ff29d2c77b034d4e8e0b981b7032d4e86299881b108a19720f7c2a503ae07540f7539f85321ccc1be539d8da61b3c81790070e511e8e23f87a289530ee4228445d9f2614bc3848fed02e2)))) (q (q (ReplayFast.packedGroup 6 0x4a1c86486ab28ba512c5468605281543e61f390f8a897193430c5447899e41d2864c69528b2062ca2e92870c0a4324a318f3919c23c341bc82531d75432618b818b0c0a193407884130db2511c15f82c728ca0de4927944b10da4322a32cf0f19c6096470d5463a50e1934a30c4130c31517e0bc94018e1e0d1a864d40128be1c248648a54a8bf500417b870921922712a2ec1190d29516e325902ca88b00f42bb839b287b1f4c3c281d285cf0b9c1bd528786be501278cc3c701060fd2772c0c108a53b8e3db83369aa7354c6d14edf8a8e155c35d4d539a6a05145f54cb383d2089a34ac3170d2a0d7ca028605287a104c6598d5305a2186479c8ee70dbe084479a4d538c320a3c75e4cb38d2a51641af94050c0a354ca1e841306f218641688cb302f21c3c943834728963b7c35589c505ee295276fcebb1e1a0754a1a825319c132cea2c943d1aa60d7ca028379082618643028edf0d5632cc5464edf86be501430294590d2a0de4209943d0c320a3c75d4695862e47b46a9943d28b20d7ca0283790d293a96325847498e33a4477186531dc91a5636c8413288e1a540bc90890e1e493c15e8347039e3e0c155939b0a960884114806327e208c463880270b5e022423c89ad147e0bdc76f46958db2104ca23860528963a94a2d869528b932ce14794448d2b1b642099447057a162435d870b0d2a1cb413b864b05ca11d465994011dfa0cb478c545da736465416485470a9208dc994801f0565516e04d9435046e01242a3939aa8b30c5c149837aa8af00fca1a54558b0e012c7e05447a88e50baa29c12123e551361268e1a9aa70c5c6a954438a4e0b0c9fc4d539aa647b2a0cc6d50e5550064ca82f71449354e18b943d06be5014209944306f21864a26852708fe104ca0c84130a4e501c35986051d4a0734a00819b0a2605d40bb82370ab217c439684b70daa125c15982c903aa3ebc7ce81e90106089c1f38efd000e354c0a29440a803149c23f818728a13a961478d451d4a3a747279441065e0bdc0a28a2518263b2c0fe9400a8a33e5c04d8515289f1c3411b544d8c0a512e1478e90a80710447f99402a89316042c1849ca88f15242ab8612a83305e43878f8528320d1aa22c34f1d39510e1af94050c0a50f42098527032e05dc0c9861901720e9c23c8dc0a8830d3c4ca543f85ee368a9e2c6d50e5a1c349e281e7005209faa1ec35f0c9a50128f1c52f23c550ee26784d9159d50e61e383f6a86f49b483a89c4a86b026c05c54338c1a4322a18c52727f33e6c9fc542f8b021aeaa16c2f70d861fa43d68f4d05be1a8414d82cca85739bc729824d1bc150a61e58466a84f149c28a530d9fde4c3272fce5f04923b9aa12c52327d9508e04f8284a843033c013526b8a920aca3ebc81709f21f9c20d45998a4e12721cbd3ed1325017623d926b0916201c073839700ba166407b87610fad45f68be8228a837079c13f5415a54a4eaaa07c07b14394e769ce9018a80b2b541d2517da2fa0232a00c2bd05c94fb6384930c854f05d415353d58d564e9e384939f869e30e29a6d3d51cfd4c361a79278a50f0c0c0bc82a520ee0d04164819b2307026c8c1521980e243ca86bc7332469426e7808e7d04923cb21c0c2970701419630680b3083d2b5618b939e874b0e947a583a515aa268c55d9065154201ec84d8ab70232146c55084d50a6a206481f87e1102e01ec84d8ab70a4e44dc947509b89aa146c29a8819207e1f847b6839320960f6c36f84ad21ad41961d28ad51576146c26a8535102e16ec83280f1023241d455b5065874a2b5455d84d521362adc7cd86a120c9460e02480b8a1370e9456a86ab28122aea832c51b28092b56870909b20ca272c52d8ad509ba0bdc8c190e114b61b0ca0d5183a1c2296c36181b902e64eb48c18af2a0cb4864943906502324c3290cd28720ca4862943d065250e06e40b981970a4e4c364e392cb15a14a1e0dc90e102e6295c8c1c527032d419626a851b20ca1aac7b65065a1c2419491489aea0cb121c26a851b0d56419284dd1831396426c579923d8232149c91cc1b9250d426e8708a5b0d860bdca0d90e114b61b0c17b851f09ba258c4b281b902e6104c0cb81930a0a419c1c881b902e6438c09a81b10972130c2628139012e1cb401392832135460ea009183243203c426a8119138e0bdc092925ea433438408c8a56a3075004a0486a121c23e6c4e38a57024a0bdc3508f9b0a36104c79d90d7103201c43f4831721660b442d2885f247143fe0b98f430362025c9d3509b807e0fc2830c8dd11be009a739c3f523060fca3ecc1a30f7f02ec23343a5874a1f6455d84d50a3627dc20986d90e6e41847398a3502661efc5508f6d156e149c271810d221621547c7c31102c91efe27381331256249c36a87bf270e4ed43d18587078a40bc39347bf8f1a29ac3df8ab69ce71f641d290610db21cdc55d89f71ce63e3a830c6ab20c2138c55b4f8f89aa146c5508535102a3e4c2098f6d156e442c0428813261a462c7c74e73874a1f642738e7320c31a8435593b5156d39ce1d286d90fb21cdc55d851b13ee104c739847f0a4e042c27386c31576135429a881510323e4c3f4918b0dca1b8453582f10b4a05e43878f49011646841fb85150e4a116423a4e738256146c55b847b09ce1b0c26a852b0a6a447c40a88190722) (ReplayFast.packedGroup 6 0x1acc350810b261a0e9c23f812b0a46248c48f81710e12462c25287750ef22abc7f787f90786190438b860515761fcc236840d081e11947f980672582106a3f1c22d07aa0c4608583108f7f042ca5b9386883711fc3d190d1076e496c55743d585ce148c490891d045a05042978413153e136408594b914661b0c09591d5156a11ec1c986ab0fea122c3f18aaf0ffa200c2d78f93100e1d6c3f68abb076e0f5431d94bf14d2106c281846701764faa20dd0ed015247e43df841aa97f3e4c095817106b2478c0d587bf87f61efa8eaca330d86042c54f84d9270e149c27193b522163ebc35086b300224a948768a69231652fc3bb82f123a952fe19582b3263152f629384e32216215642a8164a9730b9c116830702162a7c26c85231246247c20994b9156a0e4c355848b1002219ca128a69054a07bc16454bb8daa40b2a5cc52709c6043488588551f1d52de09986d5060e1e8c1f08f708fc713643f152898d864a22a5ad4b114490c46099808b06223dc2a59cfef24f3148c1a89278a963148c80554af821a3e3e0998f8ea4b70ff477247f58a3e133c23d83fd0a5e0ee41c991e50fea1fdc3f385bb0962106c92d8127025202c40568368a95b0a3c32e47f181661fc491d53dd8f820a2c1b750eba7ba06a23f1c48b100616ec3f1885321d53e067c086e4a9570d341aa900b213e0daaa54c70f1f0a0d1ca53c5f50821528e7bd85148fcb1f9c83244158a46402ca51834d06aa05c4291886110d221ac7c9845d0fca1f247f681a7082a0db425680d907b5529630694a38e120d341aa85230e3a21aca50c7c9293f0a2c1b6549d8c3e40b2a4dc0c101bd47961fe91e4a7c70a2c9f15499974e2e2412a8bc0a7c70d4430693e306e121361c6884ca92f0a2c07154959fde50461a89410a2d71f9c7f7916a8fe3037c3ae87f0a9270c147d854918b0615e41f753df8f8a0dba91dc0b324751f6e0f3829527ad129629783fd01824f7c0d184a50fb61dd2a47c7230a2952362eb8688a9172ac42d78a9a8e8708e4703405b80b605b40b783698e861d9407b422d86d20b9c11689a12112261417a943386ae04aca1954838d860bd4372547d930a0bd43b98994a75f15e42ed536b85ea04ac5814369845a0b9c4d0899528ee0da28bbc5ab22ed0da61a581710e125094430886b1f261eac3db87c906720cdc115829b26d6261436182f502560b8c9d783690356076c4e58289017618f4140536ba6d60bc4436536b86964ebc1b489cb051218f4a0d47ad9fde509239dc2f90fd240fc3d690b31e9a4dac2d082df05c61a4c073873a9f470d54a3e473b85463e8c7c5422d89ba08b417c873b29060b9c36c835506ae289446c88db02f21c3c8468523068e12dc35e86cf0da608cc1a8860d251215843558a5529130464986473b8e7608b417c94828e771cec11654758a0a51d239dc2e72112148c1aa82f902421b6447e88fb06a21b5430690850e061c74434886b0e761f242d0837100e20a241468a93060a079c9ec8226a90f0b442c0939aa90b1aac38d5483824250ce1a8836b16061f0c2789482a75b1f0c27e9036a4430484078811925721dac7c993491ec31db4546422d85ce08b417b8a3305e23d84173822d05ee28cc0cf86d914d21c2436a90850a0a144c0df819701e20464a198ab489ff14440cd422d85ce13fc519822d14d205e4491891f0db21c3c927908d068e0ab425b84c10da608cc2b0922101e204643b68ab4a44328cc36185231246247c26e930d156a488483393ad00e20e4454f85d307e94c3635c8f98845b1b0c29182e71242247409084dd02e21c241ac834f0c1a4fb4944886110ce1aa43518f930f561edc3f481ab05c60ce48598595045a20ac3c98f9489ff4224173852314d21c2427f9349261a1dd2a3cc0f102321db4a3c5085a10a1c9a27fc2e714d21c240b885230242137430693ed10c221a44338f930e761fa40d1814d029e02ec07884ff07f60ff4557864b08ce01ec1e18a9e89ff1fbc1738a6902e214bc27f847b094e51e437285270d4212741c88418a90713f43069036a9031d1c3c843cd879a168aa3fc1770a2951f61ab8a24a78b0a5431e93c4a8f714149bf5479956a0d54546547793420d544ca54758a26066aa39c2f927b551c62848466a8df152c2a985da9feb119c335846085cf0b9c18c8ff505ce06f420986d90216416c98993fd061a0deca37820f24d551be01f801f017149ae9cd926b059151b609982eca58304b401350798a5e05c438486e89feb0b9c0de810d2582149c9c184e3270e104c7fa841328da0b9a7fac3a702c23fd418c90791ee64ef40e49318a8db06f49df4323821a4e1c0de832302be022c022910aa8d70ebc1d68faf008a15f4114546980f62fbaa33c6090cb951960ba82b297db05145f652f3a5e60b2aa31c04b0335474e293849d1f3651248e9545da2fa020c114543f82323e6aa05c527280f0464a0352879e1a3aec1268e18a4af062428a52078c120a3c0598ca8a3bf07a490350c9878e1e8a210c5eb046d107620e84ed08413d567a691df2315368e304828f1dce368c1bc8e908d2b08a410f859d1ea90b9e92b90c928ba1aac4e28695250e181432684130c320b9c0c580b3051e338c1bc8ca885cf0c5c173943f14a9495ea2e90c90d562a3434a92870c0a104ca25940b03160d3c92b540b8826)) (q (ReplayFast.packedGroup 6 0x29f27d1c51d20813d26515918b14c13b8e18292c09607017c0134a55899e492a490c52322d1218e26785210d56520c431900a830306049e648d9810a043c0af47ed8866470a20ac357025641b2171c1e727ad065629080958d56402a02dc095021641c41718095028206543f6805b082a01748428ade8fdb01748428a48882b02541719071276606567d1841505e20bd40af88d911b62894042807f00ba05c41a687091ede29242948195016a0a2c013836d27921f0414d8ee2882b050420a87ed0a421aac02d94ab14491fb652a87ed151910567d1892102e20d3420a8b030f8a4fd43f486a110012486512805d270e4fd453f839f0d4229d426c8f4885c70254838810b05c60d7c49050858a524ee2490c6d9211a0c748e042e388ba042c26a853910421d7428e82e312420bc417a815f118a230451180710116021403f86ab143a3dbc7b68a1f0a520654054949692430b8c1a8835f0db20b9c51186ab28f6248484242e389c6434417882f502be058c46288c1011604b409880850a4e477417150d186a2138c17388c511824fd498686a10d66404ca3d89210e5941c604a810b06be1b64a3d83a98daa421204ac09527620ea4838898500b64ecc4e2507182420be402e907106ae4f1407892b90ed61eac86853c580ba4ecc26e82f920de14a456f86ab1e930d447a45071a7662954524876d0a5241c21d4c3a909aa14e440b8fef0b761f9c28e93b1012a4ecc5d08983288e03c483785290ee652d25d0c35105cd0ea69d880952952135429c8819207e0be485480f1032602a483785290e1e05e49ab93b30242053c3f488170fce0cac1af86d9211a18f41d484b709821af436786d31eba0d1c37286e704661aac46b8a4706a218342b08ba11b5e28f433b9490a76302549d8947d1f460be49ed8a2506a20dac1d487c4a76348849d8845d12f14ec626a8539102a3e4c02d8f4127d605ac9bfc5272761488626a853905f2224e8508820911f0d44252c28b06e10ea609084a4812b52a404a83a905f2137429c8819207e223c85443a9a96e0be49ed835f00ba29fc44983a91149224ea3c92208753144c94b43698d720ea424e4095a95252e404a84d50a3a14e422e881706d216eca23888f81e251ec452445d89aa14e441087c9102e3fbc40a87b70a3a05c41aa834d28c50da64c9852702324dfc452409586be2654449888f28ee05c49e2926d138a1484355900b10c221a47c9845d0f963fb40d394370916049c094809500760da29e2c119278952e6a5494b78e1e229292ac0f124a952d602d897ea9531b641af873706a236d2a31c70906720db48f2c23f0e3945e653e8a8523ca29ca833c7c906d92146148836c80b71aac29084cf08f614bc36182f506ae04aca41906722f221441c3803b1f261eac4038f410352071c02d4c19860e3062a19c351293d42861a8828b21414fae4c187ed13254f8e1a88b42a14b42941b853e197ee10429eec0f122f11dee3bd81a4a76b404c8b052c183ce4a4e36a82eca4b7404c816525989aa14e28eac0f1239b1484a23518d873e4e1a8aac4bb0a2943ae290900aa1bb0be441850c9869a1c249f0871aa0d715843078409046617da7a4c35729063dfc1b549218d7a1b54512851d09aa4962452c63d22c1216e850885a900705448c24801894645523fec28d26d11e7e32591608ee7183405984ef24f1129636183570e7510561aa90728623198481642e789aa0bd492842e3a70e442c086804502bd099636a945a845b0e4c320406787fa114a02ec22d00ce017435093f504ca0b8c17a93bb14a90b8e132822d00ba1a849fa82e3151a529403342e3845a017435093f504ca019c3fe892084cb1aac02ec067094a0174033822d08260b8c51f84d904ca2954173841514490b9e9c3910b0096149c08690ec84cb0b8c02e8a3f00ce0e4c320880310021e7c43394b500ce1c3c0bc8347045602cc14583510c1a0992171d3bb04590176033822d0622017417a82e700ba0bc4116806706220bd4045810b1ee204741718a251fda1dd47f794b485c708b402e82f100ce0c4417a808b02163dc409681311e92236446d817905c51906267851f09150b8e387902d068e09b48c6405d8622019c11690c900ba0b9c35093f50d560b8a173c6a127ea1aac52a405d80ba0a2c03342e38ee62a3202ec22d0282019c1e8831121923e8c86e805d02561b0c7c0836f20da190424f87c102d623ec47e8a8d05ce3e4c3d5808b074e043454381a905c60b7c1e1864b114a02ec0ed829b20d5017609586c30a5e133c28f86e510a2214c7c987ab0b7601740d450dd944a0a2c32050c9845a0c4403390c906ae43443d593dca1a304ac36182df0536493a864c70f02f2236c46c808b02164f347a4831d068e40b47b8826d02624632835d3c72792009a490d43314a924769868ff28c83190425191cc8c830d5432047fd8f7608b23fad4a90a291fb617a87728fc74e1c8858527021a518a320d1cd095e3e02252c2f527c5106e085906a86230c4411643d58dae4372173c0c107fa43aa02ec2e305be030402e4067845a0b9c0338a6907aa1b64207cf492119019e173822d07aa1f8c5198067156a41e494940678216139c491891f08fe149c9da83a7261a019c53481790e1e43b49e6851517ee009c098808121923dc47f982b90bea0d22033c4e7276a) (q (ReplayFast.packedGroup 6 0x1a8435588e891e704840d184fd11e61c5c3028a7b22ba4614255888891e704840d1816d02de06a435086ab0d461aa4474915d230a0e241de83bb0c420d74a1f88f291d350fc54247b180f6413a3cdc4ad08ad1a569f7814a801713543cd8539103621140de800b0d2a192ca7287b1131a16bc43ac60729591ec626a879b0a72206481f8121037a002c34a864b29ca101c29487b10176119c26184c109761cb4395851306ee0de41419451033603c47d1814b05ee4b04a0747b18a3a135429c8121102e3fbc40a8f93034613f443b85290d421aac14983170f62048426a853910421d7440a8f9310ea4b2c03d8a23023247e243ac8190fd2287436190b305ee1ef62d291ee8f630a4ca76469586be1ec409084d50a72206481f87e10fd2205c7f7881502a23e4c294835f0a3a1ef434a8a7100f616bc895814b07ba2a1407884ab226e1b8234ac4d50a72206481f835f102a3e4c0a888171fde1fa428e87bd0526206c42288751e9a28840f388e901761a52474c51d0242068c27e88778c0e1c5a43ac6a10d56125454247bd824203048ae91b1230a068c0d4838909560ef41dd862109fa05bc0b688890d561a8c354835d11e6455c474435d904e43f43de8077225e0d723d8c4d50a7220643f488171fde20540a88f9310f621fc4c8851d018210040d191b122b6461427e898d0956222435086ab092a264a200c0c10a3a135429c88190fd2205c7f7881502a212b4257812b08a6115c27d84f90802188c988888906ba1a8c35488270f79002e26a879b0a72206481f88151f2614a42978171001604849a481a301761ec4203864b08ce13041db84bb0e5a1cac2898379050651440cd80f10296036406a8c9f16260cb44038c9b21521b6c15f8cac8f63135429c88151f2605c400581210346030440c903f23161f8429487b1274e1aac43a8a4f14760464a0948758d421aac24a8a4e8f63002c26a8539102a3e4c0b88121034602ec40d88450526079c34ac285080b187c38f43d9894e1b0435f840523c5002e26a8539102a3e4c8c5817110321f843f48529082606f41af86d90016101c32594e510ee21e443a897d0a3a16bc3d881a30176119c26083b707921cac39683dd07b240bc1bb837900e203641c8919303ae17e434a82d10316112a3d8c4ad095e0f741ec86e10dce01e42b986ab05f61ec41ce48778016192c0b884d50a7220547c986d50e560ddc1bc90f690bb046424e400b89aa14e440a8f93231620643f087e9102e3fbc0a881bd10ba16bc7c4898110ee21cc06083b9225a46c4857851d0e12115c1ec8401080612bc094812700f2188c444800b0ae61a8c4154f8990ba0f4423b85af02e2135429c881b108a20547c981bd0db21b5418181e705264b047d8811d034602ec142861f0c8e195c7c485f9229e0232834c2f12581217626a8539102a3e4c8c5817110321fa440b8fef02a206f442e898112fa030428e8709034612b4257845711121a8435584951305222683486e090bb05c426a8539102a3e4c29481bd0daa53a40d180bb0182222c44489a90606079c1498fb1258249249f98285097e04dc3918f6f10b953c618192c0a9cf192ca72479b8f36539c0de89970c960a4ca728a77259653b451354e789aa14e440a8f93231605c43cd8407103240fc29481bd0c965394a738a41130e01ec090814b034603c414980bb29df119c14184c109761cb428994510335539e32581710daa1cac1bb83790c9643dea7381a3017643daa72c40708d2473a3cdc4d50a7220540a88f93037a1e6c36a94e5132e2a2409091850c3e1cac1bc94ed8daa079c14294eba4f609faa72c4d50a7220547c9817129ca270406081a329d30c0ca73c11d258153960b888150f6e3e4c09081a301761c24185829303ce0b9413e94e3853608ac1a7833a8f3720643f488151f2653844cb8a2721de4b2c17b8a8f0f3629daa70c1712316261ca298a50a9bf01ec07052cf8ef23e4c3fc8815259e114aa51c51b0a6a20547c9815129bd4c2698494a29eb711ac203930b078618c482b861107423d6a82bc5611ef6415a962cf9302a24b148c254df87fa5376060918ea9b7068c8c284f102a2205463654d7a9aa1304a6b54d983464b463bc8f930ff2205496854d78c761caaa6ac40708d640caa69c46f07ed534626084bd096e14a40c38515081210ac7f985cb07dd533e08c90ec89ff13fc22249a7934e29bc7aa8a38a7430abc07751938b5e4e8246cc31d11b1414e25f813120a5452e25b91928e7b1cf48a58026a99b28d48c58a6a9eef1af425586c3145a1cb430f864b1eee28baa65ca6706b228c2a64cff324b5531e1d28aa8a98b05e49ab54c3848a35c2a60c02f297f15c40e954b985ea0be44c24493809e124aa5ac34b10a152ae40e836ca95319f46da549790221e4aa48c3b9260e51f640a81511eed476e8ed87c6830304040c0547982560d5c0d454778f02074aa31c36106ca361281cd0391f35511e6c38da6a86f073c0e68340a27702ec89d47fb87720f6a3bec7fb0efa068a9f5d3af0af24f129edc27720594f5e2c18614a79b0d6482353c58a9e18529dcc10b26254ec628e84d5280a181429a916b102d4ae6434924ba03e49628eec511033147062ad8614a2d30d3c38e4fdf80d63f7a868c6b32299411e28e9046a0e30c0c1bd506d869e5212820ca1f2452) (ReplayFast.packedGroup 6 0x2c426a85391036211435086ab06ba23cc0de89b5062e18646d186df07b10d760bc870f068e14a443b83170c0e0a3c38f865d0c3e1b7c1ff90868163135429c88190fd2002c1af80b106ba3d341e094052112292a1e0c4d500161c3c29c88190fd20d743a580b102f20d1c9279357055a0f0423f8527281614547c286b9071e17d4a0143c18016493c155908909aa0d7429c88190fd21f843d8870f0e963d3405881211036211440b8fef0fce14740bc834726ae0d7c36c887b078228f452388d70c0a4ec449084010c021c5c15f84fd288a4b6c6f6487b86f21ef620287288e970bc41bb86e50d7a1c9a1e0c51d09aa14e440b85bb20ea11ec1ae88190fd21f843d8812110421d747f78815001614bc3a5902d0d7a1b943708807028a169c41d86531112038438380bf818202fc31683c1107d1d2e26a853908fb206c422840486bb02c41af86a10d560d74a0288f315c10d76005924f053611f435080b102f21c3c1a3908911e61aac26a853910362114523835d05120de4922911488fb1aac09084d50a72206481f87e9102a1eac7c9852f25961b0c17b90b3225e0b847d18f8b0b4e01cc03b878b0f261d8407d847d02da201c0d180c10e950d7635586a109aa14e440c903f0242206c42288170fce20547c9851d148e1814200831705a203c492f814b0dbe19744c080d9034502c609084d50a7220643f4881502a23e4c00581790e1e493c29480b106ba1ef47a6887b14ae11fc28a840714a246c45208495057e4ab243dc52902f21c3c9279357055a21ec1c4c47f054e145435c838f071121ee26a853910321fa43f087b11e9a048440b8fef102a05447c9851d147a21ec81694e50d7a293c0609185034613f4444487b8c3e46143258a4e8f7b002c0bc870f068e21dc1ae80b109aa14e4350887b10321fa41538a570d860bdc85983170f7921ee26a8539103621140bc883b0c3e40b425b84c5097a130443d83771eb921ee294837d1ec60ffe303828f0cba169436f8c71084a3a3a1aec0b10a52135429c8819207e20843ae87e9102e16ec40a8f930a3a002c0bc870f068e08ac195835f0d5641d4877911f01e203cc1c3819b01520d7418b83ff10ef0de497143ffa49e0aac0bc852901e2066c05b80b520c20484387834709aa0ffc9f780bb0182477c528435d89aa14e440d884510421d7440c903f102e3fbc3ce851d0c0e0a3c32e82630e2e037c2d385ab03821c1c9b28705017e02f41ae483b89aa14e4413c81b108a1c7a32bc0c1230d180620091950452020c044922e88034c040ea9435240d0ffe37186e5029e169435e807127b6089a1ecc28f28cd0e5e29394ce87131024a6442a78a5205e423f94cf02323eac24e40b1a112002a056c3030daa101c384864b0e56119c1bc909529c60a0a005c1bd0016100405680b109aa14e440b88151f26147415384af023a3fbc384830b23160e2483c86050e2e1a841cb89830232502c7cd82f120fe25f21cbca6f072d0e26a78897e854f0c2c8c58171034602ec153430b86be50144dc42a79fde1c24153897f0c9641e4302941d13061c5c25b90d48163048405681710802002c1af84d50a72411c40a83591f26068c05d80b1280a4fec52540b1815a05c409084d50a7220547c981a3017a02ec40c903f0a3a205c7f7881b108a1f843f487e7208e0d643848401089e002c0de80b10f621c5c30285fb0c020a9c4d388cd119e0f0c1ec864b0526119c370888907f619545c391e2854f1b54a0f40b181761a8435580b10c0a0a9c30f941d0982119c28183fb0a22107c05480d5213a066a153c605222a195c06c9134838f040c15340b1a7f623cc52340ad8802113c00581bd0616071c26a85391036211440c87e9102e3fbc4c7851b10fe21ec1af860507124ec438b80ad016213f4383870507fe4b6c32e91150b4e16ac413883b0c590ffe2578129024e45dc370438989aa1a8435589930a4e0464a058f9b05e23fa44c641c780160c2c0e3840086170d7c47441c789aa14e440c87e9102e113c18580bb038e3d3494793fb143d071e09084d50a72206481f87e9102e1f9c40a87ab0a3a1a8435586a30d520e2416992cb0d8642cc17b912f0b4e071c03b80d510ee181420e838707fd21de479904087131aac35080bb27f623cc511430b8242135429c88171fde1f9c40a8f930a3a14bc0d184f709fa05bc0b6838910ee1a84355830a8713206481f87e9102a1eac26a92cb0d8642cc17b912f100e169c0e3807300ee0e24908430b930229f4a05830b143d260627d923a8803002c0de835f09aa10040b88981280a2b744dc80c1024243124c0c4d50a7220547c9918b10321fa440b8fef02a205c40de851d0e1229144c087170c0a26cc06081a3095a12bc44484569303135435086ab1302528c4da8a6f12fd26064c08a6f137929167f7918b02e204840d180c10e1221dc35086ab284a291456d8a6f8616502a200c35f080223a6a028a808803135429c88171fde1f9c40a81511f260d7c28e88e910f621fc4c789910c0a528c1fe840122b6461427e816f02da107c1de83bb0c421c5c05886a30d5243f2474c51d09aa14e440c87e10fd2205c7f7881502a223a453d87b114de29c43029141294529ee35086ab22f223ce18b940a91d3135429c8819207e14743f488171fde20540a88f9306be23cc0608a7b251e))))) (q (q (q (ReplayFast.packedGroup 6 0x112c223840708ed26067868e6d047e3a8248ccee514c923ce8448a6691ab0a3c8c948cf8d421aac9fa8a66881f073c9fb4389902e3fbc0d0c51d094d02f60d08ba1034202f400584d5119e14e446a83890d8604ac26a852f102a20647c987e92316103c533847b100e0f4e1db84d50d56447c370839107a6169453088e989ce3d3a207c1790a5204ac36c840f11d122fe20388be91d31b6439b881b108a205414786070e1e4b1432e88bf080e522a1c4c4d50a724fd4350810b255a1b0c294881510323e4c3f4918b0dc216bc1c48a6091ab1b0c095841309aa14bc46a848d156d235608585290a7220547c994cd071305e41c448cf8016067c0df48cd85f225e2463c70910ff147429c887b986e1c72439c7650fa11e7628c848a834302f4005819f037e06843ce887b05161354439853910421f2440c87e90db21cdc08585290336144c0ba87270d7a1b3c159887f27ea0b3417886e506de0d54463487f89aa14e440c87e902161b64350887f0dca1aec178908090ff135429c8819270e4ab41c891cb08ba287243dc00b017a067c0df81a10f3a061c0d088730db21cdc29484d50a7220843e4887b27ea21fc46383552969231e3558a2291870d441b6487f978a3c54798945108723a241248f3890f702a414581a109aa14e4410875d01be038c05a86d90e6e042c294887b1dbe449c11b887f117e1c2c35d85870b12110c18e80bb00e21b6493591a1025a3dc48ce8476917f145425e872690ff109c84d487b8a5211fc9c39451086610fc84d487388ba289a3cec4d50e9728d450d87058a3a14e436dc8171fde129e384860722d107069ab925a8343042c29490ed02f21b640d0870f0e6e129c7e48515084e07020d0c10b0a5243b436c873702f21c3c0d08bc50a2a109c79842fb86a2181c78741a18db202a40d0873709aa0bec36d828b06de3e0425788368db71c3c39b81790a52129c28a84271e0205e41b3870f068e1ca41368ea6894f12f484642fb8e1e05e41a3924f0e520ae4136828b1d260d8475141a189aa28d428e85390c0e0a3c410919325861d74515861f01be53940608a2e82530d2ca4f40bd801602f426a8539025211740d086c309aa14e441087c9111e1b6c31e874a83431af436c908c825320547c9851d0d86129c25786bd0db2423450d817123c6068c1fd80bb018248cc51740bd833e002c0df87050c9a104c26a852f0a3a14e440a8817103220847c985bb0fd21d740d082fb08ba2e8446188bf0f3a288c83a911f0d5600ec37286e10ad21234094812701ee1d7c3b487390faa05bc05e8399034e0f5c1b280e08f3b2e8422e88c51182042c27193f5261a1a8435990070e97135429c881506a230e438185a714421cb426094d485f7135429c88190fc21fa440a81511f26042c32684130a5e0bec095848d2316299c9c393f5255a0e443508f490dca0bc48d88a6529aa0edc88791a085f7286c38482fb0b2628c217dc70927ea1a849cf41a189aa14e441087c9033e002c0df810b0a52060487680b5016e0bec3a5888f174202a43ce84d50a7220843ae87c9034120ee0458f7083430a2c1a8836d0342037a3cec2f109aa14e440a864d082614bc24688d511ae1e7401387b5811604c47b8479d85e205447c988d511ae28f4013807f234246c4a6a8a4e8e9705e4294847f270e4fd421586a10a2a1c0c1a88c3885f7002c0cf81bf021614a4876817909aa14e440a81511f261c1432684130db214bc17d812b091a1d2448d89190e1e423425e84c10a2a53542138aad29a246c454e474982f2042c2948389a1da11fc9c3842b0e1e145217dc10b0a5243b405b80b50302135429c88190fd2205c2dd88150a3a2324463802702621d2c5189075223e1aac01d86e50dc20e2409380f70e921ed417d43898c9a104c29783888e97231c46481790fc21fa429484d509c64e1c9fa92ad0c020e443508a2b145e1b941dc82f107b601c40b247058016067c0a081be8c0311fc203846b26164c22246c4d50a7220643f488170b762054355848c8b4f03040a88f9309fa13e48c745938d564e7a246c3890dc1100672f8edc80172b5400543ff80f643621ecc2f123d90f061bc822886171a8424e843f0866070678087151e5903260649420817f14a42888187089502c629480f10316489c246400b801605e43878347037a02c405f830b0a5221dc1af940509aa14e440c87e9102e16ec40a924f0a5e42244c3812b0d8607043a586e10b4a0e244e382a7299e046415e80b7255a45f21c4c51d09aa11ec83a911f100e00ec2b4859307a616d41cc835d8f9e20ba0e0c6a10d560a9c4e340bf8162002c0bc870f068e42241ae81c1017e11fc29394cf1f0a505a05fc4d50a7220643f488171fde16ec40a851d037a20ec30f902d0d7a1b8444485af0b4e16ac27e87070e0a0e2427a8983025602fa1c4c51d09aa11ec83a911f070e00ec05f8127025603dc43982638e92202a05fcf930a5e201c05f81a28383493c156908902f21c3c9ab85290712135429c881b108a20643f488171fde20547c9851d02f21c3c1a3822b037a07044c1812b0d861b842d789ab0c0e1c7c38b861f09fa53940d180c11379070629484d50a72206c42288171fde16ec3ce851d20ea447c07883870076066c0548607051e1c5c32e82630e0e1c142d385ab0382494c0e9435d8016) (ReplayFast.packedGroup 6 0x5b640a81511f260f4428e89071206135c0908529018245742d381a30d2a0ef40b7816d00ee1ce441691570d5a2a4245fc4d70242067c0df81c1017a29e445f8533188e20644108a8b207e1d742038aeb01e23d6c54b8f671f023e0e14780e09f0302ec3258f77a2f61caa7b3c4070a520de434a80bb0c9653ba7adc73329ad3d3e7a285190db53d2626b87049e7f0a4c90a90f31f62010c0464f31896a454a747cf3d13312bb64138c6c8d4f1c243534aeb933222fc09084d70295238634e82cc917f29e403d89988efb0304753853909e213b424f81a7202e3b9232dc4a30cb51b3e27885368cb703043be84548c031b2481641c1a112196c05e81c1037a180436788378d92516a32dc70f017a07040de86010d9e1b2428e88e10f3613a42948179148a1cb430f88bf06ae20dc14885371042206c3e4884506de196c17885a526ae0d1c80886fc925b042c876483786ae04ac38786c90a3a1e6c24c943315d6132c41b48bf8a3a22fc52848e18e1e02f40e081bd0c021b3c364851d0f361cb430f864b0a3a2ac445fc8270a6d1e6e0608537102a1cb47c981510e93187c8c346cf8e6e1c3c0bc85290d9e23843a488bf02560d5c3cd8e8f15d922fe3c6870f02f214a445f8a5291c31cdc3878ab30f37424425e90c28d9f147439b870f018214dc40a872902a24b1430f879a8c03431c28e86cf0e1e07040de80bd114a147429481790e1e32b4470874914a618041ab89bc91c314a40bc870f148a3a9c06083570a6e238440a8821211a05443ae84b7097a1304145851501c20fec2048071225a3fcc52185cb29a51b3e863870f038206f405e86cf114a28da367c0bd038206f4496852902f21c3c522812b211a32b425e86cf0da62acc28a8c4708122a8c2b0846f0c220e84a68844692bf419c41046019e8a14e44b0895f15da134c3004ea78a6e248440a4e938cfa19c42234e8f8996368a72fc4d31b4720dca194cad8c7e2462638c529033610cc24b4c478182134c29983b9102a4b3c0a8883c970f410c29c4b138c7a469256ec5d50dfd2b4e18986fc950b095c634489f8d961bfa44dc38f0716112a43bc5d50451215e62380db1a1121461a888508ed7407c29c462189ae0bcc928445d8ed640fc7c9881910ad0a9e20394288383067c0df80bd038242247ec89890256227c44d870f02f214a453782a7123a273c4e4828f1036211438f86210c3e270c39684072311070626b8121033e06fc92782ab02f21c3c1a393570a522914119823110ee0a9c29c8819207e07040cd80f1022a0aec15b814b004e01c490741c1833e06fc0bc870f068e21dc92782ad05564d5c2948a45031602dc0e08027033e06fc9278fd908ba29ee18b93e883831c3c9ab8ff30381117615c82bd1f065172153c1790e1e0d1c119924f055a4d5c2948a450232117415386b9038129be39990b890af31b427890c08d4f181c38e462389c240a2310c4cb10421d7440b85bb102a05447c980c1230a20f43118621293603840d183bd015200ac0b7816d21da1d1c07886a724d11ab640d8845102e3fbc38f828f0c0e197438b85910d5a16da405c6fd0c0e215a353c6a70d5a202a34ac12110421d7440c903f102a3e4c34a814e8c033d6c3008ad2924305447c980c10352069c2569106923b147429b4919880e11ac8aa910890770c7441d48f386aa20843e481288f7f207409447bd851623ca2c9c4e726f114be0249170817b002c05e819f267912368ca822888bb12dc9cb891c87a70bc417440bd833e002c0df80bd07a6117426a8539102a3e4c40b918b1fde14749f68709145a1efc2c98aa487a7067c00581bf017a12341e986d90e6e135429c8ba1103621143de852e919f1c0c93c47bd8c321834374c3511e1d14be9dd8a4b0f7a287a27ac6e9102d0f4e36c873709aa14e4a63881710363fbc422851d12320f4c3028a6f0752233c381871687a7135429c881b108a20643f488171fde1f9c40a8f93298e1b6439b852f0a3a24643028a6f119e286c38b892102561b0c27e84f507224394403938707a6532a537c70f0c321ca475290da9233298c3dec70f0f7912360cf800b037e02f424693bb12311efe18381330f7e52f248cc91909aa14e45d088170dd2287a48cc6d902f24234387818126ae0d1c11884c5096e135429c8ba1102e20843f38fef0f921dcc468888f05e24b5c0b248f385ea0d5c1b746e98fce3fbc3b9448d833e002c0df80bd14de123426a8539102a054440b852f0266229436a908911e6142c381850f14c644cc3748a6109f6139c3f9902b1231123600580bd033e06fc53784d50a72205c2468a6327fe299a246c63d001602f40cf81bf0db242343878729150a43b428185170d7a130426a8539102e1f9c40a8f930c9a12349ff8a31025602cc53d84fb07fa068c55680bb1fe912362978a2d154a04ac2464a8582f21c3c1a386d9211a131425b93ab007e3d1a53dc60d083d29be9fa84e3270e1ae435086b30a4e135429c88190fd2205c3f3881502a21b645378a630a3a29ec0cd816b0a22144c0ba94a307520acc5328f770fe61b947d782f1059129ee5318391015245d479f8f6707f61fcc5324a6f8a4e05e438790ed282a0d1a527c40b014d29162409230947b091c72940bd801602f40cf93bb037d26f641087c9286526ce91682c8934f2e741208b6e9307)) (q (ReplayFast.packedGroup 6 0x2a260bf90c31eba13149454a859f7a3f1499a853f054106ee0dd812f0e621b2481841ab82e204ac1ac81aa94a7062c87f4a218ad23e2c1cc87cf0f1526f62bb94769017356c11c8d708fb3202c3ec47f582fe1c3c3fa44ada84608da0b4c17f02d1050e26d84ad02860f724d9c17326fd26460b98a4487a7205441087b70f920cdc1b5829b07a5245626e82f90dc924169c384e3021a06f429393bf06324ee40cb83ab02c62126289817520a5210e2f585e7068d1bee27486fa907b05cc0d8480b901620f4126824f198520f64058ca904b24c12405c25b04ba094464f47d98fb2202c632825f2609202e12a8a848fb337ac63982531c01167e2cf91e68d9f05447c994dc893f146c29b4451908621240a8901f0a6e14e4276849f08a1196e49088150d9e196a392c70f0e491efe0158565082e1d2e1eb83988e930c9c98d45cf86a641ca2e1c291214614da1f1c9b305990f56085830c879f047426187d8834b033c153415582661b340aa416d8d921cbc8dc41578e621b2490f40b186aa05c428e87be80db02c4036815706aa14e42518fed02533e4c3e0812882af02c4479806c82ab0c549e1406d816201b448281bd02da05540ab88151e8a26420abc1710d923e4c3db918b034a28bc08e831505d20a6c384834f066d05560de8359145e0c5424c851d155a3d1440b8fef122a245c18784a71561054e81793b48163247405881c100da24140de89bd14c902c60e0806d120a06f4532835727762882036c15300da0d5436d406d8db6247429481c102da24140a986c9102a1d24410875d1242187c3968817093201b426585130a1e142c39785bb02a23e4c06084e90a3a02c40aa8133062a4f0c9bc83d50b8640bc35a86fc82ab0d5c4628a2711820a4408583210b860384038912481631cbc274852908ee02c40aa813302ae3d8a0aac357018213a450e8a2723620a44190811d17b101b6289850f0a161cbc1ab86c909d223dc47a8a23151e04cc18a82ed05223d8c2cf806d293640bc1e780a90b9e0e84894844a82a71b6c48e816d02a60d640b880c10d92241427481bd038214a440a88171f26054449087490b763fbc0d1861f0e5e047425184ad0e5a4e4c229850b0a1e144c2768f630932055440583c50e960c549e182e90b8640bc37e83a1057e16040b283e30885202e1ac81bd038211dc058874b02af1b24274831505da0594031859f079d05562538ab682a724140de81c102a63d14533918d260e29820a9c1c1120a06f447288e7018205b436484e90a52205440b8f9302a2169c49087490b763fbc30f872f0e5a29ac285850f0a261474529918d14ce132c2e181531ec60edc41e812b14360c54405415382ae05540a991248b87173c2e1902e94a71b242748a61236204740958f6314360c5417681f503e60f3a4c8caad231a4c1c54d49898d9a04cc87a492182a23e4c32b4905838202b40b689051322067c0df851d0a6e147440b8fef08fa129c4e04905833e06fc44ec7310d921d24811477d8ef24b443fc849f08ad196e29b853909da196a3a4c0c11f2605443a4872a82db1df40b680bd113a147429b88151f26462c9dd8a52913b1b6c3be816d037a02f41aa8359277628da3bec16d038202f454581c1037a02f4536851d1d4e0d5c9dd8a288db7248440a877c82db02b405e89c30382266436d89050e1a227428e901902d9241e1c48536913b05c405e88a1113a12dc36a8ff3131204ac1ac922529122722482c0ad017a07044cc851d0e4e1b54753835913111b6e28e80ad017a07044cc819f037e1ccc0b6c5370db6273a056c141033e06fc05687310d92487c0b640ad828202b2481c17927791e76265879c917f1354a1d4803899a4ea20b0c4e702c11ab617b90bc8d2b136c82543d989b23fa20f7c1c903dd0c3e39790de82db1ab40cf81bf015a1cc4364869503820f64272816d024205c40d180c10a3a31b440b881b1fde2114401830f0dfe16942e7837d061e1b24398872b0c8e1c9c13882e5039e40bc43a89569007147425394e082db1b24398816d0a3a31b440d884515121b2439884050e550f6634a80ad0d92067c0df87310242070440181710346030428e8c6d102e3fbc45f83d924dd22fe28e84a71595200e0b68a890e561a6e28e861f15d91a560cf81bf015a11f63648731203105b609080c1034613c4636872b102a187c40140ad89ae04840b68171015a11f47af80bb218911f605e816d0d2a1ab40b884d70242067c8c581a30d3603047c68a530a3a1b5429a847d0e551a560b681710242067c0df80bd0e663cf440a88171f263fbc0d181a11f1902b60b6819f037e02f405686950d5a101c0b881211f02068a34ac17109ae0484356918b03461a6c05d80c1159a0ffc17882930d291ab67c988151e791a6e0b8918b0346030491a8a52815b05b40b88121033e06fc05e837706f21ccc48e88151f26462c0d180bb01821a5448e8815102e1edc7f781a10e6602b452f469588ee2b34529807b0daa001c7d881e71e7e0234142859b275e453a0b6c4d7038202f428e88bf02da539c8d58909120a135c0908529151603040d1853502d6205441081510eba45748c283b70c3e1ca4395850b0a1e1c2c38684b7098a1b4c34d83a12406174c23783f5152e05be0388f8282db070405e851d117e067c0df87331d1e2a5c0b694e71515) (q (ReplayFast.packedGroup 6 0xd441a7831714cd0cd6047823b1a6636cc349857304760e1c0e2803b01ce122407d875f0ed21e5439c85430faa1c0411783bf1f960ed435783350a46136403a85a907ba40dc3ef50f5a1be43d46bd823b1b5d43d612a823f1ae1437e6b58d8f0492361239dc6c30e75425636690f48d5b04943565065a2160eba7bbd117098d34d60b8834d0ef5297e08684e302c9296e059860d0839295e1fe906494a30bd42e74a4b86ae0d645354a41a4124b4a08dc33d2289041e08d8106946b49fc7bb46238d6e188a513c08d000d276e2ec9184820f041c8da4143a26e03c40a4814b0dbe050a4c3c12706cd237e097909691bb02140b2469595d614da2f7c07b01c514ce0db9094822f07fc1404087810e28d434a8116889b04647cc41178a66261c0438a3514b6113441087c9022e297c191c2f9111d045e2f78a5b089a20843e48087146a50cc447835105161b243ae8819207e1f8429981bf022e289c4c388dd11be40b48be83230c86191c136900f1d4114ce2f78a5b036e276c05e853314bd1a5652d844d10421f2434a45ef8bde045c5138a41098a05a441e4a418bde045c7a98a268bdf021c51a89db00b6297c52d8533822e289c28e8532882317bc2084905a07e4f7a299c70f0d921cb43cd864b14a1113628e85391e8a127c29984d714ae292c520918d130d045e0438a35022e0d544ed8a5b0a3a3d2c4c384d70a6a20843e4844d0d2b0bc4447444d810e28d408b835513b6296c28e834d0e123d2c4c384d70a6a205c7f7871b10421d743e48819207e1f8444783238d4205cc0438a3505f20d9452f84990d92295c7da8a4100f6537c34a80bb0b4a11340da4117822e021c51a834d064606dc52d89870a3a135c277c53529422082191c9db02e2021c51a834d14b6147440e949e822f296c08b8a5f0932295c2908087146a0d3438488dd11be132c29a8815102e20847c98fef0f921d7438d871d0d4213bc4c3901b13b620f409a80bb236a0a2c306832301c2537c52582f100e229041d1911289df021c51a9005023a04bc7f689da822f021c51a834d0e12045c4c38a5b18721a843559186822f021c51a82f9022e295c35590eb10d61f24191c087111e28d208bc087146a016c4ed88dd11be045a0cec171208d021e1498087130e296c0b089db033a292c056831706f506761af83a514be1b24398872b0c9605844ed8a510182021c4c381211fb2414c52d8a270c3e135c0b894d882c3237c46e819d14ae021c4c38a5b03723d0c26b851d0a72205c3f38fef02c2445c08a92990326186452580a90c1a34d427793990e2d058646f88dd033a295c0dc8f43098a047441e8a5b010e261c04b92a3032614a4078910502c2297a0cec1b90a4e437c0ce416194b6292c79d8819207e135c078925f02960bc4038807b148213947da85d90e9a39ca043c32314ae2414525808714820e4c23c81bd1b76470c0598c5c810f042c27381bd02c2021c28281bd0326241452588dd11be462430c860d064e36bc0af8163069e00fc096873d144d021e46e88df037a0c64043432386462416880918d11ba237c482510194b6295c8c78a5f099e1aac0de88dd11be4ee488080b701e2416c03f91b2a31f06f446e88df2772401408580b7026246ca8c4c35f074a297a8c3d3f514ad461627283f68e9715a43a5517d82fe50028bcc1b7036545de0f0931f0b65302673b83d718112f360188bcca2df35ac6c282411ab145a6068872d0a1e144c23384c30369457609a91b4a2b7079c171863d29d542ee85d85349fcf3e5c2f58fe7046d191618f8644a2af11d424a8476a2ab0d5c1aa8a28a2a73c34788864f1e0d453e08591d8a28308dc2ab82b2a26b148c8324f758e462fdc7ba8514a26710cc1f493bf075d44ae1258dd0a25315149e251259dbe449a891c4390c31443e391924c9eeb3dd422c8410a20f3bfc77d864f1df942ae855927724ea3912855cde51c0208fc6ea408789ce057c0b18193032e021c42450298216416c10782c89f673c5436f8f088e931d242bd90aa86cf0bfc7d990288603194c1b385b3060220ce3d98832a1ff00b42b383d709120e6c1ae85b6a1fb04cc174448d810a043c0ea848ca1ef042c1f1476b8ed621a2879d2b9094d43960dc817322de065c86fd2a314a7045452950d989a6509461b92cca1ab476c1b650c586264b021e9c8151f2605c41aa8fed023a0f4a860d1230ac13fa628e84d723b63fa285ec483098d42a61948fb4a13b07048425095825e401608583212009421e05e805a829b049417b814ca1033c3c703907f848a39ba83cc13b1dc541d690d872c9e8f12fc2598f46a0cf18442b050618d6a15e437c505d870e48126c3d4471b0e518c6cf50538d921caa827d449093a409c21f84df22e9412e6b98da7065a0ccc6b850439b5e09046bd5041849635c26b9c32d066235ca818c25b1b1d40ae9a081d29da3119c2394ec39da23b0c12f824918c53e267c480fa81f3039c07c50298d260a8280bc56b03a52a1616b8a84a023144c0da4fe985e6173a7d1c2f324b93e3626d905c9ee704ec0688db982e606d21d3d3bf074e3dca6cecdb925b236727c4c87307393e0607380f69ecf3cfc73984789ebf30b41eb8ef89eb7008c00a80b89e7f139423c4ea7807a1f3c30483989d1f10342334bd98a462bb61fe860524c614da575d2e501bd) (ReplayFast.packedGroup 6 0x234c35086ab0752254c282885c916341ec445870f0c56149c4a992292112234a20cc13f12b225541bf8917210e22c209fc95512ae41ec44588b1232e23c438786c906fe245c26b851d0a72205440b8f930fce05e452285270a52254c4a3908911a604fc1798f4124a2139427d89371eda0e4c38a841892af25548cb88f10e1e1b2431590c3205a1cbc30f895720f6222c26b837f122e145c29a881b108a1ff28cbd07b11160dfc48b919711623fa4469919d861213da8cbd07b11160dfc48b817106aa411a83dd07b12a9465652a86ab10a645be7f790eaa0f741ec4ac837f122e421c7a588b0a0f70e2c9c3895306fe245c240838d09d24e4c9b7812f11a622c41ab928d1e8a05ac27e8171102e23c47f7870f148a14a493c894693671adc81b462b82fe29121bfc95506fe256431589b3276625541bf89590c5626cc0bc907b01e2064c0cb85291eb541ee1bf895912a644144aa49b386fe256483d88d30d8600942ae82b321ee222c17b9195116206e44d9895327ba45ba8cac37f004a157483d82b321ee222c46988f106b205c48238954a2df0dfc2ae907b004a0acc8b750f78716157418c938721ed45be18b83e2a0f7255418188f106fe2564315907b12ae43ce28e90f2a06f138c8b7437f86fe3f644785029a06e410a1bfc31b205222c40dc873106fd40a619589550636157401281710e62465446982b306b2465c0de90290705465e823888aa32b2554398849912a6146418d83d506fe222c03689471e76205c7f7847d094e255a8c9c6cd15d704ec9e9462b801606e445844c78a16131a314caeb0a6914f6314853d0c553d460908f50a31f3eec6d0462d8bc618b28c6c5290331462606b8d1aa30f140c23350afa34642ba858cc9d18ce08e464347fb87720e4c1fe87fb2162114a8c2c5d50d0d20ae0e185971055241609289048e771cec3e2490580f6136c1798905029d45de1fb83f30746213239ed4c50e7945ce28a8427229143ee09286c3216643ec89747a9836e1ea2162c527021a4fd427181b702e60b147b4516f8226126a8b6c169212d45160898622a26f1cbc91a50f9825e45e284ac4cf0d564a227edcfdb1f1513de09d909489634af425884f723e5412626d90489f7f03041dc812122e63e327a8c4db00f645b2363c1cb039208822cfcfbf0b3d1a3e36586c70d1d1d362628f5101161d347b8468f8d1e48343464fcf81e24e327d5c21105953e9e2bd8d788e9700c43a5413f803a009409f93d29afb042c2074d798d92414c90e87268f4b15e432f86148eab17943d246af8bca4bf207cc43321f102667e780990bf2410a04cc75501f209242fc86af1b5202646d54d75828a00b403e4099809210cc8cb80b91046149c04c81968f3316442da8799105935be2ca85b5263e3e526b1c04b1f564522697c1c50126015439c4be1901a189a405c2d70ecd1d5607c823f04923f3c2fc90431b0a083c10881f917ca36b46b385b18b2a0f5c018856f14423e2c30493208adb20d42d843b580760ed207ccfcf1aae03e45f0820f228903e63aa8d6f1f9e355c07c83d10ada35f416382bd1a5e35c46b6802d028a09540738d6b03f2358c02b916e8eab3f3c6ab820d228915b67e78d570ada358c0fc91448adb15b47e78d5701f20f4402b880b1a5e00b40a2807d0eaa203c6b882551ad608446bc86df1f4d2a160738a84901715b47e78d5701f20f4415d8d711ada095416b8d6b042235e436f85951016439a07ccfcf1aae44dc5f0914503f208346b18d6f22ee35d407c8d7d0e2a35c207cc0510b160ecc2438493057a34bc6b6802d028a039c07c8a850ebd45de8a28fcf1aae08446bc81f91ac644dc5f08057041a35bc01883d71ae21c546be82c7057a34bc6b6814501ce45be03e8a850e9d44de89b91459ad609546b851379f9e083c6ab45a99f9600ec24485a8a2274d540f0510b8b2a0164991506587d2419404651018b2a01648bb4c57801203da3eac7d50eaa01f2357c6af18b6315c1248c5ea087355c6af82491ab5410602583b11f363f0281bd0431f9f096ca6149bd937a20ba6d9c59522ed36362ca93349af735ec6ab82591ae135ee12382431ab521ce2db928500f9202e98f85b68fbf19d430c47999f7a3e2a3b4c67b0c311d8e10686f88e8b0464a1846af8d5e35ec1238dae8d5f097c8204335866a1abc38082530e8308f46b8470198b608ec62b46af866a35ac62c82471b090efe2ab861a866b0cd41df916f0476202a2d4c87301f9150e1e8808c877f0cd46b58d57049a35c219ad0f50c320cd487a8d770cee35fa19ac049017243d42c283350322150c11d8b41077d150e2c28b43077f3f3c5fb4335838a012405c809702ee023c87a85850c32186c32685dd0bca0cd415e81970a4e515476f86d90baa0efc1c385431a6633ac6d88d971b5a00ec07385690b2216cc4168fbd0e724cbc02a8d6703fa2f922a1c23b1b2236046c683310ad2164411785b30e8a1e6219ad0f50b0a012405c861b0bca179c2ee86192862465c19a83bf9b1208ec6d44335812e023c2fc8335077e08ec6998ceb1b2e0ad46cf8db309120a2c06c8be51b56085c33b8fb307061be455c43bf99ce34c46c88d931b0200ec24482b51b0a360c1df8799069e08ba1dfc7410ec64cbc07e8d65028a07f45f1433582ee0a6c19a8d311b2612241a48d85059a)))) (q (q (ReplayFast.packedGroup 6 0x6ac27c937b11b62254a5c84dd0e371b0c1c58a510f8a1fa4a418a550d421fdc4ad44f9894a06ac26a87dd0a72205c7f78709069a147404a871b0d4213e23fbc4df258d1f76528924b0f8d1ee628288a48e3b1b549e98aeb023a3fb443844a5825206ac4b3811f0e3a22840dd89611e8a20547c9901b117a20843e4834d1fd2238c09d906909491c760dd896109ce259c9bc88e30e3a3d2c45e471d86a61fea1c4c8b7025f01744a6411f8252047c0d58737025e1c741c4855d0a9604a40d5811f0e6e04bc35d946f0f724bb479b895a8f7304a40d5811f0e6e04bc38e88bf0e091c764b4896512ba3d14355916f102d04be094838b025e250c4b48965069a147498388171fde402c3509037113243747f488bb0b3341e4043412f825204bc1c4c967128a0e24983412f825251bc1c585270e120d3408c849d0d4204bc61c92ec825f0d2c784411f8356047c4a08129128a0d34384838b18721a8435581231271047e08f90d9025d13ee09188b289f30e2c09188d688f704ec6dc412f823e06ac094847b260e205c7f78709069a1474097447b835611ec08f44f78daa0a548ad447b86960cac2ac8023046e04a414a847b027e134c29c88171fde20540a8863d0a52008c00e828304fe02ec069912d09ee13e4276871b0e3a1a842fc889b0d0e062c0ff820905a113de31e8f4b09ee0a5414144f78a522644381817309a614e440b8fef102a05441c5838f09020e3405d81ad225a3d8c27684eb0e361c7435085f9093a062c44d447b813211ec6d786771b5511ee04c8dc71afe372c33d84391b2a08f463043859cde3a8c11f8f0e825f1c6c350838b12a21aac4a581238232166208fc12f129a04a44b3813f0356047c09187c50fd24eec46d86c305ea0f7452a895a824704a44b38f4b116e0d5483982f52776236a08fc96710de0e1444a807b02461f1408f903f017644bc3ed88da8247259c1918894823f01ec17c84d907721f043e281510fd21f8481f845307b63e340a484030246047c4008fcb0076490a1eec525270504be0948967027e0e2c209847107ba04bc03d83d7112a11ec06c82951d5111ee1c58023003a34847a580d2825f04fc0948967082611c400a801d144e0ff41dc847b1dca04bc45b447b89b20e2c3fb87e107b60e4c9c3895a825f04bc1fe83b908a602ec8bc43dd87fa13641dc847b09ee0f743ee81512376114c30f80bb052a001c105828489ef01c403d889500ba22dc254c1b7229d11ee1c58f1b0726256c23d807b270e225223dc38b1e360e4c4ad8015003a30cc9c3808c85c74e5c4ad41bb89be4e5a0d5c1bb025204fc171861f0356246c39b9397096e1caa0d5c92f12463d1440a88191f261fa40d588830e6e43bca0c88c883574eec7a588c9115203040d542e3827e24ac49182e31236209c7a242e3925e248c1c5938711063cf42288815103205443f082e3272e137c48642e389b216bc1dc90ae8377248c094851d03764dec486892f07161c2498388171fde4e1c836891a83771474094892f07160e344418c6d0376205c038807b121a175c1fa83f309be11bc48d93ff122506ee4418129125e008c00e8c6d103240fc89788c9060a4b0409d829501a60b8a094c6f7025212a423d81bb1106147463688171fde068449544a98e620c948f6447b8d9204a4491873108f6139419291fa88f704a449181bb112a005400e808d128201ec23e84f682c343840b0441989963db21e9cda71ae636621bfc17128a50c9e9be8ec283770dfc0dd83d3021606f4193832b004a157416982b302be085c16443d3a70a0dfe0dd8129027e0dfc41888a886ff248c1ac86da837713a40948481071a06ec9b788c88673022c2ec92f6837704fc19c88db002a0094011801d113a06ec4514339864e262216cc61f034f1cc4829412985b20ce40b88355027e030409481a685b30b641bf853311290ce645b82d9827e10641e99393023a0e3424084e926de1b2428e834d0e1214b41c58015004a008c00e833911460d4c48e8815102e20843db81511fde1f2438e900b06da0dac35082f10df61cbc81b90a9117622cc456865108f6132c1dc84a9100e13ec16c8336867314741a6870906aa05c47f68d350eea1ee47f791e506710f4e20c837f10e205c4384834d0a3a1b2429b881507a63e4c7a0887888330dfc41886c9093222347a288171fde068420c8898906304bc9c9437f8e120d341bf812106aa406c0b88d350eea411c3dc8fef067212644ad852123c90dfe1bf88b71062135c28e8539102e3fbc80586a10612222c83e872f094e22ea445d0c5106300540128023003a20c44518fe9116d20c61a6835502e220c482382f311b51fee0b8928c89ef11dc003437f8ab2152c37b861509ee04fc1bf86c90dee222c434901f0ff63d1446d47fb89a21b2409f813b15d636e427280bb08ee14e43c48941129a01ec3fd488b8a420d34384871d094e4e2c043878915d6139423b478987160e3c29484428def1b2420c44f7827e0dfc1798fe90a421b242e787c31fde129c4b284198e5e40621bfc41906fe256c9c786c91fd214e446b881502762bac3c4815109ca144ca0c8939036a187c82f441986fe1b244ad8fe911ae2bac37b84f686ff13849cb413f883241ec445837f122e04fc4ac82f912aa135c1c5851d0a72205c4108fef0f9222c447885cf2016) (q (ReplayFast.packedGroup 6 0x5fc2ac81b5017645f48468a8904ea186c35e87370c9a4e54940845307760ef41ca877312350e5626a911f0d560e5437085b5105a3ef4406932d0c4a177c71e44a591a2221c914894a85c71c3c17144a19e9a211c0a642e3823a1b641d44129916e0b8c2508095114e1c3c0128015003a008c25288a3023a135428e853510321fa40948a6f115104a6361838b05ea520c52a86a1025112962508095114e047420d86d9071615742a593870d75128608e8095114e009400a801d004622dc43884a111461b6425587a90fba12923d4c55d0a961aec9cb93b3180206fa255c2a520ed129636c838b0aba1274152906f07c60c0c0df44a18a3a135429a88190fd20e2c8778f4d11661a8409142e385c6128408e8095114e22ec36c838b0ab215742a593870ef222cc30987f90d764e22250c13f116e22ec08e8095114e1b641c582e3270e22cc28c8f45102e1f9c3bc88af0ff21cdc1fe841f220a02a4078931285c7025445388b7023a21c417186d9002a0094011801d2976228c36182f709490b8e09f88b7023a025445386d9002a0094011801d0c3e1de445782e3094a0bdc92782a5114504a681b88b2823b047404a88fd0252431c08e8965012a23f42ac854b0ef2253423a86130c0a3d6c228c0b319a90b8e28d84a1095651f429a42d988a21ff208ec2d90252025409f811d05c61ea2418c6c90e5e1c92171c8310a3a0b8c48e4831a18e23ba3fbc6630cc2336c06b8eb48fcb20843ae80dc8f531f9423a801d0046034c09f80950ab2152c30987a90d921c3c3fb8d25106222ec4a7851b0f3520c63fc949d0cb51fe630288ae8fef030445788bb115240b4148861f08a244523f2c475003a008c069813f012a3f643d4c54b0ab2184c47788a7120203043028d24823b04a416c809507160e3437b84750f52047447684e50bb20fba3d4c54b0ab21bdc30984750f524e2c6e047a983721ea437b851d027e244c49580b315d91ea637b891d102e206c3f38fef108a1dcc4a786c9080a40b23d1c4e507e913b639a838085b304a43bc8095027e0e2c1c784810a961bdc480811d11da247440a88191f2640fc27688810f46229c060871b02420b648f988e702d613c429482910a2a1a54054881f08951e8e26b84e507160e348c988c5024a17641fa80710296053c07882f311ce14a491c44ed812a1bdc08e833911d9047604a813f07a211dc3d48881023a2054983411d82a21e8c89684ed02391e8e06087a28f530f4400a801d028201ec513411d823a3d2c453411d988e04749c947a39062229a3bec6791b8d1de6387838f090205e48f845a78e1e18aa094c129027e025448485a712cd1c6e09080c10efa536a2d3c8a102f21c3c52285170a5231b44a882e3902e0ff43f24129812a242409f838b025222f40608967270e25847a288151f26248417188e328f24ff449742e38c3e52ea094c0950f52242204ac2e3012a04a43bc85a70e3622f22d3c77905c604a44b38095027e05c43d188a1208e0d642d347a387164e1c4b08f4510424ee482d875d015201c48fa477985c604a44b389690eeb147448345a7a1ae238a27dc6ab12b50fb61c58887110a223435583931e3d0b8e2d382e3012a0fb427d8733033e04fc011801d01a6030468f45a785c602f41f685a7065600942ae82b3012a15640118733046e36722d3c3ed21ae02521f6c7f705c604fc1f689650ef222621f6c13f07da0b8c05e84d50fee05c40cf838d0046007492c8815102e20647c98fef0fd2034c3ba87790182196c2d391f30d9e1b54677811d095e13b423b87a311a622223bcd259102a3e4c1bf4775a3160dfc43c43ed85c601744a685290fee225404a813f07da1694060837f0ef21d6c3ba88db1eaa1a8442e4775a4323e0a1f6c2e30fee225409f837f0fee225426e82e302520e2c2ae854b0eee1fa43f083ed0d421aec88c87a70f6225021f6c7790ff21ddc3f087e90eea16ec02e894d0a5213740cf813f0046007442e86e10dc612ac06980c10f6234a46968ee512820fb48ab84ed17b6459c4ad485d87161aac42e895a91a71aac446486f8d5625723fbc09502520f543fb48278aba009441347f7865600942ae87f6904f0f543fbc2b321ed13ee1ac90d711b50b8e171834f116e1c241c58c390d421aac27d47dd81e2046488288b285c70b8c04a871b852e06e495345939cca392c1268dd889f306e41c042e385c622dc87988ba894b22ec26a851d0a6a20643f4838b25d6416452a86a1115a1fdc45942e3812a06ae0dc9458823f15642a58614812b13e408f82e3012a067c2c9886e812b0b8c27c8095094a047c0d581290aba152c4b288b7052204ec80081b7104e137c4ad87370d7636e4a0c86ab04e63afa171c4f911b613e404a89650356047c25284f906a60bd436193e50f8a1fa438d8a5509920b8a38ec34b06e113e625281ab012a047c1a687090716496461c88170d421aac7f787f70342257204ac11f26f606ac08f84a509f21f7426a88d30a72205440b8f931fde1c7426f888d0a320252469c7dd0356488425248b189aa227644985388fbb047c3ee84f9104e137c4ad81ab112a129417c8521012a222e850886a90df06ac44a84a505f204fc011801d116e06fc06980c1060a33a2413c1ab027e008c00e86d515d622dc0df80d306aa030467647dda6f6047a27cc4a5023e) (ReplayFast.packedGroup 6 0x83c2188fa904220fda5b7c243048e2d3a5b6c4e107652dae292909096d3499493684cb09a227325b3cc1f180e0ccc60b4b658e161c34809929e96c7412c6cb4b4b9dde2d2c7644b578396073413f4b4b866639ba177c1330b3e0bba5a2c17127992cfe61b8716965f39c47624b2d8b0a4a82469c8d317652c465d9865117692c0e18f930295fb17ac30d4afb80b25202576cb39178212245d74aeb85ae021a52bd23703b507962f581e4948b095c5d14a358e2a2eea513c1cd090612042f585850ac1288617e87b30f1d26462c885670dbe3f524c4c2d70b2e1d9a4adc35d0b69076e0ed8b6312b62da412a8b7316de10e430c867716ed256e0ed8b6316d2094c58848f1897e12cc0b2818b02cd21ce23f84bb09660fd41fb843310bd12ae054895883b7256c57e81db169621cc1638b2f005a07e4106821116ae2d9c5b880570b2a23c45b683d709561d3c7de81e305ae0af45b248f180ae076c5a582c7165e00b423f8fa907a20af425588f116c921ce4ad81db169611fc25d84b316ea21cc0fc820d04222d5c5b38b710ace1b7c4c4885f1f520fdc218843316d22dcc12f8b1093132dc42ca8afd00ae076c5a58b6d07ae16dc4168fbd03c60b5c15d8b6490e7076c5a58873041a2d9a439c95b15fa2cbc01681db169611fc0a281f904222d5c5b880570b2a159c36f90ff16da3ea41e8887292b7076c1078b4a92af15ac2ca85b4853f166c4ab41db853e256c0ed8b6704362dc410c820115fa260c5ab47f187ae1fc24c1cfdb202d256628685010335076e5b481db12b1255e24184810af2482a0edc1db12ae2cfa0edcb6903b62d5c286850b068e120c242898303ce0aca4c1cb6b06c20bc425e84bf16ca0ba419682d51435256e5b48959849a2d8a2bac2bf033514ee2c0873e83b711fc0ed85770ae215d42b58b6d16e62dd45b88fcd1622093c5b18675224a1bbc5bb41db83b61e2c3c081d3053f00e401a8b2f1622062c59f41db96d60b6c23f81db1f8a1dfc14f90e703c62dc429d81d3007a00bc5b683eb15f90a7e23f800100ae074c80b8afd0aee2dc41f58b6c83b72da45b582db097a0bc425f81db05da14342858483090a0d1c1598b650ece0cb429f829e92af0de45bb4955807e120424280971605254e4a98b5304922d2a4a9c25b04822dca4a3cb33028a2c0249ccafb028a2cb249bcb31028a2bfa490c4b30a29245e2948448920f165c9978627a92e189a478ca850e9d23be11d8cc291c7238c4778c830492327a477c25f04963912471cca91c9e091c74e48db91b6093c12b823d1bb9236e46d8c730472324a46dc23f04a2318a46bc68308f1234e20b8bac91a311fca1344cd899a418a465ca9f154602f44f64899930611e2446c0170042008c04b8f9c91131e2c7d0829e910f4f2c6514885a16222146f1823d1ba5221612782431c8521e60bf9200845b1aac116485d87ae30d2423c0bb1b71209e1eb839a8ff31c3c81247f1806228823eec5771d4d0ffe26d83fe829b13740a647c78a46295a3a4c6c90e91106628d84188c57008c31547a58bca1e923d8c3191af91ea60388bcc876b15cc1da40a5814a529a185c52506151e9e26c87b08ee70494a1646e1851e1fc235ec00d28b907be18281ee8307060c7c2462b804247f22d3c119288510560b8851d069a52aa1b7c291082a0dbc27891c90f8d145e0fa82ec8957051403e44a58a52149c7e044a189d21cda1dec04b1f9a10fc95591ea85c7351c75f41af8a2a12fc0d741ab897e145209fc9f30d5627e2097cf53098a40b2094c64b22d1047632580d1146a45a43909074812b3ca4796864f1e5d002e0d580950ef20474094812f001600740cf802301a604fc06091d719e61ccc23a412f825204bc08e41ab83560254094811d00ba1de44a641ab835604a4843811c8357047404a813f0a3a496440b87e714ae1de44894095835604a408e8095027e14b447e84d50a3a14d440a88190fd240fc17184a51102128446290ef077a23da250c095023a04a40d582e3094a220447e86d90aba152c25088f70d76441435580f106064e6c8388da5041e2fb2250c095027e047409481ab094a220447e81210a3a4e5c26f8c4711d90ef61c584a1077a137c47644a58db2209a171c00b11f906ae04a88e70252047484388fc8253025409481ab11f904a609482e3093706e41ddc17f036240540b442e3835604a408e83bb112a248c17c908911b61b0c171895b0d5629544298fef0ef250444a642e38a4e169a0d5c12903560b8a1f6d021058e125a171c129023a135404a813f07160e3417188e70776220417c83ed094a01c428e8535103212ac350851711ee137c1fa849b0b4a495228bc2e3012a239c08e86ab0957047426a80950a3a14d440c87e9290641e446244a58a3a0be426a838b0a6a42ec40c80f10fd240fc3d385a111ee12bc52a43ed91ce220417c88ed260e206481f87e10fd20ee426a807b07fe0f6c0a48801091223dc2938142877b44bc85990fb07ae2d121ddcf4b02510e56355893885c71c3c31585270ef2157408e86d90a961aec387862b0a2e135429a82e310321fa409f838b071a3d2c252839509721314861902d0e6e187c335866729220fbc1f6893921de232a1cac13f023a1c3c315851709aa14d440a815105c63d2c25283fd0aba1b642a586bb10321fa440b8fef0fce))) (q (ReplayFast.packedGroup 6 0x411e7f786a129611b5e30c86d71e1d40de0df8db4a06b26dc4ba8fad80ba27326d9c5651b6515262a48faca04b21b4043502194ce1aac5365015813236ba6abcd571f2d404e1278d5aa02332d46f982431cb51b5e303860d15c90efe2a483be8a2f1b5c28b50078c0e18344dc50038c0e18345544ffd9c0633141218e6a9fe318346714ae19da62b84777437386ea0dcc6da4feb897e12f48b646e78d860bd43734fdb981e03546834fd58b2e07847d3d4970c493e8e36f8e9a9eff1aac7bf48cd85ea2332415c82b0f25347e0f58d1e9eff0bd485f94829c9f15dc0e94b03954a110a42dc6c305ea1b9642d86e48e77049439d491586d63dfc48a441586aa1052446c6b51605003e007888c904f15a44134bb3871a393a5b9c41716e518ae3888bb28a77198429d44d9802e18aa07cc04b01f1050e26c8142891b0c7424643018b220c023fbc6650fed3e162909094937b00e44de4f83808a44ca7b6c56b22153d8e0e6915c8da31b5c3684f55909a0fda7a9cf7b200e41aa368c4c10da2451a083c63d2562041c6d249b3a22e26ca4c3c987066d393e2a5855d1c9d3cde817872c9e5f0e341c78a4696cb2d948124f2d86aa1dea0f6c13d03da0baa089c3210d6e41f40894f1b9ffa3b866cb902c9d970e447f549b382fe3b2a089c6b7022626cc190914523323b8437c4ee58c764692765d357236d3b167bd90c09d873b0c9404ad38d9a2b4a761d1910a6d3a9e230800a8b7b16f43464e718396073413e4a7d9f761852402c80505951d3626085d514fa1d32727cc65071e48fc0054e498d9a43f2402c805059138f6886865c9bd70d4c4af48dd94ba0d4c54a43659dde0d9476e410f821e23726f1c2f3214a3e8a6eec089044530de36a936c825304a409a800b186d04a609480d1098a06ca6e8c8ef1d451cae39b872a9b4b1cac39484c52021367621384370a291726184872f0df216f42e48829205e45326cccff10a71365e325800b20251bee1ab812b0ef5055685b815526e23e9c37d44a7894e427ca5a4d7f8d921ad435890130e5a0a140f5902e8edf0bcc3b78fa29af3462c801849e85d31b441744d738262059a231c46308e935b665a83771991355e28785110689351e76d82511be52b7e56f8eee9a6b0d6477746fb862a1b3437d495f92be14da571c5050a1e1112570c3771b4d2b7e1bc8e9495b70a3c34a4aa58c1e419a42cc859290529f6237808b13b529ee2bf85890df9291e233800a940f101c325917b205926d6237948c92971b243964647898a12e418f85d50df90c9639886c9034e1c9c32386430e160c924a4cea306ee36123a4ca8922f90dbe56d8a0706de2a943a48a7d15be3f64571851d15c226d46368819207e1fa4387894b1292493c0bc9089055a0d1c523814d1e9a03c43508bbb046629ec2b04ae195b6281c1b78aa50e924ff453e474995b6281c1b78aa51a6a2b8c57089b5270a1cc44a589490e9235e2570cd3515c62b6c503836f154a0c6c56f851d129625246368817061e3fbc5704d3595be147456d8a0706de2a9492c8815102e3e4c7f7918b148e435c570c4a715c134b60de8db495b72b6c53e8d351a5a2a9269acadf1a6a2b8c26a8adb14fa252c4a4870921ca1ccc570834f0c0e21fa192d00f064934d669a8aa50e62252c4a490e49a6b34d456dc49b154a0d4456d4d3594fa34b61a68ada92bf0a444af4ba18522428a56dcadf06de281c7a589b50a3a2b6c57186f715c2170c179919d148d2b6e1b78a0715be247441087c91e960c8c4da436f95b60dbc5234adb95be2e845708d2d14fa52ec30f864b05b22b6a696cadf06aa05c482393bb13692e8656f8ba1210e2b8a5d0cba1136a25244a5883897432b7c26b903515be421c571901b1a690dbe1b78d2d15c50dbe5d089b506de2b8456f8fe91a690dbe5d089b505e60d5c1b78ade97430d5c56f8ba115c61b240b686db15b6247440a8f9328f202eca0f4d35a18e29f2696d08715bd159e7c585950ace4c82679cc511a9e092c69e4ced849639ba2c9c59319e609046764cf399e637f2694c4b5096e168a627cc4f1792051464e4a3d91de3a8c51e8cae99333a5c65182471c9123be4778e6f04a6326268fcc6504fd33ce2c9823b1bcd33b673282391d3133a66748ced048209346b54ced9ab208ec6ab4ce99ab635c411c8d848e8750ac67487431d4533a6930823b1bdd117e1c6838f08be002a654d0ab195233a411d82551bb933a66f582491ba132a6855927704b63b2a64bcc971952327412a8cb89953097c1298e90992f3a3465a82571db51876155861c899b147c2664c93839a3192644c03d18e715dc8154c658c7e002c8034c63a4e2318c663823d1cd9318e129823b192d23be11e823b1991238e4718c6318ca08f44774c6598c639a41298c9298c7095412b823f1911318604d9350986f46d40be4b758726107246dc8db16e930d6203930a96eb2dd461a825d225530d66328245190530ce14480d910ad2fb62a2913c97b7192c23b4bcd82f20d1a5ddc6470da640b25dac163025a3d925b1c2c91eca065c00c890287a70f4c8258b63065e35b25d9c2ad0d3d2dde3f28f4496eb236c6f58e4f048632a24eed15513ba0d4c4f548dd863a237240ec17106aa20741b544db827646da192c325233e1be21edc4db0fc240fc8b283da96e715bc01b839896e3) (q (ReplayFast.packedGroup 6 0x3be2157c2690187030c78040018b2a16d4416882f1f7a1f3c0f080010731041e1ae93328187030c751802b0872332447781071e2609e48c44107820e0abc06182171e1200ac21c8cc91d46194c8c48107055e030c02182131dba07f471a802b08723a8c4778435013e10848448eef05b6021c237900c855f030c015843925f1030e7808f0f10463a8c0618107005615bc7878f090aca3a8c32a804308262ea421b84331df20abc1c2809b04ee09e42f88e351a3608dc993910102f21e2c8b987cf0e220cfc1b282c305823c547e58d5086cb3bbc71a8ec905ba072476e82e51f66021c2c48c64855f3c3c7848ea30caa1a1c0fe8385042638d402181c9050a3b7404d8ea31752017c1be8eef06ca24ac16d8f6f004e021c8129173055e513a411c0c3042e041e7518c2d020e3c0401584390f7f036c66441079d463c3c083856f84ae3322083cf0f020e3a8c1c28f01185a00ac219856f1e2609e406c8d1a8adf3be42b78c2d0056104c3df8f090fc73d7c3a5835d0e891efe2ef865103fe38d43b4d33b0b2e3e9a083c02b01864be4047c4391e0100ae0158107011d1d5e1078e06820f3c043b481070f7e085c78481fd1c6a161401f9435017239bc04b86191a361934993879310221d5c10b8f090b0a4c543318ef91e2615a47ac8d6f089e25d23dfc107007e50d43a141079e021da40834787a5f64b32083c787020d198e33191808f0f012475180b9012e11f623e8d1a8eaf1a3436bc5e50c3511f606c8c2c820f3c046168ea31c0e00bc0838f090ad611f41e881d30ad61e1c40780d92666346c82c8f1288fb381c2b58c2d1d4611e43318f131a6a3d7c999882d1f7a03643a187bf1a35041e2bc86730fc5023e015808f020e083c7038f0f007e50d483f41078056023c01f890681873c3c75182511c0d023e015810708fa2bf46168f0f0dae0f441088f090aca0124a1a80b91cde025c68d805503f238d42ca8d6f1f2a19342d887910f263be43ab880f0b6e3c042c58049094a02e40bb808f08ea113c41180c3017a065a36bcfaf1df208447848565009250d473785e11e0211e4238864d0cde1b5c2278f13105a16445f04afd805611f40248907a86a0e12340c1c7004d11f6787802b1c0e1a0423e47bfa67609d471a46819e1e381c1228e6f04da3c4c2b88c2d0f7e0f447809435008e012c6a88ef90d023c244de87448d0350d40258ef907a209b4789868108ea113c2ef826b04d2346c71a8907265e1f763ee878a8f7f3c3c2b88f01286a11e4023804b1aa23be44de86d68e9b012ca1a47458c9e4cc236bc64d0d0219bc7848f1307ae4cc2015cb731df21d342c1802b208e2bf41078dd080572dcc77c874d0b0640645b98ef90f7e217c6648c2d00561d140fc820d0dad1efe6d292f88e9b2dcc77c87bf0e9a0fa4780474d9e1e33243a682571d451d363df8b731df233243a6885f09be30b401581f9041a113436bc1190dae38d476e82bd1aa21d7c5428ec88daf121c2d381191dba1b5c6a84b739992411c5b990371d452dce823820f16e5411e82392f8a0b3198c941504799921d3478787691e012dce6648b731d464be481bc257206e3c3a5b9c7bf16e61da41c887df07e52dce6d28c2d19921efc1e88f0f0ade2dcc3e98835049639bc1348e3504223c242ca80d50b6a346c32782791e2536966168cc91c0e090c737826b12b7035468d47bf8f7e256c6d290378b0a406657e8dd0a01b17ac7518cc901ae3c0468d866322be24b42564da58f7e4be24adccc90f7e3a8c12b8f0e8f7f36944ad87bf19923c3c107874c8f7f33246d287bf1e1e256e33d8f008f7f193478086810cde3c4c7848c2d201a16442b283d712b61efa806cef904ba3ebc7034da588f23c0269ac58322e91f8e30b85eb0e851d3612e8e068daf051407e44f99df230b471a85b11e1111f61288ea282bb09b483f41078dae11f408384f92132438498780c502ba34d4135900c89f31b5c23e810709f21d343f18aa7016633242ea82950c8a0c7c9f88341057a1d0a4bac3d108e11f8e3a682951d460c7c1b2474d852a3d2c27c8d35154e28cc4d08abd05ee3b746d280d1018a02cc6648f01017211c401f80490bae088c13a874288fb041c36b901925d240dc14a8ea302f225d419490b523721d343f1946b1df20a2c23e4975851625d280cd2e9052a3a8c14589f49bbb00fc0cd4da59d46346c06b80d9199230b401f8207275609f246ec63b106111f65538ab507262a7a0aecaa71e0211c414a81e70bae02cc66480b900923772083c47d246a05740b9847d20321bdc31e8f4b2172047425b84c509823bbc6d2800b21c6031408388dd052a52e45ab8edd16ca4f64343868d0b0611c4a2783f5040e09fa083d0b90c7a1bdc4d0891f14662af417b8107052a4f6455a86870bf23e127d6cf5f1e1111f623e815d1a5b05cc08e447d88ea3c020aec6d708fa34b40ae4d3585163a8a696c16d206d05760ae905f02e248d44ba8a4905161bea524ca4900ba29724bacaa700ba2af20aed0371b6a285c504923513ce27d44ec83530d860bd48ca8edd06d6042c507815d0f86411c7cc447d8dae11f436b8d2d12ea3eb482f90d720b234d452e505980ba41624bacd2d12ea285c86b89d905ee0c5c76e4f2d82e23cb282fca7f00ba2a527d6cfad136d4166524835905ee2b82825c60d1415) (ReplayFast.packedGroup 6 0x174c11486bd24251dde5ba8fcf10051dce1ac918b0ee61dda8bac605167e4b3244fc5c5113d45be04194389ae701fc6b9516d85a203ac16551698a3614641b75167874a282a8b2c999017a25aa766c119032539d673a8ecc95c30d64570515d89a2123a8adc3a5137114c626b81210a61456618182cca2af095c74c44c7898e1cb2313c54b0c4d204e021804105a120160e781c91009043e2718813021e4b528aac6b505a145367d48493059542b60e790ac9d67193c759514787f611521e0c3770781451623683f296d711fc5b54fb3a05a09b48be42e985520ba279bcfb31db925260f582771e6d0dce1b98948a1b31a8407882d08eb314743ac5065a97653b2724d4b921b135fe022906490030bdc40047458aca1d1227bd4b709ed34d618a8e48983310fc69a4bb38abe2eca5dace711afd2d8e8378b628ddb30645da468f8dda1a3a761c51b1d852dc65b8885ea27b18ac8cf86fca273034400591b4a2671c4c8fb512da4e610843ec512b8d561722845c5072115447e24c8998894f1474253510d863e1ad4911510b8e5e3dfc35a939c86cf132c5084127866e128c09383670b9143f66a28eab09123aea87bc4cb267d3c6e3648ee10d623c6a83ec4891b11366635085c890f71464303887b1e891dae28e8d988b9314743b543098e5e0c2436a85c920fa4f0a865cf4525f64da2771c6a115a612e47714b6596ca3fc400543258d921cc490f800b06491dae3b5929c9eff1cbc322436b86a60bd41b5489d89ae0bcc44e44f589ea127a69cc4cf1efd1e9e9bb87c68eb321ec92c46e18132372a367c63d16ad0da62928368828701ec3f487e1207e050a278c09b1a71050e0a187a681bf0a3c05980c107fa037c370875909e21b3a7f8c64b28313d4610c86fe883f432c20f408f805a023a5d8cbb11786105c593495781663fc2383c70710d11b7687b888e8a5b4c7c4ab44b1827645421dcc3b90a5a137409080c11f7e3d4489c86dd0961412e303904aa1f702e48a48097097e06ca87bd4b30f85192632492b2895f137417c8195232a21a425791fea1cf03044e950d393460bdc0434f85828a2f8a503c5472551222e3618a5490a302ec50348018d86434a3f7c35726d51dee303828d10a21dec27893ac8edb0bd47c2471991165092383c7ef14b5182e4bb805b139d114630484508a43509486587c681eb0be444787c5207e1fa43e18fef0b76137435585210eda295487288010e32504424580f50d821afc3838f8d0c164172872c5212909340e64780d51a05438e2a2854f0c354386680824319ed42fe85f8bca904f00c441350dd825a466286cc9a105ee28ca86bc40f201d430677d8c2307ae3bc285fcc0704862fd285dcc7d19822f2c3f88cbca173399c1218dfea16f08f465f44ff8a5213fa753c38d071e3a9a85ac017248d42c65a78b7d049e2c6a857c09722b13e9e7d38192998f314465e8489198d42ae0dc8192a15312fc0b24b6f83b62dbc58d50a59bf239841218cbaa14335ec62d5095816a03fc8d94fa7833605cc0df435d86ba3a624adc95b1f4d41fe2ef8fd4a0f7345c11f8d009f230e7c7c846818d02361283bce6525e232fa839c3d108f1213e030884e89c313842728fa89f8714147e142a788ee0a9c23c5071980e309c1258bca9a7309b469c506d85ae2e324a3c9471725189e2ae838f1b2e189a6f9ce5b1db609146f9506b837a3fe2833ce03048a39aa831c6b118c940de81b8f02a0bf2fd46138245180d40368068efca0b3062c80a50479a2e311412e8cf69fb73f6c71750379bfe0914733502599ee091468050199dfa37f412e8cbea01b39941228dfc9fb737341228e1c9f4f3f6c64f4f5f8bb211da7acc1bf20293b2688b81b29ba3445c0da4da5831e4f840ae4d6f81b632fa1aec35d18451a063408cea9aa30cfc34e82b29a733d74a27872899db0a2c4954be1897a05725b9c5a710bd2bf62558b1a948f38cc71484891a71256e4ad8bcb01ae2f5a4adc0d901b63112483cba717361224599468181b22f920f9c1f30d0123be1288f029047356c1288dae8e2316442cb8e2c8c4f0e34523456f87a20ec21aec0d91a250abe2cb8627267505760c781870a29030e0e68f7b289d023e0a28f808057030c047815d0cca17940028e0702ba00ac1ae871082bb00ac061808f1e1e0abc784815d0ade33223f1c25d199105760ae8e070fc6083c61647e384e238d4780841308661fc477c42af811e0abc061456f84da33b21aec0c304da023a157cf0f04220574703408f818600ac209835d011e083c61682af1e1215bc71a87f11df210c4780456f818607e404742af81860844047c35d018600ac703808f1a3609ac388408f9c0e15bc78482af1c6a15ac1ae8f130056023c6648757806a40aa157ce0706ba00ac15787108adf381c1ae802b0ade1c467378243011e33222b7c0c306ba19d42f58da086bb3c4c061802b1e1e0d742b78e6f048a1d5a2b7c20f1e1e381c2b8825d199209ac1348d1b1c6a1f8c77c8365807a40aa1aecf131e1e030c015841306ca15bc737824b1992084478485650fc60d722b7cc2d1e1e00ac20987111e1215941ae87e3199215bc4ad47118422030a1b2cc2d1c0e0d943888e348fc710cc78047119e263c3c1228e6f005e15c42b7902b1a3515be13580c286cb3c3c7038245055e39ba1aecc2d0fc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51a2012c11f07164e1c0058023023e02fc39b8025272e047c05f838b002a154c2a5801d0992137c04685db08f23ca47908c3b08be4bb41eb861f1262250c14882fa804b02fc01187370a96002c2ac8613023e244c49590db037611e2005c023023e002c1ee8025037e034408f802307ba00940df8173272e06ce25c81b4804b152c2a9811f017e4e5c26f91790bb600941c583dd002a007404684b900460a641c681b31b9236f45f792ed07ae243484388ac871b45e401280230ab2152c30a8ced1b2a09ac3704025817e008c005838d29aa1cda011c023023e02fc1c580150ab2154c2a5801d270e4e5c240855f112a137c1c4894122f2023430a85db25da01ec61e40238532047c1c593870902008c43880bd09aa048c9d986a103422202011c11f272e12041c788190fd20a6426a838b002a0094011801d02461a847a681a109f6228c60088a689f70a6426a811f272e12e41c7838b02461a840d088190fd23d3425b80bd27664544462438fa4b20a6605f811f07164e1c9cb85271142132426f8967128a147408c81230d420a644978539102e20847f7875d2016242487693b3015206fc2f78bb3052225a214cc38b023e048c3508119017e259c9cb84c90a4e0054011923d117a068448490ed2766070405c41a1869e172208fc0bf00160e3c0d0811f053213ec497891b12261aac20c890d0fe6068427d80bf125e246c3558299122615742a586bb0ab2184c39b903d125513ee14c811f09f62ecc27a80bf12a2421c45744fb817e068439b854b05321564309938b0dd10e560db938085f71e1c88a4299a2f215642a58615017e068439b800b0aa6152c27d82990f1211a42ed8629072a0bec497462999da3cd475c8f090492215474044fb817e068439b855d0a961aec79c8ced1d7e215474482491e29047e05f81a10aba152c35d896709f618a44b28737023e181c79c411f823e18a68bc8628834306842af80bf12ce13ec2ae854b0d76002c2ac85530ef245e430a878908d23cca3bcc1a10c53157c05f896709f615742a586bb002a1564011894d0172186c0598ce08abf181c306896522f225321cac5af07290a6605f886f12d106862ac854b0532185405f800b0abe1e243bc84690342181c4b4895d27aa24020d0c51d017e06844b4895d120221bc7a28709167d068605f81a112c23d3c48441a18a3a135429a88171fde068446a88ec8abf0a649c58023002a02e42ac854b0c2a14741af855d017e1aec012801d0526238c9a8924f0c524ee415a8b69192e14d440d88450abe481c43a828f12a222ee36f8eba8abf02fc4a783a512d10a662ae854b001600542ac80250abe0e34011801d29aa319439980b90c363d749a8829911c522de05493809167378444dcca906f240a2181c303056512060b988bb00150e2605f838912cd0ce6005838f071a3fd405d8015003a02341c581bf115a01ec8bc905501ba2f9c4578677082e2faa05fc0bf0aba157c2a5872f18ca414a05fc5590a96185405f833911663cfc00a854b0c520e2c012855f0046007423c85d91ce6083c4718f1b26a10ce6294889a817f002c7ad878908d2126424080bf11fa1de445b8351202902fe7ad838b017e0ce424081bf023a002a47ec015004a008c00e877926a123de75e8ea311cf096c6f748bb837249f2240c15700150ce6240810b28ea0e2c005838f0ab2152c19c8529113611142358614867312042ac854b0c360ce4459cea708be09e413988e28c530c9c42a87d88673002c19c8ee508f1189e2748fe3263512067ad9179090242141908f5b002a00740128c61090214a42ac854b0c2a002c0ab8ced26e20054085917f16c6083c86f448180163d6c29484810a96061c313845f0f1218fc53e462780160e2c9c391891eb606f4054855f08d611a48c8924f0c4e02ec4598629116f248c49590f70e0a239a314cced0c524e9447e462999da18a49d288f68c53132c28c8628916722cc45b88bb1e9e229a676c28f19d9394e3038086870b3a1c1c28e5304923af28c8d3710aba00943bc82b2a3130054012855f227243e28bdd1690a6d45e6005846b0c7e117a8bac4091f76110a481c5292366065c2ae890307c545669c3810d0a4e11fc0bc870f1ac6066a42cc4d510b249628aac86d1e353cbe0c0810b0a5213648df892c90db1ad453d82d085533cbc154886ca27b03649b3510f833602dc8875063808e04a2424c4331e311ec608c852709c64e1c18c93b9037a1ec4952838b02c621249bf483183ae4552409c305027646dc0f381d510260892376c4cb0a3245d2322c72f0c8a20c4886906287073f6418d8731021606f482d84e90706083c37650818536456240ec51d069a2072818c31f227938f635087151c7926ce11889b299f70a2467d8f269cdb095411f8e671cda1b7c72d4e87870a08ec12a8e869bc342048188e1b04923782818c24104b63a1a759ceaf1d663ac267dc6531e5533d64f780bd155531261248cf49047208c620825f19f5208e12d825918910dd61ba83771046357e6af824d2061357e6ac82551abd456e12f8ebca143091c7234c5598b2316c1268c548223138c088482390460dca6a3cd471d193cbe6cb90648c8732a43ec809b046e513c32191609af735ec97090a090ab09b41358f2e8223044442a50d1a2b6273a7e7c50323b92dd638590d09007) (ReplayFast.packedGroup 6 0x1e6ca2d89c083533d1440b8fef102a1edc7c9817106aa0d343fd8fed0e1220744c390ea83472aa41d28abe82c3073c0e4810b06420b22094c1610252021c92481a882c306a40948161142a021c1af89630e622bdc1d28ae521122a4c384834f03464394579811916ea07d41b48379115e144c9bf41a3835208844e58171024204a404388611f260dfc0d18aef01764fea0fac11916ea0da44578d9702a61c340fa82e0844306a409483d5010d04a60d482212772272c094896303520bdc1928af6825306a41498129142a08841c18a9302f214b495b83c1033514b629483170c32325a1e0c1a9062e06a40948a1507062a4c0bc9133052608844b1837d192e15246d086150b0a0f0435e8885228608c440180eb249d0e0e1a78ae0825308840d48963037204a408a90aa844306a41c193fd070606a40bc913306be258c2968af7074a2b9405b83170e1e493c5dd861d055a1cf42b080b5052651640f481d703160b44110880306d244fa296c3831fb206a21c1c1a915260d3c2968a1506b23bbc6d381bd03160ddc4e58773070514b60d4896302e606e493e84fb15de148457243838e622bda170c4ad04fd06a60d482e12776272a170c1a91576422454982e1142a048438e42e185c22a4c0d48f4b02e63dcc57789630a422b9429481c709b6045405b8fa685c30d0c0d4cabb06a22aec0d48a1507062a4c7a589cb0516021c179817312c60dc43e187e7023a45f443c8aef04620a6c1708af70d923ecc0b487c712262b9405b852903360e26020895a85c3049417983710f8a40fc7c687e90f821eac36184dd10b642cc2d0856705c10e0e0438abb06960e0c4e582f306a60a2c4828ed31d2a086c10c8201041a3bac60f8e271bf214b47c5438383523d2c50a41a9810e04ac55d81a915de1ec41c4871d07062a4c3e08f9310a251e23d8c1a915de021c0958abb15ca1c74549805d106e2bda38ec28b06963cb21c4c28b157506a6043812b15760d5c14580c103523e4c3e0838395760d5c46143199e96058a186c0b71255058e0b189f720b64ee401f831902161ec40de88b9061a0e0c1c4807f12050d9e145871c82c70d7c39b8163036e282c1b38bb497cf042c43682e902a50d9e9dd8087142a12641b38be69417285445c84f51416042c8e3800a82c70d7c39b84a11e96285482680870216471c194816302be04b4042808b1406134c5f389e90e1e1cf25f3c51d06a60d342774bc791da1bf25dac1b713d108e60ed8bb5047608e45a74bb596fa09045a64bb39c4e307c7748eeb0b623bb25d0c3f308de1cda5a8c25519b92cfe1a78a94860705e40ba83029607011c0c48fc922912a963b08f8094a7316412a8c5e941f26cc64d823b190926ce12982471c8125a68b2899492cf25a44b3825304762f1a4b4c9b304a6091c4b449b3989e08ec6438145189925a672181451a75259e5e482471809259676d86df1e0525864b089651d6d258611d82551cfd221e4b0888704a609546678ce10912314a443d0fd04be221a3c4c78912ce09244c08fa31d19259e7288e430dbe39324b2c2491c9925869e08cc704ae353c77a84891e1925760c8925692a33bf46fe82511d31253e0a2934500f925366af8daf1ab609446c249498be21582005c00b1e5d204e0058812928b002c4d948038016200a064c00b0191054e0058152821f002c087430980160c224a1c00b2215250600589489263002c818492f8016435a495c00b212907ce00581f28187002c061492380163dda48dc00b1d91244e0058dd0921b002c76246d180161b42484c00b160524060058f5291fb002c5da48ef80162a92476c00b2075136e00584da91ab002c8db48c980164e72347c00b0d1d23160059116917b002c7b148bb801640e23fcc00b0ff11cf6005873c874f002c1d348af80164ed2456c00b20ad22a60058a52914f002c9ec4841801621022f6c00b0bd907be00581ee9147002c8cf417d801605f22e9c00b0ba50c3e005830e9143002c8d94839801620e244ac00b201d03fe00580fe9053002c414488380163fca440c00b205d21c60058f9c90df002c7b7485580163dea3f9c00b1ef915860058560804f002c01347778fce16ec3bb47e384764d323c4ceb711763a423c3c54d2381059e25984bf02cd1de63bc8e15048239fa3bcc25b0492376a22ed01908ba096c12f8c6e8dd315f405f46e18dc237fc4778e9a8dc31b84126825b1d6d1b8670a82551bd118a675b8e9b04be329a2afca0f00ba2bd22aece051c3209546f645599eba1b2439b455389d21bf22a5c4bd1f9113ee05a80b709f514c65bf90cd166113ee00591171e85128e6ef82591929117e22f8e0718ee097c70d445f88be1f8c787445f84b6117a240c0a32319117e12c8ce288bb383c12c8cd487bb36ac12f8c5c871f00e407e438d8c1a181c540438b96a214521c4d16714310ce60bd913885f702646e041af9f2e513c0d742998a3a1dec14684a321a906ee5d08538829f062c08fc1cd039249ca05fc5052521009600581cd2481008e26b812106ae0bcc22e814e803b0b94043400b804a2ecc0054015869a1722005c11f07164e1c9cb84df0972002c01182990712147400a88a9121a220c965807b119241a429840158046047c1c593870532002c1c4925910421d740df8015003a4e5c26f808d004a016c43888ad0672)) (q (ReplayFast.packedGroup 6 0x1864019838115fe49cc17e82c728ea0af41af8a0f032642ac9898a3d0e6a31d45e6832d12d24d0c4b340338c322bfc1c08a3d06be2bfc17e838124e60b1c15e8253058631ec507829d1a76039c01987351c8e2b9419682d5090e26ca1afc29d15fe0e0473786190cee312214ecaff070249cc17e82c728ea0af40c990ab26260d7c1b98833047631446b680e7147a14ec642861918ea2f3439a867105aa0ccc4b48abb053a05142c88fb917961e3c0fe933718f10dce1af8aff070249cc17e82bd193618641c08aff24e60bf4163835f193e42ac9898c8d24e60b0c19882c70326161408f861b15ca1794293839712d2259c021934310e10d7e1c08aff24e60bf41638193048e08f46a183731d462b7c0198e8d0c321cd415e8ae506be121c07382d5066626ce7cf829c85fb186457f838105fa28f433b89b31c96094c62449b3848e31221afc9b31d1608f472a42fd87022bfc6488a3d14de06340c28aff070249cc1608ae1057620cc631858506be19c43308c751576321430d82d505fa2c547dd4c9195fe0cd2537c38128ea29bc30c4973938a25cc05e89c8950b42941238c668ebf2a143af808e991b1cd451e489b9136428263dc253048e390a419ca0f19610bf636f899110660bf263ccc7b18f1322e64c823b191932166428c949577324455d8cc098f731ec11d8c7c990b32ac11d8cc498eb06a444d8ca098d7156c30d4c67a14a322c1208c6a98ab2c541268b0c98a73a6412c8de69893399485b8e9889473ff42518247048231d21c0c31707021862276c4bd18990e061c0829309da4c5c9b044eda1261984149838109da3122627c1db04762e021c0c5810c3617942f5838105260c6c276c04922e20a0a1c0c5810c3613b476f847f0bce17a430c815d070113b62f385e90c321cd456e815d09d92b7625984bd15b9226e129823b19150c6e18d889b0cee0a4c2c94c4183ee168a581c61b0a4e3eea18dc29324e6226c6248619087e449c2f38c410a7608e4581831b224a125c25b872c8637226c624829324e608e42c08c4d0636061c1bd4c4d988229f2624c29324e60c5c9b04c4383d209fa620c4410c3130f605b8c39816a009a549ca93196930ce76d824b19691f561eb874b00621f52600c3cb019e11825fdc529231a4adc0bb842097e735dc6d582411ab92fc6085948697ab01340248192978f35746e0825b1b55252625f84bb090a25225dac4b5097201ba0efc2db03be0bf25a9cd05204a096c5a94b75a01a2dd4124825b1bb12dd673d82411c1d2d7e5f8824917f52d4e6248d04969f33541238e7a95e743845794aff852e1862577c529061a2bba57ccdd3190e096472d4af79d063c2c1208e1695e7310c620824118892bbe43781988ef31de481b4ae5877e50ba570cc87193a08ec65a4abb8476329a549cc870482319a411c823208d007e00f801101712a2601f804702bd28d6751915b195d285614585ee941736d46e5825b1ac1273e02f8896939729d47cd8a8c905720ac0f149c7a15a2f1a4a2c1cd128927067c19380930f15544c34069839601a2386c1cd0e1920c618f88309373012485749af839e1a642b04915809210fc05c47fb85f224523bdc3510ef507ce0e581f28d1f1bac34746378c6e1fea4d1c54d0392156c30d8ca8917b22f448d499783b6265c11d82491709265e5be823f1745261e2a88545052a347a4bbd2730cf20c9a4b1c1c7004d254e5eb824917a925260378026925700a47cb854726c524166f989051ba6096c72e4905848209246fb43b986a20d3c5328a6d13be29841dc898a9207240c5a68b5304aa2d3a481c903049a096c5c24903974609445be48c392a6076c5d18245169d22be5ae8b5f0e2a2d6a3b9c50b0a121dcc51a8b9e87130e24003486590ca3ac244bd1431bba0232442c1150206009a42bc885112e215c5f9489784a209545fa488598262fec1268c2690cb096c6f3485784b6303a428c85118aa094c809485198aa361412c8d58900715e430d47ff8206045401247fb879217048b147b199aa09546524069812e01a4013479d95f214523b9cbb90a291c9657f85148e3b12cc854470d8b362522366c2a5060e0b22343ca6d14d202f44ef44598d9a154a208c459082119766d58c5d04b23572305c3290aa516864418311862223222ccc8830e49159e21a88648ab31984396452d910640b224dc55f06dd12567dd85830c350f562ac902c878303bc01343899866215c06a8ca48707161439f437997522c9c1298b8a8677197497d853885c33acc67d86551e4d08862d1856083533a5465d823d1cc1069e453868683071ffc3ce4157834e268c0ab897702e606a409484f5137214a4110899722fa1c3c54487370d9205a481690971eae12fc09c81830e7a3ecc05b8389221d08860ab89770252268c11083530b31088627a89b9051614740d490c909de1a8426584d3138e12544d741a78352055c4bb889706be06e40d381f582e613ec8c641a982ae25dc1a78351132e126c4d141a78c32401c86887311e1d055e09481a903ea265c11089cf034e055c30f865b13810886384834f02e2496405e8759187220546d380990d421aac3db83590456271c043833b023242020fac35f1fb2273c8689259017a14a440b93b320de16ec8ea89c6835314740cf89a3037e421c30586c90932271c0d489970e1e) (q (ReplayFast.packedGroup 6 0x12f4513826d0b45078e0f182bb0501029e053894885031434280819b08fe00247d481e3057a241c1408249066a076a140c1e308fe00247d482bb057a2bb20f1c29f171e1404140850d17460dcc0ed819b04d22d741068b97058e0fac16b826d04d62efc595859700b2078c3c58fa107f20cb45d5429f85020a7c134837303b50a7e1078381097a12fc10682eb0a12140423f80091f520a04225850d053e0d241bc82c705ae174c12f8b9b1602105c51c83d71f561dca1c0c28112b10de658c825f17250d265c6825f162d0a7e5ad825f161d0a060f6833503b60a04163833104920a7a198c4bd0966083410886fd066a076c23f8b8f17462f04198835105264082140c33503b60844106847f00123ea4107871d06922ebc5cb8b39171e2ee458383d7028a0a04198898c86930924140433580920724134809b04d6083c4a442818422083423f80091f5212f425f8b9317362e345cf820f03f23d1c580894705d62d6c1eb82d712f907ee1c3803b104e34bc3e641ed8a1a142c1a240098012083400481ed042608540fd887306920a020f6c2c100130024028847f0b16072425d84b3066a07b45b88211041e21cc24184bb097a0dcc0ed826b04da25242d182350ac10dce4d98ba304962c6a0f6c3350012014423f885f03921424242850106e60e040f6822707d2020c224809b004d07b61b981ed0bb2175c4c44373866a0d26004847f1f9a12ec25e8381095648dc1bc8a2683db0cd423f800910be162c0e48483097612f4149838103da12ac91b88ef1926168a0f6c00903da0a4c1c08373097e20ec028847f10be162c0e48483090a12cc14084330136009c8b780830692175c386949910661c545c28b39160e2c440a2815683db0a4c0f643eb964a097c5e041ed897a002419a805108fe217c0e485090906121425d8501070207b411383e90106009c04d8449246e23bc1bcc5a30cc20de20f6c00906e612f425f833505760bac16385d70956526445781ed0c0e1c54836808683db07b45c2433588fe002442f84bb096607e40ff81fd10e60fdc2188281066a0b1c2e98b228693002423f83eb0586162c24182c709560af42eb821107021c3441985b306922e122d9c25503d90a0619a828115f912ae25d847f096600245b883810b8e289a1c0c47f03b6265c7e6838086e72dec5c9847f04aa0dcc7e68b9686e72e4c1298b1883db0024144805108fe217c2c581c90906121425e84b3172e2e3c4cb8335164610cc04d802703da45bc2eb81ff0e1a2d745888aea869300242fc847f10be0cd458a843317010a7e0c58b428013295c00442819646095458a4009897a12cc00482c1058e0a7c25d83ef07ea0a041c081db009a0dcc24281d71e3207f401285b3066a12ac5134335866a29145be433584a6097c5c2429f85020e040ed8009009a0dcc0e48483097612cc10b857f0e1a0fc42eb8509090a11d40648462850312ec25987d100120dcc0c59183066900261b9850d0a1612ec25e84bf0966002415e82c3053e0a041fa8f710cc6256436b821103b60d244cb8b7b16f207fc2ec8033126e0cc41758999119a262a4d9c249048e2c8a331c281096612ec1fa829f04222df2140c0091366083c2c48373039212ec25e84b3042e07f41f786630b46289c0ed838112aa0a024d9c29f041e2df45c2899704be1b5c58a429f80120af414f89b303b62a140e48955038a08ec10b81fd16662e6c5cf8b8d16522d6c01d838701ce024c57d9326950b26cc0ed8289070126ce28685010dae066a255c6630b450a7e2558373097612cc1fa83f1053e1b5c57e89b304aa2c8a4d9c67326010a7e25984bb07e20fd42558289039226cc58d8997053e26e408b4a6f8a1a14040cb400994ae00244ac86d703b62e2411d8ba694af12ec25987d18422083c1fa400987a2295c2988b3116fe0ed401d87cd0fa23ef43b28b3101fa03ec00480e716f20ad45bd8937042e07f45c1932516b1295e4ac8a57173a1b5c0248373132e45c42c286631652036414081fd1601295e4ac86d7136708ec0ed46d786e6460a2e9cb1b0e2a2c921b9c50d0a02174c0cd83730a16120c25e84390dae15fc10889970e1a1cb2419c71d17462df44a38ba50ca2055a36bc373087201240e48485097612cc1fa820f132e026c78c80268ba70b041b9846f0392142428084b30ba6112c0c580b5110a1b5c41985d906f6262639b8bc3175209545c548338966142428085d30896072405a8f1911091b5e1088f188ba70aec16082c706e6072424184bb096610e436b83f50ba63eac2f586ff8702076a36bc373087211bc107838114ad16ce5928b1d16322c545878b21161615cc36f828f22010e061c08b1b04762c521c0c247047a2df21b9c4bb09660fc410b83ee86bf084437f43019526091c57c429d84822c3214bca851bae096463340338c320a5c019422998aa42c2019c29d006617ac1df861b0b0a15e42c0837b037a08a499492f2845317ac30d85850b0215e4168916d039a08a435e82310082009a17ec1eb09590a7614e838125f20e0414e837710a10a7698b803387022bfc93982fd05860e0457f92730b0a1b5c57f838124e60bf416382bd06be283c14e80330c3207543268ae11906161408f8c8506e621c429384a5077e1aec64586d90baa2aec2c885690b660c0441689671f7a07f44c48c7886e7) (ReplayFast.packedGroup 6 0x19c433083030c1e12f424284830442009c0f888ee860703ac15d803301da11040cb842d039e2b7c0ae869d130e23ba0d4c30303510c6e02884e10c463ea404185d91ea90c0e44d8c7481db03ac1818051006610ec15d81cf05261364876819b10e21084076831b056615243308c4286371b54a49430381d60aec01982930a52136487684ff0336108433b80ed07061524a0d82b281d70a4c075821f24e61f642f5833d0066160489389af0e6a2fb42928574843f03ac18d8303030e087c0198581085a17ac5ef8615135e0cfc39a88d117d9087e181818f037a06e41bb81870636026c07586990526240c4e4833f043e02dc84882ab0e7a0dd498e8063050a1af42bd870c86eb087c05b829306060c6c48189c9067e0aac39e8377241d087e149890306060c6c4e4823306ee03aca2b83750af626bc2ce821e86eb0c0c1498903063627241bb93f086070a4c075831b129a1a6414980330b02110419e81971fee4462075c31b06ea00cc14980eb067e513c34e84d90e46419496e40eb86ea0cf401985290606066c0758a9286070dd4019852905262b84181837a95c30ddc9a74a9386ea0cf42f580330a520a4c114819b08523f9c08a873d15ba0a4c1ba833d006646341bb8a930d792b7e5ef833f1f912a4e1ba80330a522a4a56ece931b412a4e1ba906b06360cf6289850d0a0e0cf47f3455d8aba4a1a181c2b720de065c0148557060520f67a1883d0776131493d437586ea2a4a55dc70f289d15762ae825b04a23a82549c29326c21f624a9c56912a52a2626b8b86844312ec2418220950b10a424a4467898612fca47846694df3354669864f19ad2966281852908c5295e84f900a88b30c5422c4a4588261fc2486c1790a52243251cc2b7238928de441872c944f289c67182551991289e12b82531e1d277614a826d12961cda30ec17f0c3a25141a349c981363e5ca27815c9313262412882551c0526ce46288d493133c2c1268e1692b3493ca2843ed896e0fb24a9c3d70b2a105c2db48db813e025c46d43118b02220c89383111fcd14ee2c08bdf0a7614b24a8c05f00c609f48788284865313a4194889e852f0a5c852494983920734654486592a2219412a824d1c1d251e6298ca4927302d48c649378a52420a186c0c92852009a084c30d15de04240c948f183020c746b988d90e79234e3979052919b05cc26d48af95ee12ac124825b1bbd07ce05b80b503e521ce82f8b5f04b6090460548438d0619e422e482f99ea2a9a3e8cf011c26096466d479d8c7e034423247738d06117a3a6c0d5197d1c5612487151d111c76a3a8fb68daf063c8b946af9a2a33fc4a985b11a21198e1a786868ba70734119852c8b6705e4899852c8aa710cc3a644f989f23c3a255d06715ed11ce8cc84c50aa50c06180901088931124239824b04be396a239cc87049230ca224ce5d1972091c76d4417905e1f3c059874a87d30fa44ee89f906b228da1f5cf030fe23bd21f4c9dd14d90e06136832686f309b46f043739e6e0d7c1248e8086bf100479c86df1e690d268738a2e867708341af4335843a3d42198c02f20550bae74b8c0f1d361fc470f4229845242c4129825916990a7e18f840e85030d346da415f860e025c544815f03db017c01341e38a1a213c437416780fe009a053c293041e029c10688f1014e07b410880490392062c14081670492076c134809b04d625220b3c0a703da062c10881e302ce083423f80091f522ebc5cb8bb9160e2ce41eb814513550a060b3820d08fe00247d48b9b1602251c5cf83d7135507b605381e314de0b1c15d81ed06620cd404c40a78a1a14040cd820f009a11fc0048fa902ce078c14f85090a02112c1b782810392121423980c90a12078c280847f00123ea4225816706de0a0414f8473039212ec233827104da029a14fc47f0a121404225836f05021a0c5d8428191a62c7a0f1c1e30cf219ec5db41e3853e08340f1850d0a02066c1408b94853f078c107816708fe00247d4829f05d60cec0a28b3507ae209c54e87cd03f20bcc7de8d8d12710cee106820f0e3a059c23f80091f52143428089ab03360f5c1408bac85d7083c286850b0a121404580923703b6091c3ce828100050a7e107829f04222c1214fc20d041e078c38e816708fe084459b8b9f028a0d444cf41e383c6083425e84b3058e084437e873683c7059c106847f097a12fc14f81e317320b1c10881f905762f145de8b6105d62e4436f82d714b10a7e10684bd09660d7a0f1c20d041e1c7414485f902ce11fc0048b6916760d244e489c51356055c2d7833a82cf078c14f82810526059a1a4cb99028a2c22140c5850012142425d8439137219ec3578ed082cf0a7c0f18585041a059c286850105020d240cb81e303f20124106820f02ce1c7423f80091f52072424281bf2272252489886188693120c23f867915ba1aea140c281041a059c2418485059a0acc10684bd03f212fc176429f82ce2562140c1e30b0a072424184bb097a08440fc829f0b460a042b0429f8a1a142c13683468503143442181e282cf078c02682c705760a040c581ed041a083c0b384bd0966084437e858500120a4c14f850b0976140430c861b0cf219ec3188ba921f60ee214fc439168d0a060f181f9009a083c0e48281014e09cc25e850b0e59029e2868509014d0a060fc82110976)))) (q (q (ReplayFast.packedGroup 6 0x2a40f38e2f05120094785827301c6345c10e875b0eba083c781881b1096380432c8f6d260e04a20f3c02504e23c2a083c66d1e1d00960128efc806b3ebc77a4025806a0b5c71781ff1e06009461381e71d3a036468b80db198614bc10584131dea1d2c2b483d7020d0b5e0128c2703ce3a7406d8cc301b2345c01a8daf26761e2c3b087cf0a5e082c0c584131dea353c1f58fcb042a3c3476d82bd011e3b1a150c1bd28b105ee2b48000804b079c012861f04fe07f401a4025806a079c74e861f042e3c0c3118591042607f476d8e2f004a3c344c8882d1f7a4cdc7764025806a010c10b8f0304263b6c0fe8e2f0542345c04f805f004a164416382bd1d8e05ec405931d0f26113c408853c8543164401a93270f161e4c7d0880f1022264478682c71a9e0af476382d701ce0a842a0862483cf00d40f3820f184d079e0f383b11dea154c661826b071d0ec601a81e704223c0c1348e2f148a00d40f382111e060f5c2b4820d04d238bc2cb81c90c3e460c6618953082e25942da8f0f1e1a193446b84750b1209ac1e18e8f1106507a0f3c035041a083c10881f91db6309c7818e2f0e22015c99d87910f261d4c40781e707623bd42b483d70b6e35d44b286c71a9d0ec601a80510b163f041d88d750232353a0f3c0351cd2083c61381f91c5e4cec3c58797042208342f1841307d610cc661809103ce08ba1c7c0d51a2d079e99d878f0f663b6c01a8eed1cae0b6c15e82bb1e1a353c4b2814505fd00d65d180351dfa079c65487d911b636bc1c78c27129207b43f6c03f0316515c0c3818f13921b5c19f817b27924c7423489ce871f1fb4717803503ce1f6477e8e01005e0e3a3fcc15d067e27223f6c03503ce1a3e13a8ca88ad7017c0f69457007e04d4577932b08d2457a0f3ce0103ce309c0178efd006a09bc1358e2f064e0e3e99d878b0f020234105c433009645c20f3c1e7043a3c0a0f3c03504323b6c77e8e0104063bb41358e2f064e3de404b803f01721e2c219878114263bd201acd17071e3a7401a80d9184d02367278ef4807305146a7818b1b5d00d61c7861f006a018c14240359dfa079c01a803f071e32a43478f03041600e4046420b88de515a01cc949007e3804654809b004e03940a080ff1a9e00e480b80391fb9079e77e8035007e0e3c30f856b0416018c10386231db632a404d8949174602e4437852903ce36747e98eed010e0cfc16a8ec68ad700d41c78ca91a2e3804717855319123bd21c7cefd071e309c01a8d171c02087478182030ad638bc3fc935f1afe1fb23fccd171c5e00d470084330fdb0d9477a438f80e200d46138d171dfa3804017838f040a03e47178c731de90e3e7008d17006a309c6d7818b1a9e3bf401780551e0615ac3fc82011db605140e9894f0f060f441eb87651dea0e3c24387ec8ff33804781856b184e00bc3fc8d16806b345c661803501aa309a01ac7d9043a0c9c3ec82691c023c0c2b58cc3006a1fe2249c3d109251fe68158e2e8de715ec4d746c7858e3c32347c67d1e1d0ec61e883d707623bd22ded0c7211914eea1b87f88623165402c82dd1112078211cc23925bd07de16381f724e617ac89392f90452047c39785eb0b02186c29491190d2e0c4211cc947049a094c63741f783ee0b1c29d8619224e08e421685e712b915562418239039a17ac2b041f783ee0b1c29d874283ef0b1c29d82390b7a07dc2aa45bd8bce17a44ae4555858e14ec11c86710b02186c216855512ba1a5c88c45558de6257434b86c70ac107de33b80470aaa438c2de868f031607da2dec5510b02446229dc1cd0bd61604576861b087210b429d85bc83ef15440fb83748b7b25cc2a886390b7a44624b9c18b01360b1c061897283ef07dc110447d88fa3a8a583c15d19d1269e5aa824117510e2e2f485eb0bce0e2c4d38fba8edb34c47c28d828c87384c78082411cf916364ea876d13fd007e83d8d0680230a545828b07160a0044654890302f2026c55d8d630c7a174c2e6858c802332a4582809b1576240c4a489c91f2e190c4ae82cf2282006400888a1003d0dde1bb9458961f0a544a64b0d93922532585c5f5161305744a64b07831e2532582c2950fb12bfe33f845e85330d4414c41ed807e025c0f641ab82e606aa208c427082106ae0d581b495fb15342ad861312912bee25b91d095f33bfc12d8e1095ef481c1b749f3933e2ab454e8fbf13e52bb62c08fa4946b18ac2b04a27944e28d2575d0e30c36220460e4ae584a6337a570cead04a63342549d077169e097c1248c8e8ec708443b14a53869e23924d1c1cd1345284e01e901692e7257459e8b41049a2d0a292c525168124e604d889b957645ca3f1c25317a11e2612a825f17911d06583825516011cf633e84768e6b392c1248e988e0309541248d3a8d7b08ec60546539a7e08ec6a246239d3a3c0c3298f0a8bcb1e242f28e6d0fc625922f2c98104aa08ec74245759c96091c652430383d20c0a292cb4904aa2d0a276c4ed0a4a094c1238d6a8a4b1d046c244ed8e0231621e6c3cd1b5e363c1298c5e879b0f3412f8a52879b361412b8c5a86eb21bc49c888483e325cc05689e5142643cc50840ed83e203b40c3945886074d0c11342218ce219841e688ee83e303ac076858503e213b411085e50bce1cb2110c0eb000a07c6075803301da02d40248585039e) (q (ReplayFast.packedGroup 6 0x3c243278f12801b06e4006427d851e3ac20dec53104aa241a0dcc70f179a493c11981c903ae0ab46cb852c8353094c12b800081db094400040ad97be120421040338fb232a44818b0c801b0a4c18b837d04fa02b4006803301da2f7c21c8c4f28b2061c2c28733189903b600680ed04fa0c5ca2c81b9037a02b40ea81c9006614a43988733246e033c50781a902ee0614437832d12d225444b3427d862e516405681d5039200340198529005603b439887330706001491b91290a92179c2f48167019e061443782cd07c60fb47c88302843f14a41818870819f001491b85e70bd21bfc28a40ad815a0a4c939821f0e8502b6149800d0066108426c81f7015a0ddc07682ca815b00345ef829325f10036149800d0a7a51640c780ad1392026c878848508fe240c0048049230624ac6308477019e0a9a056c00d28b2062c0568235846a000469e823f1a8502b60068ca900920c5ca2c81b9037a14f4192827d00020e141bd838d0e12181c306815709ae1dac35080ad209602d465489490e62286417b85e5010e07fc4209292815b06f40ab80bd015a1cc4574438d9cb608fc746437b871a181c0ab80ad13d109f618b83eb001a09f40a2834f062e0dec0de837d0e6225a213ecca9055207f413f827d012e192c98e42a985521af460942a98492095460242358e02194a006c00d06ee0a4c51341f18f12304a006c29303e20c949dc800d0526289ca2c81b90e62325c3998157010e0bdc50c8b45152d07c63ec81d712920aa20b7c1d503ae129442f811910e10036149816f0036006400b800d0c9a238c5138f97046e43c4a2794590a8e155c4a881e9050a089c064806b03e2281c154872d056612dc11a83e708f908d60ee83f1059a11d40c6844a83e3176439e847c82df0a4c23e832527721934a2c81b9091a25243ec81d510de238c0eb8f9703e2118c23c80bb0ffe09d4a3a8871095a2344252917b10421d7457b88871dbe193427285d902de39ca0f8c7d903ae07544718f97129214a42258871072203c41638119110a446c1d981f107ce0f9411a89c6891b1f640eb81d511c63e5c4a485f121e211f47528529089613641c880f1058e046488d83b303e223b47da447d88fa12348ab8cbe891b097c3d8447d80023ac41298cd4811f023c9a38d74843f51640c58377043e0b22192cad5025211f42468503039a0c92281c293070a11f456a81290e62123659f85b888fb2b54094847d03921234149838506ee51640de81d70552140c2dc448d85264b9c56a81290ad612342dcc607000112361bb8293192e51640de847d0392510417b848d03ae0aa22b5d4591f2e00a42f885f302cd11f6459829308fa51622a0c2491d1114f639992e68a07510424682f707d70fac124823b1d2112361a78a2488fb1f6448189c888b7330412b8628882f0954473440b9cfa091c66d43ed800a179c1c187310e5a0fb489243eb9c86095472e43c99df639e41208e0c87630c645258086874b05fc1a3438f881651fa1c0d273087232a214ec1db16de091c14e433d879219220bec9a703b504d60bb8a4e80d304d40e5806902f90b8e61b8f64844b1d0c2f5822510050b5e97c87430bd6073404d82250bf20b5c13a827703d2186c2c085830af22214168820708fa1a3419e8ead182a4f446f782e307ae511219ec24d17fa036467e42d78bd6515c596861a844b4be43a18bdf085a1104308860f039a10e411242a1867a2b7a112d2bf02f222b20f3ceb5047639f20eec6bb22324dd207fcb050c7a0a544a48ca9013603fc13a89031576079c58581dc83cf240c654809b12921a2411181ed0fda15aa0eec5cd114e28da0d3c05920fd03fe14a89490c7a03fc0d3872881ff18f414a828503d22c14654809b129203fc39981e70a06143c28885f50e5a41d444184b70b9a1a2421381dd1952026c0df9489091a02e20f3c63d052a2c146548181161d077644281968303026c55d816797c21cb207fc72f230902360c08166807303fc9e4403598fa092c70e4025862a51b2000cefd006a3a740468d1701b2309c0128f0b03ba085c7818f0f0cd600e4147828b03fa38bc9938793101e000423c8aa907a20e942dc400183ba00d474e808d1a2e036461380251e163bf4787866b03fa38bc14782171e06035c661841308663bd42b4800107a22f6a0eec0351d3a023468b80d719860364613803f1b5e3bf45d18ca9028f026c083c0b90a52061c49c408d804a3c2c13c80251e163bf4787866b2506116c01c80351d3a2e8c471828f051604a4558865b13ee05cc3918d9c807300d474e80251e160a3c046827911c636bc77e80251e16116c04b82a103723c3c98e866b06ee309c0ab80391db5023601a8e9d051e0a840128f0b1746345c06c80d7184e36bc77e8cc3007e061c0c586d71e1e353c381866b06ee055c0948edb028e21fa01ac035004a3c2c0468c27041e0e02046c0351986009478580d504e6345a01ac1e71c5e0094785826d1cd236bc0838c2700ae0e3c76d808d0422012478182d70b2a45c468b818b1f2a353c3c8802d028a1d4c03e83d107ae00d2046c107184e0e3c0f38e2f1db600947858e01044a00bc1398eed1a2e0b6c0ee8efd0f1603e43c0808c871f086c0838c27041a380401781e71c5e260c78142d7820e309c0f38e2f08260fac2198efc820f0094785810700e2) (ReplayFast.packedGroup 6 0x1b2426b81ab02d20ace3828a6083570034364814d01be11dc07d81b71542266c79e881b108a135c0b98db90272225c00381ab01b21c149b4949d14c106ae00680df029a03ec0db899b1e7a20540a8802508ee3d5c8ce8d131a3a06ac385870f14c20acc1968d0a8357252c0d5861f228d0c2e69680de829b037c0b9811d001a11e437b8aa301be06dc4cd817301f6242c63688190fd240fc2a58a990a5241e45158f4d029a48a485986a101e22a742d2812309b224dc7d3847f204e0da4827842b08660c2c0ae87231102244c344826f1a51152e00680fb004a037c0db899b08f21e9c63644798a3a03ea06fc00d1216037c23c81bf1072232a23cc00d01f6194c06f8479123a205c54c854b11ba2a8c9d993ff1539152e00680fb08f2247440b87e715321f1c0124479801a03ec32980df0a3a1c3c0bc89ed0a5207048c68cad032e0094387879b097a152c1a28d9d05762f1a06fc00d0ca627b407d8aa1123a206c42280df0cb21c7c39b861f0c01037e00680fb1532127c40b87e70a3611e455089ed01be02cc91d802515b60fec89d465982f207048c686071b8e10e46e54653801a27b453080fb0ca618f44698aa31196496440a8f93231628ac45285050a26065c9bf80f1220a2a72329c00d01f629843ba8aa08c931eb440b461b869e00022f2c4d503770d440dd4023804644f42f245f1852a361a2cfc5f1066e167a2f8c00d0db20cdc07d82ef211a1304a6a84f513f50cde84380fa85370bcc4d840fb801a2a7c2f88a010c3628fc1ab8337135a0a6c56b80fb0e761ef230dc0fb211229d22f8c00d01f629d40cf829b15ae2a7c2cfc17906db04741774337801a0a6c56b8a9f01f629d438783a905160d448ac8a3f159e22fc355885a8537003454f80fb14ea05e4387945f219e2c4c92789dd02520d44146860716fa000430c92370542159c4a341f38a52424401240fb801a03ec5008171153e0d3414d8ad700ba51cc56089ad0fde042c51f86d5060e0ea4a3681f328e90a6e0068a9f069a1c2407d8a0102e20d5449e859f107204a4148836d0df61f0451f87b7066e0a6c69a459f801a03ec5008a9f069a0d540df8da681f741e4006832b153e03ec16285330be22b5a07dca3f001a26b454f82f306a60d342e780fb0f862b5c7f78499159e499c875876f0d4203c4244831f1daa3ea4168415f838e06dc87c83950216057a22cca0108b2280c1778a050b3e275424c908913fe3d3c4f044598a3a167c4ea82ef140a247440b8fef0c3641144f0900b0d42175422c461b801a167c4ea82ef140a06fc14a83131b0d167e1778a051156250c1778a0514021b2430d8a0308ee36ac1a6859f13c1186e00682ef140a22ac28e81bf0d9220e450184770b3e27841a68dea8b3f147438783510522170c4af8e9905b64f3c71542ef84c60bbc4ff800d0d56280436c925910b2205c4ea8fef032a423c4f042ef84c6280423f861b27ea138c350885913aa1b5409982ef0b3e0ae4a36461b84c62804910896e84c73d2c13145f194ea28fc4318ace84c7098c83c85f08bff003439b802a8be328fc910897c85bf224c79e426389b626b407d8a75001a21e449e893b02e61b6415691331776423407a8561096e522456740fb801a26b409284dd127e24ec36182f5069a46541a98a510ff61dbc56787c10f8a1a8435486a301e2149c3d587e9207e3e9c40082df0dce44bc82780770b2a039c00080fb0bfe098a26dc2f511610c8e3068000804b2b241918499001a2b1c19184db14e22a6c01289fd06a20a2c9a58f4b13520bcc7fd8a3a864700345668a9b004a27f44998323158e3d2c07a89a88647003456684d5153614e441087c9004a27f416283231351136e0068a9b004a27f40b98935069a17c456684d50b9214e435086ab10422b1c3e481190a4e0b14091836b1f4e28ec02581c709b517c60068a9b004a27f429989a91fd2467451d4025801a2a6c0128a71210e17c45664025801a2a6c0129087159917c60068935153617c420a89a910720a4456545f19592003454d901b1f2620547a285f0804b431c565861b1352009400686c90e1e2a6ca2f90c313ba0a34311c3511d29009600686c90e1e2a6c1ab945f129628ec13b80248c37003454d861b06ae493c1528a3a8c37431c565800d02421dec54d45f189322b1a050c17322c2028423d45e58256135c17993528b9b048488191f28ad7364c83e8d308a8300fc02187d8859f1a7434b82ce8a7b0c7c8d745318cee448a07ac35101e914b60bc9464877f0efc2c08b03285d140e44a86f8891b1f640148ca8890338ec1eb8e38882f14a40cd43f18f7e3a8a1f6c17312250f0643783c087cf1b248aa437d86a23ffa1bdc4d70242368a1bbc1451b0a062c6a143739a864f0407382bd1d150d7e65488e3181e015405d86810316350c9e08d7505863a32192ca930d06238a18bc54d18d50406096810102c90b560a280570fa9087e10f927315da1f6210fc00d023e0b1c16181d505aa0c5c47183830e6e1bbc10f4317801a0b542c4811f0e6e1bac78d927b11f90b562c48a3d1f4a289a164c5050a260662149c2db05aa388a075c2d701d9003600692ef01d651641bb8293059103b647b831701da381a18bc41728990c0e0be851485930b24165818b03ee1f620dcc1b900010bde79b835f0802150436f83728373))) (q (ReplayFast.packedGroup 6 0x2a9a34fc00d12211a360068ab28cdb00345564659801a2ac232bc00d14c9194e00689f08c7300345174601801a2aba2fbc00d14cd17c6006899e8bcb003451845b9801a2ad22cfc00d1571163600687368b0f00344ce4537801a269225ac00d134112b6006897a894f00345364479801a286a22cc00d14c51156006898a885f00345344423801a239220ac00d13f1101600689f486e300344fb436d801a274a19bc00d13bd0c96006896c8647003455f42fd801a2af2146c00d156d06fe0068a6a81ff003451940a3852a028c4a4843f023d028e17e860f01fe003417e862f0c1e0a3428985110bee0c8c05191a5136a19340288fa902ea05cc437805303d2069408783b9037e00046d8907f1acd043e098810e864705e414642fd85fa18442c5858700210bf631e828d1106144c396428d851a0c942c1860f066e19e4330811f05fa0d4c44089870e1e1c844a084ac85fb0c942c1860f066e0a3433c811f064625dc38786610cf20bf4440435385b210a219bc325066e0a5416b4343801a0d445294337864a160c0e488c8864b0cdc1a1828d085e0b64211851506a6162c341866b064a072444085f30e1e0bf21a9c295144d0d0e1468fc3066e0b64028858b039214a40cd8917071e040c08c82bb05820b1c442914d0812213404185d715f61a7c6328c410ac10cde1468b0486471f641148428861713945b642258ce20892146c30b0b16072414683230b822202191c2950616162c0e4828d087e10cc344863911010c2e146843f052a32a4177c09b15750a3621f842b0866012c21e8921051a12ec242847f05b2230c0e6809b0022009c8de808325690b6623f80091f510a36215843d0a29098e1a8800083571a5c470419d87e60092093c00d0e6e28f4513923725f1022e0458024823b05fc80440fba55a009206bc407239e009607d828d02e600940ce812701ae1bdc08e82ef14f103ee06b8025051a03ec0d58fe904c61bdc83c8a4284c70a3413180d683570a340b981ab004a067406b86f7023a0bbc4d8428d835606744b7812713c2009406b834d01f6135c7f485c913aa1a841848a050d5627fc29381ab033a25bc06b802508b203ec09389e109ae0d342e486a1118e17e408c8f99096a53549fc80fe835700940ce812701ae05b407d8f4b13c2281426a834d035627fc6cc93f4835703ec012816d033a3d2c50284d5024e278406b834d225500960d5802501ae0674501817306da2b620d5c0d701f600940938a770356021c1468fe902ad0a36012819d0a66280a0d5c19d004a41e4501419d824e009406b81ab14ee0d5407d9087033a2b640ab828d010e0a6e09990c4851b06ac01280d701f6421c56c812714ee05c41aa928d08a906ae06b81ab016203ea0d5c0fb024e23ac06b9087128629e2093c127218e035c1a8859f01f60a2c48e88210f920dc4178828d140a3d2c0d5428d81ae049c2cf80fb09ea2b140e085f0824f035c07d8025051a280c14d81c127c6049a14dc0251586035c14cc61903e70d441914127804a0a34501812715b21b2406b81790e1e03ec27a851d15861e6c0f9428d804a035c07d83bb06860a2c0db80870616055a093c28d01ae049c177428d804a05e4093811d1405049e19b80d6804b0a347a5812705b2278406b802508b220dc502428d853603ec36480d7051a0b6414c835305e6263481684990c3e432c4d5435381f6035c28e83510b850c2e1798f3d06a2428a14dc12705362814012c0d7024e0b644f081790e1e009432684590c0e0d442c6800116d6186214dc00d0c9a0a6c39b87488537035c07d829905360b642f28a788537035c17a829a85b3035c14c8353094e03ea14cc0250532287407d812713aa3d2c7a4897c8533003407d8025024e27547a5897d1e7a206c422864d080a0f52093c0fb01ae049c1ab829884cb3fe48a788d90ca5049e01280fb01ae0a4428e9087082a290c50e86c90c01009606b8025066e003406b802505de1b6432687371fe10096012907901f6147406b8537102e3fbc09389e1069a1a9a093c02501ae41e41328458804b1b5416980d701f611e4093830b2976187c06b945b05b20092185c0fb0616263409983150a2e13a418a88eb0a3a1b5429b88151f2605442dc865711010c2e06b80fb1e7a20547c98151093229cc2dc87030615049e1aa8171069a1c2440e819d20463e4c3db81271fd911e6006864d01ae1cdc3c68a7908f20d547774657821621b2329c07f10dd1806387879b28b600922dcd1610f3e187c32b80248a9710e42dc447981ae0d3453c445589322b421b4c34d00550c2e1a8887a856700340df41ab9362035c17990891485053611f800081bf27245ba40d7801a053406b80df121605cc0cb90630331053600680df01ae05cc07d85270a5243dc54c830b004a4b3440a8151029a187c94080bb0361053600680df01ae40045158527153a03ec0a6899b24522a8c282894a829b3d2c06f40d781be05cc08e800d01f6037c0a681b713363cf440a81511542135c0b9802508ee035c39b8bb703560da438782b286d31ca439385150c3e13141fd884708a906ae00680d71546037c07d81b71336141429383a9153a48a451540d7801a037c0a68aa101f606dc4cd8f3d1036211401281ab0a0a14a44a58a990c3e2f6476180d7222906ae00680df029a2a8407d81b71336) (q (ReplayFast.packedGroup 6 0x49cc2c2811f070617fc89488811295041e2f5809f04f20f5411b40db820e256c4718279013e2aec4a5827501b61632111c95b0446238c11e8279013e049c55d894a820f0fc4083423d92b6088c471810707e209d406dc56b0cfa036a111c2230c31023e6a18e8b011e3a32111c1070ad619dc1f841078ad6303c5e58257049e08f40008bf5180e4c5c91b80c9886219cc33b822280e71fb406480731602041c21b84390002215c11f8049180e0bae0358179127101ae04d8fd3139201aa083c619020b000442b823f2306301a064c7ed01922c0461681050cee000442b823f0092301c04d8275020e1a02064c7ed01b200ac08286770002094411f80c905d614bc34742eb88de09d423880248193344468a801f19ee0f5c8c1807788de0092039c0d9051e0a2c3f682eb086e10e42138073003e1a04594876c80e71fb4145828f00560bac05b858d0fda0a2c14782eb08720004094870101b201cc012847700f616d4064815703164372039c0970a561bfc37d870108d213943d186591e320edc426932b01ca067c8ce8319010e055c092807700e63cf426b881502a2115c22985df09e6100c40387470d8a20fc31242eb9ece068a153cea3185a03ac06c852f1a35088e2378fad004903de11180a7009214c407b826d202a061c39186d681ef0bac11180a70a62000410680f7055e154c14340f7809207240828c251c5a3c1476c8057267636b43c58791030e062c3b087530dae35346ba850f005a051407b83d108c603941538c3885d7088c024820d04e626e48b8820b0002104c5d986030bfa0abc6128e2d1e0a3b6477980570e224cec0eb82db070e00c43c5878f10561f3c3d9869107320e7403d848705fe1b6435286bb22a50abe3278c291c6216c477b4223820a088c14782af00920a3c8b8820b08260baa157c04916fa1a040c7818722e6143c1578f7508c50abe209843305d505363fb8e9f0caa3c12082c0db020a19dc341814d129a0abc21380331206141e387815c855f0414341814d01b619dc4a68ca900021b8442b80331206154c119850d228a009428383d704a23a5a0a6c0db020a0534157843308de00942dacbe51b5a0f5c6d4414d81b6041434182af086611bc012814d0773303c1dc8e9a829b041433580db055e10cc23780250fea1d6c21384370cee19340a685b51602301c3b6c7f9030e25622dac0010bbe01d47ea44719cce0f5c731414d820a19dc0a642af81b601240828677000219ac341864d23060abc1e8845b08e2169e70f823f1c3911c62388e9b1d3e15943cc4471847e03648b88d00855f00947d784710eb61fd422785df055e116e607823f180d036e08286770d0600042da802504ae1a0c33b800108b60f5c3b680db0b4e32f23b6ce970b4f028c2d345b58002116c2b2864d07a21db42ca85b5105a3ef47c58257981e095c5e5476d97fe387c06d8c7c8b4f1f64113c85f0b4e089a082c2950fda0d742b5804b012e1db448a81c90b161a243fd8faf10be137c1fb8f5509860f1c0ba810501de22ec34c8c648ff7028c3f6476d852a088a2b5cc231ade3a622abcd71031634f2286c70f1b49079633881e48a0f215c37083d71bf50ee61eb8e96861b064c5ea809b00d6065c29480b880d72f544a4850702d61434288851302ee05cc0ba817910de43c411b830d0a9e453c0358215077215ac0c980f92292028c18d8f911b16361c1478557051a19641b881290a3217321dcc3b90ad706241e643b982ee05e4035821517aa252443781e900a643c41dc876d1aca36246988be31b224cb4018878b0ec23e0407e8d81057a15aa2edce1f1d3e4cb43c587611f0203f474582bd27810ee60358215229e0ee401285d70aae354c12a87fa8aaf0a3c0ab43b982ee05e411b854700d608545ea914f1292155c2a7851102ea43c418681730a26143428383d103260ee412a85da8ff7367c699814517c9176e8a484432952252c2ed43b987a200046a9828f02ae20a41dc406b82ee2f540bc914f129221bc0f4851102ea43c418681730a2614342838227058201ac0c947f78ca2193c74d47f598523bdc1eb8f048eb72ffc71483d71c5901ae113831f05860b0417887f5046e177402990f11292452420987f700d649ec25b90270ff60ee47d482eb17660a3c14583e90eb6291c3558fd51e211fee42483f68fef1a045da83b9109245da3fac30527cd1fb61f990c100491f562e085608f8b0d3c22a47c38392073418b8de08f830f5c01247bf9a5a3fac3fa47bd804e07547b247b784d609b483a47b1838e204a041c08300491eb608a803f03251eae3508fd68f4f05cc387917d11a217d439084b72912220a28bc31f10ed0f0e1e18024862b0c54099851709d21b545f342638c0e098a3c0c27904e649ca3bac42f223617da1d8c7f71a55003600683b08b7b00342de476f801a27723adc00d13e50fa600683e8869300341a44743801a20ba39ec00d1eb1198e00686628d0f003434343b9801a0ee239dc00d17410f5600683d4834700340d14737801a33d2399c00d21a51cc60068e488e5b0034810413f801a04fa395c00d20051ca6006872a8e4f003484744a1801a12821d4c00d07511c86006908c8e03003449346ff801a249237dc00d12511be6006891e8dcf00344f746c7801a2aaa35ec00d14591aa60068aa88d4f003448746a3801a) (ReplayFast.packedGroup 6 0x9b41358105198a31146608c7d0c9e069a082c26b00f203542d88cfe81cf32f4048c0d504d6344203cc0d504d63452025c211001100d60048211003a000403c8055006a00dc2d8804a80f332f41258e6280ab07e4004404b9cce092c66040379796012c6038091217e00746108009016608440fc820d184a2ffc60d8595006e2f5c1398c29183e178c16d87670f161e5c3e7822f00aa2d9a01bc009009642fc1088c2503f22ffc2ca801d1842083460d8bcb0166301c04881c5070e00dc7ca80590f163e843e7835b00f2305c5b383f901ce30ac1638bdc80f30074610805585760af45ee8fcb1855012e00e8c21179600dc004826b17ae012c136826918522ffc1088c7317e9012e00e8c2100962f2c01b8009003a1fb433d8c2504d22ffc1358bd7184209b46148569246e40ac5fa404b97960074004800104d22ffc0258c2504da09ac1578c29034e2f5a025c00904ba08445fa401d8096002402a8001003a0c9c83881f9041a0a5401a844900f20b1c15e8cf30ebe39541258cb0803b002414a804b00120154000826904da09ac082801d01aa331463e81a70c06193c6608211066231a200ec04b0012015400088231a32343c106821100f2343400e8d14820b012c004805500022f2c6148c1f04ba2fd4106821100f2306c612801d857a0a4c327801c81f3308c3a68d1280970154004804b087a10ac07c8107028e061c082826d02cd051e07c804b086601541778b74820f012c2198daa820b230c28a40fd814e057207cc0f9009610cc2c580090422072414a80790bfe13843588fc71102365c4a540f98056002414a8fa900f21adc2c640f38e460a1a025c0090096217c24c82950bfd012e02580b9013a45c4a1a800900aa2dd414a84750c96118a03cc02b0b1a0024106821109c201e2047ccc504ba380a03cc02b0f5e163202ac0f3011e11fc243807500aa160c00486190f0e1cfc30a843108760e7c1d585e71b562a14437818500a607a497a8c230422009403d80791dfe38ac6a5871103c2414407e40f380ea041a047c07500aa160c0478fa9075a10c406ccfa525e9032670e824318f9023e03a808f08621862047c01f011e05d40bb8075074603240e4884d13b617fa064c08f02ee05e4210805525e9023e2c180750876032402a8fa5011d03262858222811f0d4c5b7842880eb0a540044055887e007e00482950c31002600480c900aa3f3423f8c19087e012c30c89a300ea007c2eb83bc803f03240048055087e007a03ac583094a0f1c437849480e70fd4012405580aa1fb4004857900e600240648dab173a061c6264073801219c478040558012032421c801f0192448c004402d887219cc30c401f8cee0a9a004c0c900ea03cc0248009005a1a040a3801e805b01cc06480f3001200b40ff808f0772009474b80011d361594607852f04f6104c74f814d0e9600ac39d85910fa61b642b6401f80e6391400f8093181e015434081c5011e03240798009005a07fc0c5823501b203240398c0f00aa39140478e97006203cc004802d03fe0ee474d835f00fa07ec11b80e7056a3a2a06ccc0f1d2e00c41c38e9b0e9e1d4439c87cf06e6209a047c073181e03cc03a80c9041610cc2a98681003e3ebc42f8b73031601541e883e51f320af40474073819203cc004802d03fe01d4039820b0866154c00f80d9020900260798001019212cc23f848316fa1d044cb800905b20a2c06c8073004a149459482150afe062c03d82791e8e20cc2f885d503ba06f2016c18921ea062406480f3009201d40c5818f030e45cc0c8802d01f210cc11340f99d36387c000845b0b623a5a016c00108b6064470f8057046a00b407980751292032407c82150afe093c0d585ed0bb50646000845b046a00b407980751292032411f80d91c3a007c105852f1cc601cc20982150afe093c0d585ed0b5239ac4c0933b057a1e2c5528e5483130324079804900ea460c29482ea81e7000442b8ca901e60a3c12880d919ee09e44c485df04ea1da46e640f3920632a407982771a86062442b8de5005e032403a855303221e0c3c287650fa60a8c11e8e8b1f0201ec104423d8b3a032437985f50ff208f2151cd431d2e00042ae860d1f9509de064818b047b09d434042099bca00bc6a181910f061d9410480011bca15c40178d47046e315c4a74191800252fc6f24189800232a406480f304ee3a7c03a85531bca15c442b802f07721b8494d874481e7032403a8ca90aa603cc01283b910ae387c04d8903047a011c0c48191113508f6012807b1a8637940178ca9000253043bf87831f7a1d9407e8f8127823a2c2bd86990e1a4cec74f40f390ae387c02b80011bca15c401780c900ea32a42a98e9701360f4411e80b9008e350c1ae83b507361574a60894f0efe1e146a38fbd1f8a1d4c15c807d1d1603cc019832b054614fc0f0435d800237942b8802f287908f606480751952026c48184270479095e9aa933a80eb01d41e880c906ba000474c8c2310ca36ac11f818b1cca352c13c8eff04ea38ac02b933b0f221e4c3a9880f1aea1d1476b82151df501d61ae8001004a095c74c823f1846399403a82791dfe09d42ef8fd51c55095e1478e98849f000422d8235028a0e3211ecabb161108de1bb8e8c8447144c53e41078b063e9206dc70f02f2159a064c22301b615ac064895b020e))))) (q (q (q (ReplayFast.packedGroup 6 0x6a474b41078c5206a45a88cc0820b07c43c487e281fb03cc0d4825f1d5503ce6518ccf04aa32f2077cccd179e334c076c3f30f81039e39a93908193237c8be827907a902ae02d89c2813b03ac98b8a268127186422f4091a86e0d0a03ec35100f90236273802480fb0d3c2174079912a23b451a4059a68621ba02bcca924e6179c2f4854f0a8e1554583401180ae0164085803300f2004403e8721096e13140b282b9249d01f602c810b006601e402b851680f32524076858d09420c841f34059806625243ec8ca900b201d441e818f0f7d01d60b9809b016e01d202bcca90fb2026c4a48541006605e402b805900eb231430e88d511520cfc07740598566253202bc03319521f6404d894900690156604824910ba3c72025caf91e5500de0518ae2806b021404640318ca241fa017c841218900b62408c02803f2214438401d9d520f5c757400980ea00ac0168031001200bc01b815703a202a4144801d045609843d0901f1e7a04a200ec037003e1cf40168031006a0024024801d04221fb405a820d0392231402580d1019622a423b83c10e760af4888404b806200b400e800904221fb401a80a703f205cc0798d9c806f00bc01a80370632002400e802d0422007c0fc914f025207049dd800d176500de004801d005a084400f81f909f100be00f802f001200b4018801d04221fb40fc80f7037100d60188009003a00b410887ed005e01248b880b9013a118a00fc031001200740168211003e1fb2017c01d001200c401682110fda19bc017858508724602017c009003a00b4108827304da07e410680010d5e00bc6108c0718362ffc61285e101260164993878b0f2e1f3c1178b67057a0aec6158bdd0dbe3f2c3048db2805f00240168031003a08443f681f90cde09b40008bb3006e083480a802f01fa00d434e82e50526394a01ac02d006a07246cb4037813a1042017c02f1db100d60eb802c805f3b542d88e24805b00240168271005e0024016826d0cd200d45ba85ff0c963d7a01ac5790e7d00be0048031005a00743f6866f22460074004802d04da000443987791fb616c46fd82451cc500b601680090062026c0158abb0edd00b6018804b006a00b430c84391dfd00b60258035005a00c400e802f006e0074610803d0aee002410d820518362ffc0e9877f1f7a3de460f402f805a007400480550fda00bc1028ef1015638aa02ac0310096007e21c801e809700b4018801d0012000443984ab048a00bc731804b00aa399c2388745137a155a02acb53000215c4255820520563f6a025c02f000215c413782571fb500b6701802d009600240188bf516ea08147ed805700aa4cb43c587910ea61f3c10d890500f20f4470390430062002400e8dfb031634dc46b84131f9617fc3778e0480f335d482c8d3680ab19fc6f0404b803a37ec01680011baa2fd43bc83d70b22193c3a2882d101a178c312402d803a00c401a802d006f448c3f6402d805a37f2018c079006e012c018805501aa33da02ac07d00aa012c03c8037003a00c43d4800901220354134826d0aee33fc6868d0f1a324d547bc407d80aa012c03c8037003a002404880d50166086c1008cff0fe2345202ac079006e012c01880d515e5012e03c8055009600dc00e80310f520024135826f0f02128c14b807d0486032473180aba676023e2bb935480fb02cc05587a91bf637546e685e300ae1fc499d90b90f161e3c3c8821b0f2e1f3c3d98753060208bc16d83331be201f41e8807b05fe1b649f5407d873235d42b98d37057e381203cc00900f231141378037006231a463e805700f2311400e8cbd0aee1ea43c08cc50b2e444a03cc01d197a00c4634857700aa012c01b87a9001201e401283d7198215e41028c7d20561cfc6624079801200dc00e8cbd006231a42bb80550f520f4403c820518fa50f41cc8413203a40ac662407980aa00dc00e80310f52012c65e8c69198215dc0e987850fa651843a540558062117401880370012015419380d504d6208a02ac079003a00c40008055006e002403e83d118d20c9c000820504da09ac63e808f1046069c3ee933a80fb012c0188327003a002444c826d04d6296203cc01d006200dc0008327001209a4073404b8062002401a87730095015665e825d1bf5012e01880350012007457f87ec806b007402580088063007400480350062012e33d86750fd900c6004828903a200d42fc804b04ce1e843e5803700aa31f402b81c3003a32f401883870b0a08441068cc1196a42ec7c583d70b2a15a4209878b0f221e4c30b87cf0ea6203c2ee882700fa35d42db88090a3e1a948ae404b80aa00dc004804b0422007400481050eb60074004807b015602cc0838ef300f2345473382730fea178c99d878b0f2e08bc59782bb057a35342d48f06820f007400483d10fda0f5c2ca8f8b012234443c98e6304e620443fa8477089e18b2082c20d016602ac0828e2919fe38b4712856904e609ac3a58e311c3a389c3e687d30b22178c3ca8835045e16dc19986df1c460af471941058156015c08280791a2a3b6473382731e0a178c99d878b0f221e5c3a9822f1aea2cbc15d8d4c820b015c05980ab1f161fc43c587910122344476a87970ea6398c1398d751dee3ba46a485e3057608bc1998ec08097035401b4035806e015400e804b0012000401a80e781ce) (ReplayFast.packedGroup 6 0x3d2c4ca842f02562a5447c80f5085e23ec47c812b152a04b451282f50d86044c7a58995024a055c0728a7f0a4613746968a8702e62a34293819b015205a435082230ee105a654685271396127403d8eca82af10bc0968a2502562a5417a80f102323d82072c413052a13740b984d9126e0a2c03e80f5014626cc74b90a70dca03942b981de822704b4512842f02562a5417a89e702260c74145807d1d1a3b7414a858c825704b451288fb085e055c4f3894306ae04ac3bd800c82af1264546831f025a289421781731e961bdc4ca800d0046134417982910a5204f40cd807d0a963b5a09ec0f100fa378a096d3bb025a1b5447d842f233a431489b807d00120a6415984b9027a1eb40f18a7f05724a5a0aac4f7001904b654a842f20f2279c9dd811282530a5400641138566016a065c25707860972011c023053229fa064c5270335021e4628027045646b2011c4d705e606ec006c00d20f204a40068f4b02ae008c44e8086813f0c7c2c640238046027a017c173036e3fe2011c129005e11fc14684850a0200340b98023037e1c0406486a10d560c8c065893709b2066c1a780270012241c031843306360c7c17140cb8252008c0df8709005e11fc14684cb0a121404078911b07220d3c5a1887f0316469a064c4cb034100be017809f804606fc30c872b0c3500be0068173004606fc04f834f001201c40178529001a05cc38080c9026a244a064c00d0e0202ec89c80c50196040c00f93a30152055c09484d70fca14e204fc529001a05cc01181bf0e02027c1ca819b02ae04a4078811909ae0a3488d8391069e3f4c8d488c6813f14a40b981e1016a02dc04f891a805f045449b40238e1e00348be817f0e0234b489987b7019219640ab80230d9205a409481b51eae147426b84b9027214d440b87e70f8e1aa461e821f1261008e006858d0e91003601781290046044c2c6832324b2205440c8f930fd2003404386c3231604b40df87330e4214ec52a84b729120a32006c023022616343c681bf001a3fc432c412d8252008c089832324b220547c9802f231606fc84e81a282271b240118129005e04b40df8155010e044c5a2815682ab008c364812d037e003432c864b005e05c4094851d0f3e0554287815718da20547c983cf2189003601781710252147436d865b0b9a0d6430f8157010e0034a0c412d8252008c28e802f0e1e516c3cd8658822704a40178023001a433c0df921702260a32011c12d00460034867802f025204b4011800d0f1a021c1ab86db210e4aec5784023825a00bc0ab802306ae0bac3938086804700bc090812909ae04b48448023010d0bae0ab81291e7a04b415988210f921c3c867945f0ede223ca319432825b00bc0949087025a0d5c1aa808711fe2a5c36a815505660c4c7d8820b05321eb454082e5857222820aac00d02a904b6172800d06d20b94006802f0252421c54b8321025a0d4476e42e5825200bc1bd815685b30d3c00442218a4645aa0d7c01b0441027e04f81ae835307240d441a7834e36aa01cc17500710afe2058f00857304541ba42af802e2542154c32108e50a9ea1b85a08533104c14c42a38552002214bc529071d0a4ea1b85b2850f25141d241c38a02070a13bc5d50a7904d605a813484eb28e48a5427182fe0d12137c3d108ed099e1e884ea84c30f441d9425f87a20eba012c3f7004909761f7802484af11b40124251873e0092127c3a30049092e1f080248493175c012408981120092122c5c70049090e2df8024847b0e8401242378b960092040c081004908be26f802484570f1c0124227878a00920e5c4e50049058e0e58940805f04a41b8835102c600bc043889d06e1058e0b18156805f00bc0ab822b02c7058c015402f805e00940a0822b0252089c26b908913d21eac2e4402f828200bc5088499044d08ae1b8834d211227a2113c371056616343c68db5069a27a2017c07b07a20dc40a088b9211227a4257834d14320acc5f290b50f5a00ba111c07104170d44004420986a21daa102c15910e108062878511014a0d1a0ffd3b7004904de09b93a083f719342c641f1897651c20f4c5d90049043e31a862f112a0c2200cc019021d00362c6800d0e020c6409484e90642042c0f483e7037d07a624c828d0e02485c18a8086801b0c64006858d025b0bc4094829b010e13a4364810b10da07a401281f102161ed424c816110761764261812d11d23d943de84d910bd07c60b08f1a83d304ac1ab8e5e801b163414d8129001a0c84274816102160f9a006c00d0632207424c837d151d079e68e8ccb01aa30ba07ec4c5098603f20f0c0751391077e01d8f8883b725840008e9b047e399a0e9cc490aea094c11d8c8e83a30a3c75741c583b62e0411d8b9c8387142416c84428383079c004401d87e6009400e8c10837b0f5c00341ab80122b841eb81aa83733ae45728f08835730541298bd2820b041400441a98afe1f520d3cd5d049a362a0b3c3f302ce00920c8ccb7199631bc63f8cd90dbe0d840ef418980120f241f98007004a0f5c60482411c15015602a8008805b00b40c8824903123cd20c8cd41181a1d7c72c4189987e0f5c79141859cf23c941248efa82cf00240b380ef048e30220b3c1671df505360a68efa82cf334c1238e78829b383412c8cd2828f0d2c00440fd84da4d62079c0f301fa)) (q (ReplayFast.packedGroup 6 0x73418b80b9064d006600c86f700d9006600c8085001a0cdc01180651e7a206481f88210eba205c0b9812500da12642fb80e1209203c407284590a52066c14780a90bdd03860368065063e126428e8173084604940f480e10a52043c07884d9126e066c14780a90d2a02ec489410f80da072c2fb80651e7a206481f84d70eea052c4128391021d03860328f3d103240fc03681e9039612642fb831f102e135c092845901c203940a58825021f01c43508c3100e503963f3928f0912296a070c06d093217dc1c8885f0eea43640c14085801a01940928141033e008c00c84d70a3a14e440c903f0566038422c80e500ca008c26b8539102e3fbc211806d0c0e0212072c42300ca311c824865701e2192c0d28193016e2282042c31f0a3a1b240e581e9111a1bf435086b1010a1c5a070c06509ae01b429c88170d92108c3028499063e17dc3bb81cb03d2223437e86a10d621bb4042cd970e06252a036c065010a03940368085003228a2036c0e100da2a0c042806500463cec40b8fef02ae233c45240e1810a008c8438065010a038401184dd00da278c29c88171fde233c1d440818786095c819406d8046021403280e102820acc0908081001a01dc087814913d62a2c14a806c829302149108064824301940a082b3010a135c03d9307103240fc0ad819301e205240a582f9024227aa0add30710421d740548a1481c3021414580650046135c23d80bb0a72082c41080710eba03820abc0810019039617c82df00450216072808520f20cda087c3c329a9021625380e5010200340119259102e16ec05e808500ca043c30f863b0e36195a087c10f0f72065a087c51322c103960118065094e039423c410d8a4e04640cd40e589ba14e440c87e90a3a43bc9658a410bee1a8406fc22f0899021607891cd023217da040c6d50c9a0194394869b004501b636d8dab06c6362a022c04504bd0196011810f00ca01b404080850a66037c0b04085821e01b414d808080ff021403f8529040a0422064c10d0191020603280e502ae042c0e3815f02b601fc042802709b213d4040415b81ca01c40328307209a4e0404680a9260e20843ae80e30512361a0abc3071af903960388065003228a484389d121f20b140db80bb144622dc5bb406d80da043a040ca83017a278a036c20b00cb06fc040868709d2019419b810b09320c848cc85f7098a14647a28815102e206c7c98fef108a05b400680090e3e0a3c30380e50c3e38f422c871700da13f420383ce81cb4a3c004828f1c7902068a780658846019404084590a520992040c42300ca104c1d385f701ca042c396808081cb0194038849901ca0c842fb81df08b1019603881bf066e108c34384990bee3d14410875d02b61164036816d001a0a3c07180650152055a0adc1bf0d0e12642fb815b00e2077e0458f4510321f84265841907261a841ef85a51fc102060c9803f01523d14410875d102e01c40df8337084610648fa8b770442020432b80bb0c0a21bc1e1800d032e18fc8c341bfa1f20b140db80bb0bee3d14410875d095201c445b80dc821f043c4cc8455003225e40e381bf131e14a4011887d03be421c4b5817308f6066c095c1ed0415043e22a801912f2008c095800d10fa12644c984cb021e0c248d286a10e0608220efc02301e204648828992837f008c27a845482571154326812b0532263a095c1bf12d611541a88023210e266424c899302563d120dfc02308aa0a440b9852910fa00644bc847b017614740e386950152066c08a88cc837705cc15941a389c652ba0b5c3c308ca05a631f800c82c30cdc00c89d081bf12640b0802300320d44004828b01be0394036840700ca055c61e8485038e05745118703107221ec00641578a52042c042887080cb101c040806500be4c1c230919b103611ac30f884526d20032072c161200a04c408440df89ea0a6c50f401986a2039400c82c501be039488f84db0045037e01184d7024a0bcc00c80e50a4e05cc1ff822f09320464226819b26ea1a84054839104a2037c541851d1e7a1f5c3b540df90b2008a00cc0230032037c44e896a81bf00640ab80230c420b9c4cc401981ca0064004938702b627046d5401981ca055c16981690012149c27192a51afa4fd4359810d29124e1c23f801926322d8c296808b0ade31c421f80de8033149c27192a5270e04349fa82bd003221bc9e48c3d23d1006600b801882d3008c6be93f50d420434271852705a6066c0b581751eca4b24438813114be02042699307102a20647c987e91e82520c4f5415789320392089c2770019039601180e505e20bcc17a81131e9621f44c98999061e3d14006812b90362114096411380460394095811305ea2a4428e89e506ae257c09ec16d001904ae17a82d3004614647a2881b108a04ac4af83e9025b21ec3fe87030c3e252a095c2f3025625ac15983571b4d04ae006802305e23d142658519102e16ec40288390046146426582f505a60fa427740e58046147407288f50b864d2c00682890d9d039601180e5025622744c9412b80460a2c9a541138046264c31089e481cb008c28e8f4b0b86003407289e5210e20e454840e58046132c7a29251103205b43f4888b13d5008e0958a95025a2894217811302e63d2c4ca84dd01ca003401182910a5204f40cd858d00fa152c78040e58226) (q (ReplayFast.packedGroup 6 0x64a1b8201022a3dac00f4135835a09cc164819f1b8d01a60158065831622a40e78064809f00ac010804f0316011c454806904fe18f457e404f805600844718619005649cc47185850042040c25f8173009e06347e8404f91c6040c26282c90ab228f2015c10302721ffc0e688a9004200ac0278295009e11d466d8d2b01aa03f461d404f813a1864513402b820612fc0b98021014a06c40c685150be6073445484c5097200ac14a8475009e1634108820d058e4c0c4e340fd852a083c027c61908b900ae0b981b1031a07344548021020604e426184bf09723d2c01580410a86013c3ec81e50c32125433b8148809f01047a581030272150c45484c5097207f4109821702de0b1c14286fd029219ac093402b871225d423a86770cfa1f640b780728043040c09c813b01d212fc01081cf03ea06b444282971aa204d2011c231003100860108103027206240158023110a08c40c14023832e008a010c103098a130c25f84b902e605f40d8818b0042053c07e804f12460a5c09a85f301461c8c14293d70fb2162c0b140fd82e605f40d88021031614a408184c5098612fc25c80fd052e04d48f091310be619dc2c6826f0e460a140fb8add0dfa081c03940fd82e605f40d88021029e040c09c8884804305cc0be81b10206062c29484c5097e12e414a858d249e06140108297026a17cc38588a301fa22344404185827212fc0b98fd3110a07243c3832682fb040c0d681f5039a0192081cf431b7204540818185020604547a1818b1b7205f46dc826b034a36e41938787227106960e49138833f252c2c6400788ea001a0cbc1971ce906260e781cd286e00645a58189032f0cbc1968e588313073c0e69437003239d45a54185852a05f60a7913882cb349c691864f1a490586844801882bf107c38b40fb83d2182a07bcf1b0031025e2c5826080370a5402a858d003501be0c1800880ab062c14f801b031e061c0af883101f61bbc37886b1012e0154341800d1e36365c00c806f0ef222bc327861a80df0064341800d041e07e41a780f680ab1bc437586ef1062126414f8b75014e083c02482bd00aa01ba04bc6790a62025a07dc18b1062126418f801b031e061c0af82d1014e083c108804905520acc0b080fb0cf229f20b0c6831a5a1b2413781cb0df903ee108820f00aa072c618802480ab0844107826100a9025e53e80a702c101be0248121004a0674261885f016a0f0202ac055030900b601f935d0a85006e0c781870316057c0378097016e0594016817d1bc210e421f842d0b021d54181869714fa1aec0ee867501f64bfc0c485430406006c0cb402d82be062c0c3818f00de025c05a81650392029c0fc82110b1200b421c8915085a29f47e487550d2e07740cbcd29121100b60af818b030e063c037809702ca083c00482bd041a08440fc80a70802069484d8d9d0d2e0f8c01680fa82cb104c0b2820f03f2084410681970802067c0d2c4332135067e00487151aaa3c8c61f8f3505aa38fa0cbc16503ae029c14a8a7c82cb05f46f08439087e413c0b28675231d05966f081890432521a04bc06f030e062c0af809702fa378430c87df0cf60efc16891d304323f340c440978f86063c05380490172025c0b24183869e00620b2c1d711022fda04bc0490172025c1078009041a0844037818f030e062c0af85450b1e438c0b282f720821c546aa8f23187e3cd487f8f3882cb15442a2821103f21aec0c18165092e08bc694866f20e505962a885450d76083410881f9041e15bc2488227032e0acc0b284c50b4619bc19e92ae832f15442a286bb243608440fc85a30cde34b49574183a1c6426a037c18f030e062c0af829f00de060c1078211041a012431380b90566025c0cb81b3113d065e3b18589057a0a7c3f9819283070a7c0be8de10fbe438c18f8fbb0a0501be0af8197030602dc05a818b02be171419486cb056623140378de1087244a421f81890cca080c694833480df1b2c2e280b7016a083c0fc820d0ec60cec79882bd1a520f04139806e832f065c2c48762832f17446f08439087e418410c81888307063c0c3818b02be060c28588550326378453e82cf11dd064e00c820f05b1060e0c3818b02be060c053820d0ec60574204892e830705f47e48de082db089c0124161897a230c446838b0c29057e278815b85de1dba0abc09b031609ac134829504da0734053820f041a012405c83ed030e055c28787f9056646849e493c71879055e0ae83d51f2d052625c84c304b90486115884f004903b6076814917e503b60a48d771b56048417d8247041e317410880ed087e1df430c40ed9b7e2fa40768dba829305240a5800d052a04820a4c1490cb9052e326814907ba48dc6e04149824209ac677812104d209b46e18b471ad204b42f58bdf052a0cac30c8da115da36dc1508dbf1b8a366c3498310825b37045e382111b7e193c094412181c2362a087c27900d90396124800c81c336ac0d382550476094c6e08d7718ba16142f59237054e2f7a042c2a5003101b61708689001901961e98023868200660368019226e019400680231e7a206c42288171fde0a3c03680190c0e14749b488750c3e16940428ee30e2d02163819160803302140068023003211e41a8806500da135c29c881b108a12640968a22810b0064460894300d9004e01080130392) (ReplayFast.packedGroup 6 0x32040c0810019067e326819e8403080400c42d3a402006211bc23700190b3e32693d6835306a40064037806e0032065c0cb001901e603c801880fb0cac03e42cb8c9a207a164c7a700310b1e3df8018858b0caca2042bd921a006208dc11b003103a6074800c813b027400640938c9a024a03ac075003100d601a801885770cac24640a381460032075c0eb0019047608e801885733fac00c42b1803216f400642af874a0062112c225001900ce1958032835f06bc00642ad8c9a2bb2155c64d1f490aa6575800c854f0cac7e942a58ba6006214fc32b139109c61388018853b210c006429b91e2006214cc3bb00310a563ce800c85271c7400c42919f6e0062146d45f00310a1e149801884ef261c00642738d9a0062137c637001904de09b801884cb166400c425f8c9a0e0a002c64d000900a6195802884bb0034322801884af193439f42518c9a1e1a125d24f0031002e00580188493456400c4247850e0062122d45b0031090e4a1800c846b3dfc00642338c9a44a2118c64d0a9108ae326872a84531b4400642239212003210fc01912020032106cc6500190826323800c840f4adc00c42058c5600620fcc64d1b4107de890800c83eb0cac21041ef8c9a48da0f6c019218e00320f4c6f70019079e326918e83cb45f400c41e3803252dc00641e1a6b600620efc019245600320eec9190019073e4968018837f0e5c00c41bb915a00620dcc631001906cea1b8018836348d400641ad8fb600320d5c8a50019069e9ab8018834b106c00c4199865651420cbc7210031064e9d98018831b430c00c418983de00620c2c7bb0031060e84c801882ff40b400c417986562f7a0bbc78d003105be42a801882bb1c4c00c4159856200620a9c233003105263878018828b183c00641318e5e0032093c67d0019047e33d800c820f19dc00641038cd60032080c669001903ee333800c81e7198400640db8cbe0032067c63d00190326319800c816b175400640af82fe0062056c6350019027e2e0800c812f1a2c00640878d0a003203bc611001901be33a800c80d719c4006404d82f20062018c2ad003100be1558018802f01bc0178529002e00c48c6819b00d6013405180f302b2014a026c06b00de00bc00b87d90a5200c40cd804d04de101c696844b0192025a035c06f005e005c3ec85290062066c163918d00ee049c36480fb00a500c6017806f002e289c471851302ee05e484590f10146067a00bc06f005e005c093803100d648dc017806f02dd01ae3648017005e01bc10f81490c1500c600b8529005e01bc01883810452036c89680ad09b2014e01582b280631b24006828f0a9244a408f8585019e48dc0a98ee102e614b400c82b32529005e218806f005e047c03b86770ce60b5c51e81b917f606ac021807f0a860acc00b805f029e1082017c06f0872252405a80af005e00c4019805321e227244aa81fd0509014e057843900de00c4019802f084e265c1c2815d0e4607f413f4031805e02bc05a806f0872060c000806b0132252405b88a100c6014c00080b521e236146b380311b6101ae4a482af110900be057806f0872252421b8011005e021c292806b21e9021e00c81470012062c33182b3064213a48cc8101026230f2017c06f087202bc0048019028e02dc05a8949084e10dc0b9802f0f8a040c0c5809f1fa6513c242810700f6021a04fc00900de0a8c1c2823500f6051403b809f07d5040e4a488bd21e902be057817900de10e44a48427086e1c3c4908103046606140bc8bbb249e1c8445682b514f5061625e8d9c820705e4387843900de265c6ce403983da017c01c8542815f01bc21c801080df02bc053820f020601bc0bc870f1b39040e14a810304da0f540c24103815e083c0048103030506160c980ae810f44e404341038a5202bc0bc819b05760d02057c103087210d405781730056066a057c0af020610e414a8787053a036c0c482b31af5040e0578327003640a207ec6070c3502be08180af04da073414a8529033e0bbc0c280fd0566062603f806e830b142c28994510591040e136829507a902be134826d04d60a540578019030a10e47d28563069e0622057c185031a14a4134826d04d60a542188439084a3e942b18197015e040c7898d1b1c0e40ac71a410395da0964081821902360b2a0cbcce51902312c668836518ed06365aa8ba904b609645e18439164d06266648f131a36381c3ab8e34830b117c0bec01b141505be4718585147a19dc40f858d0706252a083c7410e4903ce08280f3144e0f5c33e810682db169c00040218012007411d802082c708e491b81d2829f05fc7388912829315e411286151f4a015a07ec02b01f904e615980ec826b15bc125412f8486003208ac12f0031043676681bb0219040e67e8bfd01aa31da064c52701920acc0cc40fda8ea067a07cc24502d903a633083b0818f095c006406990f20062032c68300190086010819c809f0a5491b4021981239e2003c173000e06c40c68021039a040c09c813b01d212fc6a88f871109001e0688006805734b4003402180ca040c08a8007018e231401081c9064e25dc2ad854d000e040c30981730a52101c8c681ad08cd008600381030272062445480c71109001e0278295004201a423a804f0056040c09c817301fa001c09a81b101f2079c681818d065e)))) (q (q (ReplayFast.packedGroup 6 0x67411e800b0556003422e400b801a000c00b8007033a0e44005401f801a000c00b8007033a093c11e8005025208cc07c81eb061634a40fd8378801b0014006801b039213ec8a78036801b003400b8003000e06741278005014e072411e812900420b3c21d85e7057e07ec18586c902420a5c00f4021801a005c549400d800a04a4003801704da013c0068fc3003b067c04a400d800a055c0028129002e052a001c0050252001c00b800d041e000c010826b04da013c0b280d5003a29ba010c005001a083c0048007002e008454981670b0a0144130834f037d00760ab814a801b00140038017001a053400d8dbe801b001400b800d003a4bd2006c005002e00340de8203025216b4135826d004e37f47158d1306ca3bfa013c005002e00340de820304320e4409485af003a00141358129002e111c156819104b233e46fa8dcf1c124c9c16d836114410036005800d000a09b40948007002e3bc40139106801b0014094800b002e0034010845d004f17ac1674021800a005c00ec01b01d90036002800b04d209ac09480171c162eb46908f171c6e096c12c93271e3a33343c585eb055a00a41508fa11e3e3b3c16e93388017005c97a8b75087e382c73b82411de1001600280a3000e005c898800d003a00840138e991d6a0d3c0058063006201b40568017000a028c2948021000e00340138eb51d320d3c898801d0016018c018844308121424008803503ae220a01ac84f03ae158403c8035040a1acc133403180ee051444180e7035d002e026800b110a24dc2a14027802e00140519131004e00c403b81f5054a009c00b8005014644c401881f5009a051403b80210a5209e405680e9085a06ea018c017000a001c0184027802e001400380270063033c0364027800a028c00380170042003400e91310a52009c02181fd0106007c61e886f085a121401e82270da602b42d14027802e164a010c0170041003600b800d004307240e68592801b00140518007002e00343f6802104a60d3c0138017000e01d40774027800a005c0518007001a1fb41a780270566002c18e8cb2804f005c070400d802e00c4045800d05660382006c00d0062001400b80a3226202241f6400d806200140418017014644c40448027090a21bc006852901a600e41a782a7008200ac00b84ff085a44e424281730a5209dc01e4041800a028c0038017082601b40ed800104f608fc0b6817b1cc500f600b85150e16088a01cd139090a14a400280a3002e00ac27f833902b200e408d8277044500e600380170a1e10b408782ae806f005c09c4031801a005c00280a3226200c401c803d000a134c00b8037014644c400680310a5203b40c38047173a0104463823f054e3992020c01722620102023c34f0083053c01a82b2807b005c00280a322620034018828b0c0200dc0208d13007a09340fe8cf880830a2c0028017014644c406083ed080900f600280171a56344c12a8d2501e60a1201cc017006e001405191310a52111c222807f03a607d47e7814f056500de021803f047100c602f80d302e600c42a18041126d003600b8005014644c42948407001a00dc2228223016e07dc6008169007221bc34e81dc806f005c002816901ad00c60db90f900be0422002c607002e09f400b828f000e00c421f801d006e018c02f800503de07446f38ea91a12388401e808f264d00de0188017051e001c21f801d007e001404d8251004e00c4242800502f20a841254005802e164c0188017051e001c21f801d007e1104128800504be071402c91748063005c0b1801708f9001e0188007042a086c0084031800e00c401b86f503f500de01880070436011a018c579000e036c037806b028a08941098009012200c41324007806e001c10e82d8808f0a3c00b8eb4806f012c01b80470af2054c0fc8257022e015a025c037008e054c02580170389012e02380370af20b2c12882570a52001c00b81e7052e05d40b9804b22120f2c61e81628097034c02f82d8808f001c07e8037800e005c2948129006201ac051844308120aec10b82d8806304a400b8031012e289c0648029070900c609480170146089489881f5042e0702003c047000e012c018806b0022005c29480a30886102407381a8806314a40758031006e081c0e782b2806f05142bf81c9009a00da018c0eb0afe028c00b83850886025c38680311aad011e0258128800f02bc0258017025a001c0e4840f215a069c24980bf02520892003c04701f602bc02580170252040404b8145000e00de220842d013e06ea003c0af002e00dc1388007082d040602580fb008e04a40358011014601ac00b81c302fe3f9408a4047802e15fc2bd85790afa45b416880bf088e011c12340fb8096005c080859b01b6252407d86e902dd03ee025810101f608442bf80ea8423040406d821082ff220c0bf412d809608dc097823102522d5c0b7812d043d08c611b812f0202036c4a4816f04232524106812d806209c2073c0310495012e00b828f00962e04096859301ce07242bf823104660af2096c12d02a715e4155412d851e005c02586071d61012e00b821100960b84321404b802e08440a9826d03f2012c22e801b02590b86108801716ea15e43d282cb033d0066283801881b3193406c41638c9a058a0a7c14f00310b5e326907285ab193423a400d986a) (q (ReplayFast.packedGroup 6 0x77c1b6837f0c7100b60028141056603b40638017001600b405d81ad069100b6001800502820acc076810700ca00b400f852f129900b66788ceb04aa339a00bc003005a34b40678129006203b40038017014a060200bc003000e164c1418049002d00c6016802b03d2033c0948031006600d413f81fd05b100ce0758107006500d616c80032862217c98b800509ae002c28e8535103240fc0389457225e221c2cf4031800600ac69681e902e604a400284d70016147429a8819207e05240ef8299051a0ac403482010572049c08387f9096e130446887d910be01cc4438071225e167a016c0030252001426b851d0a6a20547c98141056603b4063802d231605240ef828d0562041c05284bd003e25344ae9457061900b6001800509ae002c28e8535102e1f9c37387c70ca500a6063816a803306cc002814105661264164400b801600140a081290516006415981930696361200cc003000a0504005810d0252149c23f8173058e033c0cc8147050600fc00bc0c50171004e0e581128017002c00b801300322bd4001800515ce0bcc09480cf00520524143828b06a207cc14885830b023a3415b93c08053000c573800505e61c6200cc017113a001200bc0170027000c05a800502821b2409882350226443435881cb00260a2c1058351055200a41068ea3001e021a00bc003002e002c52e84f51499005e1a8828b0daa00140a081291b0a12c4159400b8416000c00b8071000a0be40058709095e1b741b74017800a0be416f8003000a0504159805b0db222d407a849a8017001417c8019005a079409480170022041c00540178006005c98b8c96805b00640948020803334b40f28003014a0a6415c8018803b0f0c14a4015853a1f42007c065041e047c22f400583d2000c00a801d000a161c00786a1024611341c880310069003e0018015000a14dc00794090b0d0076001800f000a00542c3851b0a6e135429a881727fe17c2002c0051e96003c27a8003001e00140f489bb24b220843e4801d14a241e44bf401d8006003c92c88210f92078c4bf82f5111d003e0f4801d006e00b400a8891000a000c293847f0daa028423d8fdf005651d400792a512c500760018005006e04ec0168015139a26dc25a8891138a1aac01c819510c221a436a847b02a21f2c05d8641045a0e4400e89bf00ce4a041db861f098d00e60028173006e00ac09b8183002a12d4448811d025651d201bc003002a26dc29189cd130a1b0c398802d096a00140158037232a27147cc86a114ae173a01bc003000a00544e689850d861cc44db84b511220b244e286ab00722952016c015139a12d425b802d045e271401b89850e621b0c8ca8196806f00140b9802b006e066c25c81b5002a12d444881c7025500de00a802d045e271426489cd0a0a06ac00180150d5626dc25a803d130900b60028173002a099c293802d033600a425a4035896e065a016c0150232099a00acf4b000b00d400a813d000600140168a0915ce01040b8834d0fde4eec01b4041800600b45738a09000a0a2c1a88185049200dc24d83571a7100b600180050082010c24d80470726000c145820b06a201140168ef0808f0014045820a80830104a5280048083000c2918005142e01042af847f270e4fd429384e329121a84021834d201621ac3e4836b13b204cc18381a326de044409a404380064fd423f8005009a0efc0f940418082285c35584cf02160014875886910ce1f2c3f484cd290602344ec808b1f1d010650b86ab099e00140c289d9007b520c01cd49510a5005601a8015000a00e40588003210e04f40c28a4d06ae04a41458622807300d427a8004802b04f401c84d5007a4fd43508005002a092201ec0030072135400291690a6a20843e4804106ce0bc4023803d000a051c0998042808f2fc4094803280871b540fe82ec8083042c0208133060e09cc0d282e924590106001803909aa00148b4853510421f2401ec003111e13d417a89d68073000c00284f5141900de0018a48800b001409e800c80631c1ca12401d8196031c1e18237025e06e41148030800b000c00286e70a3604f420a84d50a6a205c7f7928f284a092409f4005825200740028003027a0d3c38487430d8e1d64004801f28ae026200ec0030252013400e813d032e0a343a18036803b04f424f88170fce4a3c89a83fb0f8e296c35093f5032e052425b829b017a00742cf8393010100de169801f28ae09d201ac035019e0a1c0ef8129056603b408381d7002100d61598035006e0b146da4037800600d40d88037064a161c6bc84ac806f00d41598280806b000c09c82b3026240d401a803709ea25c201bc3550db602ac06388f3260d00d60019035000a161a018d0bd0ac100b677c80651d2d00a61058027800600b2010c003013a28f200fc003079a13b498b885080031834000834f02c100360068404803b194c05e868c802f0b0415a8292801b000c351805d05f9002e0948238800f000c0e98239262e11f2002c649093d000e00281290006003400d800704a2002c041808905c900360028129000e002c107801725ea0364136858315c6067c3e84007800a002c107801708ba0014005820f0252001c00b8b7504da056c04a400b800600140948007002e067411e801f001609b4155800d0136030c00e400d800a04a40018017000e) (ReplayFast.packedGroup 5 0x135c29c8817000e1a8400980030366000400284d70a7220643f4814100120acc00386a100162094078947b0522021400686bd21de09743634009801e07b40044013a51e0dba007c0050002135c00386a103410036002800109ae147429a8817281a001a004c001000e1a840048f45102e4a3c0018005000200247a288190fd2001c350800b0d8e3d340aa86bc8013000c00280010016002479e88170fce003433687c706dd0036003800500023cf440c87e9102e1a849478003000e0014350800b0d8e3d3435e800302e64dfc00380050282043423f800109ae1a8400d81a1077e06240084009800605cc002800109ae001c350800b00121a7c363836f0d721acc28e853510321fa47a686bd04de158420688d103420572004c0050002001c350800b0282127c40c87e9001204342cf8f4d1ee61792004c003000e0014004807100f6031c1e1800d28aa12440728024801b03940ce40098152000424f88210eba037407180bb00120a24000802d0051002600280010152127c410875d01ba02ec0a0802700510006001800b0d46001c35080050166148c306800905fa0034000800f0c024a3c1fe852110a6057c7a68703023a03fa000c00300161a8c30680b30002001c35080050282009c88e810d0b71003e0058009001a031c00e40098006002c351860d000e1a8405984990b72447400940018002002403e81ec8003000c00386a100160bf4002800101fe3d344298fef0d46003c2dc800d02e6509400c937e8003000c005800f0b7211fc00681730d46001c1df8000801f000c00582fd0d46005c0b0807d0011001e00580070df2003c121800c801f000c0058007001e16e437c86a302e61834059801505fa1aac88e80e50f62000c00580070d46003c2dc80178d56001407f8f4d27fe214a00ac209063e00540ea802b059a000c0b9800b000e1be435181b511aa034401785210c01005618f802b05a1003e0028015001e01ec06f40158006149c1789406801f046400185270016001c3518005093a3e641c8822f07b61fac52d4007802e000c00281410062009c007801f0042001c159810712ea15042a18061019a36e2007c20f001e0052018c129005b000c002807b09ae147429a88210eba00b401994df182a304405d803112e900ce001800500f600b40048255049a08ec1298bf901ba25d405d803101d630fc98b8c0c806300140a082b30206041c0f881050546215c04d829f0092053a016c00901da2fbc5f1810704aa2faa00bc003000a135c005851d0a6a205c3f38017005a34b40aa86bd0f8e18e2016c017000a135c005851d0a6a20547c98141056603b4063802d0362))) (q (ReplayFast.packedGroup 4 0x5c969881909aa00240058007002600649148015007205da009c017001a149c01e822f29121ab45b2801480170024005802d0025002e007851d002e4b4c40d884505e2007c0058032803f042c04681ff1ed200fa00ec5a50065004e0098017063e007a009c00f0a3a4b4c40c80130032149c08c802b045e1134020801e8027147496988190fd2205c2dd84d5002644143558a550052122c37186c30d7e1b0401d8027002a4174182801d1dcd007e01680211dcd006e004801f005a00944ab8ebd0036372a028c1251511013e00f82208083013c18f800905860102027c31f00120b0c016817d0021012e016800080931b241224047808603b2000c0fd0001000e00182d70001011600180b88087000400182d48083000c0498000807f000c39b403d8286000201cc705000100de2288000806b0004001822a806721d400040318006217a017cbd9000100b6001944b000100ae1ec8000805343a400040278b560002012c28f000100863038000803f1814000401d8bf6000200cc00306dd005e00186c6802b000c35e401380061a9a007c0030d450036001869e801716bc000400983f60002003c0030b0d001600180012896098a000c005000e1a8400084d70342002c002814100120acc0c9400b8002001426b80070d4206840018001000a) (q (ReplayFast.packedGroup 3 0x2400180f700221ad401888868013001c364802d0292013400181e10021000601680010092001a000c0470002002c01b80070d920022005c001093e205c3f380a900160e4401a841c8017062c0c780a9000e4dcc005800d006a009402a90fc801b000400386c9005e0914336400b800202a424f88170d42013a004c2450085001e00d8001800a0002001c149051a1dbc0c64001801e002424c80191e8a205c2dd84cb0a3a003400080f10006123a000c831005a000407b4003801e002436486a101e2042c003800b0006072c56986fd002a0bc402840038006014c076400b893200647a2881b108a0072004c00f0a3a) (ReplayFast.packedGroup 1 0x50096000401680070d9206cc001828d01ee004401181d9008900060168001000e12642dc86c90366)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36928 : (runProg 6 (evenMask 217) (s36928,get4 s36928 0) p36928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h62 h64 h78 h84 h87 h90 h94 h95 h112 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1020 84),(R Z5280 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u45 Z1904 45),(R Z6800 u40 40),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u62 Z2745 62),(R Z7457 u94 94),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z176,Z4080,Z176,Z176⟩,⟨(R u87 Z1197 87),Z5728,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6958 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2885,(R Z7626 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u90 Z488 90),Z4540,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5994 u94 94),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u109 Z2314 109),(R Z7098 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3104,(R (R (R Z7786 u40 40) u64 64) u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u109 Z663 109),Z4995,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z6470 u40 40),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u113 Z2553 113),(R Z7332 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1037 84),Z5656,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1969 u40 40),(R Z6849 u94 94),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2790,(R Z7506 u40 40),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z233 65),Z4112,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1278 u26 26),Z5757,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2213 43),(R Z6974 u95 95),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,(R Z7658 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z519 43),(R Z4571 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1455 90),Z6082,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7152 u40 40),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u127 Z3238 127),(R (R Z7822 u40 40) u64 64),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩,⟨⟨Z741,(R Z5016 u112 112),Z741,Z741⟩,⟨Z1769,(R Z6585 u94 94),Z1769,Z1769⟩,⟨(R u113 Z2617 113),(R (R Z7354 u16 16) u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1100 22),Z5676,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1989,Z6886,Z1989,Z1989⟩,⟨(R u127 Z2827 127),Z7567,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u8 Z309 8),Z4470,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1347 90),(R Z5791 u112 112),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2238 107),(R Z7004 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3007 43),(R Z7698 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z565,(R Z4604 u112 112),Z565,Z565⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z6246 u16 16),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u49 Z2499 49),(R Z7226 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5038,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,Z6694,Z1807,Z1807⟩,⟨(R u84 Z2661 84),(R (R Z7384 u16 16) u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1116 22),Z5708,(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨(R Z2044 u111 111),(R (R Z6931 u16 16) u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2868,(R (R Z7597 u94 94) u95 95),Z2868,Z2868⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4502,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1384,Z5824,Z1384,Z1384⟩,⟨(R u107 Z2271 107),Z7032,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3073 u64 64),(R Z7755 u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z613,Z4684,Z613,Z613⟩,⟨Z1626,(R Z6398 u64 64),Z1626,Z1626⟩,⟨(R u113 Z2521 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3413⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5259,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1867,(R Z6766 u16 16),Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R Z7422 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1024 84),(R Z5287 u112 112),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1924 109),(R Z6812 u40 40),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u22 Z2750 22),(R (R Z7462 u40 40) u95 95),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u84 Z183 84),Z4094,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1201,Z5734,Z1201,Z1201⟩,⟨Z2175,(R Z6962 u94 94),Z2175,Z2175⟩,⟨Z2889,(R Z7632 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z496 78),Z4544,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1443 90),(R Z6026 u64 64),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2322 109),(R Z7112 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7790 u64 64) u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u78 Z702 78),Z4999,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6486,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7336 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R u84 Z1041 84),Z5660,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1975,(R Z6853 u94 94),Z1975,Z1975⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z7532 u94 94),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨Z247,Z4216,Z247,Z247⟩,⟨(R u90 Z1284 90),Z5764,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2218 43),Z6978,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u62 Z2957 62),(R Z7667 u40 40),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u43 Z530 43),Z4575,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u84 Z1459 84),(R Z6134 u94 94),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7161 u40 40),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u127 (R (R Z3261 u95 95) u111 111) 127),(R (R Z7836 u40 40) u64 64),(R u127 (R (R Z3261 u95 95) u111 111) 127),(R u127 (R (R Z3261 u95 95) u111 111) 127)⟩⟩,⟨⟨(R Z749 u16 16),Z5022,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1774,(R (R Z6598 u64 64) u94 94),Z1774,Z1774⟩,⟨Z2636,(R (R Z7363 u16 16) u94 94),Z2636,Z2636⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1104 22),(R Z5682 u112 112),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1993,Z6897,Z1993,Z1993⟩,⟨(R u87 Z2832 87),Z7571,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4476,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5797 u112 112),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2242,(R (R Z7008 u64 64) u94 94),Z2242,Z2242⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z7704 u64 64) u94 94),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4626,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1517 u94 94),(R Z6278 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2508 113),(R Z7258 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5044,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z6719,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2665,(R (R Z7391 u16 16) u64 64),Z2665,Z2665⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1175 87),(R Z5712 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2076,(R Z6937 u94 94),Z2076,Z2076⟩,⟨Z2873,(R Z7601 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z434 65),Z4517,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u95 95),Z5832,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2278 107),(R Z7058 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3078 u64 64),(R (R Z7769 u94 94) u95 95),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z617,Z4712,Z617,Z617⟩,⟨(R Z1647 u64 64),(R Z6414 u94 94),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7314 u16 16) u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3420⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z5264,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1876,(R (R Z6773 u16 16) u40 40),Z1876,Z1876⟩,⟨(R u113 Z2713 113),Z7429,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1028 84),Z5299,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1939,(R Z6823 u40 40),Z1939,Z1939⟩,⟨Z2772,(R Z7476 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z200 1),(R Z4102 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1221 8),Z5740,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2195,Z6966,Z2195,Z2195⟩,⟨Z2893,Z7648,Z2893,Z2893⟩⟩,⟨⟨Z500,Z4558,Z500,Z500⟩,⟨(R u84 Z1447 84),Z6050,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2326 109),(R Z7138 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3150 109),(R Z7794 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z715 78),Z5005,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1731,(R Z6530 u64 64),Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R Z7340 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),Z5666,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1981,(R Z6863 u40 40),Z1981,Z1981⟩,⟨Z2816,(R Z7536 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z260 8),Z4228,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1299,Z5770,Z1299,Z1299⟩,⟨(R u43 Z2225 43),(R Z6983 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2976 90),(R Z7674 u40 40),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u107 Z547 107),Z4592,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1471,Z6186,Z1471,Z1471⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7176 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u127 Z3297 127),(R (R Z7842 u40 40) u64 64),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z5026,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1780,(R Z6650 u64 64),Z1780,Z1780⟩,⟨Z2649,(R (R Z7367 u16 16) u94 94),Z2649,Z2649⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1108 22),Z5689,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z2017 u40 40),(R Z6908 u94 94),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2844,Z7576,Z2844,Z2844⟩⟩,⟨⟨(R u87 Z346 87),Z4484,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5803,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2246 43),(R Z7021 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3041 107),(R Z7719 u40 40),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4640,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u62 (R u22 Z1534 22) 62),(R Z6326 u40 40),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u113 Z2512 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3352⟩,⟨⟨Z883,Z5247,Z883,Z883⟩,⟨Z1837,Z6727,Z1837,Z1837⟩,⟨(R u84 Z2669 84),Z7411,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3637⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,⟨(R u87 Z1181 87),Z5718,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z2097 u72 72) u112 112),Z6941,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2877,(R Z7607 u95 95),Z2877,Z2877⟩⟩,⟨⟨Z459,Z4528,Z459,Z459⟩,⟨Z1413,Z5847,Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R Z7064 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3090,(R (R Z7776 u40 40) u94 94),Z3090,Z3090⟩⟩,⟨⟨(R u45 Z634 45),Z4929,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6430,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z7323 u16 16) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3437⟩,⟨⟨(R u84 Z972 84),Z5270,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1885,Z6780,Z1885,Z1885⟩,⟨(R u113 Z2720 113),(R Z7435 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1032 84),Z5307,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1964 u40 40),(R Z6833 u40 40),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R (R Z2784 u86 86) u126 126),Z7484,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z4108,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1245 84),Z5753,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2204,(R Z6970 u64 64),Z2204,Z2204⟩,⟨(R u113 Z2928 113),(R (R Z7654 u40 40) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4566,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1451 90),Z6062,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2330 45),(R Z7142 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R Z7804 u40 40) u95 95),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z5009,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1754,(R Z6566 u64 64),Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R (R Z7345 u16 16) u95 95),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1096 22),Z5672,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1985,(R Z6872 u40 40),Z1985,Z1985⟩,⟨(R u87 Z2820 87),(R Z7551 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4238,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1337 90),Z5776,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2230 107),Z6997,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2992 90),(R Z7681 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u107 Z556 107),Z4600,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1490,Z6218,Z1490,Z1490⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7206 u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3317,(R Z7851 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z806 78),Z5032,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u43 Z1789 43),Z6674,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2653 u20 20),(R (R (R Z7376 u16 16) u64 64) u95 95),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1112 22),Z5695,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2025,(R Z6920 u16 16),Z2025,Z2025⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7587 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4494 u112 112),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1364,Z5811,Z1364,Z1364⟩,⟨(R u43 Z2250 43),(R Z7025 u40 40),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3052,(R Z7736 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z602,Z4664,Z602,Z602⟩,⟨Z1584,Z6354,Z1584,Z1584⟩,⟨(R u113 Z2516 113),(R Z7295 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3392⟩,⟨⟨(R u90 Z929 90),(R Z5253 u112 112),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R Z1858 u40 40),(R Z6742 u40 40),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u84 Z2674 84),(R Z7417 u40 40),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3649⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4076,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u87 Z1190 87),Z5722,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R Z2101 u72 72) u112 112),Z6946,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2881,(R Z7618 u40 40),Z2881,Z2881⟩⟩,⟨⟨(R Z483 u26 26),(R Z4533 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1432,Z5954,Z1432,Z1432⟩,⟨(R u45 Z2309 45),(R Z7076 u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3100,(R (R Z7781 u64 64) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4991,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1671,Z6450,Z1671,Z1671⟩,⟨(R u113 Z2549 113),(R Z7327 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3464⟩,⟨⟨(R u84 Z1016 84),Z5274,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1889,(R Z6787 u40 40),Z1889,Z1889⟩,⟨Z2734,(R (R Z7453 u94 94) u95 95),Z2734,Z2734⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1021 84),Z5281,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u45 Z1905 45),(R Z6805 u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u22 Z2747 22),(R Z7458 u94 94),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨(R u84 Z177 84),Z4084,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u87 Z1198 87) u95 95),Z5729,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6959,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2886,Z7627,Z2886,Z2886⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4541,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1440 90),(R Z6006 u40 40),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2315 109),(R Z7101 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,(R Z7787 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z664 109),Z4996,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1677 u94 94),Z6474,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2554 113),(R Z7333 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1038 84),Z5657,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1970,(R (R Z6850 u40 40) u94 94),Z1970,Z1970⟩,⟨Z2793,(R Z7513 u94 94),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z237 65),Z4206,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1279 u26 26),Z5758,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2214 43),Z6975,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 Z2947 62),(R (R Z7659 u64 64) u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4572 u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u84 Z1456 84),Z6086,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7158 u40 40),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u127 Z3239 127),(R Z7829 u64 64),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R Z746 u16 16),Z5017,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1770,(R Z6586 u94 94),Z1770,Z1770⟩,⟨Z2626,(R Z7358 u16 16),Z2626,Z2626⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1101 22),Z5677,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1990,Z6888,Z1990,Z1990⟩,⟨(R u127 (R u87 Z2828 87) 127),Z7568,(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R Z326 u23 23),Z4471,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u90 Z1348 90),Z5792,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2239 107),(R Z7005 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3009 43),(R (R Z7699 u40 40) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z573,Z4608,Z573,Z573⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z6258 u16 16) u94 94),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u49 Z2505 49),(R Z7229 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5039,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6698 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,(R (R Z7385 u16 16) u40 40),Z2662,Z2662⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1118 22),Z5709,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨(R Z2046 u111 111),Z6933,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2869,(R Z7598 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4504,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1385,Z5825,Z1385,Z1385⟩,⟨(R u107 Z2272 107),(R Z7033 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3074 u64 64),Z7759,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z614,(R Z4694 u112 112),Z614,Z614⟩,⟨Z1627,Z6402,Z1627,Z1627⟩,⟨Z2522,(R Z7307 u16 16),Z2522,Z2522⟩,Z3415⟩,⟨⟨(R Z960 u20 20),Z5260,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1870,(R Z6767 u16 16),Z1870,Z1870⟩,⟨(R u49 Z2694 49),Z7424,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1025 84),Z5288,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1925 109),Z6814,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u62 (R u22 Z2752 22) 62),(R Z7468 u40 40),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R u84 Z187 84),Z4096,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5735,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2176,(R Z6963 u95 95),Z2176,Z2176⟩,⟨Z2890,(R Z7634 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4554,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u84 Z1444 84),Z6030,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2323 109),(R Z7122 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7791 u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u78 Z708 78),Z5002,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6490 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7337 u16 16) u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,Z5663,Z1042,Z1042⟩,⟨Z1976,(R Z6854 u94 94),Z1976,Z1976⟩,⟨(R (R Z2812 u23 23) u63 63),(R (R Z7533 u40 40) u94 94),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z4218,(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨(R u90 Z1286 90),Z5765,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2222 43),Z6979,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 Z2958 62),Z7669,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u43 Z531 43),Z4576,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1466,Z6154,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7162 u40 40) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u127 (R (R Z3262 u95 95) u111 111) 127),(R Z7837 u40 40),(R u127 (R (R Z3262 u95 95) u111 111) 127),(R u127 (R (R Z3262 u95 95) u111 111) 127)⟩⟩,⟨⟨Z750,Z5023,Z750,Z750⟩,⟨Z1775,(R Z6614 u95 95),Z1775,Z1775⟩,⟨Z2639,(R (R (R Z7364 u16 16) u40 40) u94 94),Z2639,Z2639⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1105 22),Z5683,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1994,(R Z6900 u64 64),Z1994,Z1994⟩,⟨(R u127 (R u87 Z2833 87) 127),(R Z7572 u40 40),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u87 Z343 87),Z4480,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5798,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z7010 u40 40) u95 95),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3033 107),(R Z7708 u95 95),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4628,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u22 Z1521 22),Z6298,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u113 Z2509 113),(R (R Z7259 u40 40) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5047 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),(R Z6722 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2666,(R (R Z7394 u16 16) u64 64),Z2666,Z2666⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1177 87),Z5713,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2078,(R Z6938 u95 95),Z2078,Z2078⟩,⟨Z2874,(R Z7602 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z440 65),Z4518,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5839,Z1410,Z1410⟩,⟨(R Z2294 u112 112),(R (R Z7059 u16 16) u94 94),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3079,(R (R Z7771 u94 94) u95 95),Z3079,Z3079⟩⟩,⟨⟨Z618,Z4926,Z618,Z618⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6418 u95 95),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7320 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3432⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z5265,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1879,(R Z6775 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2714 113),Z7430,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1029 84),Z5300,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1943,Z6825,Z1943,Z1943⟩,⟨(R Z2781 u126 126),(R (R Z7478 u40 40) u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4103 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 (R u84 Z1232 84) 87),(R Z5743 u112 112),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2201,Z6967,Z2201,Z2201⟩,⟨(R u49 Z2902 49),(R Z7651 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u90 Z501 90),Z4560,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u84 Z1448 84),Z6053,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2327 109),(R (R Z7139 u40 40) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3151 109),(R (R Z7795 u64 64) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z5006,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1742,(R Z6534 u94 94),Z1742,Z1742⟩,⟨(R u49 Z2578 49),(R Z7341 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1083 87),(R Z5667 u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1982,(R Z6869 u40 40),Z1982,Z1982⟩,⟨(R u87 Z2817 87),(R Z7537 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z4232,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1306,Z5771,Z1306,Z1306⟩,⟨(R u107 Z2226 107),(R Z6986 u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2982 90),(R Z7675 u40 40),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u107 Z548 107),Z4593,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1477,(R Z6198 u94 94),Z1477,Z1477⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7179 u16 16) u94 94),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u127 Z3299 127),Z7844,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z5029,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1781,(R Z6658 u40 40),Z1781,Z1781⟩,⟨(R Z2650 u20 20),(R (R Z7368 u16 16) u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3585⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R u22 Z1109 22),Z5690,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z2018 u40 40),Z6913,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2847,(R Z7577 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R Z348 u72 72),Z4488,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1360,Z5804,Z1360,Z1360⟩,⟨(R u43 Z2247 43),(R Z7022 u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7733 u94 94) u95 95),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z592,Z4652,Z592,Z592⟩,⟨Z1573,Z6334,Z1573,Z1573⟩,⟨(R u113 Z2513 113),(R Z7279 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3357⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z5248,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1840,(R Z6730 u64 64),Z1840,Z1840⟩,⟨(R u84 Z2670 84),Z7413,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3639⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4073,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1184 87),Z5719,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2098 u72 72),Z6942,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2878,(R Z7608 u95 95),Z2878,Z2878⟩⟩,⟨⟨Z463,Z4529,Z463,Z463⟩,⟨Z1419,(R Z5853 u112 112),Z1419,Z1419⟩,⟨(R u45 Z2306 45),(R (R Z7067 u16 16) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3091,(R Z7777 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4931,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1668,Z6434,Z1668,Z1668⟩,⟨(R u49 Z2530 49),(R (R Z7324 u16 16) u95 95),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3460⟩,⟨⟨(R u87 Z979 87),Z5271,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1886,Z6781,Z1886,Z1886⟩,⟨(R u113 Z2725 113),(R Z7444 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1033 84),Z5653,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1965 u40 40),(R Z6839 u94 94),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7485 u64 64),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4109,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5754,Z1254,Z1254⟩,⟨Z2205,Z6971,Z2205,Z2205⟩,⟨(R u113 Z2930 113),(R Z7655 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4568,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1452 90),(R Z6066 u94 94),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2331 45),(R (R Z7144 u64 64) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7818 u40 40),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z5012,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1755,(R Z6574 u94 94),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R (R Z7347 u16 16) u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1097 22),Z5673,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1986,(R (R Z6873 u40 40) u64 64),Z1986,Z1986⟩,⟨(R u127 Z2821 127),(R Z7560 u64 64),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z300,Z4240,Z300,Z300⟩,⟨(R u90 Z1341 90),(R Z5779 u112 112),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2232 107),(R (R Z7001 u94 94) u95 95),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2993 u126 126),Z7683,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4601 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1491,(R Z6230 u64 64),Z1491,Z1491⟩,⟨(R u49 Z2490 49),Z7215,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3318⟩,⟨⟨Z809,Z5033,Z809,Z809⟩,⟨(R u43 Z1801 43),Z6682,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2654 u20 20),(R (R Z7377 u16 16) u40 40),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1113 22),(R Z5698 u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2032,(R (R Z6923 u16 16) u94 94),Z2032,Z2032⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7588 u94 94),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4496 u112 112),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1365,Z5817,Z1365,Z1365⟩,⟨(R u43 Z2251 43),(R (R Z7026 u40 40) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3056,(R Z7737 u94 94),Z3056,Z3056⟩⟩,⟨⟨Z608,(R Z4676 u112 112),Z608,Z608⟩,⟨(R Z1593 u23 23),(R Z6366 u94 94),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u113 Z2517 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3395⟩,⟨⟨Z936,Z5254,Z936,Z936⟩,⟨(R Z1859 u40 40),Z6746,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2675,Z7418,Z2675,Z2675⟩,Z3651⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4077,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1193 87),Z5725,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6947,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,(R Z7619 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4534 u112 112),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5974,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 Z2310 45),Z7078,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3101,(R (R Z7782 u40 40) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u109 Z657 109),Z4992,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1672 u94 94) u95 95),Z6454,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u113 Z2550 113),(R Z7328 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3465⟩,⟨⟨(R u84 Z1017 84),Z5277,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1890,Z6789,Z1890,Z1890⟩,⟨(R u62 Z2736 62),(R Z7454 u94 94),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1022 84),Z5282,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1913,Z6806,Z1913,Z1913⟩,⟨(R u62 Z2748 62),(R Z7459 u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u84 Z181 84),Z4088,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u87 Z1199 87) u95 95),Z5732,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6960,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2887,Z7628,Z2887,Z2887⟩⟩,⟨⟨(R u78 Z492 78),Z4542,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6010,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u109 Z2316 109),Z7103,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7788 u94 94),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4997 u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1678,Z6478,Z1678,Z1678⟩,⟨(R u113 Z2555 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1039 84),(R Z5658 u112 112),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1972,(R Z6851 u94 94),Z1972,Z1972⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z7522 u94 94),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4208,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1281 90),Z5762,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2216 43),(R Z6976 u40 40),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2949,(R Z7663 u95 95),Z2949,Z2949⟩⟩,⟨⟨(R u43 Z522 43),Z4573,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u84 Z1457 84),Z6094,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2360 109),(R Z7159 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7833 u40 40),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R Z747 u16 16),Z5018,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1771,(R Z6590 u94 94),Z1771,Z1771⟩,⟨Z2628,(R Z7360 u16 16),Z2628,Z2628⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1102 22),Z5680,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1991,(R Z6892 u94 94),Z1991,Z1991⟩,⟨(R u127 Z2830 127),(R Z7569 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u87 Z340 87),Z4472,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1349 90),Z5793,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2240 107),(R Z7006 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3019 43),(R Z7700 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z579,Z4612,Z579,Z579⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z6265 u16 16),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u113 Z2506 113),Z7234,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5042 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),(R Z6710 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u84 Z2663 84),(R (R Z7386 u16 16) u40 40),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1119 22),Z5710,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R Z2047 u111 111),Z6934,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2870,(R (R Z7599 u40 40) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z406,Z4514,Z406,Z406⟩,⟨(R Z1407 u95 95),(R Z5828 u112 112),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2276 107),(R Z7035 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3075 u64 64),Z7763,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z615,(R Z4696 u112 112),Z615,Z615⟩,⟨Z1630,Z6406,Z1630,Z1630⟩,⟨(R u49 Z2523 49),(R Z7308 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3417⟩,⟨⟨(R Z962 u23 23),Z5262,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1874,(R (R Z6770 u16 16) u94 94),Z1874,Z1874⟩,⟨(R u113 Z2708 113),(R Z7425 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1026 84),Z5289,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u109 Z1930 109),(R Z6817 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z7474 u40 40),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R Z189 u72 72),Z4100,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u22 Z1216 22),(R Z5738 u112 112),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2177,Z6964,Z2177,Z2177⟩,⟨Z2891,(R Z7643 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z498 78),Z4556,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1445,Z6042,Z1445,Z1445⟩,⟨(R u109 Z2324 109),(R Z7128 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7792 u94 94),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u78 Z710 78),Z5003,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6498 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2574,(R Z7338 u16 16),Z2574,Z2574⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1051 22),Z5664,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1979,(R (R Z6855 u64 64) u94 94),Z1979,Z1979⟩,⟨(R (R Z2813 u23 23) u63 63),(R Z7534 u94 94),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R u8 Z251 8),Z4220,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1287 90),Z5768,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2223 43),Z6980,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 Z2963 62),(R Z7672 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u107 Z542 107),Z4578,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1467,Z6178,Z1467,Z1467⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7165,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7839 u40 40) u64 64),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨Z755,(R Z5024 u112 112),Z755,Z755⟩,⟨Z1778,(R Z6630 u40 40),Z1778,Z1778⟩,⟨Z2640,(R (R Z7365 u16 16) u94 94),Z2640,Z2640⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3849,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1106 22),Z5684,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1995,Z6904,Z1995,Z1995⟩,⟨Z2840,Z7573,Z2840,Z2840⟩⟩,⟨⟨Z344,Z4481,Z344,Z344⟩,⟨(R (R u90 Z1356 90) u94 94),Z5799,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2244 43),(R Z7016 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3035 107),(R (R Z7711 u64 64) u95 95),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4632 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 Z1523 62),Z6302,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2510 113),(R Z7260 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5048 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),Z6724,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u84 Z2667 84),(R Z7402 u94 94),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1178 87),Z5714,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2081,Z6939,Z2081,Z2081⟩,⟨Z2875,(R Z7603 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z449 65),Z4520,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1411 u95 95),Z5840,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2299 45),(R (R Z7060 u16 16) u95 95),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3080,(R (R Z7772 u94 94) u95 95),Z3080,Z3080⟩⟩,⟨⟨(R u45 Z631 45),Z4927,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6422,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7321 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3433⟩,⟨⟨(R u84 Z970 84),Z5268,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1882,(R Z6777 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2718 113),Z7432,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1030 84),(R Z5303 u112 112),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1949,(R Z6828 u64 64),Z1949,Z1949⟩,⟨(R (R Z2782 u86 86) u126 126),Z7479,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4104 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z5744 u112 112),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2202,Z6968,Z2202,Z2202⟩,⟨(R u113 Z2921 113),(R (R Z7652 u94 94) u95 95),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4562,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1449,Z6054,Z1449,Z1449⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7140 u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u62 Z3176 62),(R (R Z7796 u64 64) u94 94),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u78 Z719 78),(R Z5007 u112 112),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1748,(R Z6546 u40 40),Z1748,Z1748⟩,⟨(R u49 Z2579 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1084 87),Z5668,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1983,(R Z6870 u40 40),Z1983,Z1983⟩,⟨(R u127 Z2818 127),(R (R Z7538 u64 64) u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4233 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1335 90),(R Z5774 u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2228 107),(R Z6992 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2987 90),(R (R Z7677 u40 40) u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4594,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1484,Z6206,Z1484,Z1484⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7184 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3308,(R Z7845 u64 64),Z3308,Z3308⟩⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z5030,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1782,(R Z6662 u40 40),Z1782,Z1782⟩,⟨(R Z2651 u20 20),(R (R (R Z7369 u16 16) u64 64) u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1110 22),(R Z5693 u112 112),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z2020 u40 40),(R Z6917 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2853,(R Z7579 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z354 8),Z4490,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1361,(R Z5807 u112 112),Z1361,Z1361⟩,⟨(R u43 Z2248 43),(R Z7023 u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7734 u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z596,(R Z4656 u112 112),Z596,Z596⟩,⟨Z1575,(R Z6346 u64 64),Z1575,Z1575⟩,⟨(R u113 Z2514 113),(R Z7289 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3359⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z5249,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1847,Z6735,Z1847,Z1847⟩,⟨(R u84 Z2672 84),(R Z7414 u94 94),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3641⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4074,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1186 87),(R Z5720 u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R Z2099 u72 72) u112 112),Z6943,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2879,(R (R Z7611 u64 64) u95 95),Z2879,Z2879⟩⟩,⟨⟨Z474,Z4530,Z474,Z474⟩,⟨Z1420,(R Z5854 u112 112),Z1420,Z1420⟩,⟨(R u45 Z2307 45),Z7069,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3096,(R Z7778 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4932 u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1669,Z6442,Z1669,Z1669⟩,⟨(R u49 Z2531 49),(R Z7325 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3462⟩,⟨⟨(R u87 Z980 87),(R Z5272 u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1887,(R Z6784 u94 94),Z1887,Z1887⟩,⟨(R u113 Z2726 113),(R Z7447 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1034 84),Z5654,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1966 u40 40),(R Z6842 u40 40),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7492 u94 94),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4110,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1275 u26 26),Z5755,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2206,Z6972,Z2206,Z2206⟩,⟨(R u113 Z2937 113),(R Z7656 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z512,(R Z4569 u112 112),Z512,Z512⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6074,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7146 u40 40) u95 95),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7819 u40 40),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z5013,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1756,(R (R Z6578 u40 40) u94 94),Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1098 22),Z5674,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1987,Z6874,Z1987,Z1987⟩,⟨(R u127 (R u87 Z2822 87) 127),Z7562,(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R u8 Z302 8),Z4244,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1342 90),(R Z5780 u112 112),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2233 107),(R Z7002 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,(R Z7684 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z558 107),(R Z4602 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1509,(R Z6234 u16 16),Z1509,Z1509⟩,⟨(R u49 Z2495 49),(R Z7218 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3319⟩,⟨⟨(R u78 Z815 78),Z5036,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u43 Z1802 43),(R Z6686 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2659,(R (R Z7382 u16 16) u64 64),Z2659,Z2659⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1114 22),(R Z5699 u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2038,(R (R Z6926 u16 16) u40 40),Z2038,Z2038⟩,⟨(R (R Z2866 u40 40) u64 64),Z7593,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4498,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1371,Z5819,Z1371,Z1371⟩,⟨(R u43 Z2252 43),Z7027,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3061,(R (R Z7740 u64 64) u94 94),Z3061,Z3061⟩⟩,⟨⟨Z610,Z4680,Z610,Z610⟩,⟨(R (R Z1594 u23 23) u63 63),Z6386,(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨(R u113 Z2518 113),(R (R Z7301 u16 16) u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3399⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z5255,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R Z1862 u40 40),(R Z6755 u94 94),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2681,Z7419,Z2681,Z2681⟩,Z3652⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4078,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u87 Z1195 87) u95 95),Z5726,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6950 u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2883,(R (R Z7622 u40 40) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4536 u112 112),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5978,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 Z2311 45),(R Z7081 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3102,(R (R Z7783 u40 40) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u109 Z659 109),Z4993,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z6458 u94 94),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2551 113),(R Z7330 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3467⟩,⟨⟨(R u84 Z1018 84),Z5278,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z1892 45),(R Z6792 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u22 Z2738 22),(R (R Z7455 u40 40) u94 94),(R u22 Z2738 22),(R u22 Z2738 22)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1023 84),Z5286,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 Z1918 109),(R Z6809 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (R Z7460 u64 64) u94 94),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨Z182,Z4092,Z182,Z182⟩,⟨(R (R u87 Z1200 87) u95 95),(R Z5733 u112 112),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2155,Z6961,Z2155,Z2155⟩,⟨Z2888,(R Z7629 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u90 Z495 90),Z4543,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1442 90),Z6014,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2317 109),(R Z7109 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7789 u94 94),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u78 Z699 78),Z4998,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6481,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7335 u16 16) u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1040 84),Z5659,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1973,(R Z6852 u94 94),Z1973,Z1973⟩,⟨(R Z2810 u23 23),(R (R Z7531 u94 94) u95 95),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z244,Z4212,Z244,Z244⟩,⟨(R u90 Z1283 90),(R Z5763 u112 112),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2217 43),Z6977,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u62 Z2952 62),(R (R Z7666 u64 64) u95 95),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u43 Z525 43),Z4574,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1458,(R Z6098 u64 64),Z1458,Z1458⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7160 u40 40),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 (R (R Z3260 u95 95) u111 111) 127),(R Z7834 u40 40),(R u127 (R (R Z3260 u95 95) u111 111) 127),(R u127 (R (R Z3260 u95 95) u111 111) 127)⟩⟩,⟨⟨(R Z748 u16 16),Z5021,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1772,(R Z6594 u94 94),Z1772,Z1772⟩,⟨Z2633,(R (R (R Z7362 u16 16) u94 94) u95 95),Z2633,Z2633⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1103 22),Z5681,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1992,(R Z6895 u40 40),Z1992,Z1992⟩,⟨(R u127 (R u87 Z2831 87) 127),(R Z7570 u95 95),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨Z341,Z4474,Z341,Z341⟩,⟨(R u90 Z1353 90),Z5796,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7007 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u107 Z3028 107),(R Z7701 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z581,Z4624,Z581,Z581⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z6270 u16 16) u40 40),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u113 Z2507 113),(R Z7237 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5043,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z6718,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u84 Z2664 84),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1121 22),Z5711,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨(R Z2048 u111 111),Z6936,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2871,(R Z7600 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),Z4516,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1408 u95 95),(R Z5829 u112 112),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2277 107),(R Z7056 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3077 u64 64),(R Z7765 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z616,(R Z4700 u112 112),Z616,Z616⟩,⟨Z1636,Z6410,Z1636,Z1636⟩,⟨(R u49 Z2524 49),(R (R Z7311 u16 16) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3418⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z5263 u112 112),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1875,(R Z6772 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2712 113),(R Z7428 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1027 84),(R Z5298 u112 112),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u109 Z1931 109),(R Z6820 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2763,(R Z7475 u40 40),Z2763,Z2763⟩⟩,⟨⟨Z194,(R Z4101 u112 112),Z194,Z194⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5739,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2178,(R Z6965 u40 40),Z2178,Z2178⟩,⟨Z2892,(R Z7646 u40 40),Z2892,Z2892⟩⟩,⟨⟨(R u90 Z499 90),Z4557,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1446,Z6046,Z1446,Z1446⟩,⟨(R u109 Z2325 109),(R (R Z7137 u94 94) u95 95),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R Z7793 u64 64) u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u78 Z712 78),Z5004,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6518,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R Z7339 u16 16),Z2575,Z2575⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1068 u23 23),Z5665,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1980,(R (R Z6857 u40 40) u95 95),Z1980,Z1980⟩,⟨(R u127 Z2815 127),(R Z7535 u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u22 (R u8 Z259 8) 22),Z4224,(R u22 (R u8 Z259 8) 22),(R u22 (R u8 Z259 8) 22)⟩,⟨Z1292,(R Z5769 u112 112),Z1292,Z1292⟩,⟨(R u43 Z2224 43),(R Z6981 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2970 u26 26),(R Z7673 u40 40),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z545 107),Z4580,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1468,Z6182,Z1468,Z1468⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u127 Z3295 127),(R (R Z7841 u40 40) u64 64),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z5025,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1779,Z6638,Z1779,Z1779⟩,⟨Z2645,(R (R Z7366 u16 16) u94 94),Z2645,Z2645⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1107 22),Z5687,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1996,Z6905,Z1996,Z1996⟩,⟨Z2841,Z7574,Z2841,Z2841⟩⟩,⟨⟨(R u87 Z345 87),Z4483,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5802 u112 112),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2245 43),Z7018,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7712 u40 40),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4636,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u22 Z1528 22) 62),(R Z6314 u94 94),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u113 Z2511 113),(R Z7261 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5051,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R Z6725 u40 40),Z1833,Z1833⟩,⟨Z2668,(R Z7405 u40 40),Z2668,Z2668⟩,Z3633⟩⟩,⟨⟨⟨Z139,(R Z3954 u112 112),Z139,Z139⟩,⟨(R u87 Z1180 87),Z5717,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2087,(R Z6940 u40 40),Z2087,Z2087⟩,⟨Z2876,(R (R Z7604 u64 64) u94 94),Z2876,Z2876⟩⟩,⟨⟨Z455,Z4524,Z455,Z455⟩,⟨(R Z1412 u95 95),(R Z5843 u112 112),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2300 45),(R (R Z7062 u16 16) u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3089,(R (R (R Z7775 u64 64) u94 94) u95 95),Z3089,Z3089⟩⟩,⟨⟨(R u45 Z633 45),Z4928,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6426 u40 40),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7322 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3434⟩,⟨⟨(R u84 Z971 84),Z5269,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1884,(R (R Z6778 u16 16) u64 64),Z1884,Z1884⟩,⟨(R u113 Z2719 113),(R Z7433 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1031 84),(R Z5304 u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1962,(R Z6830 u94 94),Z1962,Z1962⟩,⟨(R Z2783 u86 86),Z7483,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1236 87),Z5747,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2203,Z6969,Z2203,Z2203⟩,⟨(R u113 Z2924 113),(R Z7653 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4564,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z6058,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z2329,(R Z7141 u94 94),Z2329,Z2329⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7797 u40 40) u95 95),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5008,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1749,Z6554,Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R (R Z7344 u16 16) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1093 u86 86),Z5669,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1984,(R Z6871 u40 40),Z1984,Z1984⟩,⟨Z2819,(R Z7546 u40 40),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z291 78),(R Z4236 u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1336 90),Z5775,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2229 107),(R Z6995 u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2988 90),Z7678,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z554 107),Z4596,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1489,Z6214,Z1489,Z1489⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7193 u94 94),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7848 u64 64),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u78 Z804 78),(R Z5031 u112 112),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1784,(R (R Z6670 u40 40) u64 64),Z1784,Z1784⟩,⟨(R Z2652 u20 20),(R (R (R Z7371 u16 16) u40 40) u95 95),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1111 22),Z5694,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R Z2021 u40 40),(R Z6919 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7584,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z356 8),Z4492,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1362,(R Z5808 u112 112),Z1362,Z1362⟩,⟨(R u43 Z2249 43),(R Z7024 u40 40),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3045 107),(R (R Z7735 u40 40) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z597,Z4660,Z597,Z597⟩,⟨Z1578,Z6350,Z1578,Z1578⟩,⟨(R u113 Z2515 113),(R Z7294 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3388⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z5250,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1853,(R Z6739 u94 94),Z1853,Z1853⟩,⟨(R u84 Z2673 84),(R Z7415 u95 95),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3644⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4075,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1187 87),Z5721,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6945 u64 64),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2880,(R Z7612 u40 40),Z2880,Z2880⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4532,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1423,(R Z5863 u112 112),Z1423,Z1423⟩,⟨(R u45 Z2308 45),(R Z7073 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3097,(R Z7779 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4933,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1670,(R Z6446 u64 64),Z1670,Z1670⟩,⟨(R u49 Z2532 49),(R (R Z7326 u16 16) u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3463⟩,⟨⟨(R u87 Z981 87),Z5273,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1888,Z6786,Z1888,Z1888⟩,⟨Z2731,Z7449,Z2731,Z2731⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1036 84),Z5655,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1967 u40 40),(R (R Z6848 u94 94) u95 95),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2787,(R Z7503 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z4111,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1276 u26 26),(R Z5756 u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2212 43),(R Z6973 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,(R Z7657 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z516 43),(R Z4570 u112 112),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z6078 u40 40),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u45 Z2334 45),(R (R Z7151 u64 64) u95 95),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7821 u40 40),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z724,Z5015,Z724,Z724⟩,⟨Z1768,(R Z6582 u94 94),Z1768,Z1768⟩,⟨(R u113 Z2616 113),(R (R Z7353 u16 16) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1099 22),(R Z5675 u112 112),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1988,(R Z6880 u64 64),Z1988,Z1988⟩,⟨(R u87 Z2823 87),(R Z7563 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z305 8),Z4469,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1343 90),Z5783,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2234 107),(R (R Z7003 u40 40) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3002 43),(R Z7687 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z559,(R Z4603 u112 112),Z559,Z559⟩,⟨Z1510,(R Z6242 u16 16),Z1510,Z1510⟩,⟨(R u49 Z2496 49),Z7223,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3320⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R Z5037 u112 112),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u43 Z1804 43),Z6690,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2660,(R (R Z7383 u16 16) u40 40),Z2660,Z2660⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1115 22),Z5702,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z2043 u111 111),(R Z6928 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2867,(R Z7596 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4500,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1383,(R Z5823 u112 112),Z1383,Z1383⟩,⟨(R u107 Z2270 107),(R Z7030 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,(R Z7754 u40 40),Z3067,Z3067⟩⟩,⟨⟨Z612,Z4682,Z612,Z612⟩,⟨Z1625,Z6394,Z1625,Z1625⟩,⟨(R u113 Z2520 113),(R Z7303 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3412⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z5258,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R Z1863 u40 40),(R Z6758 u40 40),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2682 49),Z7420,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4079,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u87 Z1196 87) u95 95),(R Z5727 u112 112),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6953 u40 40),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2884,Z7623,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z486 78),Z4538,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5982,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u45 Z2312 45),(R Z7086 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3103,(R (R Z7784 u40 40) u94 94),Z3103,Z3103⟩⟩,⟨⟨(R u109 Z660 109),Z4994,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1674 u94 94) u95 95),Z6466,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u113 Z2552 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3488⟩,⟨⟨(R u84 Z1019 84),Z5279,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u45 Z1898 45),(R Z6797 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u62 (R u22 Z2743 22) 62),(R Z7456 u94 94),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36928 ok36928)
