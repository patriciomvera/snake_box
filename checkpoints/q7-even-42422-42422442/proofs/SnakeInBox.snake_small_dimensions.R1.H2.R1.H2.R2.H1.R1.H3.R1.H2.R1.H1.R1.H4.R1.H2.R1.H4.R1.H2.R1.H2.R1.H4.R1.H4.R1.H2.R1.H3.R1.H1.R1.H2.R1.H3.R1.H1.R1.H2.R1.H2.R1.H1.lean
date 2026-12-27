import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s32839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 140753864646772) (lf 57349)) (node (lf 88859811120682653817520134) (lf 109955995090979) (lf 765702100633337892) (lf 88859811120682653817520134)) (node (lf 4228341807) (lf 8264916051025648255006) (lf 4228341807) (lf 4228341807)) (node (lf 1876131) (lf 954868681635692608) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499207) (lf 3309923) (lf 1153049057083326472) (lf 110510650499207)) (node (lf 1053936882281627786) (lf 83572548010008) (lf 8560118005998136262698) (lf 1053936882281627786)) (node (lf 57729259970569) (lf 9150359772062875484200) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425576) (lf 1004384090159480844) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 927828394254614662) (lf 13087408186) (lf 8560027918612425900046) (lf 927828394254614662)) (node (lf 62126769446959) (lf 136349106503738) (lf 8707718987882426777656) (lf 62126769446959)) (node (lf 53331750412361) (lf 927836086473277484) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 14966833214) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988168) (lf 819747502097350696) (lf 104465416306736) (lf 10330573028832560988168)) (node (lf 9076653869361651826838) (lf 83566776401944) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 136347495825454) (lf 8120967257) (lf 8120967257)) (node (lf 210014909153342) (lf 1071972721602969648) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 1204363) (lf 3440961) (lf 104462731952136) (lf 1204363)) (node (lf 26940786663433) (lf 927848738507571264) (lf 1153019372147982372) (lf 26940786663433)) (node (lf 35738356228145) (lf 819741998700740638) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 9150539933640156676168) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793297612932) (lf 3375473) (lf 134149814779916) (lf 7379454317793297612932)) (node (lf 59926672416805) (lf 86871083188254) (lf 8707746001783609655338) (lf 59926672416805)) (node (lf 128107132035209) (lf 864783491727310888) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 1062972117002059788) (lf 16040943787) (lf 16040943787))) (node (node (lf 936845489248239752) (lf 10939924592) (lf 127553281785876) (lf 936845489248239752)) (node (lf 97318323159184) (lf 123154966773836) (lf 1062963868517138492) (lf 97318323159184)) (node (lf 123159329702032) (lf 9150485875051465343020) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007253) (lf 1004399484933111844) (lf 2007253) (lf 2007253))) (node (node (lf 1302683) (lf 94568939208748) (lf 12348522552) (lf 1302683)) (node (lf 12953526455) (lf 954846689523875864) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 1116992771199696950) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 950367285863284792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 8781388844198808289288) (lf 4630814725)) (node (lf 101716168335525) (lf 109962102440008) (lf 8707745998485074772004) (lf 101716168335525)) (node (lf 581699) (lf 8265006123018195828766) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1008922872280514644) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3473785) (lf 8707655913298387664908) (lf 13624500363)) (node (lf 130304007577765) (lf 94567664140332) (lf 1062946276330930224) (lf 130304007577765)) (node (lf 59928551710789) (lf 9150485872852442087464) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856929871) (lf 1004410478573158414) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295408787) (lf 89620398833688) (lf 127554355527716) (lf 14295408787)) (node (lf 16443138213) (lf 6715326495137909162008) (lf 8707908145663846449220) (lf 16443138213)) (node (lf 972894631594852500) (lf 864791188308672558) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13872496543863466164312) (lf 1004410480183771174) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551816850382935736334) (lf 107213927350316) (lf 2097212) (lf 10551816850382935736334)) (node (lf 136902151184537) (lf 9150485864056349065240) (lf 136902151184537) (lf 136902151184537)) (node (lf 1728667) (lf 927851479636181050) (lf 1728667) (lf 1728667)) (node (lf 3490073) (lf 129756532932668) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 8560117987306438590472) (lf 9597689991)) (node (lf 128104984289417) (lf 116559172206676) (lf 8560145025396877279270) (lf 128104984289417)) (node (lf 8412670170696942895236) (lf 8265096195010743402526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 950360685572194312) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 774698310208405636) (lf 107212585435160) (lf 8560226075896518934540) (lf 774698310208405636)) (node (lf 61026184060943) (lf 9664593966) (lf 8781695110963702595632) (lf 61026184060943)) (node (lf 12322785372643846045710) (lf 927836086473179180) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129856913489) (lf 1062972117538930708) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893319) (lf 107212987383838) (lf 17181229094) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 756688305382555672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 954868679756480558) (lf 1728711) (lf 1728711)) (node (lf 9187586568371679461560) (lf 1099000916034355242) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351717) (lf 13087146030) (lf 17181573200) (lf 1351717)) (node (lf 173727132655660) (lf 6346436652957855711262) (lf 173727132655660) (lf 173727132655660)) (node (lf 193520556769360) (lf 900825483691229248) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227943) (lf 1098994320709419076) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 7674476113383164837896) (lf 155655)) (node (lf 127005875298439) (lf 13086851130) (lf 8560054952304818077732) (lf 127005875298439)) (node (lf 4228309023) (lf 86865311285278) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1116998268758130752) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 3228009) (lf 639588116927201292) (lf 84122371432581)) (node (lf 26941055131685) (lf 83572548304920) (lf 882798990016872490) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 900812289283047464) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117020815994978472) (lf 950350790235832332) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 97316511015049) (lf 109960827043907) (lf 8707655914397899292686) (lf 97316511015049)) (node (lf 62126769446953) (lf 954868683783176256) (lf 8560226100085774745656) (lf 62126769446953)) (node (lf 62127843418185) (lf 1116987273641410604) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528306045013) (lf 15570985064) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 101715094446217) (lf 878307491728326696) (lf 129754184122416) (lf 101715094446217)) (node (lf 35737953558553) (lf 83570400280600) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901657) (lf 100063074795574) (lf 8120901657) (lf 8120901657)) (node (lf 17249018081) (lf 1004403883919212594) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3178821) (lf 129751499767816) (lf 1597587)) (node (lf 57727112241161) (lf 1008913531800387648) (lf 8560118002699601379364) (lf 57727112241161)) (node (lf 1441187619047702576) (lf 864777994169171998) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 1008919572671742028) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3506545) (lf 738667308729532428) (lf 1006739467)) (node (lf 33538124849165) (lf 819747500822282280) (lf 8781587021274110623786) (lf 33538124849165)) (node (lf 8560226109437932765320) (lf 92366493401128) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 140752454778892) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 136349106503747) (lf 7010555462912068419604) (lf 10134659219)) (node (lf 1466419) (lf 1008919575893114958) (lf 1062977062656868412) (lf 1466419)) (node (lf 1745107) (lf 94565516804140) (lf 1745107) (lf 1745107)) (node (lf 974963) (lf 122606552842276) (lf 974963) (lf 974963))) (node (node (lf 10671579275) (lf 864785690951942188) (lf 127555697705016) (lf 10671579275)) (node (lf 106115288719513) (lf 7379562404179991855128) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 9150539923744552026166) (lf 680011) (lf 680011)) (node (lf 3227913) (lf 1062965522885083192) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 7010510420318724866056) (lf 13221568645)) (node (lf 128104984289447) (lf 113262784528460) (lf 8781587017975575740452) (lf 128104984289447)) (node (lf 1663171) (lf 7600959365160463040542) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 1004379691844468744) (lf 7449927719) (lf 7449927719))) (node (node (lf 1207006482449645572) (lf 3219847) (lf 1153022669072302092) (lf 1207006482449645572)) (node (lf 1062946280693907620) (lf 927836090902626348) (lf 7674701315354766327856) (lf 1062946280693907620)) (node (lf 59928820162573) (lf 8265069178910537269288) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856700463) (lf 1071979316391034894) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10268876933) (lf 1008895936929988632) (lf 17181212708) (lf 10268876933)) (node (lf 16443187349) (lf 711652309108768792) (lf 8781695128555888640080) (lf 16443187349)) (node (lf 974937) (lf 1008906378532012078) (lf 974937) (lf 974937)) (node (lf 141303956300009) (lf 1098994318696153126) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 999903581552459926) (lf 10939220014) (lf 129755123646526) (lf 999903581552459926)) (node (lf 33539064487979) (lf 83570400526360) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126021966727823514) (lf 1117002666804314170) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3440927) (lf 134154579509308) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 1044909887320457224) (lf 10134610055)) (node (lf 8560081976655523119240) (lf 123158389456992) (lf 6789194546121779052586) (lf 8560081976655523119240)) (node (lf 6912860231) (lf 9150593953745941037086) (lf 6912860231) (lf 6912860231)) (node (lf 108807456308923179341512744) (lf 1004407179635572744) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365067) (lf 107213659177000) (lf 1153055654421626892) (lf 87420906365067)) (node (lf 34637770743823) (lf 100065222426678) (lf 1153052358302613552) (lf 34637770743823)) (node (lf 114912858300559) (lf 1116987273641312300) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695729) (lf 14966636582) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546503) (lf 107212987531294) (lf 11408998442) (lf 10671546503)) (node (lf 105015777091751) (lf 756688307798474776) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023647) (lf 1117002666804314158) (lf 2023647) (lf 2023647)) (node (lf 1007675) (lf 950360688256548912) (lf 1007675) (lf 1007675))) (node (node (lf 10773348921001831055364) (lf 107214597996598) (lf 17181769832) (lf 10773348921001831055364)) (node (lf 35738356244511) (lf 7600815249972386922526) (lf 35738356244511) (lf 35738356244511)) (node (lf 140752589668560) (lf 900825486107148352) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195179) (lf 1062972121565462608) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 8781289765007005958152) (lf 1138821)) (node (lf 8486322021408760414342) (lf 123158389325882) (lf 6789194542823244169252) (lf 8486322021408760414342)) (node (lf 12886466742) (lf 927828389891784734) (lf 12886466742) (lf 12886466742)) (node (lf 1990851) (lf 109958679593032) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 3178861) (lf 96766418878476) (lf 110511187370117)) (node (lf 33538124898341) (lf 86871082647582) (lf 1071950177185005610) (lf 33538124898341)) (node (lf 114912455614601) (lf 1116985074618056744) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 950360685840629772) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697043081) (lf 13087408204) (lf 1071934784022216718) (lf 114908697043081)) (node (lf 11216124835161333678124) (lf 109960827076680) (lf 1153049060304551992) (lf 11216124835161333678124)) (node (lf 123709085573321) (lf 7822284272944942678060) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712114419) (lf 15973736558) (lf 16712114419) (lf 16712114419))) (node (node (lf 972878684850667668) (lf 1008898686447255592) (lf 101167015591986) (lf 972878684850667668)) (node (lf 66524279136281) (lf 7822239225953552613400) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368537) (lf 8265006136212335362102) (lf 14564368537) (lf 14564368537)) (node (lf 141303889002688) (lf 1044951123972915250) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 6125057697579801018376) (lf 1409359877)) (node (lf 31338833158153) (lf 109962102145096) (lf 1044925280483246116) (lf 31338833158153)) (node (lf 141300197744825) (lf 954849988058759198) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 1117009263874179148) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033517067) (lf 3277173) (lf 747674507984289804) (lf 5033517067)) (node (lf 90673421238059478307602444) (lf 92368641032232) (lf 1153051258388316202) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 7822284270745919422504) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 1004396184921784334) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7748434236364146507923) (lf 89620398587928) (lf 91270471270436) (lf 7748434236364146507923)) (node (lf 11289920813158002606098) (lf 116557897138260) (lf 7674728344649111994430) (lf 11289920813158002606098)) (node (lf 1744981) (lf 9150512896649229615148) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 1062972118612672548) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261708) (lf 94568939356204) (lf 17181376568) (lf 1261708)) (node (lf 136901614297241) (lf 8265006119719660945432) (lf 136901614297241) (lf 136901614297241)) (node (lf 1007643) (lf 900825483422728250) (lf 1007643) (lf 1007643)) (node (lf 3195149) (lf 140751649833016) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 7231889363602151653384) (lf 11074183301)) (node (lf 101716705222821) (lf 13087146060) (lf 1153049058962374692) (lf 101716705222821)) (node (lf 46734412128261) (lf 9150485867354883948574) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 14161084424) (lf 15638257831) (lf 15638257831))) (node (node (lf 1207006484530044932) (lf 3408255) (lf 1062926485121630220) (lf 1207006484530044932)) (node (lf 26941189349415) (lf 1116987275252531244) (lf 1153025970023153712) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 9150539916047970631720) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040935654) (lf 1004399483859370004) (lf 16040935654) (lf 16040935654))) (node (node (lf 14295408773) (lf 1116999920173121560) (lf 101166210285606) (lf 14295408773)) (node (lf 134152768077972) (lf 711652311524687896) (lf 8781713156148537688168) (lf 134152768077972)) (node (lf 581655) (lf 113254932627502) (lf 581655) (lf 581655)) (node (lf 141303956283577) (lf 1004403883382341674) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 303139) (lf 10939367470) (lf 114362363281476) (lf 303139)) (node (lf 32439015923739) (lf 927825093638864920) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 136347495530554) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 1062972120357503038) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 8560145008904202862600) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 711652313672171544) (lf 8560081977201117233194) (lf 90067113590792198824411146)) (node (lf 13490512007) (lf 774711498777133096) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915977) (lf 1044957718224109576) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124972175) (lf 10939924526) (lf 97866064740366) (lf 113810124972175)) (node (lf 61027123585063) (lf 1116992772810670134) (lf 8707718984583891894322) (lf 61027123585063)) (node (lf 8191291231262545068174) (lf 819749695282135084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992432) (lf 14966718512) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 1008913529518686238) (lf 127554758180906) (lf 1253401)) (node (lf 135802102669479) (lf 7084324427007554584600) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 954876376337989678) (lf 2023575) (lf 2023575)) (node (lf 17249034477) (lf 1004407182319927344) (lf 17249034477) (lf 17249034477))) (node (node (lf 11611185285) (lf 927848737836482614) (lf 17181818990) (lf 11611185285)) (node (lf 4362592311) (lf 774706000413687838) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 1008911876090331200) (lf 876647) (lf 876647)) (node (lf 3391789) (lf 1071984269629177960) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 96766150443016) (lf 1138823)) (node (lf 31338833174565) (lf 900827140743299136) (lf 8560081973902582349860) (lf 31338833174565)) (node (lf 12819284126) (lf 1116979577059917854) (lf 12819284126) (lf 12819284126)) (node (lf 7315726437) (lf 927851481917931592) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261243017) (lf 3309933) (lf 114358605185036) (lf 110512261243017)) (node (lf 59927477723179) (lf 900806796556959774) (lf 8707718980185845383210) (lf 59927477723179)) (node (lf 119310502109321) (lf 7822239234749645635624) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 1004407179904008204) (lf 16846266603) (lf 16846266603))) (node (node (lf 936828446616682632) (lf 116561319952468) (lf 96766955749396) (lf 936828446616682632)) (node (lf 106114751766673) (lf 109960827371592) (lf 936856480001851452) (lf 106114751766673)) (node (lf 123159329751240) (lf 900814488574951468) (lf 123159329751240) (lf 123159329751240)) (node (lf 2040053) (lf 2097375) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 94568939110444) (lf 127555295051826) (lf 1269787)) (node (lf 66524279021593) (lf 864774695634288664) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 8265042165009354391606) (lf 16711885001) (lf 16711885001)) (node (lf 3285391) (lf 140751649783858) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 7010501413119470108680) (lf 2483134469)) (node (lf 57728186064937) (lf 954873083104755784) (lf 8560145024297365651492) (lf 57728186064937)) (node (lf 140750441922744) (lf 7379562407478526738462) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 954876378217087054) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3375481) (lf 7674611223571009454092) (lf 13624254603)) (node (lf 95119232770189) (lf 92368641327144) (lf 8707691961886615994416) (lf 95119232770189)) (node (lf 15772278987) (lf 7600959370658021179432) (lf 15772278987) (lf 15772278987)) (node (lf 15906676909) (lf 116008006680590) (lf 15906676909) (lf 15906676909))) (node (node (lf 1243039678253408260) (lf 107212584730648) (lf 11006345252) (lf 1243039678253408260)) (node (lf 1089971177395601554) (lf 136349106503792) (lf 8560226106682844512324) (lf 1089971177395601554)) (node (lf 102762089264516544363790356) (lf 1008900882047959084) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117028513516142774) (lf 1004399485067329574) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1288046537603203086) (lf 954870334929666092) (lf 15570108476) (lf 1288046537603203086)) (node (lf 12416524441) (lf 7600959361861928157208) (lf 12416524441) (lf 12416524441)) (node (lf 2056415) (lf 1008911876090232890) (lf 2056415) (lf 2056415)) (node (lf 3277077) (lf 116012436029500) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 8781415865796572561416) (lf 1006706695)) (node (lf 128105521160357) (lf 113262784806990) (lf 8560081975002093977638) (lf 128105521160357)) (node (lf 117111478853765) (lf 1116979577060163614) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 1004393985495842824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940485) (lf 3539327) (lf 8560145011103226118156) (lf 9731940485)) (node (lf 26941189316623) (lf 109960827043886) (lf 8707800048277673082928) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 94561892679724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877774) (lf 1004410478975811604) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3691192343) (lf 878296495940796446) (lf 127554489745446) (lf 3691192343)) (node (lf 34638441930803) (lf 6715371531134182948888) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827033) (lf 136347495383086) (lf 1827033) (lf 1827033)) (node (lf 141303956054201) (lf 1004417077522071594) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1351843) (lf 116561319460910) (lf 127557308317776) (lf 1351843)) (node (lf 35738222026797) (lf 9150539907251877609496) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585320401323098192) (lf 1117009263874179130) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309861) (lf 950373883738456132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 1153029265873731592) (lf 9740205152082650513412)) (node (lf 90068884532267569981440010) (lf 819738704729260056) (lf 1153018273038991402) (lf 90068884532267569981440010)) (node (lf 57729796874311) (lf 7600833269868454576168) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899561) (lf 1098994316682887176) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7600770206283894702214) (lf 100065222352950) (lf 127552879132686) (lf 7600770206283894702214)) (node (lf 35737416622125) (lf 113259361976378) (lf 1044936275599523896) (lf 35737416622125)) (node (lf 1712209) (lf 9150404810258172526636) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 1728572) (lf 1990771) (lf 1990771))) (node (node (lf 10330428896601853558792) (lf 1116999920575774750) (lf 17181261866) (lf 10330428896601853558792)) (node (lf 7010591510958326464662) (lf 8264916047727113371672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 116555749425198) (lf 5973385289) (lf 5973385289)) (node (lf 17181917420) (lf 1004417077924724784) (lf 17181917420) (lf 17181917420))) (node (node (lf 30239724216359) (lf 100066497790006) (lf 7010510435711887654948) (lf 30239724216359)) (node (lf 34638576148527) (lf 7379472335485979164702) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892581) (lf 8265069192104676802624) (lf 1892581) (lf 1892581)) (node (lf 3260721) (lf 140753059340392) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 76974940848136) (lf 90117)) (node (lf 88859811120685952352403462) (lf 109962102112314) (lf 7010528450110397169700) (lf 88859811120685952352403462)) (node (lf 4228341791) (lf 774706004842872862) (lf 4228341791) (lf 4228341791)) (node (lf 1925351) (lf 9150539929242110165056) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325703) (lf 3342691) (lf 8781713103371979554824) (lf 92919001325703)) (node (lf 1053936882281627786) (lf 927825095786348568) (lf 8707691958588081111082) (lf 1053936882281627786)) (node (lf 57729796874249) (lf 819747494782418984) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 14161117196) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724190736521) (lf 105564056191040) (lf 8781388847497343172622) (lf 79724190736521)) (node (lf 35737416605737) (lf 900825488254632000) (lf 8781505964177399201848) (lf 35737416605737)) (node (lf 62127843434569) (lf 954857684640153644) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224480056519836713138) (lf 14161576004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560971784) (lf 878301994170105896) (lf 107763951239216) (lf 10330573028832560971784)) (node (lf 9076653868811560468630) (lf 900803493190025240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 864791188308705334) (lf 6510288921) (lf 6510288921)) (node (lf 210014909087806) (lf 1071979318672736304) (lf 210014909087806) (lf 210014909087806)))) (node (node (node (lf 1335435) (lf 3506497) (lf 107761266884616) (lf 1335435)) (node (lf 57727649128487) (lf 954868685058244672) (lf 828752495416639524) (lf 57727649128487)) (node (lf 35738222010417) (lf 7822239229252087496734) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693637) (lf 1008916275210747976) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399558) (lf 3408241) (lf 17181016076) (lf 7379454317793767399558)) (node (lf 33538393350157) (lf 1116979578671136798) (lf 1153029268155433002) (lf 33538393350157)) (node (lf 128107668906121) (lf 900812289283145768) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250155) (lf 1071979316256817164) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 9664593987) (lf 129752305074196) (lf 3422724115)) (node (lf 105564995944592) (lf 9664593996) (lf 1071971067906097212) (lf 105564995944592)) (node (lf 1728595) (lf 927836086473424940) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1004400584444756004) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 107213926907948) (lf 104465953177656) (lf 1269907)) (node (lf 12416639145) (lf 1008889885857628184) (lf 12416639145) (lf 12416639145)) (node (lf 761931) (lf 927841586313281590) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 1004417078461595704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 6494001586253917896712) (lf 9463472261)) (node (lf 92919941079177) (lf 109964249923656) (lf 8781532974780047196196) (lf 92919941079177)) (node (lf 614467) (lf 864777997390446622) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 9150593983432754987092) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 8781442889593360089100) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 864785696119324716) (lf 1071953475719888944) (lf 130304007577741)) (node (lf 42336231399437) (lf 1008898681950797864) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 1004417075643023374) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268876933) (lf 107212584878104) (lf 129753378816036) (lf 10268876933)) (node (lf 16443138197) (lf 711652307900809240) (lf 1153049061109858372) (lf 16443138197)) (node (lf 1098997070630109332) (lf 900819985864507438) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13872496543863466033208) (lf 1004417077253636134) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014032031887) (lf 1116999921515298860) (lf 107764890763326) (lf 105014032031887)) (node (lf 9150449853405433495704) (lf 927825091357147160) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 2056395) (lf 954873077803057210) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 129757338239036) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 1153022668803866632) (lf 10134560903)) (node (lf 128105521160329) (lf 116561319690324) (lf 7674728331454972461094) (lf 128105521160329)) (node (lf 1026937276495052932) (lf 954849989938020382) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 1004403881100640264) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 86871082819614) (lf 8707800028486463782924) (lf 1171471)) (node (lf 34637770743847) (lf 136349106503726) (lf 1153049059767681072) (lf 34637770743847)) (node (lf 12322920481182758551566) (lf 954857684640055340) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856913457) (lf 140751649538068) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282175639) (lf 878307491057238046) (lf 96768432144426) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 7600815246673852039192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023635) (lf 105560632983598) (lf 2023635) (lf 2023635)) (node (lf 9445854497302006923448) (lf 140752455024682) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10773096719422698307588) (lf 136350381572142) (lf 129757942218856) (lf 10773096719422698307588)) (node (lf 1564735) (lf 756691601904173086) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 7600959383852160712768) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 1099000917779185732) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 6272532570977943535624) (lf 155659)) (node (lf 819747502366670982) (lf 113262784528442) (lf 8707628904894762926116) (lf 819747502366670982)) (node (lf 4228243487) (lf 864777994169073694) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 927851479636213832) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454789) (lf 3260777) (lf 90169349013516) (lf 92918464454789)) (node (lf 33538393350187) (lf 1116976280136253464) (lf 936842186350624810) (lf 33538393350187)) (node (lf 99135754527527676485861384) (lf 92364077383720) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 1004393985764278284) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059465) (lf 109964250185800) (lf 1153018271159943182) (lf 114908697059465)) (node (lf 11215908654132681343016) (lf 1008911879311720512) (lf 8707800052675719594040) (lf 11215908654132681343016)) (node (lf 62128917192781) (lf 7379562415175108132908) (lf 62128917192781) (lf 62128917192781)) (node (lf 1675405039932162148) (lf 15571083368) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 119307280490633) (lf 900812295390167080) (lf 130853695766576) (lf 119307280490633)) (node (lf 66524816023607) (lf 1116976278525034520) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272277) (lf 1116992771199549494) (lf 15101272277) (lf 15101272277)) (node (lf 17249018049) (lf 116010422599730) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 130851011411976) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 105564055928896) (lf 8781478931584518651940) (lf 31339370061861)) (node (lf 1441187619047669808) (lf 900806791725006878) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 113257214492748) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3178869) (lf 8707601870102859120652) (lf 2885787659)) (node (lf 59927477723173) (lf 92368640884776) (lf 1153035865225297962) (lf 59927477723173)) (node (lf 8560262138234951729288) (lf 1116985074618155048) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722712141) (lf 14966439950) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10403094675) (lf 136352529252472) (lf 7674638249566820237332) (lf 10403094675)) (node (lf 63225878470707) (lf 113259362254926) (lf 140753058463804) (lf 63225878470707)) (node (lf 1728707) (lf 1116987273641558060) (lf 1728707) (lf 1728707)) (node (lf 974951) (lf 1004407181514620964) (lf 974951) (lf 974951))) (node (node (lf 10403094669) (lf 878307491996762156) (lf 129754720993336) (lf 10403094669)) (node (lf 136902151184567) (lf 864774696439644184) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007699) (lf 1008906379606097974) (lf 1007699) (lf 1007699)) (node (lf 3293449) (lf 1062972119954849848) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 8560036922513145774088) (lf 10000375941)) (node (lf 101716168335497) (lf 116559171977292) (lf 1153035864822644772) (lf 101716168335497)) (node (lf 1613893) (lf 7822320294045380313118) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1004380791356112904) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 882782497342455820) (lf 9887797121270128132100)) (node (lf 1062946280693907596) (lf 954857688666898476) (lf 8707718983484380266544) (lf 1062946280693907596)) (node (lf 51132458639373) (lf 927833889731887144) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 140752454795278) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220741) (lf 1008913529116033048) (lf 93469628776486) (lf 1220741)) (node (lf 16443023509) (lf 7600770210677578252312) (lf 1153049061915164752) (lf 16443023509)) (node (lf 729111) (lf 100063074762798) (lf 729111) (lf 729111)) (node (lf 141303956299961) (lf 140751649685542) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 999903581552459918) (lf 13086703662) (lf 130854635290686) (lf 999903581552459918)) (node (lf 33539064487963) (lf 1116976278525280280) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510321749) (lf 116553870311482) (lf 6510321749) (lf 6510321749)) (node (lf 3473695) (lf 17181597756) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 1062924286098374664) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 1117015865977405536) (lf 792726996932493354) (lf 8560118009301034123400)) (node (lf 98531217785703672605851654) (lf 1116979577060458526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 950367282642059272) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113809185431691) (lf 94568939913260) (lf 90169483231246) (lf 113809185431691)) (node (lf 61027123585067) (lf 954863186225037366) (lf 1153022671622438962) (lf 61027123585067)) (node (lf 131405666967695) (lf 819749694074175532) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722499121) (lf 14161362986) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282224791) (lf 927848736225869854) (lf 104465013653546) (lf 12282224791)) (node (lf 105015777091735) (lf 9150341748868272947224) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826967) (lf 116553870311470) (lf 1826967) (lf 1826967)) (node (lf 2056435) (lf 1004403883784994864) (lf 2056435) (lf 2056435))) (node (node (lf 10773348923200854310916) (lf 864791194952532022) (lf 130857722298476) (lf 10773348923200854310916)) (node (lf 4362592315) (lf 8264898036627138740254) (lf 4362592315) (lf 4362592315)) (node (lf 843877) (lf 9150485886046581620800) (lf 843877) (lf 843877)) (node (lf 3244331) (lf 1071979320820219984) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 90169080578056) (lf 1204357)) (node (lf 1035927981061849222) (lf 13087146042) (lf 792723698397610020) (lf 1035927981061849222)) (node (lf 105565935550622) (lf 954849988058660894) (lf 105565935550622) (lf 105565935550622)) (node (lf 1597603) (lf 1117002666804346952) (lf 1597603) (lf 1597603))) (node (node (lf 92919001391241) (lf 3195245) (lf 101164465455116) (lf 92919001391241)) (node (lf 24741897609229) (lf 819742003264143390) (lf 140748897353770) (lf 24741897609229)) (node (lf 128106595147913) (lf 819747495050919976) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255266859) (lf 1004403881369075724) (lf 8255266859) (lf 8255266859))) (node (node (lf 114910844559501) (lf 113259361976387) (lf 8781713106670514438158) (lf 114910844559501)) (node (lf 11216124835161333661736) (lf 927851484065415240) (lf 882809985133166652) (lf 11216124835161333661736)) (node (lf 114912858284177) (lf 8265006130714777223212) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007283) (lf 16376389748) (lf 2007283) (lf 2007283))) (node (node (lf 7969822186296669536392) (lf 1008913530189774888) (lf 11945869362) (lf 7969822186296669536392)) (node (lf 35737953443865) (lf 8264961083723387158552) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 864791191529979958) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 1044957721042681906) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 6272631650169745866760) (lf 2483101701)) (node (lf 57728185999397) (lf 109964249628744) (lf 1062939679261163556) (lf 57728185999397)) (node (lf 141300197744817) (lf 1008893184392511518) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241445) (lf 123152819290188) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3309941) (lf 1153012773467504652) (lf 9597722763)) (node (lf 97318390292645) (lf 927833891879370792) (lf 828759092486406192) (lf 97318390292645)) (node (lf 5302231115) (lf 8265006128515753967656) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 950356287928270862) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1220629) (lf 107212584632344) (lf 93469494558756) (lf 1220629)) (node (lf 11289920815357025861650) (lf 1117009265485086804) (lf 8560172060188781084734) (lf 11289920815357025861650)) (node (lf 64327672045637) (lf 8265096202707324796972) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 1071979317867429924) (lf 16712130743) (lf 16712130743))) (node (node (lf 10335977612) (lf 107213927055404) (lf 12751192124) (lf 10335977612)) (node (lf 12953526441) (lf 864774698855563288) (lf 12953526441) (lf 12953526441)) (node (lf 12765696388744587329562) (lf 105558217064506) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3244301) (lf 122608297689148) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 7674611221371986198536) (lf 13221666949)) (node (lf 97318121808009) (lf 136352529055820) (lf 8781713118765142343716) (lf 97318121808009)) (node (lf 97926681079912863791333380) (lf 954849988058906654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 14966390792) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940491) (lf 3441023) (lf 1071933684510588940) (lf 9731940491)) (node (lf 34637904994347) (lf 100065222246446) (lf 7674728336952530599984) (lf 34637904994347)) (node (lf 100344827885064449117683724) (lf 1008898683024703528) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344877774) (lf 116008409333780) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1237015) (lf 756694358199435294) (lf 11140562982) (lf 1237015)) (node (lf 134152365310100) (lf 9150296712871999160344) (lf 1153052362060709992) (lf 134152365310100)) (node (lf 974871) (lf 116553870164014) (lf 974871) (lf 974871)) (node (lf 136905641238713) (lf 122606955495466) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 319523) (lf 13086851118) (lf 127556503011396) (lf 319523)) (node (lf 94905178124558541550665754) (lf 9150512885654113337368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 954876376337989690) (lf 1827023) (lf 1827023)) (node (lf 3195173) (lf 1071972722542493758) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 8781505937789120135176) (lf 7305658333200028598407)) (node (lf 90068884532267570048622626) (lf 756688309945958424) (lf 8707655929791062081578) (lf 90068884532267570048622626)) (node (lf 13893165191) (lf 7084324435803647606824) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915945) (lf 1062965519663857672) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113810124955787) (lf 9664225326) (lf 9529950222) (lf 113810124955787)) (node (lf 61026049777679) (lf 105562780467258) (lf 1153025970157371442) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 7600878308063751618604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510795824) (lf 14966734898) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13745439023113) (lf 89620801781790) (lf 129753781469226) (lf 13745439023113)) (node (lf 105015642841255) (lf 7379472332187444281368) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002143725928598) (lf 1008919572671741998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846332141) (lf 950367285326413872) (lf 16846332141) (lf 16846332141))) (node (node (lf 15369347237) (lf 954863187500105782) (lf 17181868148) (lf 15369347237)) (node (lf 35738356146207) (lf 6715389548831227346974) (lf 35738356146207) (lf 35738356146207)) (node (lf 942183) (lf 105560633081920) (lf 942183) (lf 942183)) (node (lf 3178801) (lf 1099005866588143720) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 97865662087176) (lf 1204359)) (node (lf 22542605918217) (lf 105564055633984) (lf 8707655926492527198244) (lf 22542605918217)) (node (lf 1581121) (lf 819741997492781086) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 9150512912042392404040) (lf 7852597349) (lf 7852597349))) (node (node (lf 6198790635083801870468) (lf 3342701) (lf 127552744914956) (lf 6198790635083801870468)) (node (lf 59926403964941) (lf 86871082893342) (lf 1153025969620500522) (lf 59926403964941)) (node (lf 128106595131529) (lf 8264961092519480180776) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1004410478438940684) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638247921714299016) (lf 123156242235488) (lf 9932603412) (lf 7674638247921714299016)) (node (lf 106114751733905) (lf 1117002668415320136) (lf 1044942872669356092) (lf 106114751733905)) (node (lf 114912791167120) (lf 7822320301741961707564) (lf 114912791167120) (lf 114912791167120)) (node (lf 16712114405) (lf 1004393987374891044) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080595987) (lf 107213926809644) (lf 129754318340146) (lf 2080595987)) (node (lf 11511056563710617518104) (lf 900803493190123544) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14564270233) (lf 900819988549009462) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 116010825252920) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 7231862342004387381256) (lf 4630618117)) (node (lf 57727649128457) (lf 954873085252239432) (lf 8707718976887310499876) (lf 57727649128457)) (node (lf 140750441922736) (lf 864777994974527518) (lf 140750441922736) (lf 140750441922736)) (node (lf 16443547845) (lf 9150539936938691559502) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403045515) (lf 3408249) (lf 8707628891700623392780) (lf 10403045515)) (node (lf 130303739125925) (lf 1116985076229275688) (lf 855780690384879664) (lf 130303739125925)) (node (lf 13893197963) (lf 7822320299542938452008) (lf 13893197963) (lf 13893197963)) (node (lf 130307833233580) (lf 122605076447246) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10268876947) (lf 864780748853870616) (lf 104464611000356) (lf 10268876947)) (node (lf 12416606373) (lf 6198817661073102192664) (lf 8707800059272789360708) (lf 12416606373)) (node (lf 102762974726248130400632852) (lf 9150593961442522431532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 1004403883113906214) (lf 2039929) (lf 2039929))) (node (node (lf 1288063580369010710) (lf 1008900885470511148) (lf 15838576700) (lf 1288063580369010710)) (node (lf 16711622825) (lf 7822320290746845429784) (lf 16711622825) (lf 16711622825)) (node (lf 1826971) (lf 105560632983610) (lf 1826971) (lf 1826971)) (node (lf 3293461) (lf 122609505796156) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 6789194527430081380360) (lf 2617319431)) (node (lf 128104447385737) (lf 1117005970372755534) (lf 1153018272770555942) (lf 128104447385737)) (node (lf 1026937276696404162) (lf 8265069173412979130398) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 1004396184519131144) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 10939293742) (lf 1153025967607234572) (lf 95117487743109)) (node (lf 61026184060967) (lf 9664299054) (lf 8781587024572645507120) (lf 61026184060967)) (node (lf 44535523106831) (lf 864785690750468140) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856946281) (lf 1044951121959649300) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 107212987285534) (lf 129753513033766) (lf 3691241495)) (node (lf 31339772796967) (lf 756688304174596120) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 900825483422728238) (lf 1777863) (lf 1777863)) (node (lf 136904835801273) (lf 1044957720505810986) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1368227) (lf 123156241842222) (lf 129756331606096) (lf 1368227)) (node (lf 1423172670715281452) (lf 1008889886931681304) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1585320401323098192) (lf 123152819290170) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326245) (lf 1044951125180874820) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 8707800026287440527368) (lf 79791760605869319544422404)) (node (lf 129204227498123) (lf 83572547862552) (lf 8707664936990316838954) (lf 129204227498123)) (node (lf 57729259986953) (lf 7822194198753371848744) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 1099000913752653832) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927820697673220230) (lf 107214598701110) (lf 130851414065166) (lf 927820697673220230)) (node (lf 62125695688749) (lf 116557896908858) (lf 140749836877880) (lf 62125695688749)) (node (lf 44535523156041) (lf 864785690750566444) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 1826876) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573011789929414664) (lf 774711505823563816) (lf 97868346441776) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 774702706307989528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1117009263874179118) (lf 8120901717) (lf 8120901717)) (node (lf 16779215084) (lf 1044957720908464176) (lf 16779215084) (lf 16779215084))) (node (node (lf 56628540153895) (lf 107214598438966) (lf 8560036937906308562980) (lf 56628540153895)) (node (lf 34638576148511) (lf 774706002426953758) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925349) (lf 927847083871420480) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 1071986468652433516) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 7010393326728413020168) (lf 155653)) (node (lf 100616656707719) (lf 109955995164730) (lf 7231889378995314442276) (lf 100616656707719)) (node (lf 34638307647519) (lf 9150359766565317345310) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990887) (lf 1008911877164236864) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 3178857) (lf 1153052355618258952) (lf 110511187370119)) (node (lf 128654337392778) (lf 954846693550620696) (lf 1153022671085568042) (lf 128654337392778)) (node (lf 99135754527527676485877828) (lf 92362869424168) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150634525732254580904) (lf 14966423564) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 97316511015053) (lf 105562780491840) (lf 747675607495917582) (lf 97316511015053)) (node (lf 62125695672361) (lf 105562780565568) (lf 1153025970560024632) (lf 62125695672361)) (node (lf 62128917192783) (lf 1008900880973905964) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 14161674320) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 107213658472488) (lf 114361021104176) (lf 84122774184073)) (node (lf 1515577) (lf 954846689523777560) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 900819985864540214) (lf 8120901705) (lf 8120901705)) (node (lf 210014640652350) (lf 1099000916437008432) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597579) (lf 3522881) (lf 114358336749576) (lf 1597579)) (node (lf 31338833174537) (lf 954870336271843392) (lf 7010591500505180471332) (lf 31338833174537)) (node (lf 11806208975238779568176) (lf 8264961087021922041886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 9150593976835685220424) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793767399556) (lf 3457393) (lf 6272631652368769122316) (lf 7379454317793767399556)) (node (lf 59927477755949) (lf 774711504548495400) (lf 8560226092389193351210) (lf 59927477755949)) (node (lf 8560262142083443769540) (lf 92364077482024) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 1099000914021089292) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422740499) (lf 13087408240) (lf 17181081620) (lf 3422740499)) (node (lf 105564995911824) (lf 136349106503756) (lf 1098992666072973372) (lf 105564995911824)) (node (lf 696403) (lf 954857684640301100) (lf 696403) (lf 696403)) (node (lf 991351) (lf 1004403882979688484) (lf 991351) (lf 991351))) (node (node (lf 1269899) (lf 864785690750451747) (lf 107764488110136) (lf 1269899)) (node (lf 12416639129) (lf 83570400378904) (lf 12416639129) (lf 12416639129)) (node (lf 1007709) (lf 8265096208204882935862) (lf 1007709) (lf 1007709)) (node (lf 3178761) (lf 1044951124375568440) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 6789149491433807593480) (lf 10000343173)) (node (lf 128104447402149) (lf 1117002669690388552) (lf 8560226089090658467876) (lf 128104447402149)) (node (lf 1614019) (lf 9150449838557864919070) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1117009263874408532) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3539321) (lf 1153018271025725452) (lf 1155085)) (node (lf 130303739076749) (lf 900814493138354220) (lf 140749300006960) (lf 130303739076749)) (node (lf 59928820162629) (lf 92366493548584) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211023) (lf 1044957718626762766) (lf 7584211023) (lf 7584211023))) (node (node (lf 1253525) (lf 927848735823216664) (lf 130852890460196) (lf 1253525)) (node (lf 12416491669) (lf 7084261376612771282968) (lf 1153052359644790852) (lf 12416491669)) (node (lf 1098995421161226388) (lf 927841584031383598) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496543862660726840) (lf 1044951123167608870) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 105014031999119) (lf 100066497314862) (lf 114361960628286) (lf 105014031999119)) (node (lf 34638710399027) (lf 954846689524023320) (lf 34638710399027) (lf 34638710399027)) (node (lf 1663131) (lf 1008916274136809530) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 130856044576828) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 882780298319200264) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 1117009268907638868) (lf 8560226090190170095654) (lf 6789194545579406164104)) (node (lf 1630279) (lf 9150539910550412492830) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 116007604027400) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43433863667727) (lf 107212988088350) (lf 8781713105571002810380) (lf 43433863667727)) (node (lf 25841409253391) (lf 100065222279222) (lf 8781713125362212110384) (lf 25841409253391)) (node (lf 12322920481182758518798) (lf 1008900880973807660) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856716849) (lf 14966620196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 900809546275553310) (lf 97867943788586) (lf 10671546515)) (node (lf 105015777091763) (lf 7822176175558769311768) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 1008916274136809518) (lf 1728663) (lf 1728663)) (node (lf 9445854496202495295672) (lf 950357389721616432) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10773348923201055662114) (lf 136352529055790) (lf 130857453863016) (lf 10773348923201055662114)) (node (lf 35738356244535) (lf 6715371534432717832222) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958062288) (lf 7822320312737077985344) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326247) (lf 140751649931332) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 639585917903945736) (lf 77978150488493595035746308)) (node (lf 1035927981128999074) (lf 116561319460922) (lf 8781415881189735350308) (lf 1035927981128999074)) (node (lf 106115691372703) (lf 900806791724908574) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925315) (lf 954873077803089992) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499205) (lf 3309929) (lf 91268860657676) (lf 110510650499205)) (node (lf 26941055131661) (lf 756691608480841758) (lf 1044928579018129450) (lf 26941055131661)) (node (lf 110514274869385) (lf 927833887449923624) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 1004396184787566604) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559503) (lf 10939924556) (lf 882783596854083598) (lf 114910844559503)) (node (lf 91882494649641645491191848) (lf 105562780860480) (lf 1153035866164822072) (lf 91882494649641645491191848)) (node (lf 62128917192777) (lf 864785691555921964) (lf 62128917192777) (lf 62128917192777)) (node (lf 1675403390463279188) (lf 15839420524) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 828746454143238280) (lf 900827139132686376) (lf 134152230699056) (lf 828746454143238280)) (node (lf 31339772715033) (lf 7084369463003828371480) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368585) (lf 864791189114060854) (lf 14564368585) (lf 14564368585)) (node (lf 17248821441) (lf 1004407182454145074) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3227973) (lf 134149546344456) (lf 1089541)) (node (lf 26940786647049) (lf 107215269527616) (lf 855774093315112996) (lf 26940786647049)) (node (lf 1441187618913452080) (lf 86866519343134) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906709733) (lf 1008922871206674508) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 3195253) (lf 8781388846397831544844) (lf 2885804043)) (node (lf 59926403915789) (lf 864783497096069160) (lf 8707908131370195288106) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 7379562412976084877352) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722662989) (lf 1004392886386851854) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12013707411) (lf 878288798956634136) (lf 855765297222090772) (lf 12013707411)) (node (lf 11289668611578869858322) (lf 1117005966950203470) (lf 1071986461069115452) (lf 11289668611578869858322)) (node (lf 1990867) (lf 8265069181109560524844) (lf 1990867) (lf 1990867)) (node (lf 974903) (lf 950373881590972452) (lf 974903) (lf 974903))) (node (node (lf 10335977612) (lf 900814494413422636) (lf 130854232637496) (lf 10335977612)) (node (lf 101717107875993) (lf 7600923333064909127704) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007691) (lf 9150593966940080570422) (lf 1007691) (lf 1007691)) (node (lf 3326217) (lf 1071979319209607224) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3440975) (lf 765686707470549000) (lf 11074117765)) (node (lf 128105521160359) (lf 116561319460940) (lf 8707908128071660404772) (lf 128105521160359)) (node (lf 46734412161093) (lf 8265042151815214858270) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 950340894362599432) (lf 16577798375) (lf 16577798375))) (node (node (lf 1207006484530044938) (lf 3359103) (lf 936825693676208140) (lf 1207006484530044938)) (node (lf 1062944631225090188) (lf 1008900884195442732) (lf 8781505959779352690736) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 8265096200508301541416) (lf 59928551661581) (lf 59928551661581)) (node (lf 110620845065368920025317422) (lf 950350790772703252) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408773) (lf 89620399128600) (lf 96768163708966) (lf 14295408773)) (node (lf 101167016476820) (lf 7822131139562495524888) (lf 8781713142954398154832) (lf 101167016476820)) (node (lf 974931) (lf 1116992771199516718) (lf 974931) (lf 974931)) (node (lf 136905775456441) (lf 140752454991910) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 999903581552427150) (lf 107215269134382) (lf 134153170223166) (lf 999903581552427150)) (node (lf 67624059232299) (lf 7822347312344609701912) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321741) (lf 123151745384506) (lf 6510321741) (lf 6510321741)) (node (lf 3490079) (lf 1004410481794383934) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 1071931485487333384) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 136350381572208) (lf 7231916403891613597738) (lf 8560118009301034107016)) (node (lf 13893181639) (lf 774711497971826728) (lf 13893181639) (lf 13893181639)) (node (lf 108807751488355205487591464) (lf 1004417075240370184) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 87420906365063) (lf 107213927612460) (lf 93468018163726) (lf 87420906365063)) (node (lf 61026049810447) (lf 1008906381753581622) (lf 855781789896507442) (lf 61026049810447)) (node (lf 131405532684431) (lf 7084369473998944649260) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129454063665) (lf 14966669354) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159239) (lf 954870333990141982) (lf 107763548586026) (lf 12282159239)) (node (lf 135802505339063) (lf 774702701878804504) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023623) (lf 123151745384494) (lf 2023623) (lf 2023623)) (node (lf 2056427) (lf 116010288382000) (lf 2056427) (lf 2056427))) (node (node (lf 11611218085) (lf 878307492667850806) (lf 134156257230956) (lf 11611218085)) (node (lf 35738356211759) (lf 756691606333358110) (lf 35738356211759) (lf 35738356211759)) (node (lf 876645) (lf 927847081589702720) (lf 876645) (lf 876645)) (node (lf 3260715) (lf 1062977069569114216) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3195197) (lf 91268592222216) (lf 1335429)) (node (lf 1384489) (lf 136352529055802) (lf 7010555471708161441828) (lf 1384489)) (node (lf 12886466718) (lf 1008893184392413214) (lf 12886466718) (lf 12886466718)) (node (lf 8929278100447367282850) (lf 7822347338732888768584) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187435657) (lf 3244397) (lf 9395732492) (lf 110511187435657)) (node (lf 59926403964965) (lf 86871082745886) (lf 7231979454286396899370) (lf 59926403964965)) (node (lf 128107132035269) (lf 7084369471799921393704) (lf 128107132035269) (lf 128107132035269)) (node (lf 7181262891) (lf 122604942229516) (lf 7181262891) (lf 7181262891))) (node (node (lf 114910844559497) (lf 113262785069134) (lf 91269397528596) (lf 114910844559497)) (node (lf 106114751766697) (lf 954873081829687368) (lf 1062953972912341052) (lf 106114751766697)) (node (lf 123709085573265) (lf 864785693971841068) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114405) (lf 2097235) (lf 16712114405) (lf 16712114405))) (node (node (lf 972878684850667656) (lf 107213658914856) (lf 104465550524466) (lf 972878684850667656)) (node (lf 66524816023593) (lf 819738702581776408) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711950553) (lf 9150449851752004452406) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 1062965522482430002) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 6493992579054663139336) (lf 4630585349)) (node (lf 57727112224777) (lf 927851485340483656) (lf 1071946878650122276) (lf 57727112224777)) (node (lf 141300197695665) (lf 86868935262238) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443613413) (lf 1117015860944044108) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403029131) (lf 3342709) (lf 6494019602851450667020) (lf 10403029131)) (node (lf 97318390292621) (lf 954855489643642920) (lf 7674674293757002055728) (lf 97318390292621)) (node (lf 7181279307) (lf 9150449844055423057960) (lf 7181279307) (lf 7181279307)) (node (lf 13429720636300764741676) (lf 1004399483456716814) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46730922074131) (lf 819744752580083736) (lf 96768029491236) (lf 46730922074131)) (node (lf 12282388627) (lf 123154966904928) (lf 8560226103384309628990) (lf 12282388627)) (node (lf 64327135043605) (lf 954857686519414828) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 1004396186532397094) (lf 16577880247) (lf 16577880247))) (node (node (lf 1212556) (lf 927836092177694764) (lf 13153894460) (lf 1212556)) (node (lf 12953526425) (lf 9150449835259330035736) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 927847081589604410) (lf 1827027) (lf 1827027)) (node (lf 3293453) (lf 116011630624828) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 8560054936911655288840) (lf 13221798021)) (node (lf 128104984289445) (lf 954876383787122766) (lf 1153051257985663012) (lf 128104984289445)) (node (lf 97926681115941660810297348) (lf 1008893184392658974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1004392885984198664) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 3473791) (lf 140746884087820) (lf 95117487743115)) (node (lf 26941189349391) (lf 9664151598) (lf 8707746005082144538672) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 9150593959243499175976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040935630) (lf 1004407180440879124) (lf 16040935630) (lf 16040935630))) (node (node (lf 2080579607) (lf 878294296917508126) (lf 104464745218086) (lf 2080579607)) (node (lf 134152767963284) (lf 6346436649659320827928) (lf 134152767963284) (lf 134152767963284)) (node (lf 12618104419557378146326) (lf 123151745237038) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 141303956185305) (lf 1004407181917274154) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 352291) (lf 113262784528430) (lf 130855037943876) (lf 352291)) (node (lf 94905178124558541550600218) (lf 8265096191712208519192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826975) (lf 1008922871206674490) (lf 1826975) (lf 1826975)) (node (lf 3227941) (lf 1071979319612260414) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3473761) (lf 8560172030501967134728) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 774702708455473176) (lf 8781442906086034505770) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 7379472340983537303592) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 1062972116733624328) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955783) (lf 13087408174) (lf 104463134605326) (lf 113810124955783)) (node (lf 61027123585039) (lf 109960827043898) (lf 1153035865762168882) (lf 61027123585039)) (node (lf 8781650092566125265038) (lf 8264961094718503436332) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488242360368) (lf 14161477688) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31337759301641) (lf 107212987826206) (lf 130853293113386) (lf 31337759301641)) (node (lf 105015642841239) (lf 774702703892070424) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 1117005965339246638) (lf 1777753) (lf 1777753)) (node (lf 17248985325) (lf 1004410480854859824) (lf 17248985325) (lf 17248985325))) (node (node (lf 8412490009117514285188) (lf 1008906383028650038) (lf 6494001601647080685604) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 774706001218994206) (lf 4362592303) (lf 4362592303)) (node (lf 942187) (lf 1116998268757835840) (lf 942187) (lf 942187)) (node (lf 3211569) (lf 1099005867393450088) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 101164197019656) (lf 1335431)) (node (lf 57727112241189) (lf 107215269232704) (lf 8781442902787499622436) (lf 57727112241189)) (node (lf 35738356260921) (lf 7084369466302363254814) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047258181) (lf 8265096218100487585864) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 129751768203276) (lf 7379382255801213173892)) (node (lf 33538393350181) (lf 954849992085504030) (lf 7674728333653995716650) (lf 33538393350181)) (node (lf 128107668971721) (lf 819747498674798632) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 1044957718492545036) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845489248256140) (lf 123154966773827) (lf 104463537258516) (lf 936845489248256140)) (node (lf 864788446778294416) (lf 113259361976396) (lf 1071964470836232252) (lf 864788446778294416)) (node (lf 123159329751184) (lf 8265042159511796252716) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443547861) (lf 1004396186398179364) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080595979) (lf 819749701120606252) (lf 130853829984306) (lf 2080595979)) (node (lf 11511308769138242404392) (lf 83567984459800) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16711884953) (lf 954863182198439990) (lf 16711884953) (lf 16711884953)) (node (lf 3318163) (lf 122607895019576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 8560027915313891016712) (lf 2483200005)) (node (lf 57728185999369) (lf 1008916278633300040) (lf 7674728330355460833316) (lf 57728185999369)) (node (lf 140750441873584) (lf 7600923336363444011038) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443547813) (lf 1008919573745631310) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3424633) (lf 1153014972490792972) (lf 11476787339)) (node (lf 130303739125901) (lf 94567664042028) (lf 936845484885508144) (lf 130303739125901)) (node (lf 1053955576127045770) (lf 8265042157312772997160) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 950363984509779982) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 878307490654584856) (lf 107763145932836) (lf 10268876947)) (node (lf 12416606357) (lf 6346391613663047041048) (lf 8781587035567761784900) (lf 12416606357)) (node (lf 134704470204565) (lf 1116987273641852972) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440393785) (lf 116009617293350) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1288063580369010702) (lf 1008913530458210348) (lf 15972810812) (lf 1288063580369010702)) (node (lf 16711622809) (lf 8265042148516679974936) (lf 16711622809) (lf 16711622809)) (node (lf 1728715) (lf 1116998268757737530) (lf 1728715) (lf 1728715)) (node (lf 3375385) (lf 127557509644348) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 8560081958509419560968) (lf 4764803079)) (node (lf 101716705222793) (lf 1008922875703066708) (lf 8560118003799113007142) (lf 101716705222793)) (node (lf 954873085387358340) (lf 927828392173748254) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642341) (lf 1004399483054063624) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11611021453) (lf 89620399390744) (lf 7674728317161321299980) (lf 11611021453)) (node (lf 34637904994319) (lf 116557896908846) (lf 1153035865627951152) (lf 34637904994319)) (node (lf 61028331806735) (lf 900814488306303020) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946257) (lf 1044957719029415956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893331) (lf 819744752982736926) (lf 130853024677926) (lf 10268893331)) (node (lf 34638441930791) (lf 7084306412609045069848) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 105558217064494) (lf 2023641) (lf 2023641)) (node (lf 9445854497302812360888) (lf 1062972119015325738) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1400995) (lf 123158389325870) (lf 130855843250256) (lf 1400995)) (node (lf 1423172670715281452) (lf 9150593950447406153752) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 193520556802136) (lf 1117015860944044090) (lf 193520556802136) (lf 193520556802136)) (node (lf 3162407) (lf 1062965523690389572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 84122371432583) (lf 3162467) (lf 8707908112678497615880) (lf 84122371432583)) (node (lf 94569476931722) (lf 864774701003046936) (lf 828755793951522858) (lf 94569476931722)) (node (lf 57729796874309) (lf 8264916056523206393896) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 140751649439752) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927828394321764490) (lf 10939924538) (lf 17181032462) (lf 927828394321764490)) (node (lf 35737416622121) (lf 123154966773818) (lf 7674701319752812838968) (lf 35737416622121)) (node (lf 53331750412365) (lf 900814488306401324) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 12751364158) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988180) (lf 878296496611885096) (lf 101166881374256) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 9150359763266782461976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 123152819290158) (lf 5973385241) (lf 5973385241)) (node (lf 17181868268) (lf 1062965522348212272) (lf 17181868268) (lf 17181868268))) (node (node (lf 88859811120685952419553314) (lf 1116999922186387510) (lf 6494019616045590200356) (lf 88859811120685952419553314)) (node (lf 4228341815) (lf 7600833264370896437278) (lf 4228341815) (lf 4228341815)) (node (lf 1990885) (lf 9150512907644345892928) (lf 1990885) (lf 1990885)) (node (lf 3195187) (lf 1099008066416705644) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 7231754255613330292744) (lf 90119)) (node (lf 127005875314855) (lf 109964249595962) (lf 7674611236765148987428) (lf 127005875314855)) (node (lf 4228309039) (lf 819741997224280094) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 9150593972437638709312) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111943) (lf 3211625) (lf 78074720927756) (lf 110512261111943)) (node (lf 1417261) (lf 1008889889079164952) (lf 855777391849996330) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 864783491727212584) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117020816129196200) (lf 1004392886252634124) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 114908697059469) (lf 107215269789760) (lf 765690006005432334) (lf 114908697059469)) (node (lf 62126769446957) (lf 927847086018904128) (lf 1153029269094957112) (lf 62126769446957)) (node (lf 53331750395977) (lf 94565516656684) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528306159701) (lf 14966980688) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 101715094462601) (lf 864783498371137576) (lf 127555160834096) (lf 101715094462601)) (node (lf 35737953558569) (lf 1008889885857529880) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973286937) (lf 1008906378532044854) (lf 5973286937) (lf 5973286937)) (node (lf 1720442135784570942) (lf 950360688390766642) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 1335443) (lf 3547567) (lf 127552476479496) (lf 1335443)) (node (lf 57728185999399) (lf 1008911880586788928) (lf 7231952429390097743908) (lf 57728185999399)) (node (lf 1441187619047702584) (lf 819742001116659742) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1117002666804641864) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3482023) (lf 6493992581253686394892) (lf 1138699)) (node (lf 59926672416781) (lf 92368640786472) (lf 8707800044979138199594) (lf 59926672416781)) (node (lf 7969930299079227113608) (lf 1008898681950650408) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 140751649472524) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422773267) (lf 136350381768824) (lf 7674611227969055965204) (lf 3422773267)) (node (lf 864788446778294416) (lf 954876380364570702) (lf 140751447654460) (lf 864788446778294416)) (node (lf 680003) (lf 1008900880974053420) (lf 680003) (lf 680003)) (node (lf 8121147447) (lf 116009483075620) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671579283) (lf 864785697394393132) (lf 114361557975096) (lf 10671579283)) (node (lf 16711622839) (lf 1116976278525132824) (lf 16711622839) (lf 16711622839)) (node (lf 761883) (lf 954863184077553718) (lf 761883) (lf 761883)) (node (lf 3211529) (lf 1044957721445335096) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 747672308961034248) (lf 11074084997)) (node (lf 97318121824393) (lf 1117002671837872200) (lf 8707800041680603316260) (lf 97318121824393)) (node (lf 1630403) (lf 900806791993557022) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1117015860944175200) (lf 7047274535) (lf 7047274535))) (node (node (lf 1206988890263601156) (lf 3187075) (lf 8560117989505461846028) (lf 1206988890263601156)) (node (lf 792728653582860428) (lf 94567664287788) (lf 7231979457584931782704) (lf 792728653582860428)) (node (lf 44535388872717) (lf 1116985074618302504) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 1062972117136277518) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295441557) (lf 954870333587488792) (lf 134151425392676) (lf 14295441557)) (node (lf 16443187365) (lf 7379409281792660979736) (lf 8707908152260916215888) (lf 16443187365)) (node (lf 729159) (lf 954863182198259758) (lf 729159) (lf 729159)) (node (lf 13872496542763149099064) (lf 1071979318001647654) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 999886538786652302) (lf 107214597963822) (lf 127556100358206) (lf 999886538786652302)) (node (lf 34638710399019) (lf 1008889885857775640) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056347) (lf 109958679560250) (lf 2056347) (lf 2056347)) (node (lf 3408159) (lf 130856849883196) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 936823494652952584) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 123156241973344) (lf 1153035864956862502) (lf 8560118009301034123428)) (node (lf 5302198343) (lf 1008893185466564638) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 122604673794056) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593105863866925062) (lf 92369916657704) (lf 1153051256375050252) (lf 9961593105863866925062)) (node (lf 61026049810471) (lf 864791193677463606) (lf 1153051258790969392) (lf 61026049810471)) (node (lf 12322920480632667160590) (lf 94565516558380) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129722695761) (lf 14161330214) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159251) (lf 900827138461597726) (lf 101166478721066) (lf 12282159251)) (node (lf 101717107957927) (lf 8264898033328603856920) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 109958679560238) (lf 1827015) (lf 1827015)) (node (lf 2056315) (lf 1004400585250062384) (lf 2056315) (lf 2056315))) (node (node (lf 88255274378863047984037892) (lf 100066497347638) (lf 134155988795496) (lf 88255274378863047984037892)) (node (lf 35738356244527) (lf 756691602709479454) (lf 35738356244527) (lf 35738356244527)) (node (lf 140752589668568) (lf 8265042170506912530496) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162411) (lf 1044957723055947856) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 7010402333927667777544) (lf 1106053)) (node (lf 1035920284480454790) (lf 123156241842234) (lf 1153014974101405732) (lf 1035920284480454790)) (node (lf 105565935550622) (lf 86866519244830) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925283) (lf 1008916274136842312) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325701) (lf 3342697) (lf 93467883945996) (lf 92919001325701)) (node (lf 59926672416811) (lf 774706006990356510) (lf 1062942977796046890) (lf 59926672416811)) (node (lf 128107132035271) (lf 1008898681950552104) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 1004399483322499084) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316510998665) (lf 9664299075) (lf 1044913185855340558) (lf 97316510998665)) (node (lf 11216124826914795126824) (lf 1116998270368809024) (lf 8707908139066776682552) (lf 11216124826914795126824)) (node (lf 12396716465226540220488) (lf 7600923344060025405484) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1675405039932047444) (lf 15839518828) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 972861642219094152) (lf 107213658619944) (lf 17181311024) (lf 972861642219094152)) (node (lf 66524279136297) (lf 7379517368183718068248) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885013) (lf 7822284278442500816950) (lf 16711885013) (lf 16711885013)) (node (lf 141303956119745) (lf 1004410480989077554) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 872488965) (lf 3260741) (lf 17180983304) (lf 872488965)) (node (lf 57727649128485) (lf 1116999922857476160) (lf 936838887815741476) (lf 57727649128485)) (node (lf 106115691389105) (lf 927828389891883038) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 116555749425228) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885902347) (lf 3228021) (lf 1153011673955860492) (lf 2885902347)) (node (lf 59927477723149) (lf 900812294115098664) (lf 8781713122063677227050) (lf 59927477723149)) (node (lf 8560262142083443753096) (lf 864783492532666408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 1004393985898496014) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 774708756306296856) (lf 936830091722719252) (lf 12013723795)) (node (lf 11289920815357227327522) (lf 1008922874427998292) (lf 140753326932028) (lf 11289920815357227327522)) (node (lf 1728659) (lf 927836088755142700) (lf 1728659) (lf 1728659)) (node (lf 16712130803) (lf 1044957720103157796) (lf 16712130803) (lf 16712130803))) (node (node (lf 1261716) (lf 900827139401121836) (lf 134152767569976) (lf 1261716)) (node (lf 136901614297257) (lf 7822284261949826400280) (lf 136901614297257) (lf 136901614297257)) (node (lf 614427) (lf 1116992771199991862) (lf 614427) (lf 614427)) (node (lf 3178765) (lf 1098994319904112696) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 7010528434717234380808) (lf 13221601413)) (node (lf 128104447402121) (lf 123158389325900) (lf 8781695104366632828964) (lf 128104447402121)) (node (lf 55531042086981) (lf 900806794409476126) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 1004384089891045384) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 1044912086343712780) (lf 9887797121270128132100)) (node (lf 1062946280693858444) (lf 94567664582700) (lf 9002866888664269963312) (lf 1062946280693858444)) (node (lf 100344827939109294114947140) (lf 954855487496159272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877774) (lf 1004396185324437524) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1745045) (lf 107212585173016) (lf 97867675353126) (lf 1745045)) (node (lf 134152768077988) (lf 8264852997332330070040) (lf 1153051260938453072) (lf 134152768077988)) (node (lf 974919) (lf 105557411708974) (lf 974919) (lf 974919)) (node (lf 141303956283625) (lf 1004399485335765034) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1335331) (lf 109964249595950) (lf 17181425726) (lf 1335331)) (node (lf 34638576115755) (lf 8265069170114444247064) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 7516815418) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 1044957721847988286) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 7231979435594699227144) (lf 11208417415)) (node (lf 32438747504683) (lf 136352529055856) (lf 7674638261661448142890) (lf 32438747504683)) (node (lf 15503794375) (lf 6715389554328785485864) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205353373736) (lf 1044951121154342920) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113809185431687) (lf 9664053283) (lf 96766553096206) (lf 113809185431687)) (node (lf 34637770711055) (lf 100065222721590) (lf 1062947375842558002) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 7379517379178834346028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992464) (lf 14161412144) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6715326495144419672198) (lf 1008895937332641822) (lf 114360618450986) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 774702702684110872) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 136347495530542) (lf 1630359) (lf 1630359)) (node (lf 17249034485) (lf 122607358148656) (lf 17249034485) (lf 17249034485))) (node (node (lf 15369314469) (lf 107214598144054) (lf 17181802604) (lf 15369314469)) (node (lf 35738356211743) (lf 9150341752166807830558) (lf 35738356211743) (lf 35738356211743)) (node (lf 942181) (lf 954868679756578880) (lf 942181) (lf 942181)) (node (lf 3309867) (lf 1062977070374420584) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 93467615510536) (lf 1597573)) (node (lf 26940786663461) (lf 900825489529700416) (lf 7674638258362913259556) (lf 26940786663461)) (node (lf 105565935550622) (lf 86868935163934) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 8265069196502723313736) (lf 1876069) (lf 1876069))) (node (node (lf 110512261177481) (lf 3260781) (lf 104463000387596) (lf 110512261177481)) (node (lf 33538124898317) (lf 864777999537930270) (lf 8560145027595900534826) (lf 33538124898317)) (node (lf 114912455598217) (lf 819747496258879528) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 950363984375562252) (lf 16040960235) (lf 16040960235))) (node (node (lf 792713258540826760) (lf 116559172468820) (lf 93468420816916) (lf 792713258540826760)) (node (lf 97318390276241) (lf 1008916277358231624) (lf 1098982770468175932) (lf 97318390276241)) (node (lf 123709085524113) (lf 9150449846254446313516) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712114389) (lf 2097363) (lf 16712114389) (lf 16712114389))) (node (node (lf 972878684850651272) (lf 1116985077504344104) (lf 114361155321906) (lf 972878684850651272)) (node (lf 66524816023577) (lf 9150404799263056248856) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272217) (lf 7822320307239519846454) (lf 15101272217) (lf 15101272217)) (node (lf 3252619) (lf 1098994319501459506) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 738665109706276872) (lf 1409392645)) (node (lf 31339370061833) (lf 927851487487967304) (lf 140748494700580) (lf 31339370061833)) (node (lf 106115624272048) (lf 1116979577060016158) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 136347495825484) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3252619) (lf 765688906493804556) (lf 11476770955)) (node (lf 130304007577771) (lf 1008898685172187176) (lf 8560118009296671146032) (lf 130304007577771)) (node (lf 5167996939) (lf 900812289551695912) (lf 5167996939) (lf 5167996939)) (node (lf 15906726061) (lf 1004403881503293454) (lf 15906726061) (lf 15906726061))) (node (node (lf 1243039678052057092) (lf 89620398686232) (lf 101166076067876) (lf 1243039678052057092)) (node (lf 16308953267) (lf 1117015862554853472) (lf 1153052359242137662) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 9150539918246993887276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 950356289538883622) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 927848737165393964) (lf 13959299132) (lf 1302559)) (node (lf 16711688377) (lf 900803493458673688) (lf 16711688377) (lf 16711688377)) (node (lf 1827019) (lf 954868679756480570) (lf 1827019) (lf 1827019)) (node (lf 3293455) (lf 122608700391484) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3391829) (lf 8707628889501600137224) (lf 1105927)) (node (lf 101716168319113) (lf 1008919579315667022) (lf 6789194543922755797030) (lf 101716168319113)) (node (lf 97926681115943859833552900) (lf 86868935409694) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 950350789967396872) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 3506559) (lf 7231979437793722482700) (lf 11610988683)) (node (lf 61026184060971) (lf 105562780467246) (lf 8560226095687728234544) (lf 61026184060971)) (node (lf 100344827939107644646129676) (lf 819749693805674540) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040902862) (lf 950367283447365652) (lf 16040902862) (lf 16040902862))) (node (node (lf 1677910023) (lf 774708756708950046) (lf 114360350015526) (lf 1677910023)) (node (lf 1499191) (lf 756688303369289752) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 7516667950) (lf 1777875) (lf 1777875)) (node (lf 141303956185273) (lf 1004410480452206634) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 417827) (lf 116559171977262) (lf 17181474884) (lf 417827)) (node (lf 94905178124557991190806554) (lf 954846691403137048) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 116555749425210) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 1099000917376532542) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 8707745983091911983112) (lf 40134926082057)) (node (lf 90068884532266470469812234) (lf 83572547764248) (lf 9002803834970951778346) (lf 90068884532266470469812234)) (node (lf 40136939708425) (lf 774711499985092648) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 1071979315988381704) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 711647915559436422) (lf 100066498052150) (lf 114358739402766) (lf 711647915559436422)) (node (lf 1450033) (lf 9664299066) (lf 855785088431390776) (lf 1450033)) (node (lf 8781650092016033906830) (lf 819749697698054188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312604388730732592) (lf 14966784056) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 31337759285257) (lf 1116982328389730334) (lf 134151828045866) (lf 31337759285257)) (node (lf 135802505322675) (lf 7600833261072361553944) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 1008922871206674478) (lf 6510288981) (lf 6510288981)) (node (lf 17181917428) (lf 950373882396278832) (lf 17181917428) (lf 17181917428))) (node (node (lf 1368103) (lf 1008913531129298998) (lf 6789149506826970382372) (lf 1368103)) (node (lf 4362592287) (lf 7084324430306089467934) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 7822347334334842257472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 140753058463827) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 9127297032) (lf 1597575)) (node (lf 31339370061863) (lf 927847081589604387) (lf 1153018272636338212) (lf 31339370061863)) (node (lf 35738356260913) (lf 7379517371482252951582) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258149) (lf 954873079682203720) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454313395251101828) (lf 3342703) (lf 130851279847436) (lf 7379454313395251101828)) (node (lf 26941055082509) (lf 1008893187614048286) (lf 8560172049193664806954) (lf 26941055082509)) (node (lf 119311039013001) (lf 9150404808059149271080) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 1062965519932293132) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845489248256136) (lf 123158389719136) (lf 114359142055956) (lf 936845489248256136)) (node (lf 105564995944616) (lf 116557896908876) (lf 1044949469739221052) (lf 105564995944616)) (node (lf 1008921229322158224) (lf 900814490990870572) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007269) (lf 950356289404665892) (lf 2007269) (lf 2007269))) (node (node (lf 3959676955) (lf 878301994438541356) (lf 17181327410) (lf 3959676955)) (node (lf 11511308769138242289688) (lf 927825091356999704) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 9150593986187708924056) (lf 100063074943030) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3350935) (lf 1004407182856798264) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3490121) (lf 8707601867903835865096) (lf 4630683653)) (node (lf 97318121824421) (lf 1008916280780783688) (lf 8560172045895129923620) (lf 97318121824421)) (node (lf 565315) (lf 7822284265248361283614) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 9150593980134220103758) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 3449251) (lf 792710504258076684) (lf 11476885643)) (node (lf 97318390243469) (lf 819749699845537836) (lf 1044931877553012784) (lf 97318390243469)) (node (lf 44535388921925) (lf 900812291967615016) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211051) (lf 1004407180038225934) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220755) (lf 900809545872900120) (lf 114360215797796) (lf 1220755)) (node (lf 12013838485) (lf 711652307095502872) (lf 1153035866970128452) (lf 12013838485)) (node (lf 1098997070630109380) (lf 100059450884142) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528306077753) (lf 1004407181648838694) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1288063580368977934) (lf 94568939651116) (lf 16375513148) (lf 1288063580368977934)) (node (lf 106115288604825) (lf 900803495874592792) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056403) (lf 109956263641146) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 127558314950716) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 8781442887394336833544) (lf 2617368583)) (node (lf 128105521225897) (lf 1008922877850550356) (lf 882796790993616934) (lf 128105521225897)) (node (lf 1026930679425286276) (lf 9150512888952648220702) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 1004400582565707784) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11610988677) (lf 83572547936280) (lf 8707745985290935238668) (lf 11610988677)) (node (lf 61027123601455) (lf 123154966773806) (lf 8707908134668730171440) (lf 61027123601455)) (node (lf 12322920481182758551622) (lf 94563100639276) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856946225) (lf 1062965520469164052) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671562903) (lf 878301993499017246) (lf 134151559610406) (lf 10671562903)) (node (lf 34638307680295) (lf 7379454317788934766616) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 927847081589604398) (lf 1777815) (lf 1777815)) (node (lf 9445854497302812229816) (lf 1071979318270083114) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1466531) (lf 10939662382) (lf 134154378182736) (lf 1466531)) (node (lf 173726931304492) (lf 1116976278525575192) (lf 173726931304492) (lf 173726931304492)) (node (lf 193520556802128) (lf 136347495825466) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211559) (lf 1062972120760156228) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92918464454791) (lf 3228003) (lf 8781695088973470040072) (lf 92918464454791)) (node (lf 128654404575394) (lf 900803498022076440) (lf 7010591503803715354666) (lf 128654404575394)) (node (lf 44535120437257) (lf 774711502401011752) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 1004380791624548364) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 927828394321764486) (lf 9664225338) (lf 6789140487533087719438) (lf 927828394321764486)) (node (lf 62125695688745) (lf 9664593978) (lf 8560145035292481929272) (lf 62125695688745)) (node (lf 62127843434573) (lf 94563100737580) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880243) (lf 14161526846) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252196339615170568) (lf 92369915854888) (lf 11811651632) (lf 84628054252196339615170568)) (node (lf 9076626847213796245654) (lf 819738698689396760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1117015860944044078) (lf 6510288969) (lf 6510288969)) (node (lf 210014909153390) (lf 1062972119417978928) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 88859811084653856798556166) (lf 107215269134394) (lf 6789167521225479897124) (lf 88859811084653856798556166)) (node (lf 34638576082975) (lf 7822194193255813709854) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876163) (lf 8265096213702441074752) (lf 1876163) (lf 1876163)) (node (lf 3227955) (lf 140753462091886) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p32839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d6ca399482a93f0e9ca4f54a18b2a179aa4fcc73292e2f84a4ec3f70826473aa4bd42b292e526e3c48c7ca88f0fc4a239456a85b50b4466549798e60ef4a4b8b54a9331c2c40b88af916e22baa4bc1a1070a31c43b49493292b0e9c63754938b060564a2b88cd119e5182a15d42b18e552460788aa4a8e3067c2ed886f119e05541ff9470a8e751cc3e25373a6e606eaa47c4eb0da551763e6945d0851523607884f0a91714a42a15483a6be177463d85750b0614a4a41548982b65102a43d1a30846460229fc5290a7d521643c8876a85731fc20d942b18d9520e5aa9481828e150aa3fc3a70ebd4dce9b9817c814b0554a2040a38146003c052547d8a961772a3dc301085551e62ce8190a8ef1b1c3c15475832a02cc030813aa8e7233c43754718f8a06eaa37c5d5081a05ac0e4546d8ed2100c0cf946b8bba21bc46794698f8a2334a1b54678b3a1c52a32c02b0d1305a43445463835203a40e354618f7a51540be4809904e2022a2fc87728bb21e4411478f8ba216543c7545b90de516646788cca8af1cb41f88780a8ab04cc0d7545390de4d7aa28c145035d1d4621d8751086d513e0a381aea89b1cb42048780a897160c2ee54498f02511e46688cf103e109aa22c8710bb904ee0a1813b005550ce2e89432a88717442f3544187d2067c0dd478f8f1e179aa1fc48b10af215ca1ec8cb107150ee29285770a7650e6337935ea86f4dec0dd54338b2a50ca38ac16303211c4638887150c2950d643c87cca8671e242f3543190ee21e4461542f8f8a50b6467881ea8570c7c180918ea75317449d45429835207220f3c04103cd509e2c68540a84b0e5c2c481808fbb02dc9d5465780f21f7446387a48cab195c32a8572a8471a8436848b583b6195c45a54218c1e180c032820e8f83230c43c87c0a83f18b4340541d8c5e1a02a0dc62d0d755066025802a85071a7405b82bd05054f4e9e987d283fb0d7432481fca82f194c36853e9817e17223ead3e90fa950562cc8572a8271a7413f541183be0dcc32882490419503e34b82cca81b1a4417680ad04e9502e328824927a9206644e8818a813192c3685407815a0b9413a54058e66500e2cc867d0ec107f60e8821905e207f2a00c0bd05014ffe3fe87d0906321b441853fda79e1f420f5c1d103d54fee323866aa7f30ad405b827ca7ef0ad414153ef8db64fba9fac47100554fce21f853508a94d5e3489356a7e3074431481e4a7df1a3435853878152031a1edc7d5116e205c1ed48b580e208423cfc053270d1d963cf88b48ebb1d742ae8764911322dc44447e788460c323d8c8c90f611e4e3f3879310260f829f6c60b0da10b7616e830aa7d7074c1ad832e8f2b1e5400653e9916e205a44ac8b711291fee45688c9110d115e21f86270a6a115a3e1c8c70ff51e8e3d187c2a7cf1c3409b879d11654f963ff88b70fd54f8e01b80c688c711142314799912e1e6440c83e0a7c3192c34153df8c961a029eec43f08ae4f6e38693d9905e22c644e88b0a7af4f4c44953d580d6083a9e9c8c90fe94f46105820d0032180c142489b8f3e226a9e7c8c70fb91f86325874f0d011e5e3cb87e0910717dc3cf8882a79b1a3c13953cb8d321a6c2e453c98fba231c3f953c78c2a00ac104861500561cdc9e2c16d07011fa63ef88c90fd14ef611f81d9278a07d42fc85fb27794f160078011041e180c14053c38d3a0a029e0c7fd0f5d4efe22280550c7e117a3ddc44500aa18fc230479d8f3a1eea3fec8c70fcd12be3ef88c90ff900260eb822706b612bc0048330a77b083c00c8280a7774e040d9489991321ed643687b4a77316342a140cf819e1f9a9dbc7b3276b22dc41640cf8f26033a9d9c1d900aa18fc0fa53b1912a4ebe45b87d4a75b1a940608282819f1ebc067487f8f2e21fc2fb53ab8d420a029d4c58b0bc94e9e0ea805f05ca07fa07fc8cf0f8903f607e801901fd4e869d393a10a1213ec59553a7a7422c6427f8b12a74b0e541c5839716b12e361c7839917194e8e2848661268d4e8658e8b230a062c429cfc05b0c8e07fa9cecc810cca34829cdc26b04ca18cc33f507383e2052c1aa50598ab2155c0d2901181821722807c0bd0d3a0a12805d00f201640441749058a0170bd4175900aa01f413c80782ed20e54e6634b86d8a72f1c943a29395885622f445f8820907b229c41e53938ba2164c28b85e48d1303b49c646878d1217e434353918ba214a42c58572a71f088c10b903ca71b06840e353798ba64de27bac6a10da53dce7ba8f730ae53a5e74b8e990ae54e2e3518280a61f4e2c37686eb261d4e2e95b86e725714e260d4802a895f191c10044a9895e156c2545387888a14f431d8462a70b111431f814f08c54e0e2cd8192a703068c0d2802aa6ff166c0ca466f90e219b646588568bd719bc2f5866ca6fb12cc2684851897613da3d0c8d709be1e84428537b8aa61e029bcc46d09e94dde23685d10a2213c29bad04320b6089c82e46d78d420a1236ac6d70c061b529b9c7c5119e1ef29b8c3b10b3a06529b7c19f0ed206f49b6c781032f1f3443c88d6831b065c2af818ca6d7180c2fc936981ba1aea9b3c6b70d7218529b2c58907221d0a9b1c3ef26b54d861dc8192a6bf15dc2e585dca6bb06840e4535b82b606ea9acc5830bb102e605a80b90b914d5e0ea82eb078e09ca9aac1d103cd) (ReplayFast.packedGroup 6 0x11b4289948caa2f0e3ca8ac7270e8954062c89500906f212441b45398a4a14e2a44d4891179544e3c0840119b55446215881f10421f1646788bf0f8a22f40dd950f8aa61d12a86c3950855542e33186671a3d54262269342aa0f1f1446788b90e8953762c794dcaa0b07641a75503889a1212a60c50b1a1951961a794c106a125ee1fb8725072a05542c4946512f51e6e4028362801b0034436879aaa031c84a3453ab83ba4eaaa7fc15502f953f610b917ca9f710249ad54f999b610149ad54c58ade063a460c7450d8a531446054f78d0e47a2424c8cf10914f0e39294f6830707749e141798306152c0bc536d880e4db2a7bc6c70dea1e14a7ad459114153762948542885b21ec412842ca98b1bd4452c8a71149530e38f877aa92f0bf41fa842a8a871c5c2a15481903e10aaa34c52929014dd692c823d26e95196467881f11721ef4215874504760602a17c82508554db60fc836299030fa40aa8427285e510263ec40318f10dee2c4837a98ef53843a14c71827e052c0154be182a2525a5aac52929b925ee3e288cd0376209e2d887808f9b0e8421c44ed98e225ec413946f17c231dc2e894cb0f1a165c5aa815509da100c8e744ed92f6209ca378be1033e13b464083e303761f34392876910f2235c3c0437b82fa1f043a1437986f215c41bd4c7ba9861d0263bc97b104e51bc5f08c71033e13b46408c7716aa055439284030ed231e69b681ba98ef25ec413946f17c231c40cf8c7d09da32042c083a908061da4a3585cb18f631d60a381630b220642639c76928d12a96390854292fb198437a497ba9ea2d542768c810b1225ec5f0815518e60e5c63894410f8a233c3de817d02660fa4a62897d18f2164c2c58c7518f62a940da80d918ee11742268415238531e6a62897b17c231e4552497ba98a1744413897b12fa06840b5938d035e06c4552813f029602cca3254f18b2e52f2a62cc7d09da3204639858129e253145f054f5904e25ec4be83a5028a51440c681a50346533455254bd82c60e94a5e54f1904e17540d0816b26ba31c4a7888cd119e21bc9af8c7b029e06ba63fc1bb285e10aa63cc5d118e6179463f83f709da320439284f92726145463a8c7718f2119c25986c50f421e12a79d42d085153c62768c8107c653be39287690f0153b63928742a9d702549bf54e18cda22eaa66c08900fa00aaa5ac5d50342071c34480e9021604ec0c753b98a524ee2407c8cb101d51d6292844d0a6d31be467880298db06842ea815f0b2e4d749c685e7086206c4a3a81ae904f209c6378c7d0f1a31b2637c4ed1902160463794cd17c2056c20494b5035e04cca288b55072205f4a7087bca96b31bc204819926b631c43e68769296953a61a481aea99b13b4640858118de25ec4be85d50342536c0d881af16aa012c0998159072205f43de87bf119e22fc4668873299a4d7c1f18c7b26ba072c0a08169016600aaa73c145076a534c0c6810f036931b663784ed1902174441394cb0b2e2d541c8859318ea17a43938c6d15495396a2c88b890bb233c42e8554a9c7517c21554e1919e1f14466935b29bf16c4a2654dd828e16442a15489917e5222a56c6e30e89522643985dc904f31cc4138be118de5224638482798e6536c5aa8c6f09da32041c5858902b2068439383f128c2233c46694ac904b209c41254db83425142a6cc8d5109f229c4274c6d89da32042c284f90a2a31fc63c8c770cc2119c25987451172233c42484df0d9231b2a6bc7210eed53561da818ca9a70ed421e54d18e4e1da41fe8781299f516c2ee54cd89da320439394ada95a1e02a65c78d0bcd53262c2942b8cc21d12276c4ed18fa1e24a1544eda8561e2c2765483881651daa34c403033e51a2a37c1a128dd17662bf850d0bb113b6a418b550b0613b45f08c73298b0fdca628c70a98f02e401554c58ed2067ca3585cd18ed525636a8f10a90713b45f08c7307ee520c6379495028a519aa49c04500fa4e0409d949181a606c2276c5d5292605ac9c6935d07c631c4636876909da163c63d935f10de233c46687830d96524463c44ed8baa524c0b5938d0e6631b46398c7f063e1b1c1808eef231615cc27686d4a92706846398c6f28da2d541c49493295b1da4638546d8baa057c208935ca85750ac3c78c7d292a1c64a628be1295a31bc399875f0aea163c63d85cb28da31c2a56d4c517c250ac3c794ad18f95316552942b0f1e31f4a628b550b060684a378c6f0e5a1754a4a8719298e1d7c2af858f0b324e349ae8c7b18ea31c407883e30b961da463c87810a0252baa63d42b03421754a4a8571271a10f408281b0a98b52542ce815f297952862e894a0a987153c24454c1829607d2a5fc59d0ebe15c4a5ec145032152ee399875ea97315440bd54b7889a4742a5ac87911ae5132a3ec81f1046233c43c87c510ee51f40dd54b3a896055443d81bb0f9f209c3e754b182160652a57d45b0bb152b62049482a92b0edca4a54ab8b8e1dda402c8bf100952960be94a390e6527e45f87bea9371cc43978614a9071c64a51944d119a235c467887910de1f34a4185a726b552263b49489032e5132a4bc14100555256639949717c2527ca4d8385077a2d54a529494a953207c41188cf10f21f1443b81bb294f169c2ee54a587ee528ca26949311ae066443c87cd26b5528e38c85b10b4a)) (q (ReplayFast.packedGroup 6 0x51542e68d0caabb187c9aa545599b62dc2a03cd13280e2fdc0d094552aaf172c5b885830bce469c2ed8873293e05f40ac83a319d953e62ed866f0a75501e68985cb0a621494a8c8d1716e2160c2f38155234e176ca7c886f10e605f407f83a319da1c9caab885f01b201746869407089a11d422e91d0aab7194c10955598776179aa8cc5e70776469a3cac7950a8900360068866a78b18c422f46c1840a4f12355d5190e8111a623485f70d561b043774cdb9192336aaabc13302aa06cc0cc81bb07f633eaa7ccb711a2e1624a4f94f8aaab50c42f055198a9e1212a7cc8730bc1534607f886f0bc151c62c485e0a87712cc26f5413867e09141bf540796e2179c10a89a9134a04d40ce94f8a7ef15b43b053ef9092137a0a8c53f2916054422f53dd8d8e101c3c253d1889611349cf8d0aa79b1b1426f539f8cfa12a29c7c63108b54e16062937c8f2b4efc1aa4135806204d403c87950f4d4dbe35e84f480cf019c2b9536d82ce00aa5c6c62727b9233e0cf951891971cb49b648c98b0651c2463c5cb287522fe2c094d0917b01349c248b788064dba0f3c62b03cd22b60ee93d0914f18649f7489f83ba504a44ec1dd27ed224e0e99406911f0e545c6488184424e3a43cc229273d0cc60ea93cc83af075c198432f83ae0cba199c1d706650cb60eb832c83ff074c0ff420383a6080a13ac1d504e909c60ea827084ef075413b427383aa09ca13cc1d504f1114e21f845288ab10fc22a41e583a2079229dc5250a7514de292853683d307440f441e383a2078a432c87910c920d643c8834907f21e441f47a9916e1ea23cac8c90f2921f646488ac905723244154815919220523e9c8c90fa521b64648892908b229c422485f917e217a435c8bf1179218646588609087232c42147f191961fc2431c8cf10c5207640e889e90d320744474833903a20ca235c86d08d51ede43687b68f5721b43d5480d913a20323dcc89d0f7117de463887d0bed219e44085f68b6721a42d9486590d616ca431c8650b65218643385b28aab21842aa485f90be155241ac8630aa911ae41a846aaaa71c9463ec769033e31f2aa8c6470403074c100551b8342532e0af81c8a6cb1c9c9b254678b3a546aa14c5d52851509e1d89466a81b14a4a13540b8ba2532a22bc03f08ad50160ea940ca8030774a0053d5875e50129dec1db27a91f760ee87dc8d131754344538d8baa4e32807c1dd201d4e2e0ee938a90a3174c42846d783ba1b5a22dc44508b5118622284608e0714b438141318a5e04c20fac1d903e908460ed82108427076c109427d83ba09f22f4c5d10bd117962e885e4841f076c107420d83b60832105c1db0415151629485448a8314a42a044bd889212f222ec44508b9117e222845e89e3174c278428583ba0a1213fc1dd04fd0a060ee828089e7174c27944ef8ba613ba27ac5d309e913de2e984f68673077c19c537182c64dc20e6c5d50399071e2ea81c6839317540e441cb8baa072a141c1dd05054eb60ed940a90ef07749d6483b85664ef241bc0d901a6200e015813b02ba063a2f3c80310762dc441b8ac31a2e13b468a86630ba226ac2f393930b16342c3438d1100ee4204686844d10ee4d0a41bc837158521de024845c906f13b49c98d0b10761a1c68b8d150cc620dc2f191d90a12343241bc4ed1a2a20dc5b8483b96e213b468a8ac30b2a20de2e885e509f24e4c28a8d0d1a16343c2c380770cca20da401c87716e22b0c68988031a1613b441d8d14a6bb0f8c639c5d526b920ee03b85830a1a19942f08873117e20ec2458d0d089a233668885438b1e150a33bc5990e321d7c3ae87770e6219dca9748038b32200c68885438a52053c2a148039a2a344c276935f10de233c4668c7317ee17544018ced02d64e349ae8cfb01e20f8c3b48d0f2a9f1b143c14803871a200a639cd1326be21bc4678c72aa9b175434480d3020600ac0b2938ca6b3160c0c094a326b12256a31802a9007200c0ac872d1129552ea728742aa27544c67d4c718086026a43bcd1310ee15642af8c7116e213b46858d170cce0e642c187250e8a1f0445c88bd02aa233c45f8bf7119a21cc2ee85a50f020f8c9ae4c718b1a3444689935f10de233c4d389ab18e62fdc56181a10abe156434481af28c631c2639cc7319f5552603a817e90ef2dc443b8d12aa8f181434048779a2e21dc5528d10aa5b05641b155138ed2544a43bc4ed0732160c68a866326be21dc43c88c32a59551606c814d0359550e0d781b1029a0504a9f4aa58a52053c5525541835e06c409f814b2a7f034c015483788ce12cc3628489106e137aa31c5d528c550f62498572912b4db466d482d912a20b242bc44d1a19211e43c8846890f119c9be8487287a210a3dfc857090903b6a25887710e621e445f88c30f7e543a074c0e901da00aaa87c589073201dc333950e8f8316241cc80770cce06043e08744aa7b0e9463a553b82aa06eaa9cc50d0de954de38c875eaa6b50b421555338266522aa88c54b2a2154c640f8428aa5f1db43b58614aa5b1c943a2552b8b8e1deaa94c8bf107505e6a518178aa4f20dc242550faa1e0602a92c7451172548e46788cd0f011ffe45b87feaa4350c43a2547f8e661c64a3f551f8ed20ff43968780a8d751aca8ec54b0a9231e2a8dc73307621d8aa8cc5810ed2100ca35548d8baa) (ReplayFast.packedGroup 6 0x3cc0e3415182a205140a8848b19f650cc68b8725035e53c40d08ced17ee501e0ad9406ab3b010cab64847908e235aa6fc84d11a6537a244c86b2a52217c3a2848902a60e14ace55a380c203eaac6c8351185544e396885f11a52b0ea4285dc934f0ee40c6448b934e122c0a889ab8b22051c4d581470b22544a4d5d5850a81269e2458151028e269cac08ac2934f122c0a88591028e150422c958d091605442c881472916269c4d5818f02c24e04a7455a190d61d0aacfd5730365567603a8194ab3711b42775595a90a177aac0c095031955f62ae8571031d344e027845c9a2315c40c84d0d88ce50ea245d57d0915098e2e585770a0e11341314d0b81de00aa3fcc7f90a75122eac08d0b1a2634442e5857702a23434283844d0bb621c4439866d10d654a429b959b1a2e56540c680750916199c39f84ed011e11748d2559b9a2256046858d0d1a26172c2bb85070bb621bca2c8151284e33b4a8f8cfaab331cfc8d55597aa5606baacac15107720e942768ced2b27199ca8b559181260632a31c15f28c61a2409d46798cf21852ac7c63f08c5563604a8ac2ab1747648ab821d227d56264278874ab0f057c0ca5585809e06d2abdc1452af55606ac08ac2ab070fec0cf935a90070584401558182a2166c4d389ab012a55f40c78161106e06d2a5ac15f296955fe34b86baaafb05140a8557b877a0632243c44d090d55e60328266aaef213c46a8784a87f11342e7943f0a7131de63b853aaaeb100ca9d5573809e117aab8c4df29b21dfaab7c0f5271955b605980e0aad7164c2f254b98916122429a94b8aad3014c0d65567829e06caab2c0490139558e03a84aaaac319f433c845ea80f067ca0355598e321d72a99c84f0f95545635480c509b153ee424945929bd1c0e39a83370e05537e26f94c18b5a1dfaa38c0b901c1515607f9459289b537ca7d4aa58b162a92a22c7250efd059ea2694e526c904c60b38130a7a702f49d5415182a22b0a9e8c7250f014e163829532a6db0e44a8a4d1588da13c2687c58d15492dc60ac839103012196024845c82a305444328d0d2726342c2848d14935305b49b649a5a86a06fa466c04f08c618dc31d877a8cdf19bc29b48659a260544a608d14907314e43fcc66d28891efe2268539099e211442c473d83ee09a223bc689020e034c06c88cc88d31394a6c878284c714e4336817390e2176a0a8c17304c6345428b8d0b08d2345c33085151a1e119c5b885871a1a11dc3848d110b161c840a8853f0bf217ec31886c50d9e4792384c5cf089a1efc29c470790ca235a23bcd150a2e342c68b86610a2a343c0998d0b1a1a11dc688858b0a82522c38e845f0bcf03640da44778266119c2c385cf089a121441c81b510864e12234d43304c72dc4689826328e221bca2c93d116e2098c689858302e651c4439949f08ee05f41c88ced08d22fdc0d0816b0362041c0e3446996e2098c689858302e651c4439949f08ee05f4437817b10ea2294438866d0bce08544d489a51a1a17343fc814f1a22149429d85390e0e1c2439e873f006a113442e8d0b00ba144c03c8d151a1e11a43d247f988ee344c0b985e7042a2dc488d81b519f60f8408988c9103244643fc830a88ef04cc0b989a7135611dc688945517ee1a240d09545035a041c06988cda71a215e0b2802a88ef04ccab08d1304c6172c4678cfa84c7344c68b826316e205ccaab8873293e160c42b8075021611dc0bd4857919a215c9e955578b0617829fbc55f271923360b985e7134e26ac466807f011604449dd48cd919a215eaac8b710b06179c2e585db10e219b429d85390e0a112c9fb88571a154fde2cc867d27ee12aa131cd1304c6345a66dd381035d098e13188cc88ef054c0aa938d17ed098e5b885cb026606bc0d08cfb19b62fda0bac0d9270105ce0ba93a91a22098c0b985e716e2447ca198d17072233b4a198d17275234441c28215134e26ac2f2855d0abe555c8ef87090e7e476423b8817275e504c0f2913eaaaf052c09f834306fe08149c09491a92200aa0bad557223e05d49e9555782ea34445b881730bce269c4d5813302ee409403f808b012e555c1c88ced2702544c0d6855f01a600ac098c3350261555e2f38b7102e605dc0999025012e022c0ba8d111a2e163ca89c5412916197e31d845e82eb344c5b8858304c6197c0b989a50bce14942e585db10de21c433685390a761cf439f91d902ea205c23bc3e1236d05d62c18215275e1ea40f3913f04b60914812915702ea00d402d885d08ee01e232fcd130cbe098c2e58b710b06176c437887328b2527c0bd93d18aa6544a32fcd171a26172c5b885830bb6179c03a826310e219b429c93d11a19098e29881730bce2dc40bb90250116025caab8d0a82e7179c32f951902e6098aa70d4e10a6d098e68b91a7204a098c04b91d91a16198468a417382e6447c8d380750bce197c9d48d112a32345c9c98d0b1a2a19848ec825f0242012caabcd0d08ba52daa8cc5950bc905ce2f38b71026605cc8d383bb0746345c6768727035e066467d940703422fdaa03c76907f631e232fcd130cbe447caab93d3829e344232fd4072a32345c2f38215234e4094131825704ba025c8ec913f230a342c32f803d0cc24d549e98312a80f558ca038d11029e447aab1c13328aa55865fb955f834206baa2acd1319f6))) (q (q (ReplayFast.packedGroup 6 0x165ca2156abad563dec1198f20ad5708ac11c8f2ea76f4edc119823120e15aa6200840b17e94ede91c823d2071032601d8453276e0322b53c03326a95a96038806b09e15a8e34e82b72801523e34b8653291d5a8601c9354ad3f125c9df53c980be191c16c830f279207fab4ec07910661eb2b4dc78b2a6d5a5636587829c575a5470885011c555a5e2859696ad3313fc2818e0ead2f14142868e0aad2b13f42838e18ad2713bc27b810b0a415a4603181852ced11862c787170a7d04ae24d86310092118205dc12b017600aab47c57f0bc153ee2bf84670a021b2c2f094fb10dd51de3b49476ad1b05ac20681ccad17141436296890efe15242a785db2b12137ab44c8d511ae213ca4284df0a8e176aabbc6c5279a1cb4abb5545828e16442a0948b0c7655140d680d308be0254401818ead0f15fc28695d2ad0b42fc90982ad25815a0e13f8285016e0b3a9f5c6fb27d54c2e02486310936117a95ad30b256a1ba498456818d3a18e415d86baacff198c3308cbcacfb47ac8c586e923c959ee5348a6b13ee264c4ee8663071e07e492e56798cce13b2a85c1470a814afe95f922923f6089481e52bfa57e0864118904aa57f418410d925ca087229443a50358c6e18ec3be41738a0e05ca818d035045e088c11d9030a06b40d411a821d208547d695f950b258940d68fa9034aa17487c15490c4a57f4afc91b829f21a94afe14e82a3215d49c6938928d24620a2495f5271a4e20a2c14e9208a4e348641489270a73b13b4a85939d1a7959de02280a0acbb597490790bd05524a4ab2ed65d052e0a44857565dacba48dab3ac3552ce704b419c5671a1460aa48a45657ace2595c85b82952151595e14d9656ace343449198293251d59beb3782970552482ab37d0bb052242aab36c2e304e559ae14d9320acd318e43be5667820a044c27841ef83de1c7c1a755ab94d6198451f52cb94d225d4531894f142656ac4f052bb8cc2263290ad215257648ec152922ca5770a741509314a42b485496582ab2575599631c81f4acc70f2494d5661acbe5984521850b14655986286850714a1597e5348a3f0a06295aa7cc57729f154862e69520acbb43541499292acb7572c3405659a11e0a448455657855a4802b2ac1d903ba483ab29c26f22f150c6a188744aca31a8413f564f811e020c01551f5845247d2a90c5810cc654842ee564d8b16510ab25ca890a162a02b24c5810bb9591e27185a30bb559162e685daac87173428585daac8303d4079802aabbf076c0ec8268ab7f056c39385810812577caaad5bf0bb94e16435949f270950ae2c0850d2aaa50aaaf5d5eb10e158fe3dc8136ac7b119c42f563b8b1205f29c2c589270a4d92b1cc5ad09bd4e169c2817c908f12cc36284d5108e1dfa1bdc72706f558de2b7816909e212ee25d802aac6b1a6c25e56338b1a12b2aa1c2d505c245d29c4c6030cfd219e0a685e68f431b2c23384b30f421e1a42ec1a1036103a6b1180e88aab213c2aa45a9a702550a074c0e9096b588c0e681cb02d24e22045c08b00fe00aa235c0b301f501762d484b3096a2174433805d08d558c6078962f823a047caa6c0d92a9958b633488690fb54df628295d282e711342e5937d108605cab15c7692ba558a68bd917f0792458aa39c55f0ade12aa9add47326b5589e23980ef09e11cf632d873cac4b03740da47f98b961fe2a9fc0d92a7d588e0b28c72ac4319a4b0fc0790f562232b0ec4b309c5215e0b48856a79b142425984672799586e28a85e8ac3315ec2c28bbaab1b56343a256178cc247a2b0ac44d23ad374e2338dd2ac27182c35d561181ca571eae381c0ac1f0374167560d84fa5812b05c2c7201e0b3ab02d6052c1a582c93582a921695836144829f053a42dab05c291052642fab02d6052426429c14b91fcac0b581485282a32401582614482a1053a4a3ab03c291052a4b02b02c28d051642a2b01d6032c0a102c2008c1aac0b301c2018d3eac07101c1fe84091811580633093c2abff57fc6c584011a9957fe2038d5907f63062afac5812be94dce0aa9372abfb014c23155fb8f0a57e6a728744abef16942ee54afa95e1e12afac57b0b122f52af9c5cf0a75123e24e848f0ae5193e327864d0ae550fe284943ea7471abc9d155f1abde57b42c085890b0a2ef2af7c5770afa15e45de55ed97b2160c72141678ed2059aaf5c84309a9572e31795caabd30a4414e92788fab07943ea83e0abcf56ec0bf55d3aba6176aaf2c5d50831578e0ac817cabc3113429c5431a862176aaefc5a70b4a31e2aeec315059d0dee0ac837aabb7164ca2155d9a6ca575ea72951eaa971c9caa5951eabab0fbc0ad94a9084d503604c83ad02c64dfa22cc459029a5032ae9d52310dd57463288212a9771cfc37843ab875652ea3dfc5790f7d573e3638784ab9b02f401555cb8c5a1df2ae4c65b05ee1bdaae3d53309c957163b484010f01570e05b8280ab834d7cadfd45510dd31c60328c70ab7b11242e455bb80ea12a2adcc5cb0bb556de2ad84eea8e751cc9af55b5832e1e12ad9c6732a5d56b65fa87692b5956c632d86f4ab5f113498c55ad97e251de2009476ab57172c464544d91a65132ad4cb6f2b4f067c201876928d519ee33a867b0c29569634b8614aaeb065c67d4d17a76e114a67dc19f2ae933b61d984ec97ef18dc22f448b8352) (ReplayFast.packedGroup 6 0x39fe2dd81b09cf71bec3854e5987ee0fc41f58c1a9c9f185c3ec486d8baa105a3fbcefb1de2108c77b4643841e007c30a46178f6a031a2f7c20906fd14f62e595a686b317546a7840318150c4e02d96d0861f091c032830d8ca6083a185c5d30baa042407e42f1879e0d6419742df85d202b413a427380b608020fecf5f05aa3b22058c5d30baa0bc2016c86d050e0c34b6681fd06161fdc01682bd01620b7c1878273022214f2139c28703fa5b3418587f7005a0af4058830d05be09cc187ce750dbe0c3a139c30f0ba6174436f86e304e6147c2508fee85bf02dc0ee82f70b760b6c17082df1c963abc02180652d061834015813f035d0b7e2e985d501fa5acc0818e5881630af43fb82870ba6175405882db05c20b7c2f7861701fa041c13983128c2f3b1c36f83128bdf175420d85ef1d763abc75f8423082e0da475b45efad663ba2058c2bd0fee0a1c058853d861e09ce37286df1fd102c6143803303c61f643d582bd0fee09cc23a80af020e0c3c03c86df00b23b1a057c5d30ba21472016d6cd03fa0c2c3fb82f7061a0a1c1648e81005a1f443ec93cf0ffa20c43d5853d0bde010405780b10c2e11fc13985d30baa3d64348940504ea3b0c05380072da25abc7a146179d0209cc18780790dca001c7ac83cd8d2209d2139c5d30ba21462058c0750ba6159c2e8855908ea129c28e810700f2016475540af850e17bc020862b0d521fdc05884750c8602ba058c28701620a1c740830e81633a042e985d10baa1b9428c8f591cda1a44a0282751d86029c08196bc815f17bc23a845508a614942e78e810ba6185c348940504e609d405380b1015e0c3c37284d51082218c1e68ebb1cce040cad146179cb63d6c2508e7a8bdf17bc3488f568a7b00b4027863708be11d430b86430a7900b60f1802d03c914f67408637009e117c73f869108c61f443eb87fd0f7209d4001853d029e393a30bce8108ea190c73f86910066185c9ff81e28c87187c37186432c5a079230bc4751d0200cc0f187d90fb61eac43486170c3e3a3e3718e8b8c8619a2740c5d30baa0b5c16d82e11e6a3ac403580b30201185e30b8e7f9eb6125473dcf590dca0c3a30bc47504ea001c03c45ef8ba617547ab82d7280a09d476080a7000e5b44b578f408a7b013c231845f0a6217bc16b853c8bdf396c24d8f5a8a7b09d40058136805b18a430f862b0bde17b430b802d00060014019803d0a7a0b5c13a87eb0ffe39ec7db8ed91fc60d0c7c783c9066539ee22f8e4f0f3e3fd49858e7a9c9f393c24d8edc8fef074414387f70fe64ebc3fe81e703c607940018033007a185c2f6861f0c52189473f82bd0a7a0b5c13a453d9eae3b3c7b0853d2bf939fe7708fee861707f417b96cd061a0a1c16782c71cfe3a542b385690ba215ac2ea85591d0207943e987f51d520c2c20d841f08461e4474b8e93074e104a73fc2db05c23a2cb598e7e9d0318a475287751d5107f6b66830d0ace15a42e8856b0baa15640fe8ef11d021f449e78e8f056a3a5c74c8e8b1d5210cc20b837306d20d3c38c87909d330ad42e98e991cfe3b2c36a8ea29d97017c17996d09d330ad42e985d5017a03f4080831900ae105c36a83571d4619241004e8fad9a3bc474087d10ffa07f414385d30baa3a3c74c8f552d763f54a0296d71d7d3a3eb668e810fa21ff42e985d51d1a0c6421980fd292a0a1c7b194051d953a362ea841485e3040c07e41fd861a07f417882b7056a3a3c74683f70816353caee8fde9d1f3a342ea8c0917ce0fd4aee8c289d1b1754201840107d63f7caee8c0a85e307f4b6682871d1e3dbc15e8f7f0c4a07943e887d7279e203405b81dd050a1b5c301860d1f060bc479c96b31d6a0bd47ef8e8d040a5b3a746c3e30ad215ac109835707460df47b58335083a0e6c0158043009639740bb8ed085e3174c2ea864905e207fc02b805f02023ad20fed6cd050e174c0fe8f6f1e9e3a343e887fd26ae1b547c14e8d83a2159c2b4856b0ab2079c0f193f11ee600f47c2879f1da107f6b6682870ba61754b368e810fa21f6c9e787fd11363a340fe82eb26ae50147ef8ebb062e03f20fec28703fa229c7ad41fd9ffa3f7c12f82491ea207f479a4ffd85e20bd479a93ad1d613f7e2ea8e9b990a100c5f14e8d850e5b6c9ab8e8d05863d72740c1d1050e079c0f181e5006600f430f86290c4a5b7477082c31d36392474096d91d493b8673a8ee11ffa3f7cb6cc53d025559b6b6685d32cda1b54b6c56dd9fde0b0c74e56db9f860b0c74a56d9850e174c2ea8ea31ebe3fc47e382c30c3e0f1c7fd81e50d1e1f443fe827305d23b24b6bc10501f959b6b6682872d763a8c7af8fc705860f1c7fd868f0c4a07943e887fd04e659b41748f47275a3b22b6ac79703fd5b4e1d28194ada319240ff56cf8baa580ab66c30d1dc95b2e2e986a10c961b62b64c3a107015b1e05e86d6ad8b0d2c0d956c390de56e62bb95b8ad8319a4b5fc8690fc95af603080f8ad6f5adc7a782bf1d195ade15982b91d1d3c4e0a29624861b0a1c74282b9058a0afc7768f0f1df63bc4b5b8ef708460c34436d6bb1e210c3634782d70dbe0c343f987f50ffa21b413983c91de60d0478986210d615aee2e986d4ad73194c9de56b78b720d1c3bd56b58072078ab59c5d30baa5ac605e96af80d60402b55d6ab1f4e3dac1178f24ad5b)) (q (ReplayFast.packedGroup 6 0xb42ea96a89d2b09f413f80111d5d35166a28e951d0e0aac7504f418ba61754b6b4f3f827e00aa79dcf3b1ea60a547e14f3b85220aac7ae4f239de23c8c77d487983a621e279cc12300623cd637d93e6863b043c18e4c71821e31c2798c06501353cbe1168e529037206c7784f2b885650b43c24f25a95210aa791c29d1dc93afe20d85d5082a3afa76ac1dd050218340154ec985123ca2762c5cd2b4d3afe7ef8f009d633ac47e882831eaa0a447958eb7809a5992758c29905563d5479580b705020134757c5fb03e93ab605b827c9d3b18cc749c04d03e910b6216935e9cef19441064e758df60cca353c0390d4d39c62ee935f0b9a29323b2c7650fb539a632883690419190e328862d0c85398e0cf953a9cbf18cc12d824f808e07d209ec24f027935166a282ad05523f0a72ecf851e4a398c11a8fa69cab01e4724c7ab0fb135d630186ba9a8b3ca41578f30903708547728217045e3ba409e8f0a8fdb1b147ea4799807202a4353ce4f03d516de3c88776882f100c6c1413d8ca204ae0328210805b16dc016813d0d4e04ac3cc93fe82571e642ac833b068e0d14a4584172d9e3cfc7eb8ed51f1a088411186fb024639a47e7812b1f9a00fc29a862727cd105e2ea84168f3308542ea820d041619440328e711ffa105e75f84168b6f00b409e85b707421e6410a8ef7047208dc79d4799805a04f42db83a127fd1e4e2e588ce8b6f16dc3c986a703e6076409e802d0baa105410a85690ad60df41ac83371f3e08e411b8fcf1cd250847ab45b78f260da42db47938f2615a42b58e8d07011e4e35385690ad60cec74683828d4f04f401686a7042e3b92353c02d027a3ba410a86a7041a082c32880650f263cbc11d8e548f270854117822d1e811a9e17b8f1b042a0e841b483591e5608bc1168792827b04f474686a68f273f3c7708e688d4f04f42dbcf0106b33f7c7f4840106b104f62e9813d2929080e329820c827b04f41d083b704063bc219ac0dd0361080e2e985d5063210bc07e8eab04060bd478042038ba617442ea8ae10d8a30446b98d452b7e35d209ecefb280e106c0168215050e080c09e8eb51e363dacb5d8f830b6e3dec11e8e5d00ca082c19a8f4f05763dfc3cc88a68b6f04f4b5d8f83005a3c6ca038eb50406106c10a82870ca2083410780651cba0cd4b5b80a9005e0f8406387b510350cd6a0287ed10320f741e383c91ee20dcc7b3413d8406076ca03802d042a174c2dd85b706321b5472487930d4e3eb479981f1057e0cd40618ff1047a39dc032820b041e026c303802b027a04c2353d40704061e4c0168e490632397c19a8f1d1c960bb47db8ad51e560f24a088f22866b00b410a8651041e007c00c800f041a174c36a81db0b7216dc0f982c10d021a9c38886431f1e0cd272fd4071d5600b410183191c92397c736c2ed1dd9397e2e985690ab22b84362969b1aea198c7854793805a39242e986d50632106c10a828703c2392c7368e5f0f2608cc1188f5b05da3edc56a8fcf07923d847c947939ea21e4ca024e5f805a174c36a8e6d06320854328820f00ca397c1188f5105da3edc56a8f9f079250447c44e5f8632396c1768fb715aa39a41e494111cbd39b610a8e6d1f5939262e986d50632085414382b3056e0ad47248fad1e6639b611982311fe23b8473b4e499dca174c2e88e491f563a4c3468625007207ac3ed889b0d6a132428e8fa29c9308542e985d1046608c47248065041e194474e8fef00721a3431281eb0fb6226c35a84c90a3a3f9a724c5d30ba2392473a80390d1a18940f587db11361ad4264851d1cd9392e10a8eb71d5a08cc1188ec51dc2392a101d407040600b42e986d51d5e0c6478885d30ad217442b585d50ab22b843628c111ae65a6c6ba95bf1a8a0e042198f189d5f3ce47578ec91e8e0b947af4eaf9d5e0bcc1738eb09d5f3abc1768f349e730acc79c95dd1d5e0bd479f84331e9957761798eb704323ab279ccf471f5a08647994203a80e00b475a8f6b1e72089c7bd820305e60b947c196cb1e9d080e10196bb1f05080ea038eb51e72017c7b5802d1e360a1c2dd8649040650147a782bb057206cc2dc95a386961dea101c7eb0f2e080c1ab835d2bca3dc2a03c5d30baa03f418c8ef0a7ff3ba410f8ef6a7fb15a42b596c8a6af01ac1054ffdad9e4d5a7c7c5b90baa1c0c20c4e719ffa3e3c73853579cd208ec7e74ffd847608dc7d34fe99fd23f7e1fa8fde9fd317547f483589feb1b146084fe9881630a2603cd4118160fc46034d4187ee10246a04fe38d8a3c427efc5d507d60fdc6044fb78ba6175418c8ad50daa100c6088c170d8a3f1c1e38f5e9f1f08e411d8e629f0b3e1411e82311e5d3e1673882331ca93dce022809e8c2f00dc30b4f6186e63d027abc6510c853cee7298ee11e153c6eb558f1b1e763dac10c82311ead3c6eb5582151e423c9410f82371e363b8472a4f3b842a085c115822d1e763b847314f57842a5aac79c8ee11cb93d0e032820e9e830834105865100ca39c2740c065041507f674081fc9dc3019476ec651041d00b601680c51cfd323636386c519193b6602c80789da3102c2038be49d9f3f7c20585d508022f9a763cec71d620bd47af4ec785d60ba47644ec1876e5a6a75fc4311e313aee3969406866b15a42b5837d066a0cdc9e34ea5a7fa3b2a74cc6c51ffd) (q (ReplayFast.packedGroup 6 0x3cbc50846ad836e18340128281018a1ab4089843707c63dbc4a1819f141a268c50988479422282c3578eaa8d5b181c30686cf22de47748db91db05323cea309c78b0e321df20b9c0b107a21d9c7878f11018a121c20d84450892111c303801f0c261df421e843906960c6c08781132cce0f8cb2d820f095257c4b30894302e64c349a7926724964d2c99386af0d5a089c3ea417394c6290c0b98a688c2702c42e387671e1e3c4406e80c5090e112430686110052184c22386070bfe1dbc7b8843707c63a1ca3783390da25194423809702225a4caf896611372250a423c01f0c0e084c7438449273652344e184f912863d6c52f89bd14d629a43928a570b9e1abc4234f5b8b9a3d6c2c18577128d3d6e2ed886f28b2181c30686d12ba61e0c3928f5b14dd250e5268a53149e250c2be85cb1e5d270e30680250502111422384a70aea26e450489b31492274c5278a5104de141417d926e9373181c30686d1004a0a044dc8a1314d227844e08a5904de1b2c27e92a893733dfc7bd89b9137a173cae9872513853dee3578f7a9eff142c27f8a569ef74a9c96c828b26413dc622286070bfe0c6c219810f020a044c34081cb095225644b48f7b12e902c67878f1101ba121c2228449088e181c2ff877b0ef21c643c680b1033206840d58f6f086e0c6c08781132cce1a042549661259640947b8895912d23dee4bc93a312cd3dc6751911f02ee469a7b7c3e31d0e3a8c7b18e709ed728447b3cebb13ed3d8e2c1857d14bd3a1e4b4897512f225c44b0892d0b9a142c2c48f229ce33a8ca9d80ff0f9e21bc46c8e71142229a4a3b89dc8163112429581af0b920d2c05844878c1a17fc0a294e70f1a1e2c74384869ec30c64b074f5f8c0e17fc3404f5b8892111c36386c512b627547abc0f109ed3d5606281b49ea70514a134f5189665a2a7a7c4ff108d3d361f184368b17162c29f4f478892183422386070a2a3c827a0c445088e181c2ff85930a2e129425380970d013cee4db86c513813cce98492d7043e4992797c7252ba53c460a787212b2d3a8e49c87691e21121e75a84871d453ad60a281b49d4729ac39284451d62297c53480c501ba293c4de85cf0d5e3ad475184f90a26295c423876914213ad622286070bfe19fc51f8e97089a4d02243c4451d62005c224860d0c2200a422386070bfe05141da9625036a56040c69591018a19fc03a81110206043c0fa84f1069a1b3c75a8339297a15d47978a6514a6291c52d85cb090d3cbe75a8f2f14c62944521817382e62962797cf290cc64aea794d34725ae1b7c9a44f238e4a58aa790c6d109dd3c7636884f69e37094c0fa4f1192a2252c4a78939128616042e6850b0e4a100cae94f0f8c1a17fc9b44f0b87a21dda780c5c70ef13a5ead58a68910340c474b888123f608b48254ef7888a111c2cd84aa9dd3067c772c403286d3b3e2a981ba9d930c6421e43d18b8e06ba1e5cc6f10c60d8c1b083cb07a2086c9004ec783c2595c155966e9d6b3ad427e8507146d3ad6524850114653ac62c8950a9d57173427e84b32bd656e2751c445088e02542cd84a69d3313ecad74e97a062417490c821b24b13a3612a8e9c9d0f589435d4e858b3a14ac223873302c615ca73fc2b70d7539b60f6831504d9399e160877c9cbb0bec939489d816e227272dc3972c75394e0f6834e8cf319cc33c4c11a8b6547a40dc0b11cfd1fb62d285b1296507f62c495d726d902c601687ed103613b460880fd0ba617540fe80b101665abc13241fd805a3ab40fe4e4bab7e335a0fec0fd103600b42e986d503fa33847f18ce683fb07f47a78f8305da3ad26b1cd631c963d4c14e8f1c9c970a2c7644d639ede3c841488f4e982300b43f6830b076613b440dc0fd1e451fb607e87ed1dca3cbc77847ed86161fb41d080fd10351fb607e8f1a8c87003c00c80e086fb013c1acc63708c50c2e0168ebf02a203f47788efb06160a2c1528eed05063c3a185cef11df60a8c74240fd805a174c7ab87ed07c60d64b6783a127fa03f4185831b0daa3b1c1be85d30daa17545708ad5078e100c7fa8fc686fb174c36a8ec70baa3d7c5708ad50d8a100c608430b805a1fb47ab83e306b25b3c1d093fd01fa076c2b4856b06fa0cdc7a68ecf0616392c6b18f511e3a08c479d82331cb63d6ca1086429ac73b3c17496bb1ac6019410786511ca60a441e3829715aa043c7434e539f3a3efc1198f289ac7358c1488e6704623e726b1c5d31e523ccc1e38d510d8a355a185c7ed0b760f8c1ac96cf074215a42b5837d067e06ba07ec5d30baa0c2c07e831b1d9e358c9de93ad0bf207d472e4d638ba61754007801102011fb67ab8eed0fda358c7808e8d1ca63d047554e539ca63a1414b8efa9ca700b42e985d51d563bdc18580fd1ca60c6c276823d044a3c2c9d68ee89ac73c042178e8c8fdb1fb47ab802d1ac65aec7368f5f1f8e0b9414b829105323d1c7518f331ff608fc75b4d63ad763c4478c8e990d8a1fb47ab8ebf005a159c2b4856b0ab22b846b1831b08663d547d982971d623a5a74ccebf0ba6357c2198f008fdb3d5c75f802d0ba605443f684331ec2338436a8e9919cd3d86b5d8fff05da3d8a3f6cf571eaa00b42e98f6119c25aec3f68ce69ec3174c17686d51fa93d7612a81f49eaf16ec0168ead03613d3601685d51e9a2fc42018cd89e9b) (ReplayFast.packedGroup 6 0x10d490a55bb8e4e04cc2c08a89124224941c881590a760f8c57f87692a3e574c46888d309f219b4435949f0a723cec0bf844b0cb656eaa10c5810b9a51bc4fc89fb10ba1c9429d83e31b121da4ae984f909fa508229dc1a12c0e31ca1bdc53b06f5581e0e580b302510deea3781a1035e04cc0a78bd71b4e0e441bd453b8b021734aaf81330a7619b445d88712c8a13e427e955f10ba012c0d0813f28424d944a6894f151257fe3449540a84351bc4fc89fb15de368c07896372719233ea108e05188617344678dbaabe3343c1be84a8abdb166ca5e55eb812a53560a294d4abbb166c12355d78c6e57f2ac0c7252b01091e02184370702043c1238065013d19be283844d0cde176aad7c3e3087156ae27984f708da1482ac2d5a715fd50fe9df8544a8435084a1f55818a0e574a41bce15106d54560d281b0a557166c04a8e152556063aa88c1a50346051403e94cd29f33fd4a70c1d90699522e2838b18a843522ca1083a912ea25cc0a294e128a150861d48c7502c60514a2894bd1a2206340d181a50b36499c689950b29f229a47208e23299a5084a5b550b9f861482a7cc5cd2b4e375c6e38507296d522ea4594e792ea25cc0a29451076a53860c681a3034a5334550548ba916299c534814528a20ed40c681a3034a533459a54b386aa58940da95970c7203640fa548da7025502a1fd43f18ce17345a885890bba21bca2c8c350e4a52caa1fd43f02aa52342e6949510de516439288cf295a102c6ab417582ea06d2a62c26f07a950fea1f8bdb0b9a1c942c085dd10de03fca2c8b8908161e043c285b10d7a1b2c0de8bd101c64de42898a88a87f50fc3928b510b12319c2e68c4f0a0e176c4379459186a52ceae28c16a87f50fca458ddb1d7636aaa45c5cd119e56fc6c4543fa87e522a3cac14f0e421e52a1fc155287e52342e6949510de516407683a10e4a233c6548aff063610dc1f194ad8fda1e02a4ac5cd28955236aa98ddaa9171c945ed8bbf174a17342c08507290f100cb155469a946512aa1fd5531b8d50862838b34a83312c425985c90ba62f4266dd30f19b5501e180830716d92d7e5cd8b5f07b20c5c5b953ff82aa31f2689cd13261a1172244c66109114ff63308663155d3cae18087250d8e0fd479553f98d9258729cbc3f72792152c9cb53ef833e0fa4a8893dca7cf0c2418384eca74703fca2c93a299030f6464053dd833e0fa463f53c98e4a0fdc2158c7f103e16c4a9153a387ee4db69e885b12a754d3e1f595351d0d4d2e2c483970e894d2625984671f4d4c9e90d8f6f24e53efe0a28fbea61f037c986c14b03694bc60d280d703614bbe1d181ed04c949ee93d929925e20f2498a527ba5de4a3c1e2927aa5df0f3c1e392eea613111c2958572a5eb069405b81b081b71abc37940d581aa036c01552cba83e18b46ba48038abe200a95dc5570aca0642688c55d1a214ad60b08072835b171c0d652ab9ebe166c04a80d9106e180430484630d0251ca954c44d0cce4d0a933c1df03b60dfa932c5c70361496689693130a6a4c5a925c55b2989486623880729ebf02547af8ef6a3f712b425390318c62118a7ffc043013d3f460d281a3028a0ee40c680431fa13ff648f8acd01be4e027fdd2ab25ea0f249934ff58346077c19c861127013fc628584ff16513fbe29285cf10c1230636288c10dea151c9f788a091831c944604fe982c65b4a7f3c7251fc71b143c294d92c393f7e2e7857b0cc21134a7087469faf058c04983ad03293f561dc95909fa303840f68fcf86aa0d3437e833892bf25744af802a9c2b0584042818e9a37387c70a8d1b0d8a1abc183878529ea1bca7e6d58508bd3f1e75894690c76219c22f4fc3828a06d4088818c9f7f02644d34fb7ab2e54540da4fb3866a06bc3bb81b10efa012c3b680d31e1e1aec300802a9f5b06bc09f941903613eae2898d149f4f1c943b486c52ae13e8ea5583349f3f0f6418384249f3b164c28885e49f270fac1f88ae49f1f14542f2855b0abe13c42e281c69f1b173caf0412982d204a40154f898cc619845af4f8584464f227c1d30f25693dfe2bc943e8e1315e43844e7f8d3a39fa736c3b31cd935062058d409c575a5c71547e18a0a5a62317c62f0fc13dee39693dc9ee3172ca7c4f6f8512581a7add5f52bd93cee2c4936c96e316245b84c71848e31c2797c64b283d3c862c4961883cf02f413e41d183a2079a774c1dd27f13aae2cb940a9d0f1da41f593d09ce31ef4a4f87a328b220844628785295a10aa408c3d31022203ca1a88d11dd112ee27a84f308e612ea4e1c5d90a1a26e643a88a50ded1506222814f0a81250e3b4968a908f521c20e841f22f91ab6243860d0c2214ac01484470c0e17fc00f80b1036a06c442e81990b76171c0a788470d5a1e2c7b7843706320c6c35d8681041e1dec1a183790e7205bcb3d85730aea250c73895ff137256fc4f449b987f60ffc4e3494392c23a1c4ad83f912bd1ab605881b10b8e18342ff86ac908f18342ff878d0d5b3b2435d877882e71e34b2640b181621e342f48113087902c6787861301621d9c78880dd018a121c22286070bfe05cc0db86ad09f2250cb308847033e3dbc21b831b021e1a042544847941a268c50988471411250e224860d088e181c79046ad836e3a8c7b18449088e1ab4b33843707c63dbc2d3819f142a))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c1a492eb07321c9465f4d3588b60c547748d351b8e347cb298d669a6b475c8bc844d1bae35e41378d34a4ef09bc951526d9a265852665c73b1996502c3c687470b260ecc22d8bd71c322efa5b2c44d17412d8e5b28b5b16c614942e790809c332da434392a899971d1c1d98ccb28161e342c980a307661cec34383a12d56386458c5081833e1da4259870727a141e6226807720f138663338ccf80ee4202665c74707660e140aa85890e764e4c343878d2c36116c39283a1197e49b49548dc71b3638640cf87692a3e12cc7f788d0997f32a46678ccb197e067c3b485250b9e12cc233885f0b6549b66eb8e1f1f07199c4a4445ba06a116a3a3c78d0879059e788841b016257d40b3838507661d1c5b38663174625263928769080654923a3d49102aa3c440b383b3070a57d420d80b10e4a581c3a38d55194e1b1c33195fa8e8f1c940cf876927a2234446988d710d650d43a281c10cc659fc0718c8f199a03947f7960f199117be00c81a52a8113062fd86030d01059e3a38ba30bde1d1c7888bd502ce106c05895f5033e1da420193d111a223543368fef114a2e1c2598bcf096225244a586c7098204cc54381af036a068c0d280d92cce11cc01545ef8e8e17bc5434747a92205540b3831b0e4a17bc1cc8c7d194d17be0b3831b06321c940b382f71e22106c05895f52c0e1d1c2198ee9250a3e0c6aa8d05194e1b1c35786630bdd3ba6774951504f91d1e39d87471f0635546828ca70d8e1abc331930326023cbc97f4f838e4a1da49e888d310d61d1433184ed04de323a3a3d2f524fd059e0b38a8702ce3c4420d80b10e4a10dc1f18bd52bea2e8c0cf876927a2234446988d50cda3fbc43588a509662f3c7c18746a24704cc7efc7051f6d3e0e5d18bd52bea2e1c36384c1026658940da92f516f2397417d826f01b60df425f926c8983173c2604747a9921d145de865b0cc6144c7c1874716cd059e0b3949098f7128434344c1abe614e439f84c1097e1bba2f7c78529ea1bc20b3c1b7086e059c63d85ef083131ee19a85c72c4a568c7b045ef8d6e10f43ba83350b8e589409f92f1261e03743568703050a0b1c0ec833f0e6a00ac4d485ef26cd059e20d80b1086e0f8c0b3870518f61dec3b394211a0a35549e886af05f61b1c46a92b9114a52ea63dc6a9284234146aa872505f61b1c3c288d5114a1bc406d865b0cc2198c27c8dc5194e1d1e04b95f10241059e788841b016210f435695f50e8e1c940b385cf18f61dd4a108a0f2d2634147ef8c770d5e371409981b5035e448c06c8081270131eea109693235d059e6ea81671b491d1e788841b016210f421b83e30d5a57d43a3927718f634146aa86af05f6462263dcc7b026652ca97ad2f504f931ee0da81af01b2034c13e96cf13b633949c087690d5e4f4489188d300ea0204435952918f63592b67ce5d2d9d49de6998dd51aee1b1c357826f05f65b923a3c3e32bea1dd4b7192770e8e04ccaf9885528b252cc6aa87252b9d52ceaf9885501fe398a3a3c3e302aa1ceca5981b5035e0d4406c936b03320dd41b9938100fe4e6c13592190cb6038c0e087c70f9219b443595f30e8e5b9e0bb902ca4ef1dd46998dd51aee09bc17d889f24ed5b96972965124e5397613786af1cb95a2e0f68354aceb59d41a7559f816603da39bc54527725a2cacf47358e6e1cd49b355f98e4a57e49e856e38c02183c35d409d813a021c13655f98cc657e2b70c1132dbf053c0da56dd83561722788c14f1e215b6ea2c8f7aadb303bc28c56d781820a12b09c5fd2c253f3603f820504c9168e0ec81dd058d134e26985a309b13c467e68f10ada7100c2048d869f9b5a2c3908d0f1f995b3e682942116f15b3621991b0ad97198c65d56c9a9ca53229e2c329069d4c1e24a93c498f71614330850918f54bee39281550f814bae97d930725d64a149889063079212046e356bd80c2026a891d12323555ade31e82bf1d25448e891817720515ace2848b16ad5f18ec0278462ad57327475d8ca8ad370ddc1ba85729f9b3f342a25699ab062e4ab49cba30722361a2acc5590b915a2e31a86370a895a0e2bd85851c3959ee93394ccacdb12cc27e86cb2d121e12b30c7052be5596e3b487072a3d58de27e9644ac5b03bc08f5619816e0382685c0eb1a15583e2588faaac0f100c2058d54a87f4ee4a1f544d8f925132affc3910e4e21ac402936506c21c141948350a41f4a4c93c829d241d579e23984f6ab770f541378b86aaf337143338ca6a9232bf4a10c1552aa53ece22585352bcd39b620c8436813b02741364a418802574a04ed5790139233e0d181309197100ca77437b88162b52058c8cf29b6233c0588a2d14560684aff8b0c816302c41bd8bdb1c461624aaf813328de36ac0a78e410b9e578442a94592a3e376a1bdc37b0342557c09982631482290caff8b18816302c45ed88cb1c82277e0a7955e919751bc6d5872702b20e442c48a6714d2173caaf8133029621746be8ddb2a3e2344469866d10d6527c40285390e8a05fc465844b0cb601d466984a928e639b423b956d271902c6058837baabe06840a7814b027e29845318b310d125242058c37b0e0a17340d0955f029604fca10885d2b761a247d9833513be55044f080b11e1e270420383452c0d277e0ef860103b2183c4df89df069e1aec20396078862) (ReplayFast.packedGroup 6 0x1b143c288d5109e50ec2a89553173512162aa84cf154a14243308585090a2e7c5d08467279a1134a9344858a1219842c293491d0e554c5e688d30aa211342424841860e036a267d393177e2f4425984fb08ce133c42484e101ca2e22267d393177e13ec2598585108221545528bd70b9e1134af084cf0a6e04cc35487052b2d05d62aa8175151229ec0cf87250ed23a1c46888d32a5231f445b854b0aa2038c5528a851fde12c49bb8a7f0cc212fe284950282eb15540ba8515278a4e4c0db8f8907d23c8425f8b5f882a471225fc395070a3e240db8509097e2d7c20a88469f132e6c5d086610a124e3a25fc3e9033e06dc2848bbb1a2614942e79285097e10549894f2187d215540ba851527264f1479081b728325134743894911b23e244128f9f16e62e0c20a831706024b22a26d393278a3c8465c541987d2067c79081b70a122eec29285cf1d0e252494288d90cc61bb425f8825084a2d7c6898415258d05d65d29393177e4f145eb85cf0a4a253428a85e50aae3d1c790819f1d0e4a1446884b10cda4fbcaf0813307a205d4a0c4bb382ce0f5c2aa8a7d27262ea45d986610a1251345d693c50a2a4e3c5d7544d97664e4c5d4850926922e629fac13306a920f63928e8718fa234c2a595a08d5714dc42c866d107a22ec3555395a72a1d0a9e4c6a509791216a948484a71f11349c752eba8b23a1a738c44727e936d6975944c88f711ec42f47098b9e1984af087090cda153c45d94c88d830e8c36045558aaa50846da8e7127260e5c7958ad49ce336d41cb8e710e4a0fdc95188b929922bd2738cdb5072e05542c4872507ee4f2473892a3060e58ec45c8133299252426dacdb527262bfa6dac397036e371c5528d131bae11348d283f712f6470c65483a3082515560aa94211b762bcc5528db70a4a16249c98db10cc214242268725271e14542aa8db4a977210c7db47b18f621e9aa59c82108555246b128cfca71f47449c791d8a88321843e353ef8a2a589a9e2c51527514db61449236a023404413e52e38e4e0e2c3a14fcd8612198c9f74f6b874607b418b8fcc87af4b8c5d1816717623a1c46b943526da2de4b4c8f6b176206dc39d8b87082a0f5c1ca8b67150e0c5c5ed879106024b421ebcbb117463a1c46c882511ae50d4469886b11a2203c3b48725033e3daca2088b7292e4d3c2a582d516ce1d0c1eb83a303da1c149e2536d82ce4b8c5d88ba31d0e23444078769033e3dac1ec95baa68712cc7f752eb872e21aca4f88051e764d9472d942506c20d8c37d812325d54ce643c805b0cad4c069808301060e3392980cd7d05f234e2971d30125c54cae9958d7d0612323a995c2fd0602334a980c39702aa554c6aa8f2b1bb54bae19984af10f14206840802aa5c7059ca108db88e3b1c7435c877aa54703fca2c936ca50b1da43838e86a4ef13fc07293f8a10326a4102807f01de11cc039507989fe03940e0953327f13fde06e8317058d3dae5d883e91745091e09084eb022d059e0b38eab048d195632a82109e67181c308873926113c762ff86070cfd336e30384470c1a112478e424782ce106c0a283b529aa51440da92bb008616ec2e380b1048e5b4c18292511ed651c4799859b1c2a53e466d4f33828a0ed483c81b529aa010ca80873b1a26542cb3f86871fee420421996b3013e01947995251828a06d4a6a8043076a121ca885081886e4cd408796b29fef32f46668509089a4ce2182c1451faa3f42123c145076a41e4a2881a30b8e06d4a6a8d110e76058ca5e92670b360c14a8596b3048e10cc7fb967f0d0e476283cc43d036a06340d792bb0086043c2dd85c728e20b0c3bc4ffd8c0218243404ff78b76063402192bb2b2202640419471050e3ff4665c6010c12076c0ec867f04cd31de2bd8c7689a316b42684cbf8b36027a5b1c2532d6d0c1624380d32999059e7888167197e0c143c6940b0b261cec5b18ccb1f1253da665c78d0bd213e4a05859307661d1c21c82f707c629fc33093c314ed2d8e3c6940b0b26116c2ba873b1dd23e243438b63070a25245d08ccb17352d8e3c6940b0b26116c774873b0d0e3e242f4851509f21d1c21c82f707c64f0c5b18b8525522e0a774c3b306361d1a651c3b3062a10f2182ccbf060a502c3c6859308b6328c1c283b30e761a1c2c493fd268634d44a48e19889a2bd2651d40b0b261e342f484f902aa1cec3a38e190d0e47a433086632aa6328a70cc43907c60bdc22d83151c3258545628ad915ea1b1ca3b94f501b5386658a960115b934d658a8afb197319844a444518cc647a21f0c0552b1d0c1665f873b27260c1418d86870f1a17a4b0d84f9022606d40d885c70eee0d2421c83e323d219843318cb9191203947f34305a726162465f841b0e761e343a38d130876586c1c283b307c61a1c69a85250b9e332c70c866325c64cac9a1830508a2113c1f08817275e07ac928894919fa0d14b124e199946420465c4d358e761a1c2c48d351b8632ec6e9c663129134d63308ff702aa162439289491ba65632665c6612a1115569e684670aa932fe39d8ccb197e502c3c6859308b62f5c5df844d1c320c545bd8b891dd249dc5d24cbf9996502c3c6859308b634d465f80a316622c6483c8ab8997f1e34a0585931a6a116c2f481550b121cec18c961b0226045434381b50362171c0d2877704fa)) (q (ReplayFast.packedGroup 6 0x334c41e8b689317199c23a845d23a61aac7e68bd7089a2f22355cb65173910862108f9f131610842cb93930bae02447e38dbf1c1a32dc355857b072a2522964d02f2292086c8b040938772024a7dbc581103e208c666d459290a33324c5c73b084226344c54cb38612198c9cb498daa020514659498b884226341c2839513152636210898d1f6e0bdc9a7498d931a371292cd0430de93ede21081b7028a5144b1281a524b23edc4c692c9082646cc1ec95bf19dd4b26a2881a3034a0514b1283a51c3245f44c58303135d2636a2881a5028a281c74c95bf1b09262e0a294511faa06340d281a313162634a665259828a0fa41f78a071d323612210d25908424e4c2eb92b4884349641fb8420a56b02445db4421872e16249c985d7012210846df8c811a314aae37291a6a50b08841894421ac4a0cd4099819926e5107620e842122fd496639d81b707ee10543c891cea497523490cc0d92619485610292189fff211c8d94fefa06a118a7e8c3f328f53ede0488e0e9f3f05147ea409383da024a6e9c50308ce03946e94f8981ba3e160f68317059d3e0e0488df29e43353c392840b29593abe393942a811302246f84e99919e386270ec8d310d61d0270cc3a502c60634688967a9bc7378c50c802b299a03bc23996a5256937ee2e281b09ba70ffc36495c69a6b0554aa98db28e1314243844d1b80c200aa686c5852b25204640889aa999b57dc9e84cb188464702049c093062e0654136826502c25742047c08f0292063263fc3ef02b631fa656c04d016e0ae4757828099331c343fd8668956b10548e744af866612bc0ff4715874a1c52559c09115012ab631581ea837751740dd48c189f6343245dca7706022a2241ec58107ee1c940aa93a30fda201e43794a718f11aae3558e110cce3312355c6630cc232da20bc72702b60d844039485286a105a267d2e31172230c07f9485082f529c9b143ad87e60c0463f41758e4e0e2c1f7815b06c61d142158f85037d059e2c0838b2ba902460ba9501075a0244044817502ce0514a788d8f1b6e06bc0da8e012a3e0c1426788d31962105c6f2886b0b0a545a267d39316110eb60448aa502ea0224a7881450122165c2f284f92d5a059c39d81b7099e145c28a96251faa20f40d78fc308261c940da811101b2044c0c781611fea0eb41a3877507ee346c90a85851a064e744a444cf82ea0224a7881450122165c2f284f9035e06d418286ab0a22133c41ec39507163262267c4cf16611aae575838b16622c9c4608ab4899f2c542c28d34882f1984b65409182ea02242cb85e5028a53c404881af036a0c1420b83851f8606440c681611ffd105e0b384cf011205d4a7880910b2e1794298873b1a2605140d781b5060a1a1c20b8725036e104c35587690f02234c43588d11086173c2bd84f912921d0c3828fb7089a20f46f446ab9b7636c42268661266502460b384cf011205d4a7881450b9e15ec292859727263efc7ce8e15035e066445d86ab070a06340488ff5069a07649c089ed071e262220bc409082d22ee6c98dfb1b7612ccb2d483d8cc632b2355caad1ba62bca267c57b0a6205d404485970bca13e4b568167036e0514a788413099e0fdc55996251faa06bc7e18d13036a0e1406c81110226063c0b08ff5107a0eb438283470eea22ecaa592150d5633f21d6c3ad2b2d20f61c2883c9567133c044817529e205142cb8ab3070a06340c88161035e06d47e88ffe95670fdc267808902ea53c40b381b7082605142bd85310e7606bc68981b51fa21a1c55993fd129238649994ab395722c647c18afe907b0fdc88e91c3089a14d441e8d84899f05d404494f10b2e179427c93931f7e3e74267839507162aa2267c5cf0af614946668e1d099e252425986631565387657c8aab118312cc1848663118133365958aff0966133a45dc57b0e4a1d0c45c88bb28b219b47438ccd089a371a355c5cf089a19843554dff87725a2a666c57b0b9e14da268c85510b2516442284d10f012efe15c961897670a1ca3846ab8b0a1aaa408c59b028e116470a8eb1088a2efa1d6d66506a502260ba8bb3011205144088afd07ee3a1c75d88d915da20941d68b35156e0c24a864811976602240ba9501165e173c0a28b17089a2bf42bd83f7033e1da47438ebb11a22bb433683a50a6e1c141a88355065220441ec8acd03da2adc1ca8f82811305d4044814519993476236851323f53336a80873b19673f5495581b4979b3a1c52fd42d1f3d02260ba814502ea297c1c28395031a56444c98991011201f4a464a5f82ea58940b3950107ee5a0c0db873b14be104c7ea8d13179a32cc6e29579089a1a1c9994cb387ee1c94743894911a621ac3a1870524b20f64b3c8d1c979b5a0c70e8dd51f06333252fc1752c4a058c52f9451074a52f40da8d130b8a3f0c0c68d110ab6036403e810324ce4e042788a11147e26f452b83d91d31297e52e8a5f0bde0e9446794cd03190eb60b18099075a4e0a5dfd3812a892ece0ba8167144e28a458595011bfe15ec0a294510bde3f5418581b50b82068ca668db9196603640c6924b2afa200c1c285731292166c3338de6890b058c1d2819287af12c4430417582ce0f5c5d9855502ea1214541872507ee2a2427f8fe301ca29da5dcc7970f65133e0cf9284890b4e4c2aa84cf090a2ee439283f709fe) (q (ReplayFast.packedGroup 6 0x3c52854c3f70d8a3b3a7efc65328453f560a394dc9f8703945714f83837a06fc2d8937a9e7352942f04f21aa46207a78ac86f1d9f03fca2c87830f0a16c47674eaf87ee207c41194a928b25214afb937a938719944e14e99854e42a270cc67904d9378ea51817a934b5a5446b80e513491ef63de949f01fe21cc6f14df7ab1213826f9c40b0d8e1fb43c188d71bdb5214a1a8de3a896169ca9d4c798b060554204872d2aaa1fb42d38c78801b189c01a800c9b6f565446b4c9988165a525dfc155037d230e2c088c2900f1fb40aa85810e4a4a8c40346458c7207b435d45a1809a2efa267c0e326dd12be1ff8d82882f0f6420b44798a5656f220bc2f9085105d60ef94e082cf05d41c5858102b60fbca54842b02ce1c9c7e88309060e105c2ee85e10b4e1bb4a839362882f1c9c0ad886f10e603fc637886b2b0606fc1b1874507be017c32396d5102d05d62c084cf07160fbc20b86fb02b652a4215872702ea17749af85e10b4e16849b187c910d6201442f874506c611e430d8645044632620bac38b07de10ac393815b10de21cc07f8c6f10d6560c9b181bf02ea0d8c3a2819b00be0b641818647095d36c69af8f388f731ee44174d8f8b9614da69ac52f0a5a0ce2686d5bf15c933362b68072994320ac4434815902a1f7a467c13f119d288e2e688c88e6f169c2ed45ab8f9603fc427886f2c8d1226390814f29ae1df42e3873687ab121c75a814501a63a6209ac3d511a1023e1dc808e811304d41e985ab1e2202242c28a231be237bc2cb85e50a4a37cc27c85150e4a37b423386c50912537a044c5ab07a602249c980911bc12d962b28161298d288e2d58090931b0bfc9e145ab8bae022226ac19703810e962e6966c81130f4c04484d5026a0f4c1d2807d0b5604d41d283d30b0a173428385db10e2210c03e9501028a26342268fdf0cdd26365128a2324950e962c2813507a60e944c68d8d081205147ea818d195e0e146d98667143f1da47e343a58b0a04d41e985070b9a176c439886b074a1c9c6868f9f290e32821d2c5850b9a141c2ed887310d604d4a8083d3143e098c099818d070a0e9439287450cce3f5464a4a1f9b1e26361d28145031924ee1e491708b57287450d924a89b3198ca8b44d587a61cec09a84d50af61c944c68de11bce286450b8db128a248642f785cf290e17140d184f909fa378a26ad501131a37920dcc509279a1b142598467109a55c42d5885e826b24ec26a83d3026a2eac39280910b9a142c2c09487173104d61e98135272615546f083d30cc236cc39283d3143628742c481551292100c3b4839127a23c4490c85ef249636344698def00364204292963d1bd904d61e980891a6a142c39d87910b12055410a8f11037204d426c8097205e05dc7b887050e7e1ddc7d1877d23d21db4a0d44d589aa0f4c66644d587a63c820dcc3d302aa3c4426a80890b12055469a85cd16ca141c438884309b2098c0dc866e89ab0f4c26a44d9aaa636da26ad5531b610f5640783d4896f077c0ec834d069e04ccb3041b9889a448a09ac50b2c8a21c4421886f01fe173423a8f1107a605547579359026658940d781b502a206642e280c50d5e06e426c84d501c6016421f84b3096e3eac6fb8a1f026933360588df292770f4c49d85d7272602446f08caf25f62eaa49dc3d30e761e4478a80891e2257d41e98ccd175624f449d8b990b9a38649254f218bae3e0a757d4ff293e21cc5b2935f1bdd33360aa83d30112333469a4e198e4a067c20187692ba64f442838ba909fa23445d6886101de583a666c3d3292a21bca2c95531e41331614a91688f8b452410b916087a71f147cf83d2997308140394cb18f2247025b2d49501210f4e1e98b6488430f64183842887a70e5c1fb838b070a1f14210873b036e0f4c3308ab50f22175c04884151ffe46cc8e3831704aa4bd489d916b05222dd21e9d21907ee2e544a7894d174a1c942f7924b033e3a1c3b488b7135201fc7b5820511a2038c5bd880f00e60f641e9856d06520dfa5b2c7c508421cec65887910bae02445b28585173a32e45e44cb1836e46c41d1949c9713501c5c482f916f5329628685e0993b32c48c74bd78e86230e45c8ccd11852d960aa8bd693174dcca7f85a728d1225e1ef8819112d207640e87e493071984a9c47c5a5c6262c3e289831c32262c97187c508420e14662968f10de516474384750e761a1c65486611f8647623e2d2e3131610845b287c5084211d439d868725c606dc0488ca507d25aac2098661238d1f165b28eaf07d23314b47886f01fe560c3e28c9c9d5f32a47578c9296cb2d9470cd4f11c312d9666293768f8b21ec412842b0b0a19849f38b650f894dde1d28fc3234d331628685071989260e1c2838b13062604925814500fa063270cc0911c31330e0488cc28f8b21bc3e28872a5c7108423a873b0d0e108433385850e7647a43c885d701220e549cb89490612373a70cc14528a2233c0d28a4f1c312b0e56188229f9b1c947e387450b4a52227e3c7252a4936fe18482fd1a952d960cc833493172d946df898b0bae02445b0498b88422d946df839508ea1cec3438aa52432262a6dfc39702aa10845ebc585274611ec0cc946088f70e5c0aa85850e4a4e8c1fb8c7911721ef4a9d85ab0e8a509423d87c896cb108423a873b0f221a1c8f486610cce) (ReplayFast.packedGroup 6 0x3282598c1451d6a53545b1834c8b2316440a38eb1289e06340c881b52bca01249c249db87561c142178adf063635f46478399071e198c5c38d49081a058ca9e8c151aaa53ac97a89da835306a40e349db8e4a387446543ab886610bc8d88433085e0eac3ae8b331afd0eae1d5863304aa10cc21789db1fd20c646729465166246c27f4c3ab08661df4228c25505820c821d5c0fd086610bc1a78ca11662339418a8319191e35f422894111fd235fca5f8b87071a35241d5859901464b227f4cc8f0e760e3c1cc86871a922e1c2cd8fe909263c5cb4d44518eba11446bf4ca1885e5b32598cb31086610bc5998d7f0eba0a1c4ee89db0c26572c3bb85c70eda54bc0d8867926d60c82599c42f166635241c78391191e2e1c0a294d504a60d52599c433081a30546aa87770b8e5144a108b86966310cc37e87010eed2cbe018861b090214d422a8ca10cd52c9e0c4804504ba0424b5e4b1f8c4a0ab4b504b158d12492a584c84928b250ec57dc54f0efd2bae28585de953b0e44a644a8588ce5842212cb27165e10945848a850f1e2cca542cb27165e10945848a850aea502a542cb27163e2a140488a9c950b2c9c597842516121e34aed8b151d562a1457d87cd15d61da41fe83911f8e19845985361835e217429dc14b0a752c9e5988afb164e2baca8f88d7290a4d8458f96430b02160c599951d15092c9e57d84251612540c59395a6a8fb37b446b947699671b2c25996892d291096659842528fa2bea659c425165e2c9e2e68b1e95bb2b0c2144acb8a9e139a48ccecf103d245e1ca8cb2884b109454e85d728662ccc0488b1e9083038c7f34425884a545c58a4425a8662ccc59881a1084a2bac48c89170b263e7458f85e5164e13e41f88add0d8a3f9c46a80e3114a071c420816915964bc47d65517a8662ccc598842515d61c9c1c594c91172516456ec7272a2d1096a198b331232245c0b581a118e64e3456e83e301c62bec74388d511b2213c41294f1150a0e5ca9c842507b206c456580d7163e3eb407a8b2725f62cc2a9cc301166154ce1809600aa4f04ccaa4552598221772a91c5970bc954760af94f7828a0ef4a3c54cf89c621baa3ecb2f163e2cc428594f70bbd3abe2c094cf1d0d209e40f8eaf28fa51642a48826aa2f3e3c56e551582d631caa88c5952a171e24a3f4a5f94be547aa84c7770eba1d7c326952eaa0f0584042937eaa0751bc54e54f982b20e440be54478712511aa24c725072e5122a7bc86f28b251dc56e4f839f0653d6772886ea6c33aec54e4fff87ee3b3ca984a1f8aca155c9b0471b8e3618b43ae48478802287a20ecfff108e10748d053d98c4e4f6216fc68f05bd5386262847f08a5537e14386baa7b314d49f993d90e1d143e36e84dd0a1d0dbe2af836f1d49535ea6891b3078a0f3c8b454d1878a0f248b54ea5916a0844037857283d33a940f454c789ee146aa60c0190022027aa5cc0190022026a852d6572cde0abc14c90a4893b1d6c24e868683af1bec0eb47b7815a5014073c0e70f6e1fba2f9c35b0be552b60ff800704e9529e1c495e2a94b048408e81b1036a023404080baa93b5364b4a5495880e55daa48c86f28b251daa46c06108d5069e0d381c6a913052c06f81b29fc713fc7f15467804a005c07054638c7655caa2ec5990b2a148225cc4b909ed024e1da80929fcf13fc7f34093812a4dfc0ae945d02c2024c7af9462812702549bf81630b36024aa31c0d51d69517618c81d903ba0374163544d85921dec3b68284a8631604a1854258a2658b29b7c19f20f14d8e9b1936e8be74f3c3e182730be6075aa0cc059282700bc03c46698c32191c24186e70cd11f7e30e887908a620ac3ef50a7a2720a248b440bd817a0a1274cd0a71d31501e0af8eb529aa4e34081959ca7f33c1478385c888f317540d084788bcf518caaf41438286179a9e1d38f2747516c74353978aa63c829c7c5810bc1138e424945909c51f3620687cc98eb0ea463a53858b8e068c5b2538383422174ab681c6a6ef4eac00c820e85b3017c16c81fea6df44d489b8239228142ae0d081caa14f429c855829d053e4342855d0a721820aa4b4250a785560ab415090be9d3342ac74c90a7055e5a1274cc2a51d3142ae90d90ab054648ca9b1d363045e08ac8d45363a30e08cc8be46a38e5a0d8a13fc6a304fd49460d083349f1f0fd4ae74ee188360222272c3ed28f5138e27284e30a9e53026dbc0f11f1d339e3c294d909cd338e0df81bd0aa2154c2d785b109ce53643c3433185320cc2670cdb71ef533761e0859d02c64dc4a13873328ce0eac1a182611dc20dfa5b6cce719be4e4c66e85090cc2338c670851516d9338e284934919b12db666e8cdf27524e3c671499b93364dbc5b64e4ba4a251424cdd3631336392a9b7d42119b14d8e0a883d31579266e39283a918ea338c2bd899b19ca172caf68cdd19ce1434a438cd89337266c3c78ce89337175c4cd899919be02446368bf08e6f0fdc39b4f83833e1da4a8e85e08e6f516407f8f828a9706fc0de854b0e6d16ae3e585ab109e151c2725359a9a2398a97dc4ff27f1363e2bb8d8ea5eb1604b414f8d8af23e3270ac59b1c291a9635296d6a5c70e449c248678b0e52e23d0c4fb0f4116a643385a8a5470964a0951238b1e1e2c38b83aa9dcb067ca2c80ff0ed23b9278ac40b0d8e)))) (q (q (ReplayFast.packedGroup 6 0x44cc143863f0be6405c78d94c08be7221c8b38cc522660a1c9d9821508ae11d4434917706960d0488b916922ca00c40bb82a50246458c11f914b00b617ca443ccc522660a1c9d98251298121a66629133050e4ecc434914b047e5302434c621198a44cc14393b3042a115c23a805b110e445c018817700f61eb44349169054a458c12a91710e7e4fea443c621198a44cc14393b3042a115c23a833f22d24594152835b22c609548b8873f0c8e5654aa84457998a44cc22b93bf22d9115ea608cc52266566412a9171047e452c3238457202e016c1289167042a00d4240866b22ee21f61a58341222e45940bb81230be701ec2f987a48cd7120430c873f165e19ac88b8887067e21f473d9164ab33331489986a9050e56648b88e9d1dd9566622b9017198a44cc14393b322da00d431194c10d521204add834b22ee0d147769167047a1cfcacc8cc10c260c9aaddc457202e33148998287276645b4240803529821aa488b95a11dd956ce02d864704520802ad0d3b322da188cb5b91770a6a4fcc41788b10e1e1c3439f86fb22ce0cec8b2445788ae53068b182a522d1115e6629133050e011c35482531dda043ca6080e08273115c01f853502715676031818701355666082811321da45bc02c969d29c1565e08983229ceb048c73a4eed9dda425484782992139564e8999143053244e29dcc04f08be4ee42315591ab2233161558cc4ab2345cc14891baa99b55f477694cd0f720a1c31c8f1b202e0a5c80f4f1b808e3c6aac7c04917ed5336a66957c84e7191c139557daafa44cc1549168aafb0a5c1499138a99b1ee4143959107c2533439d958f052e3bb48da86391eaa01441a581f5237e0cfc1a28215047e095431391932afa454cacb958cab1f0314ac9959107c245b4ac791770c4e3bb431c94cd0e761ee4143957d1eaa01440fa833f042a08fc12a9165229645c4acbc64706b61204acb558f818a5662a66c0c5299a563c8bb9599869606d2ac7d4cd018a563c8b39593868a06d2ac7c2870f72564477694cd07c245b4ac991710c3a120431c80c5047a1cfc0da805103ea0cfc11f91652b32452aa66ceed2b220f8414b958f299a46d2ac7c7752381533614b82870f723bb4ac986392b225334028958f03ea46fc8dc833f068a085411f86270902464cabe91532b330d6c323959784e65656b5f866aa99b0a5ca66911aab27095496554cd852e5332ac8d43f1dda1dd48bc8297238150fe0a7943eab1f0a1c0288eed0c7207d41a282552afa563439f9177052e46faac6d171052e46e2abed167052e46828f6d1ed2b32478a776ceed22e60a5c8dd4eed855e0a6c8b447b98f723bb485382a3299f0a348b450a7a12a0a2c8474eed8f72458c848829722fd1ee677694cf2afa0a2c85341398f7204e2a67ceed22c644cc14e91689ddb533c143804d01c253147758eed01721dc48bc54cf850e013407094c5299e0a2c7788eef01721dc48c754cf9df23bec05c877123815336a6791bea98b5314a669173051646eaa67c53508495336152828f22d153168b19189053245fa79ac535007e048c79a54b58d1254fa971c15925c552ce1ec94c4a95b0fdc767547987ee3b3ca405361872e4d3a234c6cb08d136be3b487829b57533cadc4acb8b5a2b2a6d3c1472abd368e9c6801f004a03ea079d5230b2e52d40af938d0a365524079813b2abd364e7b48f6506b63cda3b5c7251f1d1c0e3b5870282af01640ab817a9b135364a1d4c278f1a17a25cac59d077a064a577c40b037927ee327868293f32e5461389f913f62bba6a5c7190efa1ddc38d95b30eb92e566d18dab1b12369ca808b951a96364c41e93611b5d36266d18d891b554d866d18dab0a86369c6c4c5cb2b4e36226d1cd4b13f227eca198daf1b46309c577cb1515dd368e6c983d315dd367ea4f94b29a9706546a58daf0f160edc6cdc4190871352e6a5841b0162367a6a5c78f1b5e175c0ca8c270122367a0cacaef032a27e44fd921901d1065657789f90d1227ec0ca8dab1b3e36243b48d4b07c632cc6d180f1271a0594a9f885c9967173427e8cb2832b367c4fd89f903424d840ca939315dd06566a583e31b121da43c78daf0e4a366c3d08aef1b6e368a03ec59d01a603640ca807d299a04ec0ae9478832b200c0ca53a789d61b529a2c40108162f9a449c1df03b60de22f8c6490d220b9ca564567a79e1ff49d385f1112509862b3855b0ade1584327826109261a0a842d08526a612049a2529d8e4a1e12829d29d0902414a91ec4812479560e1fa86cb0e4a57eaabed16322fe0a4489a49198d8e24647e85579877202649bf554982c255ba20bc3e7082d05e60bc85dcaa8b21dc34e93e905015506390878d0b161df43bb86372a731db435d55178f16184c3ae843d0d525722a81cf2b19c953ae00e802301f531de2e78c76a97f05140c7541582be4e327b9c163070206540c880651ee55046083846aa70b2a5c0488b04934f05144d3523381b2037476a52138cca2c6a4d5c16100cd0f3e4d5845c85c70f3c171835f1a7d2d960ae8b64a4031b1c3658d2e99cb33945b6d43319d22db455e4fd78b2e3f5a7f4c6830d021ccca0a4f6f9fd258247b7926a9fd3484c919828f240138762c7950893b7058c1da94bd29aa3ad42ae95dc87570eac4ed87191afd32860ae8338966704ccaaf49db93b6) (ReplayFast.packedGroup 6 0x2cbc4428b6c965f4d74542488589f22cbc3308847110a0e449a48b74965f341c680949519fd230646a884f11812a1669e8d312aee34aa53ac6611f8d26b63e089a5135a536ca19878d07a629d40a88ad1159e0fc456486c7157926b601f87c1135a0544a05855f063926b620d94430abe104463949a58f8200fc4d28151286633e41e98abf1b6e33dc6798503158a335a4d2c7c1007e2afc3c685d71b6e339436a920123e1246639383ef02b63aec6da488d9b3e06023e0c03f07a650cc44687c1180a2fcc60185850e4e2fec48c83d32d5a17a459e851502b206e45fe49198f1a26940a847c18f8250cc1e984751a5624640a8878d2c9a49b469b4919a86626b45be8cf91a7a0fbc1c4891916d926b6a198d3d19f226b41e947c187a6175c2c280890f1a3aacb0d8a8502b61c9c3e08b7b16ee06e45ba47c18e4e0e443e08ced23612a160488cf0935b3aac2cb81510bca34ac1fb85152aee34c24d2c7270716532445c94591f1e2fc2446d43313591c4e23385030d8a58e4a2247038e261c0a01fc03f0bae33944468a85272650cc5be8d3d1d563f5ca9186c702a20c7c343939d0a2a0c0436a92e0911b26940a88eab28de223459e49a58bae33944d28a85a9e229d24d2c3f508361cec9c983d3011216144d28fd72a4613b49ce84f90a2a0e544c695831a5d26965bd8b3d158a36dc2818b76807f2cbca198b7315a250cc01f8b73180a05541e985d719ca0fd420d8d3d0d8e2d7c69889a50a0616c45424b5fa86634f41e985151a5614245af4b7387a6175c67283f5083600fc5b9808918061b1c5644b738bae33944768ace965f00fc0a8878d2a820e8421e88bd28662cbc4d6c5d713592cbe3c685e928660f4c2eb8ce50a2a0c6c08a92010daa116c3439084807f00fc4df89c1162a2b3a01fc03f135f05ac9c6403f8bae3394363803f09f254644d7815111da0f4c2818ad11b6e34c2564c725072e5b2494e4ac587ea54ca01fc5d719ca1b1c4d781510602038c01f83231b6e043436a91dc935f1e342f493a723e123b61cb8f2a91d752b4a2948b381e24e32445c3f128aa0e24a4048879dca54c21e9c88707a622cc0a88f9d27262b3c2eb9433111522ce9c9878f0bae23b447588b318da2a3a4d6ca8f116722cc563488b958e2b045688ac901220fac7f38a8f01c650521e9d4331a4226b44d788870bae0f4c0a88c6d11150f4e44383d329b62fe21e9c41b286634841e98ac4910f2cbc68f8b2f16e6221c0a885d7286634841cb9502965f2cbc2c988870bae4e4c7ce85e5286613e45638ac915a2024473d8769158139ee3628a8f288a2354427961d01c633be9c690ab02d61042662d4f30f052cbe9c98ace910f221c45ec593281522ce0488ad0911b175c5ba878f01222df2443cb730bae1e3c6908ac5110e222e5fc80911a31221e3c78d210b1226b44d7946f19de33f4417951f0ed20e440ac88d31f8e201432d939d0d460ecc18d81f704d6553442e488599e60e445bb487dab961a0a43cc1331ea920be20383fd19b11feeb39833906aa004c7ae47df8e32184c3bb871b2a711eae00f802902de4c22335c14502e919a6898822f22b1195611691308be7067c9b945eb86d2080a22bc05308b90dc610693570416181c00784b4863b068442e9383009606ba13cc44d20e9001666280050d52564a073c6312ae502d605682ed09ba039c13c400982ee408a002c31d0012001414782990d520a1c77691b522fe468431f93b31e36085412a823f203e46e48a9864700b602d48db84830cd2221444693cf0f5608041ad9193067e446c0bb803100f502d6026811301c222f405a81ae863b0024002828f0532331435482872b2646d48bf82512765075e2b983710ca900fe877918b274e4612004c005051e0a6466286a9050e564c776917f009a002410a825304aa08fc80f91b922a600fc17290f301660414070403f8c8e120401a86230fbe21e435796c080131aa466295931dda01340028299051e45fc1438e9d2d6e46e48df80092236075c8d0833b2326048c8d0803f0a6a188c14391c1086a0c74434963f105d0c76240831d203d075e8df85350e7e0bc423a8481203e043c0eb42f1807e4f620ebd1bf0e7e027c051806300ca53dc5aa9153044e3342004c299051e45fcb5b91bf050e3a748dc8345067e46848c9800908ea120480f810f028a028a004c6fb0e7e0a64147917f0c460a1c004901f021e0c9c38591c1086622ac8d987c305e1002639f8623006a08f400484530d5e1c2c3fd85ea801320bc458870a800b331435482872266115c23a85f322da00148b38eed22d20a948b18251110e0d1488b40058d523314899845708ea17cc8b686230cd621f48bb82871dda45a40268e9d054a07d48b891630bf21cfc4439117067e459437d870b115622cc9e787c3106200248a5888b08a6001401a81d7202e0d5c095488b8d523314899845708ea17cc8b686230cd621f48bb82871dda3a748b8873f22d201341529163110e445c19f91650df61c2c458888b098a1abc8b785eb022608f40709017028a52e2443ce9d22e200fcad0487d850e18f40fa804d1dd919ae2f9916d08ae11d46629133042a45a4152916304a608fc80b914b006a016c43e8cc5226645a4152916304aa45c411f914b0c8e17cc8b68253202e0854335917690d300fc9f945f3998a)) (q (ReplayFast.packedGroup 6 0x28fc2cc84e08f57111423087aa9107111423094331ec6017442d85010bc1216ea1989dc8ff70174222846107d61da43fd885b110628ec9af886f28b25a544e74883888a118402e94331ec60fac3b485010bc221bca2c96950f82278242dc8252866247c92889bd082e2772404c1592a26547a3fdc8090f462094222846128663d8c1f586110052166427083390ff627dc0ac8389294e109c21581810d4604cc1ec82210e320d4c4de81ed13251fee222846107d601743fd88d7290a4d7c2f0850514c51feea8f87c113f1113e02e83e9014a1f3c46c844f0f831da4aa7444f814a03fc4378543089e29a43d5d35f14c5162e1c98c80889f16542e880a50f9e23640db81710ed2113ca8587aa889f1c8c1f5878080bb01744a2844f12d605542c58a5b2aa6282a2c5ca0b10b61e242ca844f12d63aeca3f89f0889f216c227943314b5113e02e89450f8228842c589f1071205642278589034251822c5c85b089e215445c805d128a1f045108445004a007c0b587fb14b60e5c39285890e861c142c58a5503424e340d780fb02664e4c5248f8d146d1fee39987fa889f216c3e08a2128b2220c4b58a0b0ed20fac743951f0f02296c4f887230b2a113a441cee51415216e5058a5710b629549af886f28b22754a3b8a5890b71f045108a0b14ae11142308a5b1d5e1734524405d90b627c402e896b1d76282a42dc85b29e2295a02ec85b14ae165c2e8815f2612220c4f89515271a368c1b6805c9107216c52b859702be17441ab951d1e65216e2228eb114aa172ca6d896b2b4e282a3efcebf1d091f063e089f114161f7c52b878d003e510c2f4855f105e3aec4b5482f90ba50449c647df8f8227c450587df14b656fc45f896b0b96277c52a47c187421f023fdc5d10b2a4c223efc3b70f831ab448a475dab22564a270c733089f17540b5930886c716fc2dc857283ef1a3431286b127625a9a0f7c7330f2100564ef81ef081a00546be89f91aae35e41b181f71b010d8e2e588be83ef184c1db83290f1606840d882c30fbd00560fb8363002a10342f3844f1a8e13846a645e78a162b6a227c44f2a3e354c6ac84e1ab720edc38c8875114a545a227c8d511ae2294a4295b91af60e961db87192a2d0d8e0fb81ef075635fc194c78b09c107de0f7840d07c61c9422783a506c635246aa83ab2a3e05641c8876911a6552c7e3949f100a1c1432d86630d460d8464781f706520ecc135952706a10d8e00a84250e4a005420683e30b960d8c3b494ef2ba65a1c46888d309f22b64336886b293e2b4c9b28f3b02b20e44aaf865b02663ecc29c43a583de113c1d28d5506c6354a25bd58d2135113e2c0857b1aed0e9600a842507c653bc469886b0ed21c940f78015081a2b7c5698a770b965a1c26c815f15b255e455341ef917a0f8c1d2844f096e359ca7788d3100a21ac2068d430e5a3aaca05878d170615d40ac839126ca13641b0870519120ca43be87770766328c0f79538896f113c3c788bd1ad1113e00a840d15a6005457083a52a3e234c435872d096e2a743c788d1089e19b40d081af02663e346b744b7802a3aac53b444f93be0e942068d791a8e27644eb844f18da2e12227c72d2a3e234c4358a9d0f1e35ea1e5d01720360f2480f43a5802a2b521b1c5cb081a34fcaaf8133028a2e040ac83912c76528cb2441fb8ed24f44a2d964883a71b148f8401583a607ec1d9801486570d1cb3481f4802b494400a41fb881a07ec195831b0d121ab458a81d91996025c1d2432ba4a200540e941fb876e1e2c38c86131d9210f438d875d2c260c6c3fd950528c9074e20689c7138a2c520e7c3b50cd501762cb94b12a45009e0e98649110500561f18547162a180400a88db12fe2724396876913a2501c4ef893113ae118c0ac838d0afa009c21883b713c6547c7e3805d11a6087440286a280bb07640ef922103b248dc1e49654804f173c2be8525071a05640ee81d9039e009c1ab84b71f9e215442d813318de1e8c1b0836302fe0cac0fd80770796086c02e844f244d151e0d081af0d5a0d2442e84311e1e1df2270c3b708790f4e071938c874b0994ae8826c825322142708151007e0684a37955f0362036406987c1105e1cb41d2856f02be0f4c09489bb134226c449787690b9a142c2c195d287a700fc303860d089226f43688f570a8d0e96396803f271a22cc07183d302e226d41d28fe31366179a1d2c9bb13620e944cc43d3807e151c1e98fe31a5920be01f8cf5133a267c2f388571166151a3e0c3e3105e31cc4ce899f0251138627083eb07ea3362270c4e10f81151e4d2854719d526963b483d30b9a26947a88b76934b142c3b48583135a5914679886f0d8a2c22270c9a50836104485580e301e213824d2c16b271a22cc07184e187a613844d247c1807e1f02542c5050d8a36aa4dbc301198926d64da89b70bce2dda4d6d51f11ae52142c189a52c6e0f4a4d2c9b5136e2c522a3c03f1a0a33fc680882f0e5a0e9466c44e189fa1384424884f10de2354b228549074a1e043b48cd889c312cc27e85cd2c3a138436585470a9e58ac66c47c1937626f458a43d3936226cc58a403f807e1f044d289ad07a622164df89c116290f4ea19872d07a636dc2eb88850f1a054459783f115092cbe1c594c9117251647c78ce4910b50cc1e98db72d5a510c2f4855f0aea) (q (ReplayFast.packedGroup 6 0x49bc14e92068423036c00f8211089e14fe3c6940b0bd2157c417444f92ea026406d82110f1a576c78e844f1dd22392227c78d2bb6259c3308eab125a005c00f89550142333a108c05d042225c44ba85810ed21b14a2288d7290a58dc4b4421183a6113c014861101b651bc19c81a10baa026402e860d004a181c2ff801f0d9e3ccc3378681042214fcaaf847929d221741a2854708621dc421a90ab0e42494408192330252220493d89950d5e263a390c017003e026c44089950d8a59f22a3c0990bfe181c340805d088a005c00f877d1e1e0a0c04d94730a3e22fc7fd453f81b651bc04c85d5089e3ccc22284790e4210f421b876f038a14fc2a3472181b61ab400f802501f6036c42e860d113a1ab4222946f013217542278f330bfe181c3378681003e005c04d94730a3e00a4308833900ba42ac48f84330e423fea337c9df01b60ecc012801f0d5a03ec2a3c4790ece1ab4afa805d21560f8c48f87210e4a574c281c5cb0849113e06d8025003e157c9c68c730a8e03ea0e9c0db090e03e20bfd56302fd036e227866f0a06036c04c805d0c1a181c3a887a10fbe1b3c3c881d28fbf3d0444188e48f4302445278f411221113e337850301b602642278091149e3d04369cebb11f5113e33780db0132113c4fb8f4111f5113e337850301b6113c04c87510da625c47a088e48da71b4c975881e8ea324947a08a688da70f941c584210da623d40d08f41066a26f2390c505124919be02e844f01b619bc28146d387ce51ea337d3c31d5e13f42e58d0f149915062c6853e8a070264227866f14d6017406d85410a0519be04c80db272624aa06dc50101b515164b88091149d14060a784450e42151206dc44f01b619bc04c8f1d00ba183430385011476298c33086d28a03113c06d866f00ba140451f8a430a0a4e8cadc450181b6113c33792f500ba1d442e585012746176a3a8c0db01323c7474b860d0c0e29a402e86d38d9e1e4436293528cdf026402e8a6b0a0729bc53285052b7221bca2c88b881b7113c337875101b60264369805c81b71d4402e80db01f20fac47086c51592242a06dd251007e0c1c74386c511aa22942818a3309fe036a281c50312f91d4623c8767013201745218a6f07d61c9452887a113c119be2eb80990cde25d4537809114a119be227809900ba19bc369ca471172235442793cd14a519be02e866f12ce140c9a489688cdf183430386cf01323c74337805d0cc21b148f2466f8bae02445194469a5264b14147932e88cf0f9ca59444f920e017404c8a2f0e4a1da4234844f1ebe286450e846709f612ccab886cb1399113e02e8099145e113c51484691312005c30686070bfe007c49e8a2d1e821a0436786630d8a2864050807720fd113e04c805d0da619bc22746d389fa2872337c5cd1439113e51787250ed2160422745418b1a1502234c90708d23e7c49e4469945a11a404c805d0c1a181c33784751e3a273436986c923c91b660cf8dd28cdf02645178589120e286402e80991e8228a42828a2f0ed21b14a2288d7290a591450e4469920e0264517805d088a111c32d866114323d0404b8a29095616345128a1d0b961f7a227d5d3080227320cad46f0329084e2bb866e820346cca68919481330264a19844f00ba1da40808a29127a160c109896308d227b439683fd1452017450e85cd26fa28b2234ca290ed205ac27085991432119c2808c73271a0f8c07184691399084e04c844f020224f4a1986d91451040608087510426256ca3789c68f5723eca3788e4842704043a882130f560ff439685830ed201743fd80152156278407185050d8a36ac2a189d88ff725d49be85cb11091eae080885a8ea3084c080943313ba1b66201819f2a7603fc3e7886f11b201743e087aa8427040404c893282031d44303860d0db2009402e9433003e084c08086cb04261834012828522ea43ec13780e52a86256418c918a84271b2c2008213081a472a109c6cb0c2200a4303801f0672084c1db87fb235a46741ad915c8ff727dc2008769196627ba3a8d433123e01742008769196624421e0cec7214903e60af8da2813303e404c8751028a0f04014861106ae0ce40da818d069a0d445b1874f08791d4607c83c10052184404c835706721674a7b857102be1d8459884190ea103e63fd844f120d02663fd844f120e1fec2ce943300ba18340128607003e206c47d8e8509c203e414286d90132147c45e88bfacbe14042828b188133026433e8ef6917b3fac7618f590d8a0bb4570481b8ff623ec1e08607003e058c7428733284e083c1bf833f10351feea19844f00ba121c3fd4885888a11844b647fb888a28a42308a250b96287451687df8966250a227d4330ff6113c4a58885117a1f7c7b348858ff6113c4429433129522f602e87fb12e2113c4968975003e009400b80290ba23a144af83e50836183430386cf08261b148e548b3a8b656e23fdc05d116611143fd846112da4d7c437945912ea22e61f587c08ff70fa402e8f832b4e14142e587fa9167113c02e844508c222144a3876907d622ccadc886f28b25a5449948b380ba14144a748858baa106c742946c910705ac6d147fb888a1184531444f87d61da4227805d088a11843fd896d286625c49af886f28b25a544ad47fb87d61da402e94330ff6236443d96952a3e1f0444187ab13ee) (ReplayFast.packedGroup 6 0x30724eec9d5274a0e1e1c98387172d27660d088572ade3eb24ebc6230076114a4eac9d516ba4e945b549d593aa32541c88cb493ab0e249d28c9e92db187c11a935481d715cc07585c1020a043408495690a5247ec4b642758d220b9c13a40eb821a15cc0758f048fd317e46ba42938156086c14987e881d715cc4ea810d0212129c2f280eb0b7a14a47288f0308fe131c7088e0d1bc2383cb4b84ef01e21af44758c4681d715cc4ea810d0b7a042425385e506360c647288f0308fe131c7088a31196e3464707969701d613bc9d596b9000a3b9c786822912e23c224eac1051d05274e017933886d70dac2b949d18c66095434149cf8b32129a4e6c50523c108461089098939756dc2f249c99eb657d42bb857d17b9271ea6b9192938b064465f818c936b004c04f43e796860f9c59f440988122f8a4d9c77506a926c636f868d099a1aca295c1dd0a5a14ac34e86390c290b6611182d88fc7088c5dc82d8873b0e7440687e2935b006436b49a58c5207aa4cfce7527ca09c24cec7eb0ffe39d24cdd3c127c50f3616b83cc819f0b5c34880cf04e926662e081b085b3191c16c499380920d624c7c5c1035d262e16d928492e3192c4b849898aae044c2f2497d86d23a024bac5c1036525c6296852b0c5a56924b6c52908b925ae021852b0a5e02cc68d481d9da605dc73246cd9cae05dc76645598aae1562287c4c50a1d19263248ecb103a1b324adc28b21a125564aa895b216a0a6485f495b855e0a6c9354955a18249cc14b92c092a317e42fd86d0929f14a42e440f7803e009407b494b8af251d21b1c36b06da0d8a4a3c26319812516588850b162d24f6435949f2a1d24e6215942d0f0524ce00d802101ed24c63689423281d01ee01981e31c9201ea429c03303c51fa634882e706261fa413a450f90d211fc9da88530a1d245656f8301166923d648a87fb11e924be240907a922b24544ad89dd13a61734ad389ca922b23d4472c05d01e2206a46dc48108a9209e1fb882687ff0ffca3e436f8ae20dba3dbc2ed0f6d22fe4cd8ce487ab0f5472548bd87d23e0a449c5811f9922162c494f89107189c79a48698c46538242dc0812849008e01280228f2b343c3ca42138b9a084a426c62710d120be1268e688e4305b4390481b99b601723fdcf4700b91fe615f8e8c8fbf0b1475b40c181824f223dfd3bd0c0650023d0c1592bfd1c2644993c6813b15ec384400f801e02723c9c4ff269117be2c1898a8047008c2f7477f8b9e1efa3b7c57f19491d462c194fe8e43021c90a4713a362463c11b86cf027a40ba367d18f2362087c8b045df809e0df4b198bf68a8315042ef9375047208dc82545df8a82411492b823b24b915062a085df0442088c83045df8a82416c11492b68a83087c113822520b907262ea85c90aca07221e8c4fd16550b8eb258a868423476c26691d0837b1894b53417facfa05fc36f86e323c505fe8c486db230d054e8e4919b22e60b8c8ad40fba3e2478436e91ee81f347248e586dd2389036e2fe9546813303941f981bc80bb026406d80fb01f201743c68a111426141439040db81f2036c044821081f7036c04c80fb0132284c07c80db00ba576c508858114121b3cb1b40fb94261cec5038f1d2c2d03e606d80fb013224e407c89ff072e1d4423c87670b12017422284470a82157c0a9816b13d20f4450983f128ae04cc3628fc711a62b2432d949f02fe281a2a0c09901b61d440d0805d18e6071c1f180e314263f9c504453f8cc2249207cc751013203e4508801f0a7d03ee3a880f90132284430380db0e76057c2ea85972612184439c85e50342057c2ea85972612009400f81c9038e0db407d810b2b0d121e42688d30e2503e63a885df0a82121c07c854181b6026402e8541140e51bc4f4872729f6272a2a0c0db013215043b78d0f14191dbe2c08b330ff115062a08b33013228349af8873293e036c49c858129f251bc4f445418e0a11142a045df813227fc02e80db0b021dbc2ee886f28b2177a3b7c5cd1411177e39289cb09c71b2c1fa878481b7036ca1984e301322842271c0db09c6177c02e809909fa173425984450efe5a243b7878507c611845068dab01c642aa3bfc6cb13951dbe27e85cd0a92153c2ed95892875177e04c8a0889c71d442ef89d300ba294428284e28d9f21bc42492771395177e06d805d09fa1d442ef84e313c1177e02e87510d9e13f42e685df10de42a427e85cd0bbe21bc424927713991b3e30686070d9e0174362878b23e11d4604c89608e43138c4e546d98b9a12ccb448b090efe21bc2a485da8da7166425544e381ca1b2c20585ab19c5084604c890083a7039457740db942a026602e8099042229bc36c8a6b0a0a036c36989790d8a074c4a885830bc221bca2c84e32a3e038cb4689fc83a7026410886d303a625e236cc05d0132084453780db0d8a183430386cf0f1a502c2c98a472c9a299422291d5089a294a369c099042229bc06d805d0da629ac755878d2bb6254452381550db22792369c0990422067c3b4840328d6173452946818e4a16043b48a4084231b4c340821100ba1c843a8942112951d4628294f5271d1c86a10894e8da7036c3c682110d02017430686070d9e47c439286c527fe253a340c0db090e111475882110da653c448f866f8f2610922a3d29124ea0a74906444fa516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294e02793068e2f1c5c70e4a07940e3862528c3bb1a95293e2b58b64949b39c4256464989ba0bcc32448c18d9623042714a4b832e1f0244dc4470892226a0ddc3e9037529260b6820506fd291e184839329c5284e50987368fb70fc43ed4a438d962304b4a4a418e660e9c3b04a3f89e2017251dc3f515c516de2e385b6946f0fac1fb8c3694671c14109488787ee221a518c3f507d63022517c0e309e5288e156909494430e4ca4b4a1987ea1b2c2718acb2d29284e17094ac942312e428d4a0d87d610820f8c1f106a920361c4880c941713e4ad84a0998224d7a503c1db03b20992133c20704cd26de36383f5136d27f63368f8c93ef18dc25449f1a36a446c42691be93df45348c38229203127b6180830917c527a633286f493cb122c07a802a93c313fcb0e49c78b36025468e498d8cc626324e2c50b0a0e387a4c2c3992bf1256e37491d892ab255471c86c71ae1255636586c51af1252ead5851c9267170c3bb44d5833e1da420184d4913713dc02e482d8146418a406c3f10b06109c45394469017202c4068c53113620346298dcb28de36741fe89331c6253bc469949f105a557a499c80d18a606845268a4b0f1606c458a83b70c260ca46a582c306411f363c587cc901b10941ea8bc51c5e372c67d87cf11b21da4406480b9bde202c21248c388161b1c76748a78b4a2b0a44dd4db1789202e4058c53149a292c58a480b9c5e202c6b586c706023ffa405cdcb10162f141ec8d251e261092405ce2f101638b41fb8ded0fda235c406d4831ad5202ea198e311dc210923edd457071254d23e2c27f20211f0620187c08ebf141cb47429ba1aa4cbc14d929282f3160c0bc470fa2ee451c144918c889f113c3af82910e1d1d7e3af922e8f430ecc3ef476580b6191cb10475f889e0a2c90b470fa5160a2495e46fd8dfa1c3c148829d22c51c3e89a828b22651bf689c9169051245fa348d20f0d224db49624691abd20a2c90f44ef888e1124277805c8b233dbc2c8869105160a949054691a4360a648fe45919ede5824155932684b3096474e4503816e0a0c9c5877889a70edcaac43dd850202fc0d8439f9e020cd21cdc5cf12950dc644f827f0ef10d0e1a1922324fa0a249594343868649a414e91fe86870a441459210816b1a4405a4261918653b20c8c1912c0e100460a420192aa0804130828d12b50986100928f054642ea100c2a5054e0a3c85b41f7991e32445ab880717c507a67758fd305da3af20f1c7c5231d073600291aa8323581c619418ba9361d7a0aec509089a134a0a4c00522e504d62ac940a81f31da41378401026a571206dc697281101ee3b2870e80bf0d6c8ca403d802610da016c19102ba3f3a009c319062a2aac18a831903c6004c21c802d081a00f454689e1156e54f428195a6805b00b401ec0132d5a2782016c02d03c6004c21c83e306320c5447388e9157227845548ab70e5a573c46b948526be1644212402d86320c5455340138f4210cc0f18315050e106c00982c105860adc01691a32276425cb5a87d7101a20641cf839b06ae26cc39d91b307ba0404b39834301b62792016c013062a0dc401e81630866078c160831507b6588ca14805f13661c0c35b86b902921c22009c31500260dc4016803c80bf23d42008984807b2d5c2008b5a805b10cc4ed4013802610cc18c8315155200b44ed8b68805b0c5418c84330026106c0f191a30736202c8e4802d09f21b9c07c91c712a21e2c9ef402d850e2aa417b91c5007a472c9d390f514e600b40b19155061e4dc49bf89c7157500f637e86db238e00f463d84a10b3a1d247b9403d82c64dc49bf8686805b4f3c2b3805f040245ac3209422802710cc18a835706e247240e6801316763aec5ad401383c610cc18a835706e2468c18c802d2396080c217915506b6465419c96730036004c09789c4805b078c8d18357005a0c6418a828713d227b48aa807b031644740fb8fcf227624cc312803d03d243d20fbc2bf1d69062e77f833f2ce606140c5913b0bfa1bfc2b9862503ca09843ed91c71136229a03dc18d20420cfcb39805b227617f4302807b08ea07dc34186db238d27b6740820d031a1814b3949e986ae46541ad91551cee22b48e381010db632a237ecb570d8e2da20e6c1e3062a0d5c1b889e10866588c8d183572996057c2e381cd26ae45541ad919506721bf43bd49e5a346471c39f91cc93c30c6418a8a730f430c5418c89e1156e2a9c55c81e313ca2a343c7946f15762aa41b88f7b0f42234a4f2c3150632278455b878f13c72aec0488ab093c30c6418a8aa713c22a345558ab10812288a4f0c319062a2a9c55c946f1562102455485cd19c122ce4599476938f2a9cb008aae92ff0d347e781af00363fd2442c50b28b65912217c60527d9102655c850b1561040608094d7138e0f1c8b243dba68a3a6a1b8c37119060ff464243718802101c64941e3885e10d418a83a103c6473c76884091905078e1d0842f086a0c54143841b2382473c1ed897f19060dc41fe81e287b710d4217831506320e845548407239d0d7e19e81b483c745841af919f067a0cec8929149007a0f6c0f147878e4e4d2a26ac4ef09e21af407184d50f0d0efe1df964f03191e86a4f87a1105b04cc44244af8c46275c41686b4880b1b74372918887f3396460384af07f2101461444af895e) (ReplayFast.packedGroup 6 0x3c443374d0d9a1a2c0270ecec516492d5e5ab8a9e93c7278c5464dcd868a0b3a22cc14708b237320fcc2ff03f11a062e686809c3308541a28431086a42ac29d96bd03b63ff44404e1581622c8a6e7c0b11b9d09e62128b25163633b413c4e1181222bda707cc6b2c8631626e6ce15270136de6198ddd012237326bbcaff2c862bda456cd7715d90bb6b3192f283f307e492d88ad04064d5c93c92e905da442a69bcd371b6e404c11d91409c1b2f6c26c8b929bdf4454111912096bb2d745f54751a8d21d426f1cad308162a4a6e9c0b11791372e11190149b6f34dc117822d204d36d6549809115d103de07b881a9b63160c0aa8de3289526d600d89b488a31c642698613076e0d5422883289187230c66c4dab808e01141aa4da3ad0e142c6234d9f91862b526cec6070c1a1b442774d8983be5412695c7492879255629a89549a4b1764286866524b133b69fe9212871f2b54569838f15c532e61a58e6697a31b6c96d45038d22140c8fa4bc39786142c5e84bc3979214145e14be38a1a1984a1846ff877607b438c8e532cea1bfca014b098e0a4fd2350cb012a3e2bc22bccb0915f5027e125809e849b093435040cf851a033a25fc579097d28fe51f962e911f0e4469244fb8726223a0d3c1a709f526c608389b08c3314bc676456b8c322f8a0b6c16d1971134e3c584d281a3090c068436f8ad60dba081c111020628fc06c80d3135500b638a802c8ecb08a43b249d38452274a257c4cd095d0e3e1c78d2a97a313f45e84d818a162f2a26cc40709b135ee18c81289af300148e44d218ed233ec0cf87c7101e119a0fdc3f703f52016a4f8805290a0d845b8d63b1b622dc2413ceaf1809169e1f58d208b4b3b8456641fb903e209c07f94590b4e1694a1b40f98e4a100407c85a703f535de33181fc9aeb150c2124d738a6a460a433c0770a1a19944334d71800a47ba6b5c27d04fe41626afd51f13f1353603280a09a970384a3880b30aca4e326a4c3f714611f060cf87c0911f05c4447838d1b29351e5a280891769350e0bb901894871da45214d3d8bf64e2269bd019230e08d489a4d31a70a2c3a690c4031a4134b65cc8403168934ae3b483fd2bf116162c28a749497292c67d4d258e4e54b2584c3f7161127960b5926713ca071a1b6d47715c50dae1b6836a979b0fac5e641bb82aa06ea690c40118152efe0718bbe9a3b40648c18481230d346e17c8a769a2f223c4ea4b3b96762d1267fcc730abe179267cd3f70bc933de0029028994b2c6c03b8a8a95672acc538496d806608d42418e5512d91a1623a86848fc332943f04cf58d2e505a1e8c3d11669062e34185990315236e01a88da99e7040ca4644fb9c56388c71984fb1c7933b60d185c899c3077420884b483171c440c547e1a63e419c2409318834f5a5c3f0416582ca069a66dc1a1082528fe2238449147d26c6162956c832715940c94311aafa4252170c62305c21b7c15389b127ae0c42156c2ad21a9335673b806f8ca23b74038806e999f194c9bb4ccd95c21b2c5954ccb850e0a02662c015152115c62b88ccc837b06f402d8e5499874a2cb3590cc89d7192c275406780c6019a0ffc00103fd330602d941280df01bc7f44cbfa5e21b5a40ec81d1f351a7e32586d50da2254434f8d1527c132de18f80dd064932d691a829525213296652931b09064192652c47d08fe41a262ecc5d2651324e81b906b052a4132648c6430166567c0708c8f8096557a629cc5326413206943922d052a4c5262ed231052a4a32629d28b052a48ba60ac63327bd30462a183e09357215c9c6416194921062068c0471e6103360b089ab1729000e066800301a1301e2ad84f697f35ab4aed80a297ef1a343244b739f923ed429a8ed28be31ff42f846a18ca21d6c5b9409f80ca010c088809e85b70b6cb68449f88ea117a248c6a11139033e05580ce83af00cc727896c813f567404f8491093e075a1e8c3d116452f8e36d8e8a8f634e1c3d88ed8978b18e41608f1a819302a40644bb980762e5e2638d1701a12e162b387d103a12e0e59782c696f72dec285948a831306240da40c988fa131c30e80c896fb52ac0d84b7b964614345884b778c6e55ca5b9c74d1d492d7e5af8b4689d713ac7ba4b6d850e03824d6c9ad2ab50c9e143832696d7486479f47e18fc2385c2848e2896d314245904a5b8d8e296a5b2c0b11c8d2d7e95a8bc096bb330c66a4b5781222c820ddc19f03752cee5d5809117692ace5598a8a966755d4a3b4b31953e2c840488b36965f1a7435293e905092c261f58a9495f72a5c2018af295972b2c6218aef87d630d2565c3f7080636ea561c19f28812a760488e4694df2f1c5a7809117b9054e0028152909736f40448c2889bf12cc36284ff09bd1f063b4934311a21f0226fc8611096234457d84de94d300148dd429f853e44e2511d1bb144644e2531c2870645296e3628d72881b103421b4a598816074c36595b493c31b144f04a578d8e1b146af4a438802290a33fd49d25f5136639295cf29ca136217ecadf05fa2ada247c48f0cfd230662e88c1182d1f96393838b2729009e01387e494ab0fd41f58ad4945f12c451744e389c61b2c6c446d989fa1b6225dc4ef09750e1e1ca838693bb106c4ee450f806a143a46dc61d11b50dbe2b2836e92db00cc4b649d7899a275a434c03510d1)) (q (ReplayFast.packedGroup 6 0xa7618c829d0556462218cd135054a450a18ac2af25cd0c468489095053a422a0fcd17d04764072049d57d2cb20c42007c00f03f211441d5838d001e0c640fc841b0d5a0374b12925101264bc47889219027e10dc2d18dfb02662dac4e483e31b6e29bc3b484071ed62d742048c691c8e35fc71a8e43062a51dc6858fab11a227f47124409930a21e21d5c00f03f21e34764438d801e0c640fc8407081a102423c83ab071a31ac5a98c370b063064a3b945b1c1d11e600781f908a10e3620485d7001e0c640fc841b07560374b128f11086e04cc22d83e3071a0e945ec8ba71b0222cc5c544518f163b22204c00f063207e4203840d0b02175c20d83ab0e4a102435680dd2c4a4bc478885a316d6116c7b58479100e329422887692c5613e4a528da288a330b45f38451181111e639285810e76175c1d284790ed258acb4384f90a1652945db447996b62e045ce84518a162632204c00f063207e47a64407801e0c640fc92511cd90eae2eb8092874b374c5ef4093801e037418c85a325e207e421e878b2c4a1ab409d80932926045cb6c8120871f0bfc4f4438d8b061ef4a25815502f621bc03a80ff177e045a1bdc66d26863e3470d43159afe2f747238ddd1c6a38fc0aa936e84f3017428984ee832b13447c6418b96f62c5c5b48b3480df309caed851a807b1df4a5582c3036100b62df85b90c9e54ba009c5cd1c6d003e007801303f21e2c3e6843d062a1c64309845109a6362465c86b90d6e59d430286110315004e007878b03f210f4009831511023c6478b861308a2134c65c86b900de1022009c1f9001e1e2c6cd400f801e00b41bd803d0026065459a8eab0f1a576c1c68a88807b51bc007892712562bc459b8c6d0f1a576c1c68a8a802700b4007837b10ba037ca3792f103f200f43a3940b184e3aac009857509f211e41d5838e807b1c9448f891b15be2bb459089ab080e038c7f189d91651003e2eb92f108360e94a37885d2abe264406f800f124e24ac57186a116022c944d586c711ae1da428594850db256e407a8be10849003e1d2841b0bae2644a37802d0b02003c662838f0079003e3928581074a106c0fc85d713220684aaf946f25e2051413c83ab007a004c1f195cf11ae5214b218d77121a2ba44888ab103fa3eb40f6865b001d0eae33184d9093a211c57243a5805a2a8c5508a910b022a54a3b88d7290a590c54d437b83f22a8c54f8aa115221e34ad789b4805b06dc01681f90f1610e421e837b07c650cc2128525083233742f383ab166a2c8457e8a870b9e067ca3b87690f82055446888d511ae218459488a5286a12c40e080e3125a0e922f3c5cb2b0a20b4a2943ff910a51da1bdd123083100b61bd802d03f22b8c59c8b010d8e51dc46a88d7114a52141ff8b370e8e309c3c695db05ee0c5400984f919da1bd21ffcb0116722b8c1ff8a8b18ea22b21bdc37b01222b6c59181b706f6102c4da8b3086f71c942f386f1100e4ffc1bd46f18bae09e453b45e78bae00b40fc81b701ee106c63a84251322172c39285810de22b542f394868de3172c39285810bae102c36395cf295e234c46a850d0a1621ac45286f1128a503455846f18a16160497882ff0cc61d043788b7b121a1c1435495072a563eb24dacc270f1a13e44c68880905b3b946cf402d836e00b42eb8eab0f1a576c416402d883626444da8b3715e231e454581b703f2106421b8eb5028a00b4a6a48ad964a22b421249b5836e2d5c0db95bf0e4a2bb456985810d8e378c3c288d7290a590c574482d95660e3441649919c2a2ce2496c4f90a1234544a248e791ae5214b218a8090f302c4719482d9b6a2bc20aec15d10f23e321c6c881071a328c34381f9105a4c4458d93fd163122b628595b888b31164a27439b87362c24131403d83f200f2416c1f91102328c1c68077105922060fc801308791b6659286d9165900b60fc8315057e00b47e7859b13691a065618e62825b0d54096834e8cdf29cc55d8a8d28422aaa24ec399071a2bc223cca7b14ee2a245458401131910ee69589fa881345848a48219236107e60fc83350b8e16ec2e0962501ba0c642048fa31e020d2c5c1440983f25894204877506963d82204c1f9066a171c2dd85c12c4a0c6406e952b068a2e0a171cea3125907e61db83b303f109e61718a8114f61a0454541f984f2557c42e946f070a07e41da89df06920d14204877d0eee0b0c3b3843b07c6005423c940b184e576c5fc855f0aea12749c6935711022aec55c8a75155d11e64e48479166e2cd455b88ad15f911e65b38e0d17b9102613c83b503f2217406f92f12abe10c43c6866f18e611e470c899110ad07e613c885d01be557ca3783850836175c1da89df0692272447387670cde1df4161843b07c6005421285cb08122ce455d81f915e110262eb8e150e4a574c7e386630811239eaaf834910ba11e43bb8e190862239c29d466faabe0d141a492f1086a1dc4a26445b8b9a172c4054279876e0ecc13c866f02e6502c613878d0b26127422d8a8d15462a6c21292a9153119be1c282790cdd32960588c568cdf2a7c5468aa315422a6c392952084f30ed41c2866f0bae05cca058c270f1a15d42c9849d17f2116c6868ca504f2384470ec091164538466528ced129132965399421157509e659c8ca504f134367088b008cdf2cc41d08d0d1c3a) (q (ReplayFast.packedGroup 6 0xed40078eb528a253540a281cf0b8e06940d1804312fe0efc0fa87df2985005e2808017050203da00fc3a10671005e02e8017089218340148447004a17fc00f8247001e00fc3568ed50d760ecc0fa84d12cce1642123c281048e017400b82cb138e0b8cb56827908b60ca404495a714290ca622d8281048e25e44b1896112d2259c97a876907d65602171c2470ff61e42165c281048e18342ff87fb05c609e43c882cb0d7658947d181330e0a0d2446391b114ca0e5c51242cb802e00a4012801f073e00fc76a8d70850323940db8247125610944808725059653bc46988d710d65214194890729b623849af934b123e0a0429f890a8653068400b8025001e03840d842cb87d60ff43d58906850301742888d9c84f3091c2a28a6a848f091c30686070da1091e123832909de043444d4247848e09e4194860d0bfe1aec9288f0f0596009414282c7082a06d41a2841c84f3111423082cb076228b45148a1d13fe289428595b910de5164a3b88f4848f0ca414080dd1d6a0ca414080dd09c209e402e80170c0e17fc00f8f85041e1a0c05082470a8205fc4ca42798652183430386d104f11386194828101ba37340da42818c1a009414094c5007d0b2e194860d0bfe003c35d805d002e112422382cb2cce0c6c0fa84d085970ca4165881b020e3672165c60d0bfe003c35d802505950ec63fd832986520ec44704329a8660ca226dc47d20e10ca6194891f1aea136c483935f10f6209449284e109fa23ea270c4e101ed0ca627684450b1e1664492891f084a242c3b7850d10e654a4a4f891106525174109844d02661c14433933f11d21d64b4540098a6e14d400491a48a6f5b9c8d744fd8712139447a44ed8c1a17fc35d84db28ce0c8c00b8029004a007c76a820089b7003ca33878b03621c64a5544d18c1a009414082cc85970a04100c201059600fa234d2f7244a0a4493f445188a211a493c829925cd0f061de81450e320d421d8d51d01ed0ca64888425123e098c48542cd859a0f0401f415782ae30241fb8d4e82af102c1fa8c2882a3112c29c853702661c140d781b506fa54aa0a1c59b012a20da094d4630369040e1f096af06a900fe01f8f110b7103c62c08f22807f0ca407881570206054401f85cb104e04a419480f102850ca60ab810302a200fc5fa89a313420ca45b7847919d61694560432982ae536c5fa40f182ae00fc2bb85cb0bba21bca2c80f12a3e0ca4a8e83b117e50ca60788329007e15dc2e585dd10de51640948acf28ee2af2194c10302a200fc2bb85cb0bba21bca2c951f02ae25644ab8bf30652300c45c8bfd0d462a3a194c15706522cf2078c03f0aee172c2ee886f28b221240ab810302a22fd40d084d116de11e4675816b038e33640718a191a0203c456044d182ae54745fa4157807e15dc2e585dd10de569c268400d826636c40ab88c7001a14e2268c8c31a0d11e62bb85cb0bba21ec4128873293e21bca2c8c6f07e21cb42f38784865300fc08181510b96569c2bb85dd07d621ec41284ed072610ac9f38c028287040c0a8803f0aee172c2ee886f28b23a1c5684103807e172c19484d10286040c67e4143828657b4268803f0b96136cad484fd09a200fc403840b08f113f637a84d089b7050c39985991d8113460a1946f09a2235ca42803f0aee300cb218bfa89a3050ca3795ad1805050e0a184db09a200fc2bb85cb0e5a176468383fd2c5613f469445d9807e15dc2e585d90bb621bca2c951f1a0d1766194803f0b96149427c89bf1382347c6838d2f2a3e11b446883d7180635ecb1843d78ed21cb41eb44db9582176426844d5a86a056c0cf81c109b620d21ebc15b033e0f5c26a45d9941200fa268c9f90287050c675803f0aee335ca3b88d7290a590c678414382862b041948cfd007e04a45fa8c792bd62dba0a1c72d065200fc2bb85cb2a3e0ff446b962b290a142c2828ac71a4600fc2e585311a32512c5ba8143138d12760788a3e86531274194803f0b961a842ec886f28b22af47bd8abe893b51bc01f85cb0d421764437849d17e21a8401f85cb0bb221bca37849d2b4e336224ed45928ee1b1cb548ecf17e90ca624e803f0b961a8409484d106521bc460244d1807e172c17b831b09da34944e186c70d5233a43c5877d1466337a24ec03f0b961a842ec8875114a1cec3928be3070a04a4268843705ee260c363849c89a300fc2e586a10bb21c9439d886f28b20f8cae784d08deb00fc2e586f1ab4e3422350c03f0d4204cc1318d288d43557c601803f0b96569c6834103ab4e00fe01f81028b4b4864344816b119e2252081c103159a26ec4de8b150d423002081cacd137626f40a281b50b4a349c0c6807d020634ec0488c0087630ec42ce8163028a2e5438c86d986aa397c52046a3919e486401190808b4b0ed41de81511a76536c2d28c008d432de46828d3916663392308c4450f1640d438b45e78b0605641c4880d0d46547c215818107be20544c541979932065c67144d78d52135a2dcc5b9007e34ca2dcc5b917fe04a421245b99a06136622d95a687570bdc1d5840689a3005424ecbf108f322fc674445188d20a2c15292b0881b102496b92df0dba4b82204c4090dce1b84972440997a24b62203cf290dca1bac9a843ab8dc61bb49a6438d871a0aac154909c871b422c15791428633459c88b8177202d) (ReplayFast.packedGroup 6 0xa1c9654335866a00fa309c2871cbd17fe1438e9c8b730a1c76a458f850e3a522a2c2872ca1135e14393d283cf0a1c0f344d3850e1f72258c28727650f4e1438876876f41cc01f43b18b7200fa1bdc6b7007d0b16162803e85830b0401f42b9857200fa15fc2bf007d0b0e161803e857b0af401f40df81be00fa15dc2bb007d0ace159803e856f0adc01f42b5856a00fa13dc27b007d035e06b803e83db07b401f41f5850e07d218fc287063d0c861438320859f0b3c01f43718d7200fa0f9c1f3007d0b1e163803e84fb0a1c13e4317862e00fa06ec0b1286603721a6c7110975051e0ef81d9028a0ef41a640dd86e202c406e8b3906f65ab470e814686f72c3457f8e8711ae50d454480a51542557c099892110ba14ec46a884f11a219b4552842516463e3458c85931f3a179427c8b2b082233340b583d32c3903760588371076238241db8c6b07ee03746ef8769036a04cc0d881991bf60edc6358e3714da4e4c7888eb50d5a39145ef93ef06f61f1ca9d40dd9c124e4c7138e371e2239142268d1301ba00fc8da83d91bbd0ede53686f087630edc258925110ba0ec401f86f103b207741948590896302240a3939316a2313c6218c570e4a12c463193c5118112c6392839718ae4e4c62789730d5a12c49f788c0896311342e784b10b8617146fd81af018a04cc7c68c7710b21c1442284d70ef50ede04493932c9a134c1db8d13189e585462b44d3a88617a42af854510b90edeb268c6314c217a423b885c86e302c43c7832b167202c4195940b0abe0c7470e8aa0863b003c18e41bb8a76557a058ca6703760dc4719841b0162391c00787170c26134c1db85ff0fd221f21b8ce330376106c3c58b648647163c0dd885d18ce0c8c00783708b1f06ec42e8c670646163c719841b14ce1c5c5b2458f837600142c781bb001e001416687e910ba319c1918e330836299c5b2871b0e321cd63038776864738cc0dd878b153906ee1918bdb1c0a376c39a8c67014a1f3c46c8d5f1c0a376c39a8c6706462f6c05287cf11b23a1c72387190a8639043e3866d037600fc1d387c50726334c9ea968b1c4604cc7c68e328f8b381439a8c6707ee0c8c5ed8ddb014a1f3c46c8e871c8e0e9c38c81bb007e150c720857d033e05549ee937302665a2c9954735966a06ec1da4323837600fc7898b348377381414393011afa299c6ed826f07b206ec63385d503421bc41918f6d0f8a49aa0ddce051bb60f64143930114ce06ec5ed8b351dc2391c03eceb5077a01f225ec5c9279612f20a3d4db028d11660079406828f119ca738c4282532d54758814708b204a2233c41b08ce3d4ca78879088cf536c60b89f90e5a30d43b495c511a2203ca28819908ce00fc7898aa0835306a401546158c2a1cd43b04815828a1c646ff480d87b2221a2f8cc3907b230aa144ceeb0be20a2c1448f268be33db41488f1e86f3557c1fc401f8eea06ac00f83b30fbe0d4a00fc00f2c26068c00f41cd809651c20a4d091054a4272002c00f000a0d2c1bc4005801e001431c81f500a20de2002c5f1001e1df430987fb1d263a742fc85fb101a10cc007803f2b8607340a48a69000a35e48f191ed078e32ac11e822719ee456c09589db18e1203600787fb1d2617ec01f95c32989200e7228ddf0a7a31aa3fdd52b036117c6007834506f1038608894b901c111160588e4486f306d40d787df1d2618f4a95415386f2054a189c00f08890a869e785f0853b08941894143853a46ec89c82a122fd005e00b81428b4b005c2d247cd802e52d222cc01708b100b600b802c8f83005cb2047ab802e27923b7c01719c11d6600b89aa8e83005c4ec4735802e526a1dfc017077d022e00b808a8e2f005c5284711802e342a384c01710ad03ce00b80f280fb005c03e46f5802e293a378c01716291b4600b953e8d77005c50346ad802e492a351c01721011a8600b87348a77005c29d467b802e200a06ac01701a919e600b8fac8cef005c4d44615802e19e205dc017017516a600b85a881d3005c07444b5802e12d2306c0170cf511de00b84768c0f005ca9745ff802e19da2f3c0170e2104ee00b813a8bbb005c38445db802e4eea2ecc017270116e600b93668b47005c30a402b802e00aa2c7c00f007e581421a965c82bb210c336815c86571744007803f28161e342ab832b036a06c42e394ab1e020d2caa280928657003c3c68ee9184e00fc06c81130e8e0cac2814545820e4e322a0cc890cc635a229fc7df29890bd614882f48a034be428092308a6f14dc9268291255914de155829924111406118906889fb31840488e4289df003c3ae803e89c311d434142f584624152177c01710ae31ca175d09f211e0bac84b42e985d247fc17782f523ee333c91541bd857e08fc74940338066086c0de42ad855a48dc85782af24a90ab627082ad265d138615584e089db47048a4829122f1138615490e6871b0e3451144d18902274a224c24919a9111e0078eac87a30f447f884470a0a2c82223cff1163901bea218c0700dd11166b8803e876b494401f43b190ba04140898cf8873f15642f243298c1e18049b442e383ba07642d19605007d0b261648591007d0b2e978803e8503037401f4279802e0774ae64247ac4a00fa07bc0170efa1c6c2ca950880bb160c0aa83ef07121ef40c0402982b20e445b84025802e)))) (q (q (ReplayFast.packedGroup 6 0x1d445ad41538102167c033412d86ee1ce200fc01f035d02d616480138f16003c1ce8847039210d4219815306360cac1ce810f0226041417582f509de1dc46c483d5001e004c23488e10d6e4edc0fb80fd025a0d540f4804b017212ec0d584bc802710d4219815303920c6c195839d021e044c08282eb09de0f540c883db001e106c3f488e10d6e02d417485010026305a05ac0b511f5140617486652be2150217ac153001e1dd43ae42eb83920e74082843321550ba68058235047a489417490fe8307008c0c140b5a76e140495f82f5041e482492792452202015c1e380b4839307242c7851d073a054c00782eb0ba61d744708771109213ca175c6730739072628e843312661e340d082eb03911e36499800f0b1e14742e9878d073a054c321959f0eba2516470894b109316f42e288489267003c2c781530ee21d722c7c43303ba06ec007839d0a3a0f4c248878d2b56190cacf451d8f1a0e740a9800f088e14741e88920873b054c1ce44e98126003a1cec00f1266024a1aec7030bb90bae2e284e903950a7683e9069053241520a9c005047e094c12a831b042a163c219843502a61dd43c68771123e003ca66863929be1a6c41b841b01fa251484982eb211a400c84f909b212e428414e835d0e7e0e724a2c881176624b44a58f0482a7001411f831b0b1e07642198435001e247c4a286430bb206bc19f8152928b06d493295a28b1f003c4a2831b0b1d251600785a1126706c4498c1a504f924b627c83d126f2062a495c639124b247c0fa4921a2de46dc148913e8137019c04d491f80a201340da405f86ba017a2fac5650ac214bc2fa491b8ab6157c03944d589aa3202488cc5312220a64155920692234a9c1489246921b40cc14c903e9217438c14b92a6920f01142ec49018c7201440fa48fba5024be414b8291218e1f7c91448f5a55e4cb4148925291d31a6c49988e58c6a537a470c951106d21260e681ae8a6f14dc62e48238532439a3f2c3d304fe4fa413e4745812621241c644d589aa0a64148923a89ab480c155929887f7010c025818c862b4b1418a90c486c30fec396951f290e135446b402982b210ac3f2881f1042208c637886b293e52141b087450c3600a2461c3f10856207c4119459290a57dca2b48c1a38247bc155914881830304b1a82c8917f0e24a7148b38d3a537a433c5cd15d50eae6c483aa82c72a940b140f78f1203da308c61108c119ce433800e84cf19cc13343a5806a0e920ddc1bb10b921b6007886c915b0104556461583b6185243ec04d13611dbeb0282c68ecb2ddc687837c8e6317642e4472f801e1dba2dbc00f0b6d065e07286cb032d0b3e74c82ce8e132cb47e18aa289f7345c4ee84fb13a90a3e775828f05160a647be428f9eda0a3c7e046f7843a412227dc4fb17691b660f682ce8beb01cc015453588fa120c8288291207513168c29189098a460a188c14b027e00aa14fc53506220a8c14f4535862245fc154913484f304fc0a58278865f470c88e853523990cb680a9019042e404a005c7fd0f860cb4197800b0bea09da30ac0b300d600aa0c9c557032517862c0873f1372590a1d7d1b721320aa489f4267875e099a050c475014116769218481208116462128b03089a2c12200caf308022b5a27ece4f26a91226585850b1619121654c850d1541119e27e880a87af1cb40ad88d107ae234a214c58326b110361408aa6880f1bdc82185e087831c240e343ab8aae14b430a4131826210421d4c40d07561ba420343a58c3a12043b241f1a872363a0e7c0cd1792073c5a880b10b9a569c5d241cf95122534378414dac46233c208406daabe21740b5938d02820534059939100da00aa0b1c4890a861e42016c53d15fd004e2eb83a502aa00b4ad39553002500b66e78dde804b00b40128163005a073c00783a9028a51444ed94bd119e0694219887d077e00144d9859082c700b40e788ac805b00b451594db18862c3403e80891c1100b601680cd8bae0372016c8b30f22051c45987910b3a3f5421480b108ce00b41ec8dd7028a1c641de95c113f21b64242402d91661e442ce830b0782051438c83bd050e0d540f881f302c634d43978761005a1dec3ef80cd0bb500b63808ca100591cbe39787310877181c1d8877a82c71c640a283bd06aa16740b18485148200b421d877b0b821f7c0d944299166119c0588791036e2b2c7ea81fb085222fc6eb935f10de284c6ab48bf9faa1362459d4db15962ad2456c3d5001e051401294d328a2233c19081a5077d0f5e42f846507ad2056392858117ad00fe7fb803e850f205401f41cd850e073244fc2872b85038614380e091370a1cacb46d9850e1b6244ac2871a950ba614382e8807b00f401f471d8e3a00fa443c2872c192216b05803e801f003c01f4881850e55b237fc6ff007d140e143850290fb0a1c6b54643850e190a43cc287113d093e143824e90ef0a1c7494867850e32421eec28707b9218665f803e83e307c401f4183850e060a12cc28704b11fa614387e890b3522401f4857ad1600fa424c2872a89211e1438eac908b24c401f47bf850e1efa421c287283520de143957e905b0a1c78d48279f1200fa40dcf13007d09fe143827e901f0a1c5c447dd9ed600fa3e2c2872c251c6e14396e28d431a8401f4711a5de00fa35cd30f007d035606a803e8d6f) (ReplayFast.packedGroup 6 0x4f6c46d415380de14a42b18557004e0b041a5890104aa1d842b2823f067e0dfc5e286a905ee002c3dd8e451c0638847218da9028a15fc2868bd90712101c7d084811cc104d6160806f004e14a42b1856502a604d47d889010696095411f833f20023fe47a5837f1f321cfc1ad8da882a7009c2b185572a6d04d60138bc503260bdc354806f0a52002c3dd89c91dc639f47f2813517b22f545dd81cf0cc211fc20341359f6205dc73e4127858218e400585bd0ac2044c43e8837298d01be4c7806f058201444808999024b2f142b18557047e0b0431c800b03b216d42b08565106e049435680eb00e504962b08b6d1102214428d93a11e09030e2e085bd0185038611f8255058215842b1852b0a8a1962037c06f067e263a061c0c30be901be05c806f12e90346730873f1cf101be03780b9869616fc3bd406f81723bac3fc80270a52002c3dd80d1032603847ee8fa91dbe3e547f68e73090205dc03783c91735038615f829900dd03465b1835081730afc02681d9107602dc44e81e70bf620b42fa406f8ff2009c294800b0f76158c2b28f9b16e63ed47c58fbd0c7a5adc5b181bd143e399440e837f1e7a12041ad8b8e804f17041a281ae801714a41f080b9004e263c19f834b068a11d40ec85bf0a5a148c3bd83b105760b143208eeb03aa01bc7cd8f691f423ebc7c38e91087e189c37d83c9015600ec1ef881710261ffc9da88af10fe1ff4005833308aa1c2c34a869304e2049409385330e4e16cc16982d10f3501be2df898f067e009c1a5877b03b214b41d881ed068a01bc2b1856506fe003c068867101c1034600785630aae1d84070406f8b7e263c013834b0ef60aec16281d90a5a0ec402885610aae194425584a500de051406840e1828a13ea05cc027057e2662013c999131e01440ec85610aae009c070828f0b4202dc05c8107022217d425582450bfd03864c780510ac2155c3fc84ab094a094c0a280e0804f263c2b085571202009c12a8bc50955009e4c78901067e0d2c0ec852d026a3ed47e48f6d1f1610fc31386fb02a6184c4b8860d048a39947e2868b1e7a009c4c54153931e0d1409a8f9b06963f242b18901280618e402881d90b7e16f42da85610aae12ac2528fbd12d6044441b873f112a3ae427b8708826b15842ab81350956129408885a10f7104d64c78901067e0d140ec85610ac615942ab8613254625c412284a72d0221f4775828b1eca3e0479b8d931d660f241798d3e825b08e43f340b983b214bc2b08557094e129430980b881ab035c01540b981020352037c5c10b7a14bc040810b018600aa004c00f00de1a7400483dc80df01bc00780b9025a0a5c146917e825b01bc00490910012003c05c828b212902e6004908f00de003c8b182a322d101be0098009036a01bc1a58b7c8063097c018406f801213a202bc4a906fa177c23885a8803f40f414890548013002400f8435001e0a0c3d084ec80631d4ca0f401f8506002400783b30fbe1bf2004c00f083604d46c487c50fd207dc141806f0e8e007c31c804d287e0f843ef88370c0e08543bb878b0172557c0d783510b8216ec0d281a30bb204b419c837506e62ecc1df805702a64e6c13586a308ea123c01880c103d200240c8911a83d3202c233850b0889064688b828b223103065e18a6e8063003c81281e9018200c403c87a50f4e4f3c4158191109a477a0c8d33d25a60b6c93140c1a2560a2c89340b983ee007c09a800f1b121fa431c87c50b461f7c0378747050606ac19f813f017203042ea85d302c21b4405783d103923eea060c1f7003e04d40078d890fd218e4303813f03561f142d1869b106e01340378747050617240c880c10f9a1062060c69b1102252c0604191801e1f1409a8d890fd2007c31c85a30d36181c0d585c90aca02e409f833f106e1f7c026806f0e8e0a0c524837f0da218544a280c1925a07247dc40b98ac615a4060401f80de0a0c00781351b12358c14481910ee2007c05c955f034207342e48477093a58d20c8c691001d01be0fb8283026a003c3f48d89086623a43bb86070c7218b431b806f021e044c082832b11c212a4279819080df003c0fb8135086652ac0d7804b110236243f487770c0e18e4474828311c201ba0fbc437002610e20f4d12f264a4c8c4aa9318826b1dd409a843c839307249e58f7905163d620e4ceeb05163dda09ac635001e537c09a81af0b8a1704aaf80fd0eea0a0c31a800f106e1dcc0e486431766567c48f806f80de252c4968920839304d40d781a3034a17140ba82830c6a003c41b831b021e044c08280d90656001427981910c0607242c6859906fa130425441c99ce229348fd8611283d04d607e8775050618d400788370ee6012c0d5834b0f3e072434d93cb026a15642b08fcb1dd60a440f4810f0226599c25381a71e5907a6440892d12963cb20e4c8e5001d06460d38920816b49c437686e10a8e02d496140c1a796537a05ac2912439007e00f80130f72003a00fc00f00261c3c3b780d306560f541448d63016a4dac38d87c50f161dc478886ad003e0d0c21b8355069e04cc0d5812d279617240a994df018218b442d927126c609b439f8b5d198e251c668401f816a004c3b7800f0e361ab4788878b0f8a4dac19583d50512358c1c28431003e0ecc1d0833d0266507c39c810102a636dc69b845b17ce)) (q (ReplayFast.packedGroup 6 0xa0442e81b103460c5c0948dfb0bb24fbc2eb841501ba1b5409591cb191a4edc8d1412b8b4e055a094c6870e9e1a0c3018605082a1774b3a40e19d6a165c07080232a46044406c8113025219eca5f4129865205a2070c14501c206bca788cda81c304ec07083b92a3604a4012812b0bae46040b589e2832b4a548278481252d063689692ed262e220c989412982520c92070c66b01c105ae184801881c305142cb85d1036a06bc95d8d11031a0fec070416983b20774164413b828a53c41bc4139827604e2095c3bd028a514475a94f702ea171c1fd86f48253514475a94f1060903ce121812a803300646ba81e9003103ae20581968033240c00c80f303ee04a42124019961e05a40ca8b031f3a2c1c0b5801901d506564818b05161e05a42eb8d3103760f8c42e80c52abe04cc586872508ea14240b184250b2205362e7819481e7240c582814d0bae05aca918d31160e1444079414d961e1c945858489029a17342c08a97290e2bca0b5cb0d0bae2c140b594331a6105ae0b59433271a10044208b0e82d32c2c0028af302d2053454b8afb100d05a63928b0b161a2b9c0ac83912a3e0ff40fe95d911a6235c32e8804803307dc0f48b0f15ce240c1358a97034206ec42e81af07c6012c0ea81690032071c3a080e3160e2c347f38b0483ab07541358a9710ba031448181bb07c60684587800507221cb45868af30ed2161458186791f3a0b2c5828b070d5e173c7a7426b800a06dc63c8d3083ef07a4587857b15ce14c42928af329b62a5c698845b0ed20ff439695d309f2547c1b083d7160d07a6a1981d59616172c5858af31206569c54b81bb082205360a68af303422c2c481816b08022b5c0e3876903aa1f045838cb316090756647930c83271c0c1d84177955e141c55b41738bf6332a0b3cc93121a0aac148905682a71dec1fc84130eda227c26a413b8276498410d9070827708d437b4139a47247e41149038826b32d447a41278026298a092c29722f103e6002839307122aa2068c00502aa05645494015909e139a002ca7b039e03e400a8a71000a2a2c2c0840311ce53ba002c0d114fa04943c58127000a0c84281412781a229f43c588dd0e2d03e60688a7d002a2a1c3c78ab281a30054538812514f6073c183880c802b29ec00a8a87026a29f4a05855f063900560688a7d001204940688a7d11ba06ec42e8847002a557c277834b0efa073c0098e5d1501034609283eb07b203e421285cb0aee034207cc0f90a862a2a07cc12507b203e453b4125824a29e409c8a711d7629ea092c13b0e66003c53e8a7707ea073c45d81270d8e29c47679479114204941c28a870b2a1e24a8c8a0b0ec504ee0078a7d14ee2a2c0e781270ed651640928ab28273003c53e8a77026a073c0938a792db6049209aca7b150e03740938a7928662a2c1c5885d11ba557c29d83e300961da4a8f8bcd0b0a23541658a7f109e1d645408f9d01c62784541412791ba05ac42e955f00964e3453b8a7b01c602cca3b88d5109e2a0497d874115050496437841b26be03ae0b1842481c3019c2ec40d19a362b7205cc7191b121c5a037c06f017224a2037c0d100de149c22180e1084a172c47f819f0ed21c1c46540e18e4a01bc2c080eb120a03840688527088231d447c815b106a235ca8f88fe81d701bc06881251252150c075412581c20344037816711f254f4075c4250a7a23fa070c8df11e603440378df3124500a61cb858107da00a2068c8f3017224a447180d1120a0384a6d88de81c323b449140d188b2237c037858328de23e42938441101223fa061c15f2a92122c09d955e817301bc47988ff0a861094491949126bd01be48e806f286624a2037c06f120a24742208443017223e41c583f11246030c46f952309f223fc3b48fa70b0a244c2888908818701bc4828923017223e43938527088205642c4885f11a63e3c47940b9923a02e4a7888de81732474037890512461c942208443072e02e4471951502d6068447f88f307c6071c3b486c701c6161467389091f3a244a05cc72527fe23fa037c91d0f1e24a403788f928de02e2037c91d0f1e24a403780b991c60244487406f8f1e24a40b984250af6149c220845911fe202446f4027804e003c2e0891f035e06c405c81251255009e01380b9131d009e2ab802700de049c2f2406f8ac61594160806f120208fc0288bc503b216d42b0855701c2030c0758a6280df009c16089751312298a013c06f004e3bd2037c153178a01bc294800b0f7604e4068823d026a05dc76b848111b632ec6f28829047e0e249e782730d9904d60138bc5032601bc294800b0f7617045ea8bbb039e06cc2868481024e3f62068c153026a2f14726852900161eec735865b00de009c2e085630aae1dd43b08e7901a20bc47228e4303661434093902482732f1416081391cde064612a831e8273009c5e28153032604d4354806f05ee14a400587bb03223f6c3ba8138832317043fc81b2827314a42b185570ec23b6c7f9817702722f645ea81e9039d054e5e282c10d5201bc01382f70a52002c3dd85630aca24041a58255047e0cfc1bf8153032207547ed8f451cde3fcc7c8803506b61bec5c68da513f207a64e285e083ab158c2b2802706fe01bc294800b0f76034439f8f971fc23d24240835b1b2d06467d08e611f0e3ebc7d286fb0c4e) (q (ReplayFast.packedGroup 6 0xc4a007c00f015d03f622380fc801f09ac0078451076609ac07e800f02d6230207ec0fd001e09ac09d40fd801e004c07e812b055a009c3f2416b84e6227a0b0d6c50ef5041e083829905164ae2095c3050535041e93482a5250503ce98f92a505224912014c7270051030606092a105224902060c2ab0532481205ac647275e1e5c0ff955c800350143f787b50152137406380010f6d02be135843c811717fc15c4073808e03cc12185f903e901c6a80842480af30ac6e4883d173501361bd800b0012298c34e837b0f72002e34e837b0022044c37e860f0016068c3688011020e044408980d9035606940d085bb0b8200241bd86970d3a182c3ef87651e22013402b80710482081425c807307f2103c28c85e3083a175c06e8a57266d015e788869700120dec34e86030bf6246c039856f0ada11cc28c85d72866510c06e848f27361dd420a812b0676015a039c69700120dec34e860b097205b428c833907f2103c2eb94332886037469e877500af063402b828b060e0bec0ca8d5a80af44a496692c712aa4b3a026c5171ce21c8419c83f9081e0134039947302d64b448e0828b25350136120824506a21074369877510960bb48e0400b8012002c18593ca80170044307804d08ee041c0888113035e00241bd86970d3a158c2b0852f051212e436887df00160cfc1a2851902da058420e85d707f2037452b8fd2809b06bc34c801100120dec34e80af039a013444d8288809b158434b887d00162842008c0090d360dec34b8699002217444e586190bd21dd404580570fbe01342fd93b92abe5464a9185d10bae182c30785e5035e155c2ae8593033217645d98d3d00fe105409580dd0d820a3c19c8b5f031a17c404481551ad2386c83c8e12811706ac1cf4057802217a43ba835300ae1a5c34d80111396022cab593a08117004402b86990d36174430c95190bae0dec34b869d0c16183c2f286ad272617a469e80dd13660ce41b380b5020a043c48d40578d321a6c00885d10c3200241bd869d0c16113c2f48057067226cc1d18cb680af00442f4877506a50046004830b06f61a64307808b00ae1bc40d08643112a004433c408b8116343c1be86990d36002418586190d2e566c1bd869d0c1e17ec49280c101b2034c3688e710102273c26095f081830f44193844e80af1a6c34b808b2b360dec34e86990c1e015c32183d127f2248402685d880af022c7df8d0f06fa1a6434d80090616186434b959b06f61a7430786a901b2034c04b8e712be24e7c25389c90aae5b740bb80570cb6030437e8259034e0a2c18c41a7a232350c8be40578d2e1a643fc805704be26ca060c0c1039e29bc6a3880f080d05de004808b012e57c40b591c08117002434d86970d32183c1858619034e46dc30786970d321a6c004869d061618640d3916f0c1e1a6434b800906361f7c1bd85fb06161a6c30c81a7039201342e08bb3034a022c812831d042a2ddc3058603051605dc3ba918513a206f4128835106720d5c8ec91d103aa455a0bbc17725b9072634e81c927950c7634d869d0d3206acb6e81c9804e072218dc60f0d2e1a6434d800906f61a7418586191242069e0d380d90315069e0d3834d0315015e140810f0226041434d84f30e36002406980d9063e05dc0d3805704aa097c12485f5020a0c2c35686192dba1c847e74177822647820a3c177156101f60a3807c82730d4c1aa870102710c562e087e483230b340c88200860b0c1495882af21790c1614b882284db0c5c13642f581520ba2175c6eb231d0ba601c84fc85b70e9c2f38337069d0b4e0c882c0858f22349cb842a827704ec18a42c59986242c157829921710a9e91e902481d34864074428f84ae409499884812669095e12b906f09064cca12bc47f09b5093e12b824e851b456c152914c84e717ec43b426b84d6111c009800f00125312138c27104e60a8c14b916284e7533c8bf4271a14e4242135c00f002600240a4c14923764624151909c829309ac157814884d745fc15390948413068420c41f787ce2d120f7c5831e7107a600d846b02c9075601a848100b6195cad941c7838e1b9c3709252838f491c36d9248832f188c26686b31132000a0b5c67d0f2105a60f7837e827704ec15382a3265d04ee87382a521a904e61d18338803b174414081b10b82171c00e8129123e174414081b10b82171c00e812903da0a0442e81b10b8200746fd82e30bb24fbca1985d10b8e04a409c82010c72068c1658247068a0dec07085d7082a037436a812b06ba107427d8a57260504e616582850c0617ec2e88281036217042e3801d02520aec9c98139104e1a0a09cc5d1050206c42e085c7003a04a443082bb0bae05fc06e4129858e2cbc167401d85022174123939301c20c5c90c8129003a180430481db03b259dc3419433082a04ac09c898712a63b844cb4129850204a41af81b10bb20c5c42e82cb01c2105409d9433078619dc38186a1070608241d8413b8502091c1a487fa82530a040d8824702520b041a5952a82530a0416581290bf60a141b882cc82530a040d883170346171c42e82cb01c204a4a5084150ef20dec1ae83f909f64c12094d393050237ec0d885d927de0c5c0d1824710ba0b2c07085d7025204ec6a69691022a17942ae8595082a037436a812b070213ec98192ff0dc24bf209dd3930596) (ReplayFast.packedGroup 6 0x226a19ec0090b4d055e0048156867300246774337801234b219ac00916750cae0048cb686530024565432780121552185c00906150c960048d4086470024513432180120c9218fc009195d0c760048c3a863700246fa431980123632189c0091be10c160048a1a85f7002458742ed801237f216dc00917590ab60048c3c855700246fc429f80122eba14dc0091c050a3e0048baa851700245da428980122ec213dc0091b7909ce0048db284d700245cc425f801236e212cc0090f21091e0048414848b00246a7424380123572120c009190d084e0048d6083ff002462241d3801231020e4c009188506fe0048c3e8357002461441a78012302a0cec0091689066e00483c2831b00247034177801238020b5c0091b75049609290a282c70a0c14f4095812a0032075cf8d001903960f683a306a90266254800c811f47a48f0847d23ad02261f980e50a0a1b242d581bf0132152c2a885af1bed005607585b101ca03ac0e98a590b5a1f2c2a780148107566c006407d8a4213d202bc6a90ef500fe45f9556803b0fa42144017811e269ca2880830bb100360048057001a00fca1980171406372404486f11855005e004800d007e015c070801701ba50cc03e816316be0e5c5e6801c82c7002403e800d007e038402b80dd002e0ed45e68397127e1bc203ec00d007e015ca198a4500fa1bc4628407d8012003401f943301c22f04522801700ae03747728a4b103e1ab40b58a0d02ee4fba02bc00d007e50cc58d800900ae003401f801701c206aa02bc0dd001b00240b18057001a4d7c1098c4a801b002403e816300ae003443794591dca07220bbc5c50669003603e81ff0b06005c5008a051b8630ac2e5935f07ee1ef46f687ed11d651ac437887111ae1e0435f86c30332066c0ce87370cda1ca400681ae80af05dc004801703fe01f40b181a700ae1c64074818d02d5069e9af8a390de210920c6c3eb0ed206840d7813310ba012c2c1886f10e621eca2c949f104a4dec506817d05960e146c4874081d3141445c945b2aad015e004807d002e07fc2eb818d1b922914658879107b2015c35c82cb076a1d040d3407d802e175c0c6807d148a03a403e85d700ae07fa03ec009002e371c1f581ff0b06058c70f853d0b964d7c627952510de068442e89f928b206bc0258733119e0e9c3d58daf00fa359a0ffc241002e175c0c681ff29b62594628957b29ee514475a83bd0b8e1c646d586f483ff090449f81ff168d09060048241173614f40b18bba8483005c2eb818d1e22084c29e85cb0aee3724aaa8f531b09084e26c8dc283ff1bc4002415182a20c1c23c41d5801210420e6c42b114e24e20e4d477181906f616d85a280af05c400b803f031a015c62895a70b9a384a00bc009002d01f6365816a802f005c0048b03001230e40048d5b039206f401f807d175237cc6f441c9801202246f541bda86600246f081bd187203845d485551bd506f6004801796060024aaf885d142e005a07bc719077603da0c6c03f031a06f477094db12ca204462585cb1d5e30aa0dec0090e761e440de8a9907ee2ad20ded4db0319069e01f816b0a3e27320c6c03f034e06340de883d000906f6004873b0f2200fc242852123c106360c68176835700144768ad8834f0024044818d1856063450186f0831b00fc75785cd176e00fc75785cd1d0e235ca1a876907d60294a2483d9031a0a0442e8c46831b00fc75785cd162105de50186f115e903a63788b1a807f37140048a3d162e00fc62685a5082203a201fc009162e379c01f8ee11c4900fe0048de702ee2ef40c68b1702e2091c5de8b170266371405287cf11b23a1c71287c9293e05541fb8a3d18fa3aec2a48d99074e17cc0bd839300ea32f40d387dd03da0c5c188803f04ce09ec16d86ba834f37140c6cd211ac905de03e8b1681ab037c06a416d8012298a0b5cb1302d6385c51a94331c16386c04886f1189105ae51a816b18921bc4589416b9b823b14705415b801202220a8c389118504fe0ad858307123c9209dd18d1ae64462021c043008e0b3a095c0090039041e004831e802f1a2406983108027004ca6d812b1842002400980e1025630944ae88111846172c0a28eb5002e307c3af82130a0e113443887052975004e004816b027604ac07e8023020e0f0ca198f11243205dc099813f00261bc41da89f513e60c0c0b689e6802725745a08c251846257c2c185cb26be05e4438807500ee19b460f81510b3211c42558757002505deaaf8247184a308c60d830302db0f642164107820e05ae09d812b01fa0e4c49a86f11681041e0048107076a103c1fc91a2820f002407e813b06060c7c95987f71ed21f941a1892b020d04ee004812b13d61bc460e412b801204ac09d8d91286605aa09dc009025605b46c380fd011236b409d839302aa162c9ee828106120c8a0b6c009036e0fe420980fd01c250cc1c383c3234504ee03e8b92825703f409d812b00fa36fc1fb81fb08560e4c2a18b9113f223ac3638b7e825700240958d8282d702246ca413b825600240448d8a82570024044812b2b4e17346d0412bab4e150c22d40fd81fa326c0958be5190627e464b8f1510cd04ae55489810de103f60048c9501c22d64a198c9f13f223b464140b9ac3e15aa057c3bb0171004eae587530ce21cd2007c40f0013002400780fd0026))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc0d882e3123e176403285c706961ddc1a2806302d22174009800f2c06017e8d1805f22a9051e0d881470b8e16ec2e08128822f045c002412b8362051c0958004828f06940da8887123e24040fa81730401050629f86fc82630cac14081310dfa1f7c534413186560a0c6568143050103de0a1862d116503b6944850f220d015e0af805681b30a0400594de802318dc140801129bd034649881ae81670a0442394c480fb12a43f0800c80df034c06c868900fa0bbc03787cc80fb07740ec82810dfa041419c406f83420c44098405782ca06a2025c481001900b643c876e803319c4369401783da066a00ac1a110b20b2c3a040058096006402b8769005a02c400283d9136e2b7a002c04b0166005c00a85430e320eec016800527aa215c00684251642115c290818b296d001600c80570ed200b40258aed28ae236441288d3293e02cc00b801501620fac2a1842507761c64210828710ae1bfc00281332bde529a016c01900ae0fac3b48017002a1c6405983bb0a8610942bb85cb26be5494437887110f6516433688250f021c8ca01800d005a27e450681ed07362ba2016c017002a1c6405983bb00ae1da400c83eb0a8610949af886f28b21e043918daf10f62094467806f005a06845708ccd082e0edc3d5406f8ed20fac00a8543084a4d7c43794590f021ca43958daf10f62094438866d0b9615dc1dd871900de2834a3b86bf10ae04cc46385390c4e1c2c45588ef0bed015e00b80150e3202cc2a184250096006457e8aff0aee172c9af886f10e654a402b8a952aaa23ac39b90a901a21af40718af927aa01f4006855b08ca290432d84bf15ed015e00b80150a8610940258afd003202cc9af8875114a21bca2c8aff0e32536c00280cd15ca4f5452a8ad5001a0c04363850d0f061bcc3b38056819b15dc0a84017819a00640598017000a2b544768afe802f23f400b40cd80320faca7788d7290a03349af8f1108490336025801915fa03340029361122a0062066c04b29b62d5a059c0cd01ee10946d3800501660054025801902822bf45558d0f001a03b42e68af682830e5c2c4876907d653bc7e388d302824f0c687800d127a051a0a0cab70cce03e6687800c81ef02cc00a80cd00960064a6d800501ee0faca77936111ae52149af82fc81ef006406694db000a012c57e8aab26be21ec4128a2115a903360598015009600641a480cd152a2bf455581fb12f616041ca800504c2543438283030b6e5142066c3490166005402594ef11ae5214066842526be2d5a066c34901660054a7788d9104a1c9400c9501000a19bc9ff8a21152102ce02580cd0166150c21280d101ee2a54ae08afc81ef3aec5048a9e81a3012c5498ae50a7a2bb2066c3a70166033400c402d809602c40168aa08167150c212804b0032536c00280b301622b8455c935f28be2882059c01914aa15f402580b301a22b7c5538a4726bd034600c947711ae2364a42882526be288455b40b3803229540258afd15562b5418483930399012e02585d701a202cca888d0c8167038400281552aa602ca068c0e1000a012c0aa80190bae0374068801502823aec47b80f701f22aa418493dc828300642eb80dd01c2001402580d1002a2b9447e888b061203dc55540d182aa23b4aa9891915c902cea8880148097038400285d701ba0064a19801511da02cc548951507c6012a059c0e1000a0064a198015072e16242eb80dd1f2605040078a95152603447438bcd269e07f4aa588d30dd21c1478886b9293e47242128e5b06b204cc197404ba86600540708005135e038c0258ad50d8e2b240068f9d15f23f9c57b404b90ba26bc059955f009650cc00a872501c200141cb85891d0e1da446985851f8e21ac006865b0e86164c7ce870503d253ac6798e710956545442e85d11e2223341f085bf06c65a6c1a74141834250cc00a85d701ba00640ea81bb19fe072c47894eb09f22b14075cf9d00190336190824708390316a719556818705542c183931e4901c6236800c80db164c006401580e2038400280cd05f601b41a6801515e20e2452f8b00802b01b417d8015135e05b458081e704de2b8a00ac071019a0d340618b2d0d8a005455140c385f601c406189af1546033403683070189030e061814f00e2033417d806d060e03aa061c071019a0bec0368307018603aeaaf8aa3018b203458040c380e2052c7ce800d026610940368b2500e2038400280cd0d5e14247c688810efe215442e85af01fe54ec551406d80e2033449380c3154606ec42e955f07c6035c06f81330eb22c9407180c50e461cb4578806d16022b8c212876928ee19fc4688b2d0cda3e7407540c581862a8c038885d01be249c06b875901c62c94aaf8133018a06ec1f180cd1fc62cb43e08f9d02820034212844d0a12053200ac01515c5030e58082fb00e2038400280cd014a1f3c46c836c80e30d440028071166e0bec1a88005124e2ce41ab8b2d01862a8c47586c715c50d5e1ab8aa3282a369c0718a8508490d5e36282fb07ee3b3c437886716490d4659c8b370b062b8c59283ff16010d3651d82fa839b1b1c0e642f98c42225c358426f87b209bc17c926a83230b2408782cc801300240c841f7801207da169c00905a505a6004816882a700240a940e1801203821a4c0090af1006600480188263002409843438012) (ReplayFast.packedGroup 6 0x200a00cc025039e3c4463181c901ba4d7c4379459186a357c4379459186a0064a88801a803321bca2c8aef186a006400dce8718d50066438866d005a02c42c1870310e6527c437945912e600241d387190ed24dec0c0817d00ea04cc072835517da07cc6088077003600342378018805b02c40048385072e0e4c6358bed0a861c649ea81ed18c600341cd8c56804f0e9c0f6826d062e051c13240238cfa0032010c00d0a2e001200fc0091036001200dc0090875004608d80048017002c0a2800b002206240d785c72a022332008c00b00920f3c04281750bb65404081400b82ca0124004800b08be197c432871d0012053c0d682812aca028c00d81388017123424c830b0022059498580490012343c2318fef0bf217ec2fe86010e3e1dec2df800b0046009c37f874b0ae6019c04d8191003e0a1408480210e5e05ba013c30b03361ce4043825d0ae60b3c06b80d5062204bc1a9402380924c2c24b84991a1e118c7f7871f1482179412c401f85020b3a005c71f0bfa59d4520800b000900464c98d0f2b1d002e9c982588013001400480b3001600240c186fc8017002c3ef804d0c89002e01680098022008c049816d0022002442e80232726041c00693bf04aa094c123807d032a007c01a400982da041c1288795020e08fc128825304aa0764011801100120f84005810d036249940da891f069617643bb81bd04b1002e254800b0019008e13f8011004604ac01381610b761f92011c1510023211c0048343000a043c011804d10860364008863901cd008e002810f06860024488802301a60302073c03501e612a4006905305220a9a069c15f001a4efc093803481834a949a38299263d008e16287f91221007e14b90d921ae1204802400b806a002c0e0829720a5002e98f90e1052e4a92004c0050012060c011800900160034060862d0c6e007c0878092803f00d4069801f08fe48fc148929e803f007c01a40d38a6a00d2060c02300120364049402380121fa400589d1178a4efc006806f00fa091c12b40098016003401180c1277e044c00480d3021e3bb2004c5ff0011030600682cd032200d40b3847f090614dc07380c08227095412980d3806a044c14e812108fe0a6494f4023804609f2005c4f9000a052c08780d300160782069c005029613e4087815f0eba034c13e415f8ff2057c254414b800a13e40a581cb1a1e0f840b484a8829700140e581cd036607a416683d3000a072c0e681b303d20b3413f814a83d313e40f0876d0d36052a0f0d4df108627da0a5c4f90ab20c2c687814b0b9215848fd41cd8b8216ec2e387448397023404080230362068c2ec85b903b21c6c16641c1a1ba4024870804b8952012a0dec91b0ae21d820c5c0ff28b21e0c3c086bd0aa615340e08a2f10c5033e01d84c7019d05ce141814082af166c006415383fe2324145414d849625f20a3c65103b61dbc167869d0c5a06f209ad1db23ba1b7c8c24131a3c20bac8f74127a0a60a64497933a824341f423f93408227120c23e907705324142076d007055e41da05cd671238101f619e815680df01bc42e40798b9620e202cd17f203e08ec8dc403582a605cc01a80590ff201e202cc173006a0164248807d14d218b441b407d82e600d40a9807880b305cc01a815300b201e61a1807c80b305cc0b68173006a04140898059026208541248283237601e4090906d0dba419a03cc05902e600d40898131113a1a2c14191bb049208540828153237a01e498c910d24be1b743244079a376041408991b70a1e43ca02cc05902e601e40b6815300fa18b406c803480f300d41a1817280b344e401a8173237604d414a929300b2044c0934059a3760a540b98153006a059c94580ed020a05b201ac05902a2425401a957c80b30e3401ac05902a605cc0e6803500fa0954495403589f205cc17b81e100b21aa405c82b10fe2228c80f818b2162016c0a990cb006a043484481cb219e051c240822900f21e949e78ecb0de502e60b9901f0316016405c82d302a605cc03e863902da0434886910f220a39fc41b84d1220e0b9c88840b9a03e016431c818b017207a40a6883722a607d417982e5252107d64e984b6829b054c0a641e980b2072e1698172817321e402cd01f0316054c0e58173237601f40a680592196497c98d816d0452016c017800d0a2602e436a931c80b300340b6810d0a2601644eb88330f5a07a48879105045233020f4c9d710661eb4a0c8215020d016601a9089219e42c402c822901721b5486941cb82d205ca0c5c173047e041a0b4c255020d054e0028153009e014c0da4153831605cc0b4845d07c2118c31d877b039601bc0a99393238209649ea832a839709fc166416982e65b849d481692381062e0e5818b2dbd07360b681728397062caeb81b4831718dc0c541a9895600320b9c173005a001406c863905061bf20c5c04d29bd05ce00280b3816600b6016814882d3150c12c402d805a09c20b2d3bf02bf343c1f0402dad0200b20a8c69d07b9053680f91b9090246d20a3d0cb074a433a095cd45062a06c2090d04720da419c5fb900c823b407c80b83cb204e40b4814868f0dd20be2034c11d0009017e0908004802704ac17181b5036221742e38147123e0d2c19f85d90eee0d140a6811700d601a40b4800f2c06001402f8012829b001409581b5028e)) (q (ReplayFast.packedGroup 6 0x5fcb14918d0d1a0be2080c089042a0d9c19d8e811a6d01ce45a8073096234740d4801b02ae066a044c21526c6022406bc7df00250226044918722fa08f480c8215044e4534032830d015a04440094089a6c6085404480d702020a9411c82230dd207e48a88065061a02b48d681110d1a424cb4f81972349040604480d726c646a42118237043e409c8ac8065041e194c05691e50216044487c909b2d3e0b848e940d7a35608e48f140ad87520062044d1a1047246e2035d35700d600fc04490f3079243b2044c06b013a080c072886d007e58a406b83cb022e08dc11d822d023e02b48b891331dd602248b340ad879202b48d08ef9237246f489c83cd0ca209345298633068a0d1c3f58685276a27c206bc03f027a035c49d91b881af080c06b80c322e9035e01f83c9237a030e3718018813b040401f40898ca20934319834506de066c342812680d702248b2917b007e040403590f105aa039404e8f43041a406c08b8369232208dc206409d85aa464c3298651233a4664a0286e30ffa1fcc0ea812d06d24642035d19300d65ae49de919d0ca2082c16b919906d246442118239048102260098cad0506050c08d407da38e44ec117918080f33bec77983c5007f03cc04e821500260bdc03e806f00f20224095812f007e0e4c0618c3126be21ec6a4942e8187022404e839301e606d4099821500260bdc03e80c30ea20fcc2e58d52813b027403c80af86160eec0048719015e046c08681ed0ede0b3c34e80b30ee20eac094409d8112027401f806f17ce00646f98c84813b04ac03c407d8a8601e604e803f00f209ec044806f035601f4403409d80f209ec2eb806f01ad01e603c809d007d037604d800b00190276010806f0112002408d81b1036a0664099809d186e28dc6e8953b0f8e19b47c68f111bb1027608d81b5026606c40cc802100de006404483970e4a11eca648c2d10d602742438c31185e04549d440d9823606d203cc08900de04fc41e8a3101120024037811b027e20f41cb85830bae3edc40a80dd1126109c382861b07be036440b81af2ace22240998c3100f24d7c2e58c2d089a21bc0bc945904763a3c94e413f811230dc6ac81399be6006206bc1ab012209ca024c0490161008603680208113007c00c80d704d600fc09c8b9f00de2d0c0448b80827309ac5ce803f0a1604e4038813f174256e4437806f1686024c39b84cf295904fe07c81399e2200fc5ce875f10e22e84355826303e204cc38281af2a561aa40ae40d7973a035ca198ba681af04e42eb8009126e02445a1885d01be035c3ac80e31fce00545cf4139926e09ac1f183f703762d0a095c06f0256006403e82470daa472c36286c71aa104be0979433007d04be00c8245003e09ac0378df3035504ae2ca81150bc9049e0ab8095031d0496163842b0a923c8206ec725272a10ac382881f28b24f443b382590eed00fe03780dd007e36da06ec0dd194e097c00f8ba300de30cc4bd8ddc81bb329c12f801f17460e4c0378c330a8637542be8009023606d409980dd0031048600980f38012046a06ed4ff293e20847e88d54819b011403f802a807f0024507825f01ba07b45d1803f1b0e046c08682cf04ce039a03ac07109e901762ba8587004300842f2403f803200a401f800902360fbc1c48159036a06c40998199075a4dcc63f858705ee004c043805f0042355201fc06f00520e2400c8c33001250cc08d8c37036a04cc616803f27521794618809d00d900fea198c370e4e16240ac8115004206e461740298032002408d80290b060e240ac803f00ba0fbc2f794a91fa204cc0d9819926b6354a02ec06f071230c49af887b104a1394604403f803201bc014838918f230b42c181592c86142c43981ef0266537461b87272856009c97140298012046c2c183e500320e240ac802900ba22340c08301293e1e8c43988c52aae1bb479d806f019a3062014c01900ea0f94004806f005203cc00e82f706120c0427c850b002222140f68c8a80530334090803f0a16303c0148c58824303342c182f7060227b460c81ed0242590c60740cd8b060e242a188c306020334609412190de21cc637886b111e1cf43c3402383da0e6c00d80230ec100660378018823301c427840058232001208fc11f0009024e0498004811b02340024087810e0012016c02d0009025604a800482370a0400241158a2a0012082c1050009042e085800482270454002410f821e0012088c1110009043618b800480ff01fc00240ef81de0012084c109000901be037800481db03b4832401580120052081c125238103ce1f7813e81cf00240c940798aee01e2072c14104e102d610e80b481bb002414340d9801216da06ac0090761034e00482ca818300241bd40b380120dc2058c47508b9028e23a8686801b12b4006409b894a003204bc4950019024e289800c811b02340064087812e0032042c67500190206249800c809b128c006403d8936003201ac4a1001900b6040800c804f1634006402588de003200dc5990019006600c801b01ba3c440bb853d02d5006e00c8025039e055400d80090652001414080dd0bae160c3de87ed04b231e44fc8f1109b2375c2e5946b033206cc09985ef02f60e4c03a80271951006e06e801b004a073c194801900123c2c01e8133193a17ba00dc0dd000a3c4400c815b0e32) (q (ReplayFast.packedGroup 6 0x1ed401e803722de02ac490849f00a64f8c88f403d801200f415f8037236e06d419f8017007d011e8ec90250096474201ec121001207b201bc0f3003200dc1d7803d056e2214034403d803200dc89f80f32132476c167803d204a010c87b804d163e1f643da8019006e03cc84c83af008e000a026c21b046a455c9d691d8808f03cc00c8037075e0b3c086803d204a010c87b91db227e08440da8053017a17ec301849f277a00ce01991568087038c002403d803200dc07982cf23b6426489f8039075e042487b80a91c9e006401b913f0c4a03cc84c8039075e07aa01bc0f300120acc15d918500be476c090825b0dd6256a01ac06d0bc9005e8b783c9232d003e02c8089001e0804088804d002e00dc02c800f059218cc00c8043042a00d49ef8047007a1d3c8c7404d802e003c021915b2312087c8d5403d806e022410a8059001e0b243198019006a192c270803d27be1cec00b80e50086011c8a6916322fa46348c184c50d1e188417886b52232224419f87c32c524fac8bd40478dd6455c10f91a6802f016400782c90112006401b8215002e1d5c60a8c7b006b04d4202918b0dd647aa00bc059001e0b240448019006e085400b8c1518f603ea00bc00f011200dc3ad8017006a01ca00bc03700b2003c1648089042a3c5c035400f801e085402c8096801f003c84880590ede00dc3168089002e013401a80472309013602c9163212202ac021914d1dde022410a80e5006e028c27080790c9601348c59119133609d2023c05922c602ac01b821501ca00f48c184c70076032c3d987af276a1ff422985ed0c4e09dc8c683412c51003e01b862d002e027c021807d00320bfc1848037011201643b7830b008e0b8c10a805718f6042c01a800f00f2138404e84b500c6069c02683410e2a3f549858213064a0cba02bc057043e4574372915680af4aac8d6400f806e022402c876f0616011c171821518f6042c01a807909c219340318067009a1c5402b800e80fb01f4773404d806e01643b7830b008e018c0c2864e802f00dc04480590ede08540728345067625d4985809d013e005c3ad808b00d600d200bc30b01460134040809506d6005a045c0370eae022a04fc2e30c5a192c34b842f0b45022610a80430112035c02c8201042a025e072811a811701648c79179214647848f880cf23ad01660218037042a0164044808b022e025c80f901920060a8c15d902900be13ac04f902a812f016410a8037008602240458117012e45348a9908d05460aec02f915b09d6457404fc6df0031025e10a803700860164044808b0c660894110917d012e22cc0a4409780b2085401b80430112022c08b805f09d6462c84882bb23121a348c787570146025c257918281130cb4044821b044244d2044c0430caa4532032c11b059d01660328059006e085404f80a101121d5c63d80ad226a4614051803d2306010431588ad0fb220c422984c5098e02de15e9090815b085401b80a100ca027c044875718f6085c89f80190dca1bac8a28f2f2285022604494fd226d0286032804303c5027e032804303c60194044804322a200dc10a8757013e31ec8ab409f806e0194044804322a21d5c8a68215013e3cbc00c86e522b9027e021914d22b61bac00c4089808602248a6822b2261022610f8219226901f610f8ef480f3010c01b87550d9d018e01b82150142018c033864f0d0a1ccc3a4871280e71d5c098801880d7011c035818700c60282035c30b008e18cc32786850e9a0ef403380a080cb00dc10a808b0025010e01b8065006e194410a93bd006e045c02182150c6621dc08d40658ca208547a1405981ee00da021c2150026010c0b981428087085408d8012806f0854044803700b234dc039866900d6053403e8101008601940ed82c9059e02dc015852f00f20c3404f406b80d6016469b803700e619a4044814d00b200dc039866902020272039c223042e4502035c06b057a0342035c16300b3022410a812b00e601643ef863900d603943df824f022d01ae10a82bb013a0da4035405980e604ac0448215015a01640bf86530bd65ae404e82b91e86045a02cc0ad00e604ac044805901a20ae40a6809c81a308540094059815a01cc09580370112085402c80d1023e045a068c2b9068e047411d91e323ce46640969170815b022410a834501a20392039c12b006e022403980ad02460a94146822323c5048e0448037025602b41a3812700e608541a28def0246088c8a7915b0dd204b48a582b9002504b61e4868f05f1048e8f191592332004c15c917105a20f244ce8330815b02b41a3812700e608543ef8639068a093c6f782bb0246088c84d9171233202ac16883c9133d048e8a7908d22961bec09180ab07920ccc30b880082570cec0444127a2be088c8f340ad815a08ec6e540ada2b208848134073a2a6088c8dc40378112461c03989ef229a087489a8347231a085409380ad0fbe42441a2833b223245ecb148123006e39d4400879d026e14c44c9813a815b085410e9135024e458c0728347231a186c8bf91890d1e0cec8bd96290df60be41ef8663293101ce7778ef101120854080807306d202740938d3700ca0c3404f8163057a004a04fc2cf013e02b2093ccad0025047eb5c817f003101ce080917f01120854740820326ae34dc08b918b00e61f7c65683472312) (ReplayFast.packedGroup 6 0x26b2016c009000e187c002822f00060bd415e90e9004b002415e8003000a001c117861f0f3207943e893cf05b2002c00dc009057a1b5cb5d86a519ea02fc74487710b91004620f82dc8017002430f87990186427a001c0050186000c005810b21f6002c0018005000e08bc30f810b00120af484382e9014e1b5a005c009057a0adc80781168007000c01b4007800600dc00280c32d024514003800b2d0244f47ef800500120af4b408011226200948454011ad02001c08590ea800f00140618009057a5a0415b865b000e004401e859d022e523c01a4011800a030c00482bd2d020adc0018010800f00140618009057a5a0415b8003000e004600896c72491001e0028009057a5a0432d803d0126001c36a801a804b00ec3f193868037030c9219041220642b401d823b0f61001e00482bd2d020adc003400580120adc00296812269001600482b7000a02da003c01304d201bcb5840058c3e00243cc8009056e403c877400380d2006c0018009056e00140059182800b000c00482bd2d020adc034806309f20044b6390c3243a417c0eb800712d9000e034801b00ce000c96a8005005e0192001c00505660ad4430806300ce13e432d90e5017a187c3cc86a72226001c084896d000500160338063004a001424891ea800b079c01280672376006c27c865b020e001486f82a92482094c07684830131001627c800500860e32012c01b00d2019c27c80ad25aa135c26982cf0c7e01542588011093e021a00dc06900ce13e400d8025005a02b426b91090192134c860402d8cb6112c27c847d013200940438106804b006c32d844b09f211f404c861d00ce07745dc8025056a3a8474f802d011a49946fd8730804b006c03380690c3a11f45dc811b2181006e23e861d00d2018c00482b7057a2ee48618009057a01a4b4082b70c3a11f4012844b09f2196c00d4025a18a487c01c8b968037009406e804700360962012c02500e24e6200cc0330031000e0018018818f03a400c40bd838e006205cc867003102d626f801881630e3c00c40ad88120062055ca4b003102a652d80188147161400c40a1897e006204fc9e10031027645c80188137245c00c4097a0f2006204acfe70031023e3c980188117250c00c4089a79a0062042d477003102067bf801880fb520c00c407b8612006203cc6c7003101ce362801880db13fc00c406b8a120062034c6ed0031019e373801880c71b8400c40618a16006202fc6ef0031016e332801880b3198400c40578a1a0062029c301003100c60268013036a06c402f8031120d013e07981b48097012c0e9404d8012046c171404b862602440c6404980de580a023c06d0135010e01782530961010623980ef09e100f608d81b50f3e49943bd811b00b100d6134801280672d9c6648a4b17d500c603f805e805f0f840a780d88007420c373907e8003000409080091e32046c0da92651bf60b8c02f8069008a018404385d9129e0124047825b04f21dba000c001205e000c00b90a3000a00bcb519179020602ac08682c1018e45243d987af03ae1ea48f4862d275a458496482a100b6504c8f8864b09c1005e00482c28007006400180170235000e007801923de1b9c8f48001205e470485181b5055e132400187b3276a21a48eb80532dbe40c2000c0192382003c08781092146000407d91ef0dce0abc8f4810d0d3d000608790a3021243f40548bc5229202e401c82b7018e45e43d987af00024ebc8f889a5061e47cc8b082e5016a159c8f482190c9600c48d8401781f612446b8400fa3c200dc01e892122de005c007804100661f443fe8043234e00d4ac5830f023647740da9405164e43da01ac043234e005c10a8757014600d412c404380661f443fe8041002e003c01b803d124244fc8b78233043247648ab830f275a4774a0290f6806700f489f803323a200dc49088ac8083005c0078215007a44fc01991d1008200dc490916f204a011c10d804d0462455c87b91a70ca21d5ca0f941d23b6477c4d287d10ffa0b7c41791c4802f00dc8b791b7002e0f1c01f40178086461401991d1006e00f4490913f22de46dc8e2804b23ba1b544a880d3009e455c5c290f7048e00fc0ea81c3038a03d400b836506ee06bc9338310809f00cc7828f07061e1124023404b807a44fc01991d1006e24840e887d10ffa45bc150940522ae43dc9d68109008d010e01e803705ee1dbc490811a8067012c3188037007a248489f8f051e0e4c2c8128043059a476c027849f00ae33540194057807a00dc021804b0c620b34027846327524784ab082588087012c9859025006e00f4490913f22de015c1619099008643dc9d6915705264774325884480af012c98590250c6200dc01e8921227e46dc007876f10a60484027837d0fae127c2988819116202148f0877507be477c00b86290e1a077c37c80d4809700dc01e8921227e476430f804b001e0b243b7812106fa18dc027849f03ca1f5c458800b2bbe015a025c03d006e012c16680598c6e5b7cafe81b480af47840138531007a44fc8ec861f01821dd406e91df004a1c3437c85a2809700dc01e89210586476c00c91d90db647744a8804f0096118c01386d500e20372025c03d227e187c01b89210cca1984025804f093e02c431d853123be01ec9f8404b806e00f4490913f059a426431b96a10fb2)))) (q (q (ReplayFast.packedGroup 5 0x12e7438010808f0224005404584c6002a021c44d001501062e6800a80770e4c0084039872e004201bc07b002100c61f48010805701b4005402780d6002a00bc0610015003e1f98010801b014c008400587d60042000c00f001a000401880db002e37ec0024001801e00c4000800500ea171408281b08003000400680310056041493280268057003400080310232170c013c0090ef60434317400d801e01c401b800d0132009c004811b01a606c40da8dfb0d72068cafe80410c0200aa01bc031021e04246fd8118801f003c005403181e600c201ac0ef2bcd00560058077002900ce05c800a803701fc0228730801f01ac00740118012046c75a800b0012046c0da813303620664037803f0ed2004419b819d00360a242e68061005e0b6c788829f2b72098c4378093031500be00585cd0966022a00dc5d728660cd200ac05b010100460058f1100360044079885d036200fc0da801503321da409985250b9e02d401781ff05da03ac7c68ee510a900be005801b1e220044079885d002a173c29281b1033200fc3b480b5064e0ab4075806b005b0454007401580160a6c19381be8023002c00d80d3001200440258323031a068442e81bb01be0f8c1e080e3002a02541554011803600fc037800b00c2004200dc71900de3c4401f80f3036254ac05981b52bae03040d180d300121ae4a19801b0e060e9c12385dc8037002c0cc87690412580c77e91c3212e131c26584c30d02218c0df96c303a50046005833d02e2173421480f102a6069a005c0110016007c147400b8022002c008802128660c6c02c80e1051e0174069800901b200fc037831d060a25240fe839906320c4418f820500fe0434388401180de006c0088c55005a50cc62c402d8022006c62a80e116920e5c010803f07d600963b480a28023006c0128011003e2f1a008c0e1002250cc5e5401181c200244a087250136046c01f8b61116e043407180310022045a012c155003600fc05295530ed21f3c46c807d1ada50cc6b7401b804a006c01f801d014a015c07f80f910de4d7c40540259e22202c9af886f28b200fc0428c0e8037006c788880a803714c401f84d9003e2d22008c111022606c40da8013034a068c066400b862601bc18e81390485001eb018419239d0016049808280070024003861f000a08bc00182f501860af4008800b21a6435401e90cb03a21f449e782d90035004600480070c3e0014117800305ea0af4b4082b70ee61dd47538ea90251002e00480070c3e0014117800b08461f52005c02d0012001c30f8005045e000c17a82bd27e2002c01287d10fa643249e787f505b2004485990db06d2) (ReplayFast.packedGroup 4 0xfc00e8583008201ec02580050ed258ac9bd8723005e013c09980451ee207bc0118705070a317c0058be8805f003400b8037007601f2015c00d006621bca2c8017007e00747888085182500a6004811b01a606d46fd80350621000627c80170056000462d80591c7d006e01b803b00a5004e0048080801b00fc037801f001a07dc006806f003e004c5a9801b169600bc02a8021169d006e00084f9001a01bc00f801316a600a45a7804101e1004ea198009001a01bc00f8b4f002e00f42308b4d2b7221bca2c8b3f010a00fa006c00d002e018c01f400f8012046c0d885bb0b8237ec93281b5009a004c00d8116801b007c0048075036e29bc5c3800f00ba2f3c01e824708c22f540048079000200f427c800d0126016c0218b67021a4b1a02ec03f033e01d45c3800f005601742a8855300d5016e02d80b1114222a4a2c883f0f0a153c0384075804250cc2eb805901c22e2c070803f00ea00a45e94081821a1b62014c1150001008e04980008017008c00540118052004203fc125002101f60628010803b0074008407b818e004203aca43001501c6050800a80db027c005406b8022138c00540698fb60042033c9390021019604e801080c722f40084061864e002a02ec09700150166048800a80af3e340054055811e002a029d3dd0021)) (q (ReplayFast.packedGroup 3 0x2401f8017003633ec3e588a50016046c0118019021a004c0f6804d0d52039c3b78267000602a4000805e803700340aa801a8047003401f801719f61f3c46c87c70cda00c400580090046046c0da813300ae00a435e8dae80533c4452e8028802f0034005803f000a1da400b8beb006e00ec0158c5b004601dc03f402b801a002c00b8beb007600dc01f8769000a01cc0334017801200fc005811b12de00ac62d806511aa213c023801680570024086800b12de007600485d3023606d493281b1001e170407780bb00a204a200bc0870012043438180130e22081c06a400b801a0024015803310e219b44379459002e) (q (ReplayFast.packedGroup 2 0x14012400380120004006943301b204cc0108003021a2fbc552801518c9000e000943312ee00fc007801d01c6317c03694d900c90006001800100de001c01f8769015e002c75d801b01f9002e0068001184a2fac01b8068800f003400880030002012401780af01f9000e12c806f000e0006037800d003e) (ReplayFast.packedGroup 1 0x378001001a002401f80d9004204cca1980270006018467d802d0f8e19b402b80ab154a38ea001c00d0002008401f80030072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32839 : (runProg 6 (evenMask 217) (s32839,get4 s32839 0) p32839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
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
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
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
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h63 h64 h78 h80 h87 h90 h93 h94 h102 h120 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R Z6710 u64 64),(R u1 Z3 1)⟩,⟨Z960,(R Z4517 u93 93),(R Z7414 u94 94),Z960⟩,⟨(R u63 Z1587 63),Z5217,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2510 113),(R Z5775 u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z174,Z3773,(R Z6877 u64 64),Z174⟩,⟨(R Z1091 u87 87),(R (R Z4743 u8 8) u102 102),Z7592,(R Z1091 u87 87)⟩,⟨Z1853,Z5324,Z1853,Z1853⟩,⟨(R Z2676 u120 120),Z6036,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4008 u8 8) u93 93),Z7077,(R Z352 u87 87)⟩,⟨Z1210,(R (R Z4856 u8 8) u93 93),Z7744,Z1210⟩,⟨Z2054,(R Z5457 u93 93),Z2054,Z2054⟩,⟨(R u113 Z2937 113),(R (R Z6264 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4266,(R (R Z7335 u16 16) u80 80),(R Z590 u16 16)⟩,⟨Z1411,(R (R Z4968 u87 87) u93 93),Z1411,Z1411⟩,⟨(R u43 Z2248 43),(R (R Z5581 u87 87) u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),Z6482,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R (R Z6771 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z995,Z4564,(R Z7443 u64 64),Z995⟩,⟨Z1630,(R Z5250 u102 102),Z1630,Z1630⟩,⟨(R u49 Z2527 49),Z5804,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z191,Z3826,(R (R Z6930 u16 16) u80 80),Z191⟩,⟨Z1108,(R (R Z4780 u8 8) u120 120),Z7614,Z1108⟩,⟨Z1882,(R Z5363 u93 93),Z1882,Z1882⟩,⟨(R u113 Z2720 113),Z6088,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4034 u8 8) u120 120),(R (R Z7183 u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z4878 u8 8) u102 102),(R Z7783 u94 94),(R (R Z1250 u87 87) u120 120)⟩,⟨(R (R Z2101 u102 102) u120 120),Z5478,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z6304,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4326 u93 93),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1440 90),(R Z5006 u93 93),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2298 45),(R Z5684 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,Z6542,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,Z6790,(R u1 Z45 1)⟩,⟨Z1017,(R Z4606 u120 120),Z7470,Z1017⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5272,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2575,(R Z5853 u120 120),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3862,Z6978,(R u65 Z239 65)⟩,⟨Z1134,(R (R Z4802 u8 8) u93 93),(R Z7656 u94 94),Z1134⟩,⟨Z1949,Z5387,Z1949,Z1949⟩,⟨Z2790,Z6144,Z2790,Z2790⟩⟩,⟨⟨(R u78 Z492 78),(R Z4090 u102 102),(R (R Z7302 u16 16) u80 80),(R u78 Z492 78)⟩,⟨(R u90 Z1342 90),Z4925,Z7823,(R u90 Z1342 90)⟩,⟨(R Z2203 u110 110),(R Z5522 u87 87),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3073 u64 64),Z6376,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4356 u120 120),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R Z750 u47 47)⟩,⟨Z1458,Z5026,Z1458,Z1458⟩,⟨(R u109 Z2324 109),(R Z5718 u93 93),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3437,(R Z6586 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,Z6843,(R u65 Z115 65)⟩,⟨Z1034,(R Z4678 u120 120),Z7541,Z1034⟩,⟨Z1781,Z5298,Z1781,Z1781⟩,⟨Z2645,Z5990,Z2645,Z2645⟩⟩,⟨⟨(R Z296 u102 102),(R Z3976 u8 8),Z7022,(R Z296 u102 102)⟩,⟨Z1158,(R (R (R Z4822 u8 8) u87 87) u120 120),Z7679,Z1158⟩,⟨(R Z2018 u47 47),(R Z5424 u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2846,Z6220,Z2846,Z2846⟩⟩,⟨⟨(R u107 Z547 107),(R Z4212 u93 93),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u107 Z547 107)⟩,⟨Z1383,(R Z4944 u102 102),Z1383,Z1383⟩,⟨(R u107 Z2232 107),(R Z5545 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3102,Z6444,Z3102,Z3102⟩⟩,⟨⟨Z883,(R (R Z4408 u87 87) u120 120),(R (R (R Z7387 u16 16) u64 64) u80 80),Z883⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5193,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z5753 u102 102),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3501,Z6646,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z6725,(R u1 Z9 1)⟩,⟨Z982,(R (R Z4524 u93 93) u102 102),Z7418,Z982⟩,⟨(R u63 Z1591 63),(R (R Z5224 u87 87) u93 93),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2514 113),(R Z5783 u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z178,Z3795,(R Z6892 u94 94),Z178⟩,⟨Z1096,(R (R Z4747 u8 8) u120 120),(R Z7598 u94 94),Z1096⟩,⟨Z1862,(R Z5331 u87 87),Z1862,Z1862⟩,⟨(R Z2680 u120 120),Z6046,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z385,(R Z4015 u8 8),Z7114,Z385⟩,⟨Z1219,(R Z4862 u8 8),Z7754,Z1219⟩,⟨Z2061,(R Z5461 u93 93),Z2061,Z2061⟩,⟨Z2960,(R (R Z6274 u16 16) u80 80),Z2960,Z2960⟩⟩,⟨⟨Z605,Z4276,(R (R Z7339 u16 16) u80 80),Z605⟩,⟨Z1419,(R (R Z4975 u87 87) u120 120),Z1419,Z1419⟩,⟨(R u43 Z2252 43),(R (R Z5659 u93 93) u120 120),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3302 126),Z6496,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R (R Z6775 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z999,Z4572,Z7448,Z999⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5258 u93 93),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R Z5818 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R Z6937 u94 94),(R u1 Z195 1)⟩,⟨Z1112,(R Z4787 u8 8),Z7620,Z1112⟩,⟨Z1886,(R (R Z5369 u93 93) u120 120),Z1886,Z1886⟩,⟨Z2734,(R Z6100 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R Z4039 u8 8),Z7230,(R u65 Z434 65)⟩,⟨Z1254,(R Z4884 u8 8),(R Z7787 u94 94),Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5484 u102 102) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z6316 u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u109 Z659 109),Z4331,(R (R Z7357 u16 16) u80 80),(R u109 Z659 109)⟩,⟨Z1445,Z5012,Z1445,Z1445⟩,⟨(R u45 Z2306 45),Z5695,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3353,Z6554,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z6798,(R u65 Z65 65)⟩,⟨Z1022,(R Z4624 u102 102),Z7476,Z1022⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5278,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),Z5956,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3868,(R Z7000 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1143 u94 94),(R Z4806 u8 8),Z7661,(R Z1143 u94 94)⟩,⟨Z1959,Z5398,Z1959,Z1959⟩,⟨Z2797,Z6160,Z2797,Z2797⟩⟩,⟨⟨(R u90 Z499 90),Z4102,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u90 Z499 90)⟩,⟨(R u90 Z1349 90),(R Z4929 u102 102),Z7834,(R u90 Z1349 90)⟩,⟨(R u43 Z2213 43),(R Z5527 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3083,Z6394,Z3083,Z3083⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4378 u87 87) u93 93),(R (R Z7373 u16 16) u80 80),(R Z773 u80 80)⟩,⟨Z1471,(R (R Z5032 u102 102) u120 120),Z1471,Z1471⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z5722 u93 93),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3463,(R Z6594 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R Z6851 u94 94),(R u65 Z125 65)⟩,⟨Z1038,(R Z4696 u120 120),Z7568,Z1038⟩,⟨(R u43 Z1801 43),Z5304,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2651,Z6000,Z2651,Z2651⟩⟩,⟨⟨Z328,(R Z3988 u8 8),(R Z7036 u64 64),Z328⟩,⟨Z1162,(R (R Z4841 u8 8) u102 102),(R Z7686 u64 64),Z1162⟩,⟨Z2026,(R Z5428 u87 87),Z2026,Z2026⟩,⟨Z2853,(R (R Z6240 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z556 107),(R Z4224 u102 102),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u107 Z556 107)⟩,⟨Z1391,(R Z4948 u120 120),Z1391,Z1391⟩,⟨(R u107 Z2236 107),(R Z5556 u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z6454,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4472 u93 93),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z907 u26 26)⟩,⟨Z1575,Z5201,Z1575,Z1575⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z5757 u120 120),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3519,Z6660,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z6745,(R u65 Z20 65)⟩,⟨Z986,(R Z4536 u93 93),Z7424,Z986⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),(R Z5228 u87 87),(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2518 113),(R (R Z5792 u102 102) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z182,Z3810,(R (R Z6920 u16 16) u80 80),Z182⟩,⟨Z1100,(R (R Z4770 u8 8) u87 87),(R Z7602 u94 94),Z1100⟩,⟨Z1870,(R Z5337 u87 87),Z1870,Z1870⟩,⟨(R u49 Z2694 49),Z6062,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z392,(R (R Z4020 u8 8) u102 102),(R Z7142 u94 94),Z392⟩,⟨(R Z1225 u8 8),(R (R Z4868 u8 8) u102 102),(R Z7762 u64 64),(R Z1225 u8 8)⟩,⟨Z2080,Z5467,Z2080,Z2080⟩,⟨(R u126 Z2973 126),(R (R Z6284 u16 16) u80 80),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4294,(R (R Z7343 u16 16) u80 80),(R Z614 u80 80)⟩,⟨Z1423,Z4996,Z1423,Z1423⟩,⟨(R u107 Z2272 107),Z5667,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6514,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z6779,(R u1 Z37 1)⟩,⟨Z1003,(R Z4590 u102 102),(R Z7456 u94 94),Z1003⟩,⟨Z1658,(R Z5262 u93 93),Z1658,Z1658⟩,⟨(R u113 Z2551 113),(R Z5825 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3847,(R Z6950 u94 94),(R u1 Z213 1)⟩,⟨Z1121,(R (R Z4791 u8 8) u102 102),(R Z7629 u64 64),Z1121⟩,⟨Z1890,Z5376,Z1890,Z1890⟩,⟨(R Z2756 u62 62),Z6120,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z455,(R Z4066 u87 87),(R (R Z7293 u16 16) u80 80),Z455⟩,⟨(R Z1278 u26 26),(R (R Z4890 u8 8) u120 120),Z7797,(R Z1278 u26 26)⟩,⟨Z2155,Z5491,Z2155,Z2155⟩,⟨(R u107 Z3033 107),Z6336,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R Z4338 u102 102),(R (R (R Z7361 u16 16) u64 64) u80 80),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨Z1449,Z5016,Z1449,Z1449⟩,⟨(R u45 Z2311 45),(R Z5708 u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3373,(R Z6566 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,Z6811,(R u65 Z69 65)⟩,⟨Z1026,(R (R Z4636 u102 102) u120 120),(R Z7482 u64 64),Z1026⟩,⟨Z1749,Z5282,Z1749,Z1749⟩,⟨(R u113 Z2605 113),(R (R Z5966 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3882,(R Z7005 u94 94),(R (R Z273 u8 8) u14 14)⟩,⟨Z1149,(R Z4810 u8 8),(R Z7666 u64 64),Z1149⟩,⟨Z1965,Z5405,Z1965,Z1965⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6188,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4112,(R (R Z7310 u16 16) u80 80),(R u90 Z505 90)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4933 u120 120),Z7843,(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2223 43),(R (R Z5535 u87 87) u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3091,Z6412,Z3091,Z3091⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4390 u87 87) u102 102),(R (R Z7377 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1483,(R Z5038 u120 120),Z1483,Z1483⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5729 u93 93) u102 102),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3488,Z6616,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z6858,(R u65 Z130 65)⟩,⟨Z1063,(R Z4734 u8 8),Z7573,Z1063⟩,⟨(R u107 Z1819 107),(R Z5316 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2662,Z6012,Z2662,Z2662⟩⟩,⟨⟨Z335,(R (R Z3994 u8 8) u87 87),(R (R Z7057 u16 16) u80 80),Z335⟩,⟨Z1166,(R Z4846 u8 8),Z7708,Z1166⟩,⟨Z2044,(R Z5446 u102 102),Z2044,Z2044⟩,⟨(R Z2862 u64 64),(R (R Z6248 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z565,Z4236,(R (R Z7327 u16 16) u80 80),Z565⟩,⟨Z1395,Z4956,Z1395,Z1395⟩,⟨(R u107 Z2240 107),(R Z5566 u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3186 126),Z6464,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u90 Z926 90),Z4488,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u90 Z926 90)⟩,⟨(R u63 Z1579 63),(R Z5208 u87 87),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2495 49),(R Z5763 u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3528,Z6680,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R (R Z6767 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z991,Z4556,Z7429,Z991⟩,⟨(R (R (R Z1624 u87 87) u93 93) u127 127),(R Z5232 u87 87),(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127)⟩,⟨(R u49 Z2523 49),(R Z5798 u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z187,Z3816,(R (R Z6926 u16 16) u80 80),Z187⟩,⟨Z1104,(R Z4775 u8 8),Z7608,Z1104⟩,⟨Z1878,Z5357,Z1878,Z1878⟩,⟨(R u113 Z2712 113),Z6072,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4028 u8 8),(R (R Z7176 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1241,(R (R Z4872 u8 8) u120 120),(R Z7776 u94 94),Z1241⟩,⟨(R (R Z2096 u102 102) u120 120),(R Z5473 u102 102),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z618,(R Z4314 u87 87),(R (R Z7348 u16 16) u80 80),Z618⟩,⟨Z1433,(R Z5002 u93 93),Z1433,Z1433⟩,⟨(R u107 Z2276 107),Z5675,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3324,(R Z6530 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,Z6785,(R u1 Z41 1)⟩,⟨Z1007,Z4598,Z7463,Z1007⟩,⟨(R (R Z1674 u80 80) u94 94),Z5268,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2555 113),(R Z5839 u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,Z6965,(R u65 Z227 65)⟩,⟨Z1127,(R (R Z4795 u8 8) u120 120),Z7648,Z1127⟩,⟨(R u109 Z1930 109),Z5383,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2778 126),(R Z6134 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4080 u93 93),(R (R (R Z7298 u16 16) u80 80) u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1306 u93 93),(R (R Z4898 u8 8) u120 120),Z7818,(R Z1306 u93 93)⟩,⟨Z2177,(R Z5499 u120 120),Z2177,Z2177⟩,⟨(R Z3047 u127 127),Z6356,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4348,(R (R (R Z7365 u16 16) u80 80) u94 94),(R (R Z746 u16 16) u47 47)⟩,⟨(R u90 Z1453 90),Z5022,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2320 109),(R Z5712 u93 93),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3417,(R Z6578 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,Z6815,(R u1 Z89 1)⟩,⟨Z1030,(R Z4660 u120 120),Z7507,Z1030⟩,⟨Z1772,(R Z5289 u102 102),Z1772,Z1772⟩,⟨Z2626,Z5976,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z284 78),Z3886,Z7011,(R u78 Z284 78)⟩,⟨Z1154,(R (R Z4817 u8 8) u87 87),Z7674,Z1154⟩,⟨Z1969,(R (R Z5420 u87 87) u93 93),Z1969,Z1969⟩,⟨(R (R Z2839 u87 87) u127 127),Z6208,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z522 43),Z4196,(R (R Z7315 u16 16) u80 80),(R u43 Z522 43)⟩,⟨Z1361,Z4940,Z1361,Z1361⟩,⟨(R u107 Z2227 107),(R (R Z5539 u87 87) u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3097,Z6428,Z3097,Z3097⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4400 u87 87),(R (R Z7383 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1521,Z5044,Z1521,Z1521⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z5740 u93 93),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3495,Z6630,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3763,(R Z6868 u64 64),(R Z164 u8 8)⟩,⟨Z1068,(R Z4739 u8 8),(R Z7577 u64 64),Z1068⟩,⟨Z1843,Z5320,Z1843,Z1843⟩,⟨Z2669,Z6022,Z2669,Z2669⟩⟩,⟨⟨Z348,(R Z4003 u8 8),(R (R Z7063 u16 16) u80 80),Z348⟩,⟨Z1203,(R (R Z4852 u8 8) u93 93),(R Z7736 u94 94),Z1203⟩,⟨Z2049,Z5451,Z2049,Z2049⟩,⟨Z2893,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z586 u16 16),Z4244,(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z586 u16 16)⟩,⟨Z1407,Z4961,Z1407,Z1407⟩,⟨(R u43 Z2244 43),(R (R Z5573 u87 87) u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z6472,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z941,(R Z4498 u120 120),Z7403,Z941⟩,⟨Z1583,Z5213,Z1583,Z1583⟩,⟨(R u113 Z2506 113),Z5769,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3548,(R Z6686 u64 64),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R (R Z6715 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z962,(R Z4518 u93 93),Z7415,Z962⟩,⟨(R u63 Z1588 63),(R Z5218 u120 120),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2511 113),Z5776,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z175,Z3774,Z6878,Z175⟩,⟨(R Z1093 u93 93),(R Z4744 u8 8),Z7593,(R Z1093 u93 93)⟩,⟨Z1856,(R Z5328 u87 87),Z1856,Z1856⟩,⟨(R Z2677 u120 120),(R (R Z6038 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z380,(R Z4010 u8 8),Z7079,Z380⟩,⟨Z1212,(R Z4859 u8 8),Z7745,Z1212⟩,⟨Z2055,(R Z5458 u93 93),Z2055,Z2055⟩,⟨Z2942,(R (R Z6266 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z591 u16 16),Z4268,(R (R Z7336 u16 16) u80 80),(R Z591 u16 16)⟩,⟨Z1412,(R Z4970 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2249 43),(R Z5653 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z6484,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R (R Z6772 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z996,Z4566,(R Z7444 u94 94),Z996⟩,⟨Z1636,Z5252,Z1636,Z1636⟩,⟨(R u49 Z2528 49),(R Z5807 u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z192,Z3827,(R (R (R Z6931 u16 16) u64 64) u80 80),Z192⟩,⟨Z1109,(R Z4781 u8 8),(R Z7617 u64 64),Z1109⟩,⟨Z1883,(R Z5364 u93 93),Z1883,Z1883⟩,⟨(R u113 Z2725 113),Z6092,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4035 u8 8) u120 120),(R (R Z7184 u16 16) u80 80),(R u1 Z414 1)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R Z4879 u8 8) u102 102) u120 120),(R Z7784 u94 94),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2102,(R Z5481 u102 102),Z2102,Z2102⟩,⟨Z2999,Z6308,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4328 u93 93),(R (R Z7354 u16 16) u80 80),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1441 90),(R Z5007 u93 93),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2299 45),(R Z5689 u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,Z6548,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,Z6794,(R u65 Z62 65)⟩,⟨Z1018,(R Z4608 u120 120),Z7471,Z1018⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5273 u120 120),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2576 49),Z5854,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3863,Z6979,Z244⟩,⟨Z1137,(R Z4803 u8 8),(R Z7657 u94 94),Z1137⟩,⟨Z1950,(R Z5392 u102 102),Z1950,Z1950⟩,⟨(R u63 Z2792 63),Z6148,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4092 u102 102),(R (R Z7303 u16 16) u80 80),(R u78 Z496 78)⟩,⟨(R u90 Z1343 90),(R Z4926 u93 93),(R Z7826 u64 64),(R u90 Z1343 90)⟩,⟨(R Z2204 u110 110),(R Z5523 u87 87),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3075 u64 64),Z6380,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z764,Z4360,(R (R Z7370 u16 16) u80 80),Z764⟩,⟨Z1464,(R Z5029 u102 102),Z1464,Z1464⟩,⟨(R u109 Z2325 109),(R Z5719 u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,(R Z6588 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R Z6847 u64 64),(R u65 Z116 65)⟩,⟨Z1035,(R Z4680 u120 120),Z7546,Z1035⟩,⟨(R Z1782 u102 102),(R Z5299 u120 120),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2646,Z5992,Z2646,Z2646⟩⟩,⟨⟨Z300,(R Z3983 u8 8),Z7023,Z300⟩,⟨Z1159,(R (R Z4823 u8 8) u87 87),(R Z7681 u64 64),Z1159⟩,⟨(R Z2020 u47 47),(R Z5425 u87 87),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2847,(R Z6230 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z548 107),Z4216,(R (R Z7320 u16 16) u80 80),(R u107 Z548 107)⟩,⟨Z1385,Z4945,Z1385,Z1385⟩,⟨(R u107 Z2233 107),(R (R Z5547 u87 87) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3103,(R Z6448 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R Z904 u26 26),(R Z4410 u87 87),(R (R Z7388 u16 16) u80 80),(R Z904 u26 26)⟩,⟨Z1572,(R Z5194 u87 87),Z1572,Z1572⟩,⟨Z2478,Z5754,Z2478,Z2478⟩,⟨Z3503,Z6648,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,Z6735,(R u1 Z12 1)⟩,⟨(R Z983 u87 87),(R Z4528 u93 93),Z7419,(R Z983 u87 87)⟩,⟨(R u63 Z1592 63),(R Z5225 u87 87),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2515 113),(R Z5789 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z179,Z3797,(R (R Z6917 u16 16) u80 80),Z179⟩,⟨Z1097,(R Z4748 u8 8),(R Z7599 u94 94),Z1097⟩,⟨Z1863,(R (R Z5332 u87 87) u102 102),Z1863,Z1863⟩,⟨Z2681,Z6048,Z2681,Z2681⟩⟩,⟨⟨Z386,(R Z4016 u8 8),(R Z7117 u64 64),Z386⟩,⟨(R Z1222 u8 8),(R Z4863 u8 8),Z7755,(R Z1222 u8 8)⟩,⟨Z2063,Z5464,Z2063,Z2063⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z6276 u16 16) u80 80),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z606,Z4278,(R (R Z7340 u16 16) u80 80),Z606⟩,⟨Z1420,(R Z4976 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2269 107),(R Z5660 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3303 126),(R Z6498 u94 94),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R Z6776 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1000,(R Z4574 u120 120),Z7450,Z1000⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5259 u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z5819 u102 102) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3842,Z6942,(R u1 Z200 1)⟩,⟨Z1113,(R (R Z4788 u8 8) u93 93),(R Z7622 u64 64),Z1113⟩,⟨Z1887,(R Z5370 u93 93),Z1887,Z1887⟩,⟨Z2737,(R (R Z6108 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z437 65),(R Z4040 u8 8),Z7232,(R u65 Z437 65)⟩,⟨Z1267,(R (R Z4885 u8 8) u120 120),(R (R Z7790 u64 64) u94 94),Z1267⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5485 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),Z6320,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u78 Z702 78),Z4332,(R (R Z7358 u16 16) u80 80),(R u78 Z702 78)⟩,⟨Z1446,(R Z5013 u102 102),Z1446,Z1446⟩,⟨(R u45 Z2307 45),(R Z5698 u120 120),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3357,Z6556,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,Z6801,(R u65 Z66 65)⟩,⟨Z1023,(R Z4626 u102 102),(R Z7478 u64 64),Z1023⟩,⟨Z1731,Z5279,Z1731,Z1731⟩,⟨(R u113 Z2602 113),Z5960,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z7002 u94 94),(R Z270 u8 8)⟩,⟨(R Z1145 u94 94),(R Z4807 u8 8),Z7663,(R Z1145 u94 94)⟩,⟨Z1961,(R Z5399 u120 120),Z1961,Z1961⟩,⟨(R u63 Z2807 63),(R Z6168 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4104,(R (R Z7307 u16 16) u80 80),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1353 90),Z4930,(R Z7836 u64 64),(R u90 Z1353 90)⟩,⟨(R u43 Z2214 43),(R (R Z5528 u87 87) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3085,(R Z6398 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4380 u87 87) u93 93),(R (R Z7374 u16 16) u80 80),(R Z774 u80 80)⟩,⟨Z1472,(R Z5033 u102 102),Z1472,Z1472⟩,⟨(R u45 Z2330 45),(R (R Z5726 u93 93) u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3464,(R (R Z6598 u64 64) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R Z6852 u94 94),(R u65 Z126 65)⟩,⟨Z1040,Z4700,(R Z7569 u94 94),Z1040⟩,⟨Z1807,(R Z5307 u120 120),Z1807,Z1807⟩,⟨Z2652,Z6002,Z2652,Z2652⟩⟩,⟨⟨Z330,(R Z3990 u8 8),(R (R Z7053 u16 16) u80 80),Z330⟩,⟨Z1163,(R Z4843 u8 8),(R Z7696 u64 64),Z1163⟩,⟨Z2032,(R Z5443 u93 93),Z2032,Z2032⟩,⟨Z2856,(R (R Z6242 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z557 107),Z4228,(R (R Z7324 u16 16) u80 80),(R u107 Z557 107)⟩,⟨Z1392,Z4949,Z1392,Z1392⟩,⟨(R u107 Z2237 107),(R (R Z5560 u87 87) u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6456,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z908 u26 26),Z4474,(R (R Z7392 u16 16) u80 80),(R Z908 u26 26)⟩,⟨(R u63 Z1576 63),Z5203,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2490 49),Z5758,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3521,Z6664,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R (R Z6764 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z988 u87 87),(R (R Z4540 u93 93) u120 120),(R Z7425 u94 94),(R Z988 u87 87)⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z5229 u87 87),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u113 Z2520 113),(R Z5793 u102 102),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z184,Z3811,(R (R Z6922 u16 16) u80 80),Z184⟩,⟨Z1101,(R Z4772 u8 8),(R (R Z7604 u64 64) u94 94),Z1101⟩,⟨Z1873,(R Z5352 u93 93),Z1873,Z1873⟩,⟨(R u49 Z2699 49),Z6064,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z395,(R Z4023 u8 8),Z7167,Z395⟩,⟨(R Z1227 u8 8),(R Z4869 u8 8),(R Z7769 u94 94),(R Z1227 u8 8)⟩,⟨Z2082,Z5468,Z2082,Z2082⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R Z6288 u16 16) u80 80),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z615,Z4296,(R (R (R Z7344 u16 16) u80 80) u94 94),Z615⟩,⟨Z1430,Z4997,Z1430,Z1430⟩,⟨(R u107 Z2273 107),(R Z5668 u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3318,Z6516,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z6780,(R u1 Z38 1)⟩,⟨Z1004,(R Z4592 u102 102),(R Z7457 u94 94),Z1004⟩,⟨Z1660,(R Z5263 u93 93),Z1660,Z1660⟩,⟨(R u113 Z2552 113),(R (R Z5828 u102 102) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R Z6958 u64 64),(R u65 Z221 65)⟩,⟨Z1122,(R Z4792 u8 8),(R Z7643 u94 94),Z1122⟩,⟨(R u45 Z1892 45),Z5377,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2757,Z6122,Z2757,Z2757⟩⟩,⟨⟨Z459,(R Z4068 u87 87),(R (R Z7294 u16 16) u80 80),Z459⟩,⟨(R Z1279 u26 26),(R Z4891 u8 8),Z7798,(R Z1279 u26 26)⟩,⟨Z2172,Z5494,Z2172,Z2172⟩,⟨(R u107 Z3035 107),Z6340,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4340 u102 102),(R (R (R Z7362 u16 16) u80 80) u94 94),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u90 Z1450 90),(R Z5017 u120 120),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z5709 u93 93) u102 102),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3375,(R Z6572 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,Z6812,(R u65 Z70 65)⟩,⟨Z1027,(R Z4640 u102 102),Z7483,Z1027⟩,⟨Z1754,(R Z5286 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R (R Z5968 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3883,(R Z7006 u94 94),(R u78 Z275 78)⟩,⟨Z1150,(R (R Z4814 u8 8) u87 87),Z7667,Z1150⟩,⟨Z1966,(R Z5408 u120 120),Z1966,Z1966⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6198 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z512,Z4190,(R (R (R Z7311 u16 16) u80 80) u94 94),Z512⟩,⟨(R (R u90 Z1358 90) u94 94),Z4934,(R Z7847 u64 64),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2224 43),(R (R Z5536 u87 87) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3093,(R Z6416 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4392 u87 87) u102 102),(R (R Z7378 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1489,Z5039,Z1489,Z1489⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5732 u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3489,Z6618,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z6860,Z139⟩,⟨Z1064,(R Z4735 u8 8),Z7574,Z1064⟩,⟨(R u107 Z1828 107),Z5317,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2663,Z6014,Z2663,Z2663⟩⟩,⟨⟨Z341,(R (R Z3995 u8 8) u87 87),(R (R (R Z7059 u16 16) u80 80) u94 94),Z341⟩,⟨Z1167,(R (R Z4849 u8 8) u93 93),(R Z7711 u64 64),Z1167⟩,⟨Z2046,Z5447,Z2046,Z2046⟩,⟨(R Z2864 u64 64),(R (R Z6252 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z567,(R Z4238 u120 120),(R (R Z7328 u16 16) u80 80),Z567⟩,⟨Z1397,Z4957,Z1397,Z1397⟩,⟨(R u107 Z2241 107),(R Z5567 u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3189 126),Z6466,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u90 Z927 90),Z4490,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u90 Z927 90)⟩,⟨Z1580,Z5210,Z1580,Z1580⟩,⟨(R u49 Z2496 49),(R (R Z5764 u102 102) u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3545,Z6682,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R (R Z6768 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z992,(R Z4558 u102 102),Z7430,Z992⟩,⟨Z1625,(R Z5247 u93 93),Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z5799,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z188,Z3817,(R (R Z6927 u16 16) u80 80),Z188⟩,⟨Z1105,(R (R Z4776 u8 8) u102 102),(R Z7611 u64 64),Z1105⟩,⟨Z1879,Z5358,Z1879,Z1879⟩,⟨(R u113 Z2713 113),Z6076,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z402,(R Z4030 u8 8),(R (R (R Z7179 u16 16) u80 80) u94 94),Z402⟩,⟨Z1244,(R Z4873 u8 8),(R Z7777 u94 94),Z1244⟩,⟨(R (R Z2098 u102 102) u120 120),Z5475,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u90 Z2987 90),Z6296,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4316 u87 87),(R (R Z7349 u16 16) u80 80),(R u45 Z631 45)⟩,⟨(R Z1434 u26 26),(R Z5003 u93 93),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2277 107),(R Z5676 u120 120),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3325,(R Z6534 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,Z6786,(R u1 Z42 1)⟩,⟨Z1008,Z4600,Z7464,Z1008⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5269 u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2556 113),Z5840,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3859,Z6967,(R u65 Z231 65)⟩,⟨Z1128,(R Z4796 u8 8),(R Z7652 u94 94),Z1128⟩,⟨(R u109 Z1931 109),Z5384,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6136 u94 94),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z486 78),Z4082,(R (R Z7299 u16 16) u80 80),(R u78 Z486 78)⟩,⟨(R u90 Z1335 90),Z4921,Z7819,(R u90 Z1335 90)⟩,⟨Z2178,Z5500,Z2178,Z2178⟩,⟨Z3052,Z6364,Z3052,Z3052⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4350,(R (R (R Z7366 u16 16) u80 80) u94 94),(R (R Z747 u16 16) u47 47)⟩,⟨(R u90 Z1454 90),Z5023,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2321 109),(R (R Z5713 u93 93) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3418,(R Z6580 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,Z6819,(R u1 Z91 1)⟩,⟨Z1031,Z4664,(R Z7511 u64 64),Z1031⟩,⟨(R Z1778 u102 102),Z5293,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2628,Z5980,Z2628,Z2628⟩⟩,⟨⟨Z285,(R Z3919 u87 87),(R Z7015 u64 64),Z285⟩,⟨Z1155,(R (R (R Z4818 u8 8) u87 87) u102 102),Z7675,Z1155⟩,⟨Z2003,(R Z5421 u87 87),Z2003,Z2003⟩,⟨Z2841,Z6214,Z2841,Z2841⟩⟩,⟨⟨(R u43 Z531 43),(R Z4200 u87 87),(R (R Z7316 u16 16) u80 80),(R u43 Z531 43)⟩,⟨Z1362,(R Z4941 u93 93),Z1362,Z1362⟩,⟨(R u107 Z2228 107),(R Z5542 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3098,Z6432,Z3098,Z3098⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4402 u87 87),(R (R Z7384 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5047 u120 120),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z5743 u93 93) u120 120),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3496,Z6634,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z165,Z3764,Z6870,Z165⟩,⟨Z1078,(R (R Z4740 u8 8) u93 93),Z7584,Z1078⟩,⟨Z1847,Z5321,Z1847,Z1847⟩,⟨Z2670,Z6024,Z2670,Z2670⟩⟩,⟨⟨(R Z349 u87 87),(R Z4004 u8 8),(R (R Z7065 u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1205,(R (R Z4853 u8 8) u93 93),(R (R Z7740 u64 64) u94 94),Z1205⟩,⟨Z2050,(R Z5454 u93 93),Z2050,Z2050⟩,⟨(R u49 Z2902 49),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z587 u16 16),Z4254,(R (R Z7332 u16 16) u80 80),(R Z587 u16 16)⟩,⟨Z1408,(R Z4962 u120 120),Z1408,Z1408⟩,⟨(R u43 Z2245 43),(R Z5574 u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z6476,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z945,(R Z4500 u120 120),Z7406,Z945⟩,⟨Z1584,(R Z5214 u102 102),Z1584,Z1584⟩,⟨(R u113 Z2507 113),(R Z5770 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3553,Z6692,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z6723,(R u1 Z5 1)⟩,⟨Z970,(R Z4519 u93 93),Z7416,Z970⟩,⟨Z1589,Z5219,Z1589,Z1589⟩,⟨(R u113 Z2512 113),(R Z5779 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3793,(R Z6882 u64 64),Z176⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4745 u8 8),(R Z7596 u64 64),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1858,(R (R Z5329 u87 87) u93 93),Z1858,Z1858⟩,⟨Z2678,(R (R Z6040 u16 16) u80 80),Z2678,Z2678⟩⟩,⟨⟨Z382,(R Z4011 u8 8),(R Z7086 u94 94),Z382⟩,⟨Z1214,(R (R Z4860 u8 8) u102 102),(R Z7747 u64 64),Z1214⟩,⟨Z2057,(R Z5459 u93 93),Z2057,Z2057⟩,⟨Z2946,(R (R Z6270 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z593,(R Z4272 u93 93),(R (R Z7337 u16 16) u80 80),Z593⟩,⟨Z1413,(R Z4973 u87 87),Z1413,Z1413⟩,⟨(R u43 Z2250 43),(R Z5654 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z6488,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R (R Z6773 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z997,Z4568,Z7445,Z997⟩,⟨(R Z1647 u64 64),Z5253,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2529 49),Z5808,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z193,Z3829,Z6933,Z193⟩,⟨Z1110,(R Z4784 u8 8),Z7618,Z1110⟩,⟨Z1884,(R (R Z5365 u93 93) u102 102),Z1884,Z1884⟩,⟨(R u113 Z2726 113),Z6096,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4036 u8 8) u120 120),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u1 Z420 1)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z4880 u8 8) u102 102),(R Z7785 u94 94),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5482 u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6312,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4329,(R (R Z7355 u16 16) u80 80),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1442 90),(R (R Z5008 u93 93) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2300 45),Z5693,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3351,Z6550,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,Z6796,(R u65 Z63 65)⟩,⟨Z1019,Z4610,Z7474,Z1019⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5274,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2578 49),(R Z5857 u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3864,(R Z6981 u64 64),Z247⟩,⟨Z1140,(R Z4804 u8 8),(R (R Z7659 u64 64) u94 94),Z1140⟩,⟨Z1955,(R (R Z5393 u102 102) u120 120),Z1955,Z1955⟩,⟨(R u63 Z2795 63),Z6152,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4096,(R (R Z7304 u16 16) u80 80),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1347 90),Z4927,(R Z7831 u64 64),(R u90 Z1347 90)⟩,⟨(R Z2206 u110 110),(R Z5525 u87 87),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3077 u64 64),Z6382,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z767,(R Z4374 u87 87),(R (R Z7371 u16 16) u80 80),Z767⟩,⟨Z1467,(R Z5030 u102 102),Z1467,Z1467⟩,⟨(R u109 Z2326 109),(R Z5720 u93 93),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,(R Z6590 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z6849 u94 94),(R u65 Z117 65)⟩,⟨Z1036,Z4684,Z7552,Z1036⟩,⟨Z1784,Z5300,Z1784,Z1784⟩,⟨Z2647,(R Z5994 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z320,(R Z3984 u8 8),Z7031,Z320⟩,⟨Z1160,(R (R Z4838 u8 8) u93 93),Z7682,Z1160⟩,⟨(R Z2021 u47 47),(R Z5426 u87 87),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2850,(R (R Z6236 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z551 107),Z4218,(R (R Z7321 u16 16) u80 80),(R u107 Z551 107)⟩,⟨Z1387,Z4946,Z1387,Z1387⟩,⟨(R u107 Z2234 107),(R Z5554 u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3104,Z6450,Z3104,Z3104⟩⟩,⟨⟨(R Z905 u26 26),(R Z4412 u87 87),(R (R Z7389 u16 16) u80 80),(R Z905 u26 26)⟩,⟨Z1573,Z5196,Z1573,Z1573⟩,⟨(R (R Z2483 u80 80) u110 110),Z5755,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3506,(R Z6650 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R Z6739 u94 94),(R u1 Z18 1)⟩,⟨(R Z984 u87 87),(R Z4532 u93 93),Z7420,(R Z984 u87 87)⟩,⟨Z1604,(R Z5226 u87 87),Z1604,Z1604⟩,⟨(R u113 Z2516 113),(R Z5790 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z180,Z3799,(R (R Z6918 u16 16) u80 80),Z180⟩,⟨Z1098,(R Z4768 u8 8),(R Z7600 u94 94),Z1098⟩,⟨Z1867,(R Z5333 u87 87),Z1867,Z1867⟩,⟨(R u49 Z2682 49),Z6052,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z389,(R (R Z4018 u8 8) u102 102),(R Z7138 u94 94),Z389⟩,⟨Z1223,(R (R Z4864 u8 8) u120 120),(R Z7758 u64 64),Z1223⟩,⟨Z2066,(R Z5465 u102 102),Z2066,Z2066⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z6278 u16 16) u80 80),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4280,(R (R Z7341 u16 16) u80 80),(R Z612 u80 80)⟩,⟨Z1421,Z4992,Z1421,Z1421⟩,⟨(R u107 Z2270 107),(R Z5664 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3306 126),Z6504,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R (R Z6777 u16 16) u80 80),Z35⟩,⟨Z1001,(R Z4576 u120 120),(R Z7453 u94 94),Z1001⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5260 u93 93) u102 102),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R Z5823 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3843,Z6943,(R u1 Z206 1)⟩,⟨Z1114,(R Z4789 u8 8),Z7623,Z1114⟩,⟨Z1888,Z5373,Z1888,Z1888⟩,⟨Z2746,Z6112,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z440 65),Z4056,(R Z7257 u94 94),(R u65 Z440 65)⟩,⟨(R Z1275 u26 26),(R Z4886 u8 8),(R Z7791 u94 94),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5489,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6326,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4334,(R (R Z7359 u16 16) u80 80),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1447,Z5014,Z1447,Z1447⟩,⟨(R u45 Z2309 45),Z5699,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3359,Z6560,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,(R Z6809 u94 94),(R u65 Z67 65)⟩,⟨Z1024,(R Z4628 u102 102),Z7479,Z1024⟩,⟨Z1742,Z5280,Z1742,Z1742⟩,⟨(R u113 Z2603 113),Z5962,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3880,(R Z7003 u94 94),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1146 u94 94),(R Z4808 u8 8),Z7664,(R Z1146 u94 94)⟩,⟨Z1962,Z5403,Z1962,Z1962⟩,⟨Z2810,Z6178,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z503 78),(R Z4106 u120 120),(R (R Z7308 u16 16) u80 80),(R u78 Z503 78)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4931,Z7837,(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2217 43),(R Z5529 u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3087,(R Z6400 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R Z775 u80 80),(R Z4384 u87 87),(R (R Z7375 u16 16) u80 80),(R Z775 u80 80)⟩,⟨Z1475,Z5036,Z1475,Z1475⟩,⟨(R u45 Z2331 45),(R (R Z5727 u93 93) u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3465,Z6604,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z6853 u94 94),(R u65 Z127 65)⟩,⟨Z1041,(R Z4710 u120 120),Z7571,Z1041⟩,⟨(R u107 Z1815 107),(R Z5313 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2653,Z6008,Z2653,Z2653⟩⟩,⟨⟨Z331,(R Z3992 u8 8),(R (R Z7055 u16 16) u80 80),Z331⟩,⟨Z1164,(R Z4844 u8 8),(R Z7697 u94 94),Z1164⟩,⟨Z2041,Z5444,Z2041,Z2041⟩,⟨Z2859,(R (R Z6244 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z558 107),Z4232,(R (R Z7325 u16 16) u80 80),(R u107 Z558 107)⟩,⟨Z1393,(R Z4952 u87 87),Z1393,Z1393⟩,⟨(R u107 Z2238 107),(R (R Z5561 u87 87) u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6458 u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u90 Z920 90),Z4476,(R (R Z7393 u16 16) u80 80),(R u90 Z920 90)⟩,⟨Z1577,(R Z5204 u120 120),Z1577,Z1577⟩,⟨(R u49 Z2491 49),(R Z5761 u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3522,Z6674,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3599,(R (R Z6765 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z989,(R Z4544 u93 93),Z7426,Z989⟩,⟨(R (R (R Z1622 u87 87) u93 93) u127 127),(R Z5230 u87 87),(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z1622 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2521 113),Z5796,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z185,Z3813,(R (R (R Z6923 u16 16) u80 80) u94 94),Z185⟩,⟨Z1102,(R (R Z4773 u8 8) u93 93),Z7605,Z1102⟩,⟨Z1875,Z5353,Z1875,Z1875⟩,⟨(R u49 Z2700 49),(R Z6068 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z398,(R Z4024 u8 8),(R (R Z7174 u16 16) u80 80),Z398⟩,⟨Z1238,(R Z4870 u8 8),(R Z7772 u94 94),Z1238⟩,⟨Z2084,(R Z5469 u120 120),Z2084,Z2084⟩,⟨(R u126 Z2983 126),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4300 u120 120),(R (R Z7345 u16 16) u80 80),(R Z616 u80 80)⟩,⟨Z1431,(R Z4998 u120 120),Z1431,Z1431⟩,⟨(R u107 Z2274 107),Z5669,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3319,Z6518,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z6781,(R u1 Z39 1)⟩,⟨Z1005,Z4594,(R Z7458 u94 94),Z1005⟩,⟨Z1669,(R (R Z5264 u93 93) u120 120),Z1669,Z1669⟩,⟨(R u113 Z2553 113),(R Z5829 u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3849,Z6959,(R u65 Z225 65)⟩,⟨Z1124,(R Z4793 u8 8),Z7646,Z1124⟩,⟨(R u45 Z1898 45),Z5379,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2759 u62 62),Z6124,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z463,Z4074,(R (R Z7295 u16 16) u80 80),Z463⟩,⟨(R u90 Z1283 90),(R (R Z4894 u8 8) u120 120),Z7803,(R u90 Z1283 90)⟩,⟨Z2175,(R Z5495 u120 120),Z2175,Z2175⟩,⟨(R u107 Z3041 107),Z6352,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),Z4342,(R (R (R Z7363 u16 16) u80 80) u94 94),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨(R u90 Z1451 90),Z5018,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2318 109),(R Z5710 u93 93),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3378,(R Z6574 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z6813,(R u65 Z71 65)⟩,⟨Z1028,Z4652,(R Z7485 u64 64),Z1028⟩,⟨Z1755,(R Z5287 u102 102),Z1755,Z1755⟩,⟨(R u113 Z2616 113),Z5972,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,Z3884,(R (R Z7008 u64 64) u94 94),Z276⟩,⟨Z1151,(R (R (R Z4815 u8 8) u87 87) u93 93),Z7669,Z1151⟩,⟨Z1967,Z5409,Z1967,Z1967⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z6204,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u43 Z519 43),Z4192,(R (R Z7312 u16 16) u80 80),(R u43 Z519 43)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4937,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z5537 u87 87) u93 93),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3095,Z6420,Z3095,Z3095⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4396 u87 87),(R (R Z7380 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1490,Z5042,Z1490,Z1490⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5738 u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3491,Z6620,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z6864,Z141⟩,⟨Z1065,(R Z4736 u8 8),Z7575,Z1065⟩,⟨Z1837,Z5318,Z1837,Z1837⟩,⟨Z2664,Z6016,Z2664,Z2664⟩⟩,⟨⟨Z344,(R (R Z3996 u8 8) u87 87),(R (R Z7060 u16 16) u80 80),Z344⟩,⟨Z1168,(R (R Z4850 u8 8) u93 93),(R Z7722 u64 64),Z1168⟩,⟨Z2047,Z5449,Z2047,Z2047⟩,⟨(R Z2865 u64 64),(R (R Z6254 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z573,(R Z4240 u120 120),(R (R Z7329 u16 16) u80 80),Z573⟩,⟨Z1398,(R Z4958 u102 102),Z1398,Z1398⟩,⟨Z2242,(R Z5569 u87 87),Z2242,Z2242⟩,⟨(R u126 Z3195 126),Z6468,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z932,Z4494,Z7399,Z932⟩,⟨(R u63 Z1581 63),(R Z5211 u93 93),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u49 Z2499 49),(R Z5765 u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3546,Z6684,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R (R Z6769 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z993,(R Z4560 u102 102),Z7431,Z993⟩,⟨Z1626,Z5248,Z1626,Z1626⟩,⟨(R u49 Z2525 49),Z5802,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z3823,(R (R Z6928 u16 16) u80 80),Z189⟩,⟨Z1106,(R Z4778 u8 8),Z7612,Z1106⟩,⟨Z1880,(R Z5359 u120 120),Z1880,Z1880⟩,⟨(R u113 Z2714 113),Z6084,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4031 u8 8),(R (R Z7180 u16 16) u80 80),(R Z403 u80 80)⟩,⟨(R Z1248 u87 87),(R (R Z4876 u8 8) u102 102),(R Z7779 u94 94),(R Z1248 u87 87)⟩,⟨(R (R Z2099 u102 102) u120 120),Z5476,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u126 Z2989 126),Z6300,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u45 Z633 45),Z4322,(R (R Z7350 u16 16) u80 80),(R u45 Z633 45)⟩,⟨(R Z1435 u26 26),(R (R Z5004 u93 93) u102 102),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2278 107),(R Z5681 u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3326,(R Z6536 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,Z6788,(R u1 Z43 1)⟩,⟨Z1009,Z4602,Z7468,Z1009⟩,⟨(R (R Z1677 u80 80) u94 94),Z5270,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2557 113),(R Z5843 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z6970 u64 64),(R u65 Z232 65)⟩,⟨Z1131,(R (R Z4799 u8 8) u87 87),(R Z7654 u94 94),Z1131⟩,⟨(R Z1939 u102 102),Z5385,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2787,Z6138,Z2787,Z2787⟩⟩,⟨⟨(R u90 Z488 90),Z4084,(R (R Z7300 u16 16) u80 80),(R u90 Z488 90)⟩,⟨(R u90 Z1336 90),Z4922,Z7820,(R u90 Z1336 90)⟩,⟨Z2201,(R Z5503 u120 120),Z2201,Z2201⟩,⟨Z3056,(R Z6366 u94 94),Z3056,Z3056⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4352,(R (R (R Z7367 u16 16) u80 80) u94 94),(R (R Z748 u16 16) u47 47)⟩,⟨(R u90 Z1455 90),Z5024,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2322 109),(R Z5714 u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3432,(R Z6582 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,Z6824,(R u1 Z92 1)⟩,⟨Z1032,Z4674,Z7526,Z1032⟩,⟨(R Z1779 u102 102),(R Z5294 u120 120),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2639,Z5984,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z287 78),(R Z3974 u8 8),Z7016,(R u78 Z287 78)⟩,⟨Z1156,(R (R Z4820 u8 8) u87 87),(R Z7677 u64 64),Z1156⟩,⟨Z2006,(R Z5422 u87 87),Z2006,Z2006⟩,⟨Z2843,Z6216,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z542 107),Z4206,(R (R Z7317 u16 16) u80 80),(R u107 Z542 107)⟩,⟨Z1365,Z4942,Z1365,Z1365⟩,⟨(R u107 Z2229 107),(R (R Z5543 u87 87) u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3100,Z6436,Z3100,Z3100⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4404 u87 87),(R (R Z7385 u16 16) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5048,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z5744 u93 93),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3498,Z6638,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z172,Z3765,Z6874,Z172⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4741 u8 8),(R Z7588 u94 94),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1849,Z5322,Z1849,Z1849⟩,⟨Z2674,(R Z6026 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4006 u8 8) u93 93),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z350 u87 87)⟩,⟨Z1206,(R (R Z4854 u8 8) u93 93),Z7742,Z1206⟩,⟨Z2051,(R Z5455 u93 93),Z2051,Z2051⟩,⟨(R u113 Z2928 113),(R (R Z6261 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4256,(R (R Z7333 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1409,Z4963,Z1409,Z1409⟩,⟨(R u43 Z2246 43),(R (R Z5577 u87 87) u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6478,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z958,Z4504,Z7411,Z958⟩,⟨(R u63 Z1585 63),Z5215,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2508 113),Z5771,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3555,Z6696,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,Z6724,(R u1 Z8 1)⟩,⟨Z971,(R Z4520 u93 93),Z7417,Z971⟩,⟨(R u63 Z1590 63),(R Z5223 u87 87),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2513 113),Z5780,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z177,Z3794,(R (R Z6885 u16 16) u80 80),Z177⟩,⟨Z1095,(R Z4746 u8 8),(R Z7597 u94 94),Z1095⟩,⟨Z1859,(R Z5330 u87 87),Z1859,Z1859⟩,⟨(R Z2679 u120 120),Z6044,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z383,(R Z4012 u8 8),(R Z7098 u94 94),Z383⟩,⟨Z1216,(R Z4861 u8 8),(R Z7753 u64 64),Z1216⟩,⟨Z2060,(R (R Z5460 u93 93) u120 120),Z2060,Z2060⟩,⟨Z2949,(R (R Z6272 u16 16) u80 80),Z2949,Z2949⟩⟩,⟨⟨Z599,Z4274,(R (R Z7338 u16 16) u80 80),Z599⟩,⟨Z1418,(R Z4974 u87 87),Z1418,Z1418⟩,⟨(R u43 Z2251 43),(R Z5658 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z6494,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R (R Z6774 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z998,Z4570,Z7446,Z998⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5254 u120 120),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z5811 u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3830,Z6934,Z194⟩,⟨Z1111,(R (R Z4785 u8 8) u87 87),Z7619,Z1111⟩,⟨Z1885,(R Z5368 u93 93),Z1885,Z1885⟩,⟨Z2731,(R Z6098 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z423 1),(R Z4038 u8 8),Z7221,(R u1 Z423 1)⟩,⟨(R Z1253 u120 120),(R Z4883 u8 8),(R (R Z7786 u64 64) u94 94),(R Z1253 u120 120)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5483 u102 102),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u43 Z3009 43),(R Z6314 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4330,(R (R Z7356 u16 16) u80 80),(R u109 Z657 109)⟩,⟨(R u90 Z1443 90),(R Z5009 u93 93),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2301 45),(R Z5694 u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3352,Z6552,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R Z6797 u94 94),(R u65 Z64 65)⟩,⟨Z1021,Z4612,Z7475,Z1021⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5277 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z5863 u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3866,Z6996,(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1142 u94 94),(R (R Z4805 u8 8) u102 102),Z7660,(R Z1142 u94 94)⟩,⟨Z1956,(R Z5394 u102 102),Z1956,Z1956⟩,⟨(R u63 Z2796 63),Z6156,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u78 Z498 78),Z4100,(R (R Z7305 u16 16) u80 80),(R u78 Z498 78)⟩,⟨(R u90 Z1348 90),Z4928,Z7833,(R u90 Z1348 90)⟩,⟨(R u43 Z2212 43),(R Z5526 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3078 u64 64),Z6392,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4376 u87 87),(R (R Z7372 u16 16) u80 80),(R Z772 u80 80)⟩,⟨Z1468,(R Z5031 u102 102),Z1468,Z1468⟩,⟨(R u109 Z2327 109),(R (R Z5721 u93 93) u120 120),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3462,(R Z6592 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z6850 u94 94),(R u65 Z118 65)⟩,⟨Z1037,(R Z4694 u120 120),(R Z7556 u64 64),Z1037⟩,⟨(R u43 Z1789 43),(R Z5303 u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,(R Z5996 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R Z323 u8 8),(R Z3986 u8 8),(R Z7033 u64 64),(R Z323 u8 8)⟩,⟨Z1161,(R Z4839 u8 8),(R Z7684 u64 64),Z1161⟩,⟨(R Z2022 u47 47),(R (R Z5427 u87 87) u120 120),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2852,(R (R Z6238 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z554 107),Z4220,(R (R Z7322 u16 16) u80 80),(R u107 Z554 107)⟩,⟨Z1388,Z4947,Z1388,Z1388⟩,⟨(R u107 Z2235 107),(R (R Z5555 u87 87) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3105,Z6452,Z3105,Z3105⟩⟩,⟨⟨Z906,(R Z4470 u93 93),(R (R Z7390 u16 16) u80 80),Z906⟩,⟨Z1574,(R Z5197 u93 93),Z1574,Z1574⟩,⟨(R (R Z2484 u80 80) u110 110),Z5756,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3517,Z6656,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z6740,(R u65 Z19 65)⟩,⟨(R Z985 u87 87),(R Z4534 u93 93),(R Z7422 u64 64),(R Z985 u87 87)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5227 u87 87) u102 102),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2517 113),(R Z5791 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z181,Z3800,(R (R Z6919 u16 16) u80 80),Z181⟩,⟨Z1099,(R Z4769 u8 8),(R Z7601 u94 94),Z1099⟩,⟨Z1869,(R Z5335 u87 87),Z1869,Z1869⟩,⟨(R u49 Z2688 49),Z6056,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z391,(R (R Z4019 u8 8) u102 102),(R Z7140 u94 94),Z391⟩,⟨(R Z1224 u8 8),(R Z4865 u8 8),Z7759,(R Z1224 u8 8)⟩,⟨(R Z2072 u8 8),Z5466,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z6280 u16 16) u80 80),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4284 u102 102),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z613 u80 80)⟩,⟨Z1422,Z4993,Z1422,Z1422⟩,⟨(R u107 Z2271 107),Z5666,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3309,Z6508,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R (R (R Z6778 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z1002,Z4580,(R Z7455 u94 94),Z1002⟩,⟨Z1656,(R Z5261 u93 93),Z1656,Z1656⟩,⟨(R u113 Z2550 113),(R (R Z5824 u102 102) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3845,(R Z6945 u64 64),(R u1 Z211 1)⟩,⟨Z1115,(R Z4790 u8 8),Z7627,Z1115⟩,⟨Z1889,(R Z5374 u102 102),Z1889,Z1889⟩,⟨Z2750,Z6116,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z4062,(R Z7259 u94 94),(R u65 Z446 65)⟩,⟨(R Z1276 u26 26),(R Z4889 u8 8),(R (R Z7793 u64 64) u94 94),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5490 u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3028 107),Z6332,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4336,(R (R Z7360 u16 16) u80 80),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1448,Z5015,Z1448,Z1448⟩,⟨(R u45 Z2310 45),(R Z5702 u120 120),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3372,Z6562,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z6810,(R u65 Z68 65)⟩,⟨Z1025,(R Z4632 u102 102),Z7480,Z1025⟩,⟨Z1748,(R Z5281 u120 120),Z1748,Z1748⟩,⟨(R u113 Z2604 113),Z5964,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3881,(R Z7004 u94 94),(R Z272 u14 14)⟩,⟨(R Z1147 u94 94),(R (R Z4809 u8 8) u120 120),Z7665,(R Z1147 u94 94)⟩,⟨Z1964,(R Z5404 u120 120),Z1964,Z1964⟩,⟨(R (R Z2834 u120 120) u127 127),Z6184,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4108 u120 120),(R (R Z7309 u16 16) u80 80),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4932,(R Z7839 u64 64),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z5532 u87 87) u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3089,Z6404,Z3089,Z3089⟩⟩,⟨⟨Z830,(R Z4388 u87 87),(R (R (R Z7376 u16 16) u64 64) u80 80),Z830⟩,⟨Z1477,Z5037,Z1477,Z1477⟩,⟨(R u45 Z2334 45),(R (R (R Z5728 u93 93) u102 102) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,Z6612,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z6856,(R u65 Z128 65)⟩,⟨Z1044,(R Z4712 u120 120),Z7572,Z1044⟩,⟨(R u107 Z1818 107),Z5315,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2654,Z6010,Z2654,Z2654⟩⟩,⟨⟨Z333,(R (R Z3993 u8 8) u87 87),(R (R Z7056 u16 16) u80 80),Z333⟩,⟨Z1165,(R (R Z4845 u8 8) u120 120),(R Z7701 u94 94),Z1165⟩,⟨Z2043,Z5445,Z2043,Z2043⟩,⟨(R Z2861 u64 64),(R (R Z6246 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z559,Z4234,(R (R Z7326 u16 16) u80 80),Z559⟩,⟨Z1394,(R Z4955 u93 93),Z1394,Z1394⟩,⟨(R u107 Z2239 107),(R (R Z5563 u87 87) u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3185 126),(R Z6460 u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4484 u102 102),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u90 Z924 90)⟩,⟨Z1578,Z5205,Z1578,Z1578⟩,⟨(R u49 Z2492 49),(R Z5762 u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3524,Z6676,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R (R Z6766 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z990,Z4554,Z7428,Z990⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5231 u87 87) u120 120),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨Z2522,Z5797,Z2522,Z2522⟩⟩,⟨⟨Z186,Z3814,(R (R Z6924 u16 16) u80 80),Z186⟩,⟨Z1103,(R Z4774 u8 8),Z7607,Z1103⟩,⟨Z1876,(R Z5355 u102 102),Z1876,Z1876⟩,⟨(R u113 Z2708 113),Z6070,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4026 u8 8),(R (R Z7175 u16 16) u80 80),(R Z400 u80 80)⟩,⟨Z1239,(R Z4871 u8 8),(R Z7774 u94 94),Z1239⟩,⟨Z2093,Z5470,Z2093,Z2093⟩,⟨(R u126 Z2984 126),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4302,(R (R Z7347 u16 16) u80 80),(R Z617 u80 80)⟩,⟨Z1432,Z4999,Z1432,Z1432⟩,⟨(R u107 Z2275 107),Z5674,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3322,Z6526,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R Z6784 u94 94),(R u1 Z40 1)⟩,⟨Z1006,Z4596,(R (R Z7460 u64 64) u94 94),Z1006⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5265 u93 93),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2554 113),(R (R Z5832 u102 102) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R Z6962 u94 94),(R u65 Z226 65)⟩,⟨Z1125,(R Z4794 u8 8),Z7647,Z1125⟩,⟨(R u45 Z1899 45),(R Z5382 u102 102),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u126 Z2769 126),Z6132,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4078 u93 93),(R (R Z7297 u16 16) u80 80),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1284 90),(R Z4895 u8 8),(R Z7816 u64 64),(R u90 Z1284 90)⟩,⟨Z2176,Z5496,Z2176,Z2176⟩,⟨(R u107 Z3045 107),Z6354,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z724,Z4344,(R (R (R Z7364 u16 16) u80 80) u94 94),Z724⟩,⟨(R u90 Z1452 90),(R Z5021 u102 102),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2319 109),(R Z5711 u93 93),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3388,(R Z6576 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z6814,Z88⟩,⟨Z1029,Z4656,Z7502,Z1029⟩,⟨Z1756,(R (R Z5288 u102 102) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2617 113),Z5974,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3885,Z7009,(R u78 Z281 78)⟩,⟨Z1152,(R (R Z4816 u8 8) u87 87),Z7673,Z1152⟩,⟨Z1968,(R Z5419 u87 87),Z1968,Z1968⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z6206,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u43 Z521 43),Z4194,(R (R Z7314 u16 16) u80 80),(R u43 Z521 43)⟩,⟨Z1360,(R Z4938 u87 87),Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R (R (R Z5538 u87 87) u93 93) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3096,Z6424,Z3096,Z3096⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4398 u87 87),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1492,(R Z5043 u120 120),Z1492,Z1492⟩,⟨Z2435,(R (R Z5739 u93 93) u120 120),Z2435,Z2435⟩,⟨Z3493,Z6624,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z161,Z3762,Z6865,Z161⟩,⟨Z1067,(R (R Z4737 u8 8) u87 87),Z7576,Z1067⟩,⟨Z1841,(R Z5319 u102 102),Z1841,Z1841⟩,⟨Z2668,Z6020,Z2668,Z2668⟩⟩,⟨⟨(R Z347 u87 87),(R Z4002 u8 8),(R (R Z7062 u16 16) u80 80),(R Z347 u87 87)⟩,⟨Z1201,(R (R (R Z4851 u8 8) u93 93) u102 102),(R Z7733 u94 94),Z1201⟩,⟨Z2048,(R Z5450 u120 120),Z2048,Z2048⟩,⟨(R Z2866 u64 64),(R (R Z6256 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z579,Z4242,(R (R Z7330 u16 16) u80 80),Z579⟩,⟨Z1399,Z4959,Z1399,Z1399⟩,⟨(R u43 Z2243 43),(R Z5572 u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z6470,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z936,Z4496,Z7401,Z936⟩,⟨(R u63 Z1582 63),Z5212,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2505 49),Z5768,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3547,(R Z6685 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R (R (R Z6770 u16 16) u80 80) u94 94),(R u65 Z27 65)⟩,⟨Z994,Z4561,(R Z7433 u64 64),Z994⟩,⟨Z1627,Z5249,Z1627,Z1627⟩,⟨(R u49 Z2526 49),(R Z5803 u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z190,Z3825,(R (R Z6929 u16 16) u80 80),Z190⟩,⟨Z1107,(R Z4779 u8 8),Z7613,Z1107⟩,⟨Z1881,Z5360,Z1881,Z1881⟩,⟨(R u113 Z2719 113),Z6086,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4032 u8 8),(R (R Z7182 u16 16) u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z4877 u8 8) u102 102),(R Z7782 u94 94),(R (R Z1249 u87 87) u120 120)⟩,⟨(R Z2100 u120 120),(R Z5477 u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6302,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4324,(R (R (R Z7352 u16 16) u64 64) u80 80),(R u45 Z634 45)⟩,⟨(R Z1439 u26 26),(R Z5005 u93 93),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2294,(R (R Z5683 u102 102) u120 120),Z2294,Z2294⟩,⟨Z3328,Z6540,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,Z6789,(R u1 Z44 1)⟩,⟨Z1016,Z4604,Z7469,Z1016⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5271,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),Z5844,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R Z6973 u94 94),(R u65 Z237 65)⟩,⟨Z1133,(R Z4801 u8 8),(R Z7655 u94 94),Z1133⟩,⟨Z1944,(R Z5386 u120 120),Z1944,Z1944⟩,⟨(R u63 Z2789 63),Z6140,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4086,(R (R Z7301 u16 16) u80 80),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1341 90),(R Z4923 u87 87),(R Z7822 u64 64),(R u90 Z1341 90)⟩,⟨(R Z2202 u110 110),(R (R Z5521 u87 87) u93 93),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3067,Z6372,Z3067,Z3067⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4354 u120 120),(R (R (R Z7368 u16 16) u80 80) u94 94),(R (R Z749 u16 16) u47 47)⟩,⟨Z1456,(R Z5025 u120 120),Z1456,Z1456⟩,⟨(R u109 Z2323 109),(R (R Z5717 u93 93) u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,(R Z6584 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,Z6826,(R u1 Z100 1)⟩,⟨Z1033,Z4676,(R Z7532 u94 94),Z1033⟩,⟨(R Z1780 u102 102),Z5295,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2642,Z5988,Z2642,Z2642⟩⟩,⟨⟨(R u78 Z290 78),(R Z3975 u8 8),Z7018,(R u78 Z290 78)⟩,⟨Z1157,(R (R Z4821 u8 8) u87 87),Z7678,Z1157⟩,⟨(R Z2017 u47 47),(R (R Z5423 u87 87) u102 102),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2844,Z6218,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z545 107),Z4208,(R (R Z7318 u16 16) u80 80),(R u107 Z545 107)⟩,⟨Z1371,Z4943,Z1371,Z1371⟩,⟨(R u107 Z2230 107),(R Z5544 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3101,Z6440,Z3101,Z3101⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4406 u87 87) u120 120),(R (R Z7386 u16 16) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R Z5051 u120 120),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z5747 u93 93) u120 120),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3500,Z6640,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z173,Z3769,Z6875,Z173⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4742 u8 8),Z7589,(R (R Z1090 u87 87) u93 93)⟩,⟨Z1850,(R Z5323 u120 120),Z1850,Z1850⟩,⟨(R Z2675 u120 120),Z6032,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4007 u8 8) u93 93),Z7072,(R Z351 u87 87)⟩,⟨Z1208,(R (R (R Z4855 u8 8) u93 93) u120 120),Z7743,Z1208⟩,⟨Z2052,(R (R Z5456 u93 93) u102 102),Z2052,Z2052⟩,⟨(R u113 Z2934 113),(R (R Z6262 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z589,(R Z4258 u87 87),(R (R (R Z7334 u16 16) u80 80) u94 94),Z589⟩,⟨Z1410,(R Z4967 u87 87),Z1410,Z1410⟩,⟨(R u43 Z2247 43),(R Z5578 u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),Z6480,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z959,(R Z4516 u93 93),Z7413,Z959⟩,⟨Z1586,Z5216,Z1586,Z1586⟩,⟨(R u113 Z2509 113),Z5774,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3557,(R Z6708 u64 64),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32839 ok32839)
