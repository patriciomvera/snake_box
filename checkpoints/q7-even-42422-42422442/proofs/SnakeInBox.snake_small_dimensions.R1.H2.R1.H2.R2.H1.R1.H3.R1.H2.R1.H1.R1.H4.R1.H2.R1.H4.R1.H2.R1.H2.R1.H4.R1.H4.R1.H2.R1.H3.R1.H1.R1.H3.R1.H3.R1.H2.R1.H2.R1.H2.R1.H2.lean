import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s23551 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 113262181384270) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162629) (lf 828750302298963988) (lf 59928820162629) (lf 59928820162629)) (lf 130307900154029)) (node (node (lf 110510650499207) (lf 864774701002719248) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062946280693858444) (lf 1008922877649223764) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 6789149506826970382372) (lf 1744981) (lf 1744981)) (lf 9224480056519836713138)) (node (node (lf 44533509398537) (lf 7822239225953552613400) (lf 44533509398537) (lf 44533509398537)) (node (lf 828761849185206420) (lf 950352990869733412) (lf 828761849185206420) (lf 828761849185206420)) (lf 2056413) (lf 3252619)) (node (node (lf 10330573028832560971784) (lf 102266795638824) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 581699) (lf 87970057682952) (lf 581699) (lf 581699)) (lf 7047258149) (lf 3457353))) (node (node (node (lf 1204363) (lf 12080930856) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 105565600006198) (lf 15503515783) (lf 15503515783)) (node (lf 1062970472097464516) (lf 1062939682751217700) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192058063)) (node (node (lf 9597722763) (lf 105564660170768) (lf 9597722763) (lf 9597722763)) (node (lf 1368207) (lf 1004399483054063624) (lf 1368207) (lf 1368207)) (node (lf 679959) (lf 8707691961886615994416) (lf 679959) (lf 679959)) (lf 16577880247)) (node (node (lf 792721505079378060) (lf 94568603516958) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16577388723) (lf 950360687853895722) (lf 16577388723) (lf 16577388723)) (lf 794719) (lf 3408153)) (node (node (lf 7969822190145161576584) (lf 131954281152552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 117111747289221) (lf 765686708812726280) (lf 117111747289221) (lf 117111747289221)) (lf 1892455) (lf 3490133))) (node (node (node (lf 10000343173) (lf 113261778591822) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999397) (lf 112163072458828) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998050958) (lf 828759099197292592) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 62129856716849)) (node (node (lf 774698310208405636) (lf 954868683783176208) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686353) (lf 116009215361044) (lf 16174686353) (lf 16174686353)) (node (lf 2023623) (lf 8781713129760258621496) (lf 2023623) (lf 2023623)) (lf 8523833451)) (node (node (lf 99516071190675) (lf 102266662273054) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824107) (lf 1071979318672736304) (lf 12550824107) (lf 12550824107)) (lf 1013431976714764448) (lf 3195173)) (node (node (lf 1288081172555022350) (lf 1144014372453990454) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 40136939708425) (lf 720654015100207116) (lf 40136939708425) (lf 40136939708425)) (lf 7584161865) (lf 3260771))) (node (node (node (lf 13355786375) (lf 131954483085424) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 1144046259230720112) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395921) (lf 127554087092304) (lf 53331750395921) (lf 53331750395921)) (lf 132507057856689)) (node (node (lf 10671480971) (lf 105563317141528) (lf 10671480971) (lf 10671480971)) (node (lf 133603213631667) (lf 1098994317488193556) (lf 133603213631667) (lf 133603213631667)) (lf 14564368585) (lf 141304358985967)) (node (node (lf 3691241495) (lf 954868684722700318) (lf 3691241495) (lf 3691241495)) (node (lf 17114292407) (lf 140753462091886) (lf 17114292407) (lf 17114292407)) (lf 1876131) (lf 3244337)) (node (node (lf 1008894837821472912) (lf 1144024268058640456) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107668906121) (lf 140746884251660) (lf 128107668906121) (lf 128107668906121)) (lf 7449960491) (lf 3252619)))) (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 810742502000967812) (lf 139650460450942) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12249124497688531386436) (lf 140748226986004) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1080994218402152652)) (node (node (lf 110511187370117) (lf 9371657637358869921808) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040468651) (lf 1144037463540351072) (lf 16040468651) (lf 16040468651)) (node (lf 12544308436063486623764) (lf 792723699739787300) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 134706483601589)) (node (node (lf 10035389090457605750792) (lf 927843788020891672) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098979476296204436) (lf 1044957720103157796) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1826971) (lf 3547567)) (node (node (lf 101715094462601) (lf 12886425640) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 140748226887688) (lf 1613893) (lf 1613893)) (lf 7852564517) (lf 3457357))) (node (node (node (lf 1597587) (lf 13087801384) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 1008908583326974006) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 828753601639153702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175194319)) (node (node (lf 13624500363) (lf 1144008873016803344) (lf 13624500363) (lf 13624500363)) (node (lf 1071953479747289230) (lf 122604673957896) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 974871) (lf 1071953475720052784) (lf 974871) (lf 974871)) (lf 1144050111280365750)) (node (node (lf 3422724115) (lf 1008893184392364062) (lf 3422724115) (lf 3422724115)) (node (lf 3825655849) (lf 1044951123436044330) (lf 3825655849) (lf 3825655849)) (lf 1843423) (lf 3522841)) (node (node (lf 10671579275) (lf 1144037459110920232) (lf 10671579275) (lf 10671579275)) (node (lf 8412670170696942895236) (lf 1153018270757289992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274535) (lf 3424599))) (node (node (node (lf 11074117765) (lf 102266795745334) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 131954281758832) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434573) (lf 1062946279820984368) (lf 62127843434573) (lf 62127843434573)) (lf 62129454063665)) (node (node (lf 918828891447050372) (lf 8855337954478412857360) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132504104607889) (lf 1004393986301149204) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 1153051260133146692) (lf 1777753) (lf 1777753)) (lf 16846315707)) (node (node (lf 117108257235077) (lf 1080962877219536926) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953542839) (lf 1004403883919212594) (lf 12953542839) (lf 12953542839)) (lf 843877) (lf 3326245)) (node (node (lf 8191075032088930599054) (lf 116560716202068) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874249) (lf 747685508469276684) (lf 57729796874249) (lf 57729796874249)) (lf 108807456308923179341512744) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 112163072270412) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 1008916280579457096) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843385361) (lf 17181179984) (lf 62127843385361) (lf 62127843385361)) (lf 1153054011731837104)) (node (node (lf 13892837519) (lf 105564660236312) (lf 13892837519) (lf 13892837519)) (node (lf 8929061901273753084066) (lf 116009886548010) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 14564270233) (lf 17114783983)) (node (node (lf 12282175639) (lf 100067101294632) (lf 12282175639) (lf 12282175639)) (node (lf 2089143) (lf 6493884492663606050824) (lf 2089143) (lf 2089143)) (lf 1892515) (lf 3277107)) (node (node (lf 319523) (lf 1080977171810222158) (lf 319523) (lf 319523)) (node (lf 8560262138234951729288) (lf 747685508603494414) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726059) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 102265521373208) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 116561118920788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124497688531337228) (lf 1153055654958497812) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1067481769849749676)) (node (node (lf 900799099506311300) (lf 105562780270608) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450127) (lf 8855365006862502707272) (lf 1450127) (lf 1450127)) (node (lf 9003002018649834406036) (lf 1153049058962374692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134706416484532)) (node (node (lf 97316511015053) (lf 900825488791502872) (lf 97316511015053) (lf 97316511015053)) (node (lf 11437512781245968597014) (lf 1004399485067329574) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 2056395) (lf 3293453)) (node (node (lf 119309428007061) (lf 123157785346088) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681115943859833552900) (lf 738665111048454152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638241477) (lf 3440975))) (node (node (node (lf 2483101701) (lf 131954482970736) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 918839889314283574) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556295) (lf 1062940782262845478) (lf 61028197556295) (lf 61028197556295)) (lf 17114718415)) (node (node (lf 9887797105876965343236) (lf 837769595913158672) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 167133284016168) (lf 122606285062156) (lf 167133284016168) (lf 167133284016168)) (node (lf 1777863) (lf 1153049059767681072) (lf 1777863) (lf 1777863)) (lf 1693418338862825528)) (node (node (lf 12013707411) (lf 102266125402142) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974297) (lf 1098994318964588586) (lf 101717107974297) (lf 101717107974297)) (lf 1843297) (lf 3522845)) (node (node (lf 221205) (lf 116560313548884) (lf 221205) (lf 221205)) (node (lf 13893181639) (lf 9002839845076273135624) (lf 13893181639) (lf 13893181639)) (lf 16577798375) (lf 3375457))) (node (node (node (lf 13221798021) (lf 12886425763) (lf 13221798021) (lf 13221798021)) (node (lf 163834346430498) (lf 1144024268998164552) (lf 163834346430498) (lf 163834346430498)) (node (lf 44535523123217) (lf 97867272945714) (lf 44535523123217) (lf 44535523123217)) (lf 13577312604388730732592)) (node (node (lf 43432789794823) (lf 711652306692849688) (lf 43432789794823) (lf 43432789794823)) (node (lf 1378164161762451490) (lf 950360686377500692) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 5973385241) (lf 140753058463824) (lf 5973385241) (lf 5973385241)) (lf 958573)) (node (node (lf 954846693886673028) (lf 900822190659272734) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581239) (lf 116010825416760) (lf 1581239) (lf 1581239)) (lf 876647) (lf 3162411)) (node (node (lf 106113677910161) (lf 112163072344140) (lf 106113677910161) (lf 106113677910161)) (node (lf 99135754527527676485877768) (lf 1044923083876270092) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 131957033582820) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 116561118781524) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577765) (lf 954875284074168396) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 140753058922600) (lf 1728595) (lf 1728595)) (lf 7852679219)) (node (node (lf 26939175854093) (lf 954857689203769368) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740181) (lf 10738098256) (lf 101716973740181) (lf 101716973740181)) (lf 679963) (lf 141303419248833)) (node (node (lf 12282159239) (lf 112161729380392) (lf 12282159239) (lf 12282159239)) (node (lf 12953526449) (lf 6789041405042750504968) (lf 12953526449) (lf 12953526449)) (lf 1990851) (lf 3547567)) (node (node (lf 1368227) (lf 1144037462198173792) (lf 1368227) (lf 1368227)) (node (lf 5302231115) (lf 1044923084010487822) (lf 5302231115) (lf 5302231115)) (lf 9224444023324234301610) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 98966986539038) (lf 1597573) (lf 1597573)) (node (lf 10847144904496058220550) (lf 1080973873812209736) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960629957) (lf 828752502127525924) (lf 130306960629957) (lf 130306960629957)) (lf 13503521126143666995278)) (node (node (lf 1138699) (lf 1008885487810969616) (lf 1138699) (lf 1138699)) (node (lf 16040419495) (lf 950349690455752712) (lf 16040419495) (lf 16040419495)) (node (lf 974937) (lf 1153018272770555942) (lf 974937) (lf 974937)) (lf 1040503)) (node (node (lf 97317584773257) (lf 1008911879848591384) (lf 97317584773257) (lf 97317584773257)) (node (lf 12416639143) (lf 1099000915765919782) (lf 12416639143) (lf 12416639143)) (lf 15101305045) (lf 3490065)) (node (node (lf 6789122479188201341064) (lf 112163071557672) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125908377215173) (lf 6789149491433807593480) (lf 125908377215173) (lf 125908377215173)) (lf 15906676901) (lf 3375445))) (node (node (node (lf 2483200005) (lf 12886376483) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061861) (lf 1080969475899916342) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929432590) (lf 792727003643379754) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856946257)) (node (node (lf 95117487743109) (lf 954865385248292880) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953460909) (lf 1004399483456716814) (lf 12953460909) (lf 12953460909)) (node (lf 2023635) (lf 1044936275599687736) (lf 2023635) (lf 2023635)) (lf 1693417238545760312)) (node (node (lf 1677893651) (lf 954857689606422558) (lf 1677893651) (lf 1677893651)) (node (lf 864792845495992472) (lf 1004403883784994864) (lf 864792845495992472) (lf 864792845495992472)) (lf 193520556818512) (lf 3473695)) (node (node (lf 1302559) (lf 918834391085056054) (lf 1302559) (lf 1302559)) (node (lf 13893165191) (lf 1071931485487497224) (lf 13893165191) (lf 13893165191)) (lf 16577781927) (lf 3514795))) (node (node (node (lf 2617368583) (lf 113262785413198) (lf 2617368583) (lf 2617368583)) (node (lf 12550774955) (lf 954876383183142990) (lf 12550774955) (lf 12550774955)) (node (lf 53331750395977) (lf 1071957877122252856) (lf 53331750395977) (lf 53331750395977)) (lf 141303419363561)) (node (node (lf 9731956871) (lf 7822131139562495524888) (lf 9731956871) (lf 9731956871)) (node (lf 133602945179827) (lf 1044951121959649300) (lf 133602945179827) (lf 133602945179827)) (node (lf 729161) (lf 140753863868496) (lf 729161) (lf 729161)) (lf 1720444884832141406)) (node (node (lf 1237015) (lf 1144016570537721886) (lf 1237015) (lf 1237015)) (node (lf 2089153) (lf 140752455139384) (lf 2089153) (lf 2089153)) (lf 1892581) (lf 3309867)) (node (node (lf 123705863905425) (lf 131954281644144) (lf 123705863905425) (lf 123705863905425)) (node (lf 128106595147913) (lf 828739302619283468) (lf 128106595147913) (lf 128106595147913)) (lf 131957033566408) (lf 3482023))) (node (node (node (lf 79791760605869319544422404) (lf 139650862964862) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062946280693907620) (lf 954876383585796174) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1745107) (lf 1099009161700474990) (lf 1745107) (lf 1745107)) (lf 16443662515)) (node (node (lf 44533509398543) (lf 102266662223896) (lf 44533509398543) (lf 44533509398543)) (node (lf 101716973625493) (lf 134154579869812) (lf 101716973625493) (lf 101716973625493)) (lf 12765696389844098957338) (lf 1157564758318907584)) (node (node (lf 10330428896601853558792) (lf 12483723304) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197695665) (lf 738678308946083848) (lf 141300197695665) (lf 141300197695665)) (lf 1876069) (lf 3293509)) (node (node (lf 55528088969221) (lf 1008906384169500726) (lf 55528088969221) (lf 55528088969221)) (node (lf 13893197963) (lf 1098956382189256718) (lf 13893197963) (lf 13893197963)) (lf 7315693645) (lf 3441021))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 116560716267604) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388872717) (lf 87970862989332) (lf 44535388872717) (lf 44535388872717)) (lf 132507057823917)) (node (node (lf 110511187370119) (lf 774706006990241808) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879669927) (lf 1080980471687282772) (lf 11879669927) (lf 11879669927)) (node (lf 64327135043605) (lf 8560036937906308562980) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 10035389073414974177288) (lf 105565599760408) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098979476296319140) (lf 1004399484933111844) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1810587) (lf 3285391)) (node (node (lf 84122774184073) (lf 105565330522152) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 1044923083607834632) (lf 1614019) (lf 1614019)) (lf 7315693637) (lf 3539273))) (node (node (node (lf 1335435) (lf 12483584040) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 900822192269885494) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 1071946882005975076) (lf 990904631520952460) (lf 990904631520952460)) (lf 16175194343)) (node (node (lf 10403029131) (lf 918828891647868944) (lf 10403029131) (lf 10403029131)) (node (lf 1958055) (lf 950360685572194312) (lf 1958055) (lf 1958055)) (node (lf 778311) (lf 1153022671488221232) (lf 778311) (lf 778311)) (lf 17114783975)) (node (node (lf 792721505079378056) (lf 98966650028062) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 9076626847213796245654) (lf 1004403883382341674) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 778319) (lf 3424537)) (node (node (lf 7969822190145161560200) (lf 139650862661672) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8412670172896167502018) (lf 6789194527430081380360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449944167) (lf 3539285))) (node (node (node (lf 11074084997) (lf 123157383241824) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 113262584086606) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998018190) (lf 882802294725836848) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129722695761)) (node (node (lf 918813498284261508) (lf 1144019868133081104) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106114751766673) (lf 122606285127700) (lf 106114751766673) (lf 106114751766673)) (node (lf 1630359) (lf 1153052358839484472) (lf 1630359) (lf 1630359)) (lf 17114816755)) (node (node (lf 117108257235091) (lf 105565197156382) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824091) (lf 1099000916437008432) (lf 12550824091) (lf 12550824091)) (lf 9445746397716005191840) (lf 3227941)) (node (node (lf 88521357615247) (lf 12886425772) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729796874309) (lf 6493893502061884063756) (lf 57729796874309) (lf 57729796874309)) (lf 7584161833) (lf 3342697))) (node (node (node (lf 11208351879) (lf 139651064479870) (lf 11208351879) (lf 11208351879)) (node (lf 15772115115) (lf 918844288031883336) (lf 15772115115) (lf 15772115115)) (node (lf 62127843418129) (lf 129753110380624) (lf 62127843418129) (lf 62127843418129)) (lf 141303419347121)) (node (node (lf 13892706443) (lf 1143997876691861528) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 140751649538068) (lf 133602945163411) (lf 133602945163411)) (lf 14564368537) (lf 141304358953199)) (node (node (lf 10268893331) (lf 1008911880251244574) (lf 10268893331) (lf 10268893331)) (node (lf 1532063) (lf 140753864745076) (lf 1532063) (lf 1532063)) (lf 1925351) (lf 3326257)) (node (node (lf 1008911880453079192) (lf 927853684967718988) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1044953874296258756) (lf 1153051256375050252) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040960235) (lf 3375481)))) (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 1026919682631049378) (lf 109964049154120) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12248998395249496195084) (lf 9002839851673342902292) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1080994218402152620)) (node (node (lf 110511187435657) (lf 94567663992848) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450151) (lf 1144046259633373296) (lf 1450151) (lf 1450151)) (node (lf 134704470204565) (lf 8560081973902582349860) (lf 134704470204565) (lf 134704470204565)) (lf 134705544077493)) (node (node (lf 10035389090457605734408) (lf 954865385785163800) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1499191) (lf 140751649669156) (lf 1499191) (lf 1499191)) (lf 1728715) (lf 3293449)) (node (node (lf 88520954912905) (lf 109963645616168) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734412161093) (lf 6125057697579801018376) (lf 46734412161093) (lf 46734412161093)) (lf 6778560549) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 123156241842216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 1080966177365033014) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097415308) (lf 882796797167697958) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17114718443)) (node (node (lf 7453250302387237781643) (lf 102266662158352) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 1044957718224109576) (lf 1450033) (lf 1450033)) (node (lf 103367511432038938879508502) (lf 140749300170800) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 7986815033)) (node (node (lf 3422773267) (lf 1144001175226744862) (lf 3422773267) (lf 3422773267)) (node (lf 3825655833) (lf 1044957720505810986) (lf 3825655833) (lf 3825655833)) (lf 1827023) (lf 3375389)) (node (node (lf 12550627475) (lf 100067639132214) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172895966150788) (lf 801715505831755784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449927719) (lf 3359067))) (node (node (node (lf 13221601413) (lf 107214867447862) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 139650863153278) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523155985) (lf 1071953479075741744) (lf 44535523155985) (lf 44535523155985)) (lf 13577312605488510992464)) (node (node (lf 918828891648401540) (lf 7600977371862391160848) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080969475564863632) (lf 950352989795991572) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6510288981) (lf 1153055658179723332) (lf 6510288981) (lf 6510288981)) (lf 16846250171)) (node (node (lf 117110136316053) (lf 837769596852682782) (lf 117110136316053) (lf 117110136316053)) (node (lf 1581243) (lf 1044957721042681906) (lf 1581243) (lf 1581243)) (lf 876645) (lf 3162407)) (node (node (lf 88521357598865) (lf 123157785968736) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135754527527676485877828) (lf 792721504743063564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789404873) (lf 3342701))) (node (node (node (lf 1122313) (lf 112163273834572) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 1080973874617516104) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192721) (lf 1062977066146562152) (lf 62128917192721) (lf 62128917192721)) (lf 1153054011731804336)) (node (node (lf 7600770206283894702214) (lf 900814493675225112) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929043885775664726162) (lf 116010289201200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1007711) (lf 9445881521099734106334)) (node (node (lf 10671546515) (lf 12483657768) (lf 10671546515) (lf 10671546515)) (node (lf 17114259615) (lf 630578719991365640) (lf 17114259615) (lf 17114259615)) (lf 1990891) (lf 3424567)) (node (node (lf 352291) (lf 1144027566593523790) (lf 352291) (lf 352291)) (node (lf 1044953874296258696) (lf 792721504877281294) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040943819) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 107214867202072) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 123158188687456) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 747687708834709540) (lf 130305886871749) (lf 130305886871749)) (lf 1080994217999302828)) (node (node (lf 900803497552822404) (lf 900799095143464976) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1958065) (lf 8855365009061525962828) (lf 1958065) (lf 1958065)) (node (lf 9002984002601856041108) (lf 6789194543922755797030) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1103514964915290292)) (node (node (lf 88520417992841) (lf 918839887301017624) (lf 88520417992841) (lf 88520417992841)) (node (lf 12416639155) (lf 1004403883113906214) (lf 12416639155) (lf 12416639155)) (lf 1663131) (lf 3293455)) (node (node (lf 101715631349897) (lf 131953878499368) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111747322053) (lf 8560027915313891016712) (lf 117111747322053) (lf 117111747322053)) (lf 15638241445) (lf 3457359))) (node (node (node (lf 4630585349) (lf 100067639058486) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 927847088569040950) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465414) (lf 1071947981517602854) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9372026984762366017742)) (node (node (lf 95117487743115) (lf 864791193677381648) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369155862660448272) (lf 950352989259120652) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 2023641) (lf 8781713125362212110384) (lf 2023641) (lf 2023641)) (lf 1693418338862694456)) (node (node (lf 12013723795) (lf 105564660285470) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 140751649718314) (lf 106115288719513) (lf 106115288719513)) (lf 1585320401457315920) (lf 3359007)) (node (node (lf 221197) (lf 102266796605494) (lf 221197) (lf 221197)) (node (lf 15503794375) (lf 882780299124572168) (lf 15503794375) (lf 15503794375)) (lf 15638257863) (lf 3408225))) (node (node (node (lf 7231862348606289805445) (lf 13087801530) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342130965958639626) (lf 954875283671515212) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62128917192783) (lf 1044932980823097394) (lf 62128917192783) (lf 62128917192783)) (lf 132507192107241)) (node (node (lf 9961376916589078724614) (lf 774706007527112728) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1378164161560985618) (lf 1004403881905946644) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 6510288969) (lf 1071986461069115472) (lf 6510288969) (lf 6510288969)) (lf 208915397509228)) (node (node (lf 954862087250813074) (lf 954865386187816990) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953510047) (lf 1044957721445335096) (lf 12953510047) (lf 12953510047)) (lf 942183) (lf 3195179)) (node (node (lf 123705863954577) (lf 113262583971918) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485861384) (lf 1062937482385784844) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1080992019110461640) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 116561320345684) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577741) (lf 1008918479602712652) (lf 130304007577741) (lf 130304007577741)) (node (lf 696403) (lf 1071986464424575084) (lf 696403) (lf 696403)) (lf 111830139851395719213236274)) (node (node (lf 44531361898509) (lf 1008900884732313624) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025331) (lf 14161281104) (lf 134702591025331) (lf 134702591025331)) (lf 1007691) (lf 141304291786976)) (node (node (lf 6715326495144419672198) (lf 116559775957032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526433) (lf 639585919246123016) (lf 12953526433) (lf 12953526433)) (lf 1990819) (lf 3178821)) (node (node (lf 1400995) (lf 1144046258291196016) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 140748226936846) (lf 13893214411) (lf 13893214411)) (lf 1941613) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 107214867251230) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 1008922876843917396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793800333) (lf 882795697656070180) (lf 121509793800333) (lf 121509793800333)) (lf 140203907735787)) (node (node (lf 1006739467) (lf 1080943082922639376) (lf 1006739467) (lf 1006739467)) (node (lf 1400975) (lf 1004392885984198664) (lf 1400975) (lf 1400975)) (node (lf 729111) (lf 8560118003799113007142) (lf 729111) (lf 729111)) (lf 974903)) (node (node (lf 6493974569610265067656) (lf 1080969473886650392) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639127) (lf 950356289807319082) (lf 12416639127) (lf 12416639127)) (lf 15101305037) (lf 3522833)) (node (node (lf 7969714099905612644488) (lf 113262583201832) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 117111478853765) (lf 747672310303211528) (lf 117111478853765) (lf 117111478853765)) (lf 16443547845) (lf 3391829))) (node (node (node (lf 4630683653) (lf 12886376611) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 1144019870683217974) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 93469226434602) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129856946225)) (node (node (lf 112709673787525) (lf 1080966174814896144) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686289) (lf 950360685974847502) (lf 11879686289) (lf 11879686289)) (node (lf 1827015) (lf 1062950674377605176) (lf 1827015) (lf 1827015)) (lf 2056315)) (node (node (lf 5704425491) (lf 1008900885134966814) (lf 5704425491) (lf 5704425491)) (node (lf 101717040857240) (lf 1004410480854859824) (lf 101717040857240) (lf 101717040857240)) (lf 141302345474209) (lf 3490079)) (node (node (lf 10551960965571011592206) (lf 954863188104085558) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1646665) (lf 1098953083654373384) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3539297))) (node (node (node (lf 9597689991) (lf 116560716128340) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 1080980471284629588) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418185) (lf 140749837697080) (lf 62127843418185) (lf 62127843418185)) (lf 132507192074417)) (node (node (lf 10671497359) (lf 94568200863768) (lf 10671497359) (lf 10671497359)) (node (lf 102816485367955) (lf 1044957719029415956) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973286937) (lf 8781713156148537688168) (lf 5973286937) (lf 5973286937)) (lf 1720444884832075870)) (node (node (lf 2080579607) (lf 900825489194156062) (lf 2080579607) (lf 2080579607)) (node (lf 17114341535) (lf 127550328823888) (lf 17114341535) (lf 17114341535)) (lf 1925349) (lf 3326251)) (node (node (lf 123708011454617) (lf 139650863038590) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107668906181) (lf 882782498147827724) (lf 128107668906181) (lf 128107668906181)) (lf 7449976939) (lf 3506545))) (node (node (node (lf 79791760605869320014209030) (lf 139651064529022) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707655931444491223180) (lf 1008919579114340430) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 140753461575790) (lf 1728707) (lf 1728707)) (lf 16846348531)) (node (node (lf 26939175837705) (lf 105565197107224) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025317) (lf 17181179987) (lf 134702591025317) (lf 134702591025317)) (lf 1827037) (lf 141303352131776)) (node (node (lf 10330573011789929414664) (lf 12886376488) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197695649) (lf 747685508200841224) (lf 141300197695649) (lf 141300197695649)) (lf 7315726437) (lf 3375433)) (node (node (lf 1315073083908046852) (lf 1144014372990861366) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8634004080183119200394) (lf 140747018469390) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13429734148749317144652) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 123157786034272) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162573) (lf 1044923084413141012) (lf 59928820162573) (lf 59928820162573)) (lf 132507057627309)) (node (node (lf 84122371432581) (lf 837756401773428752) (lf 84122371432581) (lf 84122371432581)) (node (lf 1450155) (lf 1144030866470584404) (lf 1450155) (lf 1450155)) (node (lf 12544308436063486623812) (lf 1153012775078117412) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 958565)) (node (node (lf 82209907429028706310520840) (lf 900822190256619544) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1098979476296319124) (lf 1004403882979688484) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1827019) (lf 3350935)) (node (node (lf 88520954929289) (lf 1008906378532012072) (lf 88520954929289) (lf 88520954929289)) (node (lf 1630403) (lf 1062937482117349384) (lf 1630403) (lf 1630403)) (lf 7315693605) (lf 3375437))) (node (node (node (lf 1597579) (lf 13087752232) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 918836590779400246) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062962225558880396) (lf 140748495519780) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140203907735759)) (node (node (lf 11476770955) (lf 954857688666898448) (lf 11476770955) (lf 11476770955)) (node (lf 16040386703) (lf 1004403881100640264) (lf 16040386703) (lf 16040386703)) (node (lf 974919) (lf 1044931877553176624) (lf 974919) (lf 974919)) (lf 17114783927)) (node (node (lf 792721505079361672) (lf 102265184911390) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1515577) (lf 950367284923760682) (lf 1515577) (lf 1515577)) (lf 1040479) (lf 3473689)) (node (node (lf 253979) (lf 918844280247222312) (lf 253979) (lf 253979)) (node (lf 7822338331541218279556) (lf 792708306576998408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7986815079) (lf 3359063))) (node (node (node (lf 13221568645) (lf 139650057658494) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061833) (lf 116561118969940) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523156041) (lf 96767761317936) (lf 44535523156041) (lf 44535523156041)) (lf 62129722695729)) (node (node (lf 7527046280383705464964) (lf 7527172381168909221904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 950349691261059092) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023575) (lf 1098986069003206724) (lf 2023575) (lf 2023575)) (lf 17114816747)) (node (node (lf 117110136283283) (lf 918833290633904158) (lf 117110136283283) (lf 117110136283283)) (node (lf 16845856947) (lf 140751649767472) (lf 16845856947) (lf 16845856947)) (lf 1153045214564941984) (lf 3260709)) (node (node (lf 10805829787) (lf 109963646435400) (lf 10805829787) (lf 10805829787)) (node (lf 44535120437257) (lf 6789041407241773760524) (lf 44535120437257) (lf 44535120437257)) (lf 62129453998121) (lf 3178861))) (node (node (node (lf 11208417415) (lf 109964049014856) (lf 11208417415) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 927851487286640712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192777) (lf 130852622024784) (lf 62128917192777) (lf 62128917192777)) (lf 141303419314353)) (node (node (lf 10671480967) (lf 819749700382408728) (lf 10671480967) (lf 10671480967)) (node (lf 133603213598867) (lf 116009618112550) (lf 133603213598867) (lf 133603213598867)) (lf 15101272265) (lf 17249067255)) (node (node (lf 10671562903) (lf 1080969474289303582) (lf 10671562903) (lf 10671562903)) (node (lf 2089147) (lf 5239505895649074839560) (lf 2089147) (lf 2089147)) (lf 1990887) (lf 3162419)) (node (node (lf 1008911880453079184) (lf 1080976072298594380) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 972888033719779464) (lf 1153055654421626892) (lf 972888033719779464) (lf 972888033719779464)) (lf 16846266603) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 107214867136528) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 112163072409676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124497688531386380) (lf 140747421122580) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8855504637150434525356)) (node (node (lf 684626317392527492) (lf 819734300642836496) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637135) (lf 7600977402648716738632) (lf 11879637135) (lf 11879637135)) (node (lf 9003002018649834406084) (lf 1153018272636338212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706416615636)) (node (node (lf 79724190736521) (lf 1080966175351767064) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 140752454975524) (lf 31339772796967) (lf 31339772796967)) (lf 2056403) (lf 3195149)) (node (node (lf 101715631349909) (lf 112162668904488) (lf 101715631349909) (lf 101715631349909)) (node (lf 97926681079912863791333380) (lf 6493992579054663139336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906709733) (lf 3359055))) (node (node (node (lf 1089541) (lf 13087752364) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 1144016572148334646) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 91270203179046) (lf 1695823) (lf 1695823)) (lf 17114718439)) (node (node (lf 1155085) (lf 105565197041680) (lf 1155085) (lf 1155085)) (node (lf 62125695639569) (lf 140752454746120) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777875) (lf 8707908134668730171440) (lf 1777875) (lf 1777875)) (lf 7852597305)) (node (node (lf 10134659219) (lf 98967590518814) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 1062965521945559082) (lf 3825541145) (lf 3825541145)) (lf 2089183) (lf 3391773)) (node (node (lf 12550627467) (lf 12483723436) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 828737103596027912) (lf 1630279) (lf 1630279)) (lf 6912794663) (lf 3391835))) (node (node (node (lf 11074183301) (lf 105565331415094) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 954873084648259656) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 1098975076840013872) (lf 53331750412361) (lf 53331750412361)) (lf 13577312605488510795824)) (node (node (lf 1171471) (lf 8855355968876922372112) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1004399483859370004) (lf 1466419) (lf 1466419)) (node (lf 5973385289) (lf 1062977062656868432) (lf 5973385289) (lf 5973385289)) (lf 1144052310303654074)) (node (node (lf 117110136283269) (lf 864791194616905758) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953542815) (lf 1004410481391730744) (lf 12953542815) (lf 12953542815)) (lf 942181) (lf 3211559)) (node (node (lf 106113677910169) (lf 131953878990960) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135164195684672269221896) (lf 828750301762093068) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789388489) (lf 3162479))) (node (node (node (lf 22541666230281) (lf 113262583201827) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 1144024269400817736) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901350691461298454544) (lf 1071984265401319528) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1153054011597586608)) (node (node (lf 1187857) (lf 918828892184739864) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 122607358967856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 680011) (lf 141304358904033)) (node (node (lf 12282159251) (lf 12886310952) (lf 12282159251) (lf 12282159251)) (node (lf 2089119) (lf 720654014831771656) (lf 2089119) (lf 2089119)) (lf 1925315) (lf 3506487)) (node (node (lf 417827) (lf 1008922876307046484) (lf 417827) (lf 417827)) (node (lf 1044953874296242312) (lf 828750301896310798) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16040943787) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 105564056256536) (lf 1204357) (lf 1204357)) (node (lf 10846928731713944436742) (lf 131954281709680) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 112713566560397) (lf 765702107344224292) (lf 112713566560397) (lf 112713566560397)) (lf 1957999)) (node (node (lf 900803498022609030) (lf 918813493921382416) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040468623) (lf 116009886015530) (lf 16040468623) (lf 16040468623)) (node (lf 9003002017000365523092) (lf 792724799251415078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134705476960436)) (node (node (lf 88520417976457) (lf 927847086555775000) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957927) (lf 1004410480183771174) (lf 101717107957927) (lf 101717107957927)) (lf 2056347) (lf 3375377)) (node (node (lf 119309428072601) (lf 139650460008488) (lf 119309428072601) (lf 119309428072601)) (node (lf 125907840344261) (lf 1153011673687425032) (lf 125907840344261) (lf 125907840344261)) (lf 16443613413) (lf 3490127))) (node (node (node (lf 2483134469) (lf 12483723299) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999399) (lf 954868686333313078) (lf 57728185999399) (lf 57728185999399)) (node (lf 100948774286038799349235726) (lf 1098969579281874982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1974385)) (node (node (lf 112709673787531) (lf 105565599694864) (lf 112709673787531) (lf 112709673787531)) (node (lf 167133284016144) (lf 950340894765252622) (lf 167133284016144) (lf 167133284016144)) (node (lf 1777815) (lf 1153052358302613552) (lf 1777815) (lf 1777815)) (lf 13872483031964266987576)) (node (node (lf 7748434236364146507923) (lf 900814494077878302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 1004400585250062384) (lf 106115288703129) (lf 106115288703129)) (lf 1585320401457315920) (lf 3408159)) (node (node (lf 172045) (lf 105565331488822) (lf 172045) (lf 172045)) (node (lf 13490512007) (lf 1044909887320621064) (lf 13490512007) (lf 13490512007)) (lf 15638257831) (lf 3440993))) (node (node (node (lf 1006706695) (lf 109964250529864) (lf 1006706695) (lf 1006706695)) (node (lf 1342130965958639626) (lf 1080976073238118476) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53331750412305) (lf 101165807829048) (lf 53331750412305) (lf 53331750412305)) (lf 141303419363565)) (node (node (lf 9731956875) (lf 837756402310299672) (lf 9731956875) (lf 9731956875)) (node (lf 102816619602099) (lf 950367283447365652) (lf 102816619602099) (lf 102816619602099)) (node (lf 794713) (lf 140753326932048) (lf 794713) (lf 794713)) (lf 2089087)) (node (node (lf 954862087049461892) (lf 1008908581716361246) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341559) (lf 1071979319209607224) (lf 17114341559) (lf 17114341559)) (lf 942187) (lf 3244331)) (node (node (lf 123708011454623) (lf 116561118855252) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147973) (lf 140748226920460) (lf 128106595147973) (lf 128106595147973)) (lf 128108541542600) (lf 3408241))) (node (node (node (lf 79790579942186610048679940) (lf 123158390112352) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 1080976073640771660) (lf 130303739076749) (lf 130303739076749)) (node (lf 942163) (lf 1099008062188847212) (lf 942163) (lf 942163)) (lf 16577896691)) (node (node (lf 26939175854089) (lf 1080958478770372632) (lf 26939175854089) (lf 26939175854089)) (node (lf 99517816152213) (lf 14966587472) (lf 99517816152213) (lf 99517816152213)) (lf 614427) (lf 141304291786944)) (node (node (lf 1253401) (lf 123156845821992) (lf 1253401) (lf 1253401)) (node (lf 17248559289) (lf 1152999579059339272) (lf 17248559289) (lf 17248559289)) (lf 1597603) (lf 3227973)) (node (node (lf 1466531) (lf 102266796671030) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 792711605111881742) (lf 15772262603) (lf 15772262603)) (lf 7315742797) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 105564056305694) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 1080980470881976404) (lf 12282290311) (lf 12282290311)) (node (lf 130305886822541) (lf 90170691551268) (lf 130305886822541) (lf 130305886822541)) (lf 16175194347)) (node (node (lf 2885787659) (lf 819749699845537808) (lf 2885787659) (lf 2885787659)) (node (lf 1958059) (lf 1004393985495842824) (lf 1958059) (lf 1958059)) (node (lf 680007) (lf 828759093828583472) (lf 680007) (lf 680007)) (lf 8523800631)) (node (node (lf 720655664502898824) (lf 1144019868669952024) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16577405111) (lf 1004399485335765034) (lf 16577405111) (lf 16577405111)) (lf 14832804045) (lf 3277077)) (node (node (lf 7969822190145161576596) (lf 116561118134312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125907571875973) (lf 8560036922513145774088) (lf 125907571875973) (lf 125907571875973)) (lf 16443547813) (lf 3424597))) (node (node (node (lf 4630814725) (lf 13087801524) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128485) (lf 9371954895824997842998) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978770998051014) (lf 1044928582776586282) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 62129856913489)) (node (node (lf 112711552868493) (lf 1144016569598197776) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 1004403881503293454) (lf 16174686381) (lf 16174686381)) (node (lf 2023647) (lf 1071957873766563896) (lf 2023647) (lf 2023647)) (lf 1040507)) (node (node (lf 5704458261) (lf 1080958479173025822) (lf 5704458261) (lf 5704458261)) (node (lf 105565532897432) (lf 116010288545840) (lf 105565532897432) (lf 105565532897432)) (lf 141302345441441) (lf 3522847)) (node (node (lf 1288081172555055126) (lf 1008906383632629814) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 44535120453701) (lf 140746615816200) (lf 44535120453701) (lf 44535120453701)) (lf 9076870068535266164902) (lf 3162467))) (node (node (node (lf 10134560903) (lf 116561320296532) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 1144030866067931220) (lf 15772000427) (lf 15772000427)) (node (lf 44535388905489) (lf 107762877595716) (lf 44535388905489) (lf 44535388905489)) (lf 141303419363505)) (node (node (lf 113810124972175) (lf 819738698689347608) (lf 113810124972175) (lf 113810124972175)) (node (lf 133603213615283) (lf 1062965520469164052) (lf 133603213615283) (lf 133603213615283)) (node (lf 729113) (lf 1153052362060709992) (lf 729113) (lf 729113)) (lf 1720444884563640414)) (node (node (lf 1677910023) (lf 918839887703670814) (lf 1677910023) (lf 1677910023)) (node (lf 1532087) (lf 1071984269629177960) (lf 1532087) (lf 1532087)) (lf 1990885) (lf 3178801)) (node (node (lf 123708011454609) (lf 954873083708735560) (lf 123708011454609) (lf 123708011454609)) (node (lf 119310502109321) (lf 1153029266142167052) (lf 119310502109321) (lf 119310502109321)) (lf 7315742763) (lf 3539313))) (node (node (node (lf 79791760605869320014209028) (lf 774702708455309328) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1062946280693907596) (lf 1080977173152399438) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1990867) (lf 140753864228980) (lf 1990867) (lf 1990867)) (lf 16577880243)) (node (node (lf 44531361882121) (lf 837769596450029592) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025301) (lf 17181696160) (lf 134702591025301) (lf 134702591025301)) (lf 1810643) (lf 3187075)) (node (node (lf 10330573028832560988180) (lf 109963242962984) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1153027619828400288) (lf 792721504474628104) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 7852597349) (lf 3408201)) (node (node (lf 1315106069458231330) (lf 12886425780) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1679437) (lf 747685509006147604) (lf 1679437) (lf 1679437)) (lf 132507057873101) (lf 3506557))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 131953879056496) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551661581) (lf 1062937482922655764) (lf 59928551661581) (lf 59928551661581)) (lf 130307497500845)) (node (node (lf 110510650499205) (lf 864777999537651728) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879669903) (lf 1080987068757049440) (lf 11879669903) (lf 11879669903)) (node (lf 12544182333624451366932) (lf 6789194542823244169252) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 958549)) (node (node (lf 10035389090457605750796) (lf 918836588766134296) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098977826827436180) (lf 1044951123033391140) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 2056415) (lf 3514795)) (node (node (lf 101715631349911) (lf 1144014369366392872) (lf 101715631349911) (lf 101715631349911)) (node (lf 1663171) (lf 1098966279136378888) (lf 1663171) (lf 1663171)) (lf 7852564549) (lf 3391821))) (node (node (node (lf 1335443) (lf 12886237224) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 954865387798429750) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472097464460) (lf 792724804620124198) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17114734831)) (node (node (lf 13624254603) (lf 1080958478233501712) (lf 13624254603) (lf 13624254603)) (node (lf 1958031) (lf 116007604191240) (lf 1958031) (lf 1958031)) (node (lf 581655) (lf 1062946276331094064) (lf 581655) (lf 581655)) (lf 16577781943)) (node (node (lf 1204243) (lf 105563719794718) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 116009885892650) (lf 31339772715033) (lf 31339772715033)) (lf 778271) (lf 3490073)) (node (node (lf 10671579283) (lf 1080980466318344232) (lf 10671579283) (lf 10671579283)) (node (lf 8412634141899923931268) (lf 8560081958509419560968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274567) (lf 3408215))) (node (node (node (lf 10000375941) (lf 102266795638819) (lf 10000375941) (lf 10000375941)) (node (lf 57728186064937) (lf 123158188736608) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412365) (lf 1044931881311469616) (lf 53331750412365) (lf 53331750412365)) (lf 62129722499121)) (node (node (lf 918828891648401546) (lf 7600959357463881646096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132503030833297) (lf 950350790772703252) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002143725928598) (lf 140750642348100) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816699)) (node (node (lf 99516071190661) (lf 927840489888661534) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126002723126591642) (lf 140752455073840) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1153045214564909216) (lf 3309861)) (node (node (lf 10805829775) (lf 112162669690956) (lf 10805829775) (lf 10805829775)) (node (lf 57729259970569) (lf 639588118269378572) (lf 57729259970569) (lf 57729259970569)) (lf 7047028777) (lf 3244397))) (node (node (node (lf 13356032135) (lf 109964250579016) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577771) (lf 954873085050912840) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750363153) (lf 134151156957264) (lf 53331750363153) (lf 53331750363153)) (lf 1085498367919587504)) (node (node (lf 13892706439) (lf 102266125352984) (lf 13892706439) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 122606687879206) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101272217) (lf 17249067247)) (node (node (lf 10268893319) (lf 1144019869072605214) (lf 10268893319) (lf 10268893319)) (node (lf 1499295) (lf 720652915320127496) (lf 1499295) (lf 1499295)) (lf 1892547) (lf 3227955)) (node (node (lf 303139) (lf 1144026467081896012) (lf 303139) (lf 303139)) (node (lf 1044945627757707400) (lf 738678309348737038) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906726091) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107215269789712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 113262584037454) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124496039062568972) (lf 1153051256911921172) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1080994218401956012)) (node (node (lf 7379382255801213173892) (lf 102264245387280) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468647) (lf 8855355999663247949896) (lf 16040468647) (lf 16040468647)) (node (lf 8117540287063797563540) (lf 8560118002699601379364) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 134706416615604)) (node (node (lf 88520417992845) (lf 1144016570135068696) (lf 88520417992845) (lf 88520417992845)) (node (lf 11437512781245968695318) (lf 950352991003951142) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1728667) (lf 3244301)) (node (node (lf 101715094446217) (lf 116560715481128) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115941660810297348) (lf 6789140484234552836104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443580645) (lf 3408207))) (node (node (node (lf 872488965) (lf 112163273670732) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 900825490804768822) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806735) (lf 1044926383753330726) (lf 61028331806735) (lf 61028331806735)) (lf 16040911055)) (node (node (lf 5167521805) (lf 918833289694380048) (lf 5167521805) (lf 5167521805)) (node (lf 167129056083984) (lf 116009215295500) (lf 167129056083984) (lf 167129056083984)) (node (lf 1827033) (lf 8781695110963702595632) (lf 1827033) (lf 1827033)) (lf 1693418338862825560)) (node (node (lf 10403094675) (lf 819749700785061918) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719541) (lf 1071972721200316458) (lf 106115288719541) (lf 106115288719541)) (lf 1826975) (lf 3440925)) (node (node (lf 837756402512576650) (lf 12886376620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5302198343) (lf 8560117987306438590472) (lf 5302198343) (lf 5302198343)) (lf 16040927463) (lf 3318163))) (node (node (node (lf 13221666949) (lf 107215270101046) (lf 13221666949) (lf 13221666949)) (node (lf 163830118498314) (lf 1080973874214862920) (lf 163830118498314) (lf 163830118498314)) (node (lf 62127843434569) (lf 140749300826160) (lf 62127843434569) (lf 62127843434569)) (lf 13577312605488242360368)) (node (node (lf 43432789811215) (lf 8855364976076177129488) (lf 43432789811215) (lf 43432789811215)) (node (lf 1378131176212152338) (lf 950357387842568212) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 729173) (lf 1071984262045827152) (lf 729173) (lf 729173)) (lf 1007725)) (node (node (lf 810731505810817156) (lf 105565599809566) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114341563) (lf 101160640446520) (lf 17114341563) (lf 17114341563)) (lf 827459) (lf 3227943)) (node (node (lf 123705863954585) (lf 109964049088584) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527523827993837576) (lf 87970326118412) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1080992019110461640) (lf 3244399))) (node (node (node (lf 40133852274697) (lf 113262785462350) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 927853686309896268) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461164236816) (lf 1099005863165591656) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1990771)) (node (node (lf 9346855575561) (lf 927836091439497240) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 122607895838776) (lf 101716973740197) (lf 101716973740197)) (lf 1007699) (lf 141304358772929)) (node (node (lf 10671546503) (lf 109962706092072) (lf 10671546503) (lf 10671546503)) (node (lf 1144019870952112286) (lf 6493893499862860808200) (lf 1144019870952112286) (lf 1144019870952112286)) (lf 1925283) (lf 3350935)) (node (node (lf 1351843) (lf 1144030865128407124) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 87970460336142) (lf 1663051) (lf 1663051)) (lf 15772246187) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 107215269855256) (lf 1335429) (lf 1335429)) (node (lf 10847144912192706764834) (lf 139650863104126) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130305886871693) (lf 792723705108496420) (lf 130305886871693) (lf 130305886871693)) (lf 69826572574799)) (node (node (lf 900803498022609028) (lf 927820693310341136) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1400999) (lf 950340894362599432) (lf 1400999) (lf 1400999)) (node (lf 729159) (lf 8560081975002093977638) (lf 729159) (lf 729159)) (lf 2023543)) (node (node (lf 97317584773261) (lf 954868684320047128) (lf 97317584773261) (lf 97317584773261)) (node (lf 101717107957911) (lf 1044957720237375526) (lf 101717107957911) (lf 101717107957911)) (lf 9224371956932425629850) (lf 3440913)) (node (node (lf 119309428007049) (lf 109964048269352) (lf 119309428007049) (lf 119309428007049)) (node (lf 112713432342661) (lf 6494001586253917896712) (lf 112713432342661) (lf 112713432342661)) (lf 15906676933) (lf 3293521))) (node (node (node (lf 4630618117) (lf 12483723331) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 1008911881861857334) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 140748629737510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856946281)) (node (node (lf 112711552835723) (lf 900822189719748624) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369155862660448272) (lf 950352989393338382) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728711) (lf 1153055656837546032) (lf 1728711) (lf 1728711)) (lf 1693418338057388088)) (node (node (lf 1220629) (lf 918828892587393054) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 950360688256548912) (lf 105565532897460) (lf 105565532897460)) (lf 193520556818520) (lf 3440927)) (node (node (lf 156132396138508) (lf 900819992575541302) (lf 156132396138508) (lf 156132396138508)) (node (lf 15503843527) (lf 1062924286098538504) (lf 15503843527) (lf 15503843527)) (lf 16040911015) (lf 3490145))) (node (node (node (lf 2617319431) (lf 112163273785420) (lf 2617319431) (lf 2617319431)) (node (lf 1342130965958639626) (lf 1144026468021420108) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843434513) (lf 1044936279357980728) (lf 62127843434513) (lf 62127843434513)) (lf 132507192107185)) (node (node (lf 113809185431691) (lf 864778000074522648) (lf 113809185431691) (lf 113809185431691)) (node (lf 100617462112403) (lf 116008409497620) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288921) (lf 140753461166160) (lf 6510288921) (lf 6510288921)) (lf 14093884496544902529118)) (node (node (lf 954862087250813060) (lf 1080966175754420254) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1581215) (lf 1099000916973879352) (lf 1581215) (lf 1581215)) (lf 106994141370981130044981282) (lf 3260715)) (node (node (lf 106113677861009) (lf 123158188621920) (lf 106113677861009) (lf 106113677861009)) (node (lf 110514274869385) (lf 792710505600253964) (lf 110514274869385) (lf 110514274869385)) (lf 131957033582792) (lf 3441009))) (node (node (node (lf 79791760605864921497911300) (lf 131954483134576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792728653582860428) (lf 1144026468424073292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 679955) (lf 140753327358060) (lf 679955) (lf 679955)) (lf 16846332147)) (node (node (lf 44531361898505) (lf 1144008873553674264) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 127558315409512) (lf 134702322573477) (lf 134702322573477)) (lf 1007643) (lf 141304291655872)) (node (node (lf 31337759285257) (lf 139649520484392) (lf 31337759285257) (lf 31337759285257)) (node (lf 17248559265) (lf 666607517010395144) (lf 17248559265) (lf 17248559265)) (lf 8929278100447367282850) (lf 3260741)) (node (node (lf 1351717) (lf 105565331554358) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 828740402130911246) (lf 13758980235) (lf 13758980235)) (lf 7584194637) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 107215269904414) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 1144030865665278036) (lf 15503646887) (lf 15503646887)) (node (lf 130306960629901) (lf 1044925284241702948) (lf 130306960629901) (lf 130306960629901)) (lf 140203907735783)) (node (node (lf 2885804043) (lf 102266125287440) (lf 2885804043) (lf 2885804043)) (node (lf 16040419471) (lf 950352988990685192) (lf 16040419471) (lf 16040419471)) (node (lf 974931) (lf 8560118009296671146032) (lf 974931) (lf 974931)) (lf 17114783987)) (node (node (lf 792713258540826760) (lf 9371900836136794882072) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282388647) (lf 950357389318963242) (lf 12282388647) (lf 12282388647)) (lf 123160135106764) (lf 3375385)) (node (node (lf 7969822186296669536392) (lf 123158187999272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125908377247941) (lf 1153012773199069192) (lf 125908377247941) (lf 125908377247941)) (lf 15369543845) (lf 3473749))) (node (node (node (lf 9463472261) (lf 112162266964044) (lf 9463472261) (lf 9463472261)) (node (lf 31338833158153) (lf 109964049203272) (lf 31338833158153) (lf 31338833158153)) (node (lf 999912930287337614) (lf 801737501433020464) (lf 999912930287337614) (lf 999912930287337614)) (lf 62129856913457)) (node (node (lf 112711552835717) (lf 900825488254631952) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174817457) (lf 1044957718626762766) (lf 16174817457) (lf 16174817457)) (node (lf 1826967) (lf 1153049060304551992) (lf 1826967) (lf 1826967)) (lf 8523833459)) (node (node (lf 10182981044251920580612) (lf 1144008873956327454) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105565532881048) (lf 1044957720908464176) (lf 105565532881048) (lf 105565532881048)) (lf 1153045214564942040) (lf 3178789)) (node (node (lf 1288081172555055118) (lf 1080963977670688822) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 57729259987013) (lf 1153049057083326472) (lf 57729259987013) (lf 57729259987013)) (lf 1908841) (lf 3228003))) (node (node (node (lf 11208302727) (lf 123158390063200) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 1144037463137697888) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192781) (lf 1062957274937262148) (lf 62128917192781) (lf 62128917192781)) (lf 141303419347177)) (node (node (lf 13892722831) (lf 102264782258200) (lf 13892722831) (lf 13892722831)) (node (lf 133602810945683) (lf 1071972719723921428) (lf 133602810945683) (lf 133602810945683)) (node (lf 15101272277) (lf 1153055660864077932) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902529118)) (node (node (lf 3691192343) (lf 927847086958428190) (lf 3691192343) (lf 3691192343)) (node (lf 12550856863) (lf 140753327874156) (lf 12550856863) (lf 12550856863)) (lf 1876163) (lf 3211569)) (node (node (lf 864779649745617040) (lf 1080973873275338824) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128106595131529) (lf 1062926485121794060) (lf 128106595131529) (lf 128106595131529)) (lf 7449960523) (lf 3391859))) (node (node (node (lf 84122371432583) (lf 837753103238496272) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062944631225090188) (lf 1144027567935701070) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 6494001601647080685604) (lf 1728659) (lf 1728659)) (lf 16846315699)) (node (node (lf 44533509398541) (lf 864791194214252568) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322458773) (lf 1004393987374891044) (lf 134702322458773) (lf 134702322458773)) (lf 1810635) (lf 3227907)) (node (node (lf 10330573028832560988168) (lf 131953475846184) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 828750301493657608) (lf 565315) (lf 565315)) (lf 7047258181) (lf 3424585)) (node (node (lf 10773348921001831055364) (lf 109963646500936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710789) (lf 792721505279934484) (lf 59928551710789) (lf 59928551710789)) (lf 132507057873069) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p23551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c5b9806500ce007c00e8aa71552349c17582f105e62ddc5dd80390b1235ac5d082630aee16345494d6b83ce027c1278d698eaa1f843a182029a4f157433e82dd098e0cec27485d4842f085c6938297042d349e5d082650e7e1fbc3a88d27013e3592693c20b1722079c12985e105462ee210bc21707571fbc39f826584162e440f3826517760eac5db858503f90eae1058b9103ce07ec14fc59504162e44016803d007200d45d98b7716d60e0c24583aa84cb079c2c481fc842f2e6c5d281f5042e35a417882f316ee2eec14f826517422a4c5de8d271ab32ee4699c5ab0bc234ca693c3751ab21b9c37a426584ca17a454942659a4e0294132826d15250a7e1058b9103ce35ac5cd42178ea21d2c1058b9103ce0c2c10b82150aa216ac004805917722dcc129829f174135a65cd81f51ad20b9c1058b9103ce35ae6b587510e9609441278551001208626b4c751173607d4010813116ee35a46b682e90ad619e45dd8d6f04ca2a4c1368d269adf082c5c881e70ea22e8469982530b56027c3e54d6d84162e440f382511ad535a61058b910e962e6c0f38551043201646b48b729ad70d045d04d6985362e842f082a71771085e1058b9103ce0c2c18a8b9b044a085a6b3c58d0ba1358e2bb85ff0ba1358603382229a9b013c68941ad835a06ac0154d3383d61d2c3a882190012094a696c5e1177134ae07882ae841b016410682189a4b07a410c805905362dca106c5ab0419348e2408483176622be1c183ab883a0eaa3b2c37f0b0e120c1c844138832104c28b420b9a5a082a394c7ef0ec91c260bf86fd8e121ca2105c20b1a45083614e8bb8841722bc5bb86fd175a082c5dd81ef0b320834107826b05de2e845d581eb0ce204a41698d4d19cf1d9c3f087549433155c3e287ef0f7922be37e8bad04162eec0f782f9115e083a380ca190b8e25fa37ecd2d04162eec5de8d230b3234ac5b58d25174a07bc673820f04d62e840f58d6105ea2eac3388d4d0ea21d5437e87010eba1d9c168830d173634cc6b18bb5048e0abc0788d6585422dca6b1c5b50ba135866958d309a6718d432f82b1048e2ed2697c3830755348e1058d229a57082c5dd804919ce09d45494ce784162eec0f7820d115f1664549488d8bba07ac6b0420b99ce082c1348b6b04d62edc6928ba5111a35745d98425080e0a6c5b9811f01e222ba446cb6b1a4a2e9417d82f7175a2eac14d829716e6047c5cd80f1045a0c34446835111211c3638687f10ebd082e2ce81ef0415339e2ce81ef19ce082e105820d05fe34aa673cba103d616746928ba503de34bc5db8ce70bba09f40248d4d041e1d443aa82ff05f60bdc37e870116ee2eb45d5875d0f8a1d9c09482b50ed20b4c15880ed06160c342a68247173617ec5da83fd0b6a030c00d82229a5f09d45b58d3305fe34ba699c27516d616740f78d33041d358604e84070bf61f1437e875104a51f2e5dc82a716e51c1638287ca9abf1fbc3a54d5d83de01442cf820e99cf2edc5d286350c8a339c5da8d5b8b5e17426acc6551779355e380874e9aab18246a9c5e50bce145a6a8c6790d1d35366a6825116d6177413a8bb69a9b02741274d3d8e9a34de3f887528ed304a416747038e061da2694c1ef1a99349669e8b771a5234945dd859d1a6e353e0f7820c9a9b01241064d4b8cc62ef26a4c2bf12d935161c180510b3e0e9a69fc38300a2167c1d44d259a6e34945d68d451a7d351e0f482169a8b34dc69e8b770b2607bc694820c9a8718342b185d09a831fbc3a84d3d809a34dc6928bad03de34f417f8bbb041a164c69fc6ad176934f60268d37041307bc104442b822e2e02212c42b09fe109269dc1c703bd34e63d787109a6f09bc5b58271176e34dc0da86d116ee0bfc5dd47758fc21dd269bc26f16d609c45db8d3303de083c2ce8d358da22eea699c04d1a5d34966968d249a632dac697c1b516ed34b60268d2b96ee34a60248d27836a2daa692c1ef0412083417d85991a472eec549c6d1176d2a460f780510b3e0832547c7c7151b1f843a148cf8b0a00e410148cb8e021efc2ab46138a32137c2a0460f8c1e156c30948c990021cca463c4ab0e6e1fa43d448c5918e232c462845b088a233a463ca8d118a232422488c6951b2a34547844b15212a36231845715192336194832d11fd232e234845d08a22a4a462c8cb119a113c46249a78d0e269a690c6790b1e1a3268fc5290a7a1bac288843c9a3b1fac68dc7d90f01176629484e50a81175e2ec85590bad3466294847909be131a68bc231044a2e4a682c5291a091b162958d0087b70f6c1ea84c68cf7131c28b867b0aee1b143544d15868e0fb636586c90aed06a60d4802a87cf0fb425883e69a270e0c245859b07553446274819e9a1f13a40d04d0d8f66342e3fb879a8f3b06dc397c79d0fd21cba684c72d0fee1eca3cac3f108151c1e38387949a0f14ac1d88d0587e610fa681c5291a030ec42214cff876214a421f4cfd8a52146c29f4cfb87e6108267ccb97174608d45d34cf782fe1c7e39988010e3d33d636c81a38e761ee44044199834612d40cc4cf38b46178430c4cf18b1e173a677c527034a33a2676c4dd06561aca675c521099614da674c1610379339e5dc8bb70c762e92672c52108d6029e26b85328147028c053851699c704c417541ff83ce07fa670c0470185) (q (ReplayFast.packedGroup 6 0x6944b68ce312ea1d4c4bb86ef0a8d1d4e293875299c7069429384d50e6714dc3d888010e6633a262fc0af17a52eee19a81989773135429b45478a52151a5dbc15f176b0cac5d9c13d0d0e0eaa5d6c6d90cae14da5d5c96d069a25aa5d2c14b09212e8626c85c10d6d2e6e16a83048a67134c2328532972312941e84b778d7a16e208bc137027a045c4b94b73871631723a9c6bd0ea633a25b5c4d308ce14d2554c479022d2a9e2bc815b0f7606f439ec7710e792a4e28d85408ed71fa43b547cb89ae15e40be87bf8f6a1de63f487228ea7068c2dc47118e221cca3a8c47d0d861a023a7c58d0ba51d3623c84908e970e4c246474588f212323a1c7b90f6d1cee1418720812f1c7c0be4095812a004404b462d8c5618b42bb461f8c4e1baa30dc61b0c3e15da337c5250cdd1c4640087b0868b14941a2466f8a6e1ec440083458e661ffc1a243ab89a211cc1d5441388261e6a330c6bd19d616e432bc7b10c2720043ff460d9a9a317a2ddc0ef036d16e6292869d0db115e626b85368aa30ec41f5454f8fee1fd22a4c79b082f1fdc3be44138fee200a1d5c48902fa0dc63cd87f70e410d160de84a90db10d0e0b4819c853f1ee439d42838fee1cb2133c7b70f721fb2132c73310021caa129c5290c25083628e8393091d082e1fc8cfe840716ec2dc84c683f307c42dd8d60824f09742bb41118fda1ee439340cb8e521cfa033c58f0ba1001e08880c0800b001c0028ba0800f032c1058b91050a0a5c5d2822517350016065820b1722079c00287e10eaa19845d2822517360a8c1508282800b032c0338bab04162e440f387430e9e1efc093800505160a441498b9b16e62ee411380590bc216ac5d6821b06e20c2c0038bbb041a07e45db400783ce19c40038202841b082c5c881e70419001609387670e86032c1058b9103ce2e9411c8225047a2eb45cd8bb506320a8c2da8005176e1b445dd858f0ba219a41ba820d866e0bf44678b76800b019c5d5820b1722079c1068bbb0ce2080c00282d2841b082c5c881e703f30a7c10141278ece1bfc0338bab04162e440f3854d024e2ddc09482d2824f082c5c88589177616145db858b1766032c0fc854f0a96079c027848b1a260ff420e8b6b013a094c3ac87af0e2202c41068ba505160a445cd8b73044e01645d6800f05fa049c0aa420d8196082c5c8822501e235945cd40cb84162e440f380cb17360a5c15182a117422ee45b982170eaa1f843a182648197032c5d0820b17220994133873f16e61fbc1538d58800f001c2ab40cb853a2ee42d58d2507561d2a033c20b1722079c0338bad01962e9411c83430e7e1fbc3a583451736104c5d0829b041a2dca209c34517360d0c39f87ef00ce2eb41058b9101962e9411c8d3304ce1f2a1a2c3430e7e1fbc3a8820b1722079c14b82a305420a0c5d0434380ce2eb41058b9101962e9411c826481970a145d080cb0cde0992065c067175a082c5c8822705162e6a063c0c70026032a190c5b10cfa0c8437286a885072ee45b982178bc2085a133c05903ce099c10c85490aa207f404c821684cf079c3a5874d0fde1fc439f875303fa152c10b4255896212cc68f4217813e094a08bc5190921019e1898067176e045c10b8d348133350439f4067952602641a18066842f07d4179867905d502661a28a9280cf2a9c554806707fa104c20b8bb316d6082c5c8803d0b160dfc08b81e70132080c2408747072208063d78778813306d45bb8b8105e206340a9406780ce0264133827317422dac330820b172200d40f387550fc21d0c3a28bb504020bcc12a420180ce045c0fa82eb0cf2085c5dd4099813217a4033820b1722079c1418289050e2e6c5dc8b730b5601646a5860d0af2165c2c68bb3176a00f41158201043203166af873e813302640168ba100ce031432b866f8e7e1fbc3a8866184162e440f382931a5a094232bc745176a16346a142559776162410140c584162e440f386610cae2ed45dc87450bc21cfc3f7875104a1026606280991742019c0fa820b1722079c30786610cae2ed45dc85810bc2168c12a87550fc21d0c3df8745000e00e42ab8b770cde0bc4671474584162e44215c581083f079c10140c59742019c20f8b6b0856031220fc20b1722019c0f38035013a183c3308657176a2ee42c085e11ad2095220bc417083e145a08bc13116ee005401080670e8a045c5db4bbd8b2a1a3a08bc1b517022dac08b827301811d1669a813116ee2a4c17282db024e1d140ba833a8e8b082c5c881e7119e1d143e8871d007204fc24086909527019c5de820b17222a4c0fa831305d219e45dd82e702622ddc0f385890072080c3a287d10e3a049c19c81b502ea2dac691813e977b0de45de4a9385e62eec03381f51ad634c4549831305d92a4e01080151702045c06082731525348e2418bb31a46165c5494d23802a348c5494d3185e234c26b5c06705e62eec5de8d6b0cc62a4a6b5c06705e22ddc1798bbb0ad615746b54d6d876a00aa6b5c6d1176e182c0da827316d5085e2b2855d0ba21984549406783ea082c5c881e7154e2aa45d28217044a08f45cd8bb5062a16d4111801d00ca019c17382ed05e20bcc2ae867d16ee2eec01c858904061d1c2ea87af07760f6c3bc8bb31a4f0dfc241838e80cf2e941058b91042e08945cd831503ea08f45da85b50446) (ReplayFast.packedGroup 6 0x276e26b85358a4214d218bc2f30cf204cc18b82ea8e97138428e874a8dbb149436e49d98d3633b23fec1dd0ff91d9601d8764842f07ac10b421183de0842107c1ef041d0e8e1c183a287530e0c1d4468188fa1a0209ac47f0269088e0f882228a8b14a42a245438a52150a2a0c5290a81125623c8494891f11e4247449388f2124a1fdc38707f50e961c183a4874f0e0c1d3443f8a5610fa220c52b088110f6295843c888714ac22146eb8a5a1baa176c1f505d90bae0fa82ea85cf07d417342e983ea0ba20e4c52f0391275e272878a8ea31a7c3a849d589ca33f24e9c163033527461d984c6939f06ec27a8434938717dc63b49b582be029e26b852102fe1efc053497592421aca499c03f011923a62c7868d114315942e8448d8b8e1232445c5b10ba91ffe29583b1098d1fb61d684650b8a0f423dbc19d0342050c4b7479b82be0eaa3c5c52915251e060d287528e4f1ee43c54723875e1e541e68417882e1e1a2bcc5210af21edc3da87b90fd21fb439185368e4b14842bc448d88f201cc26e832d0f3612a4252817f0e4a1c9c3ec87b90f021fb41e786b907121a0c24647f589ba1a1c39089710d691cb61b0833c8e4313744ba453789ba0cb403985c71af90b2e4e18365059512462908536881f022c0cd84c307d50d16194869b0d650b2e08b89db0a4a1a6416588e9065a13746a589d5068a137c27089d7139e362c2bc434593b60b2c1a2869911d2045c1968d4b13aa146423c84dd0fea2284036879b139e1ffc3598683091a12443a58389026e27440bc80af0e421fdc3968787036e13d4368840e8fff1af46c6479b88f2137419685c70f361adc25387eb0fda1f643dc87810e4e0f3c0bc8389026e123a3fac1170d320cb46a589d504a61af40e98933034a056c67a479b89ba0cb403985c70daf05fc264c1110d6d0d164ed8699059623a44eb84dd17590b2e4ed86990a4a045c16584c909ce138c27489d713aa273c34385c711161aba165c9db1b32275c165834513850b2e6cc89d70a52276c08b86f513b2170c36b89d50a32150c0ec88a10596236c15685d719611b5e34c86bd0a4a11cc26786870d5e1f8c3f288010fee1ffc3cd87f50dae12143698617071217cc2fb89d313a226be1f98d9c868b045c6cf8325065226bc4da82d5068a11e428c814b1b410d1608b8d9f065226d41af8933034a05a419286990d7a275426786871b4607646d283449b4f144c2f8434588e61af429286d9068a200c40087f70f321fcc3d684850da613e41c483ff0be60fbc21089d09b4b228429484ff0a76146c4e880c7015e2f84225845d13a6273c1d886290879368e2678473034a067409b84890f3220041a24d9f8a52367c4ea84790a3215040e78933034a1d4c4da89af02960cc416a8da1891e2a441804d9f8d321af42928473099e1a1c35987e30fca20043fb87ab0f361fd424484850da606c41c485f309f20fbc1ff89d11b3b146c2104d9b8fca1aba6cccd3513b5365e198814b1a3d3656293815b0379364e2268d789b2304dc3a6477f826e06723b8c7e90efd1cc63b887309afb35f40bf4d018c5234026c7c6b71b1b1f8c40085250ffe1b626c5c5c70cdd187e296861e8ecf1f843b3466f84ce1ada0e5c66f0936126467a41a98396059429782c101b6048c0e4807f010a069c0d44d898a52074c2a24d7b80e235ea6c3c3291b0b1a6c35b4d8383021dea680c52f1a01360605d802a9a0303a4680448788e6121a445c88b0fcd14fe294853e9aff04f41d54d7d89521ada6bdcd5902121dfc3f487169af30ebc1e84d7783b217626bac2c102412a9e0d28527154d35ce0ad817c9ae308946204d6b8a4e35aa6b7c08b024535ae25481bc9ad301b40bf4d65913a02bc4dc4ce98a4e33a2064c4e90116049409180a10192012c02383e519ff130c0cd478d81be33fa38dc7710e350606400878c82f3060424d81788e9711e43a54d61815e112c083420d88f208326acc5c709b201c41d7845107a1344e2688d1299f3325c1258cf89a9b1a6467a4ba588f22e924b6c96d0fe933d62928cf492d713744b54d4b89ba11cc09e86870912350e4b886b29a6b135434c8bac92eb11cc09e89749a6705340a2802a9a6317041e84d2d815e06da692c3f30a2d2eb629086bd175925ae0be81110d65045e08b896a92db1fdc3f2411792da0d2408b47a18d7a1a6423984cf0d0e1e82691c13d02b60eaa5c8cb910d5d33d667a81bc9a3f05a45dac4e3033925de23989758d0e12224b9c08b1a1d1ff629486f10a891e86244879b0f421fdc3dc87e510061ff435786d70c6e1b4a4b8cd0b0fc925be042807f005525a63f286b29243184c3f147a5875e16e640087a5095513de27b85b891171fa444548db8a52139429f488b8f6a14da403c8070f271f643c9411792d225dc4b6888b12420584671897503b6236c195811709be2ecc4b941178656338c4ba8161034a149c34d81170fd21cdc674488b8d3607440ea81cd111625d446d852109aa14dc0af832b0f661edc3da87cb0fee1ee43f48137027a1e1c3f6872312e61acc0bf84790d0601bc4b784e1041a124c4b88389015e11843688410975701bc0bf411789ba1f9c39186b302fa1a0c343811708f225ca4bbc969175624840b089771a3e25d427384df11b62ed44b94d1f89921cce0d285270e65344e09e817c92ef))) (q (ReplayFast.packedGroup 6 0x388c70f834913950eae09e83aa83a30b2c0e884f511e2075449c815b03ba22943e189ef0d32137408b832d1ad2170c26447c3869e272227ac2cb03a213d43e188f38692239a3e1c2cb03a213d40ea81dd0f851e8629287a090fb149409e87a086e3056c0d284d1027a0dc424487990f46232439885bb03751f0e16587c3069224c23e1c2cb11e60d2444f44f583aa077427a88e511a6069443e875311ee1bbc4d889d511d611a4293816108e6133c343869b0b821abc3f188c9030216e40dd87c3075a033468288ee936321f431a860f1b7223b227ac13d03aa077427a88f3136127b66e7871f19dd26c6710892e91e7056c0d2879d0e421fc40778d1689eb13d41d547d98652045a27ac32b1139074670182cb136213d449c835313da0744452846b0fb2045a27ac2cb176e38144798e1d0d0e1f9427a4e0599d61ec43d987b50c261ebc2a78e1d0d0e382447b836111cd2ede70288f3176e26f2702cceb0f6a1ebc3d9854f0f62184c70f88d30d0e38241ad88f69b0b17dc20649b19c060b2c71488f1139227b439289b11b0a26ec0ad87b50f5e38ac09b8e050f7938ae16a832f060a1a0c27a4e2985963894479868719d6239c3d887b30f6a184c2a787af1c12389e1a788f69c4b04f470283aa9c4704f470f89bd1c430cac1d54e1f8e4a1ecc70ecd0b0e41386e314866a9c3313fc29f4d69865a35a270bcdb30f6138560228d2e9c270e1c28b46dd8b3a1a320d1c1a30db9384603785c10221383e4648ce88edb1db43b5829f09ef201427b4e018d321aca6c2c7b50f5e38046c24e0d8bc615da705c3f3052a10f2704c6bd0d321b4c35786370dbd13d608b832d0b861ae221bc0cf09ea10da081c0cf0205381e06781ba9c0b0cb408b4e039c0623c426b89ec9c07134426588f29c03170c08b47d9914a23c44dd89ed00da1f626ffc1a5037937f61e58d1d0d5d2ee63ca8bb9090937ee242897192e21aba6ebcdd7037537e61dc80e71a0933c62c78cf11bef15943474d099a12124233bc6770d1d37d61d8843c89e713cc2064df38f5e1dc43f74dbf8bee36fc2044df187e213e26f7c04b07491316262819c9bdb166c1d44deb875e1fa2383c4cb08b20e2c3834ced99da1222072c3a90b2e109a070c0e101ca00aa6f4c5c71b0d379e1f98d8a8f870ebc3e14de580e22e462e38b909bc718a42214de18e2214d26efc2e10d01377625884c3033d36863b887af1b41376e0ac81ba9bb3167c6974d21860234841844dd7894e10d26eac6310879374e30b8439086e129c27ac4f50375374635e86170dbe129421c49db8f7e276a6e7c15f0656344a205c389081537366a184889b97012c1d34dc98c5210f2219c433100e1b7a6e3c7791b5d37161d780cf1b8a36ba1b8c371091137163b883d09b871dc41e64dc1881a36fe27986d29b7b016c0474db58d7a1a646da47c3819e1f0a6dcc0c70bee36e26ddc08f003a053a6dcc0af17c536de25486b29b6b185c36f42d98d420b643404db39192184c27bc4f719d11f3626f87cc8db71af436d43bf877e1aba37fc47307d60f9c1d683890dfe342c24241119b4604446c24db18b1e33c42b2868c939f18c4220454987a61524242416d82da273a6d7c7370f221f0a6d6cda3022227626d5c6990db136463418d909b0b0cac6c24da9871635f26d2c3f70845368e0af832b02fd368634385c11721200646488008f9705c43e54d9f8b7e17cc3334d179a2e1e626ccc0df08811e7609e879d0e4136360ad81c09b1718a42204d7d8d0e33ac686cd0d090935ee24881a50f62345e46481ba84cb09940dd4ced9a161ecc2484bb98f121e7a383c4871a161ecc29a464b8866192c38387da882f0f2c20b840882d705ac0154b6b8d321af436c464d8bee1932549c0ab0055273e16b8134936b166c1d3496992e2121234ac3f308791a4634a855d0d210eae268868709120eac68584a912d10f0634d84d108e61a1c4ec87e30fca16e468583c10909233e27a8434900303340dd47f782d604d23efc13d1a260e2c3ef47f189ba04f4390837186e205ea3f7c6af094a0f2a3f4c3f108651f9e1c485bf07951f8602783a6801f003c05847df86e2121a387c6170865003e007870e8fb30c9c4da47d38d061b4a3e8c041008a123a030c061098d1f3628c853e8f9705b401547c38a46273a3dbc4e30f6d1f062288d7a8f7b14843e5440f89d2103a3dcc52116d51da62908bb885a708bc68b41ed83da1da20f3c1e7119d06fe29381be842b07a410a42d183da0b42167c1ed05a5093e0f682ce843307a410c421b83d2086a0f5c1eb049d09460f5825084af07ac12b438d86fe0e321c7c37f071d0e461bf839083fb079c0fe44358a4610d2244c4730911121623984848a73148429c46d98a4a1b620ddc5270375070629381c08db7149436d46df8a4a1b7a21dc523087510e629184388867148c21944378a4610da0fdc1e703f51c663dc8718801f1f8400747418fe21d023c4c7d90f1112ae3f484aa8f5f1fa43f346738fee19ca3d3c7f70f4d1e1e3fb878689f3200427c476f8ede1f4a3d6c76f0f851e5e3d787968e271ebc389470b8f5e1c2a38ec7d10e391ea63f787a88f571fbc3e646738fbe19ca2abc7c10aad1ea63de855689f31eac27c47a78f5a13e2255c7a909551bfe3d384aa801f1bfc00745338a4214ca0dec5270379) (q (ReplayFast.packedGroup 6 0x13ee429825a83973a6425f84af03ea0c7c16b8aff09f60bdc17a8b19033e2b2439781cb169a08b458a412b9d321414283852d097e14bc257836f025607d418f82d7160a13ec17b82f51686067c566872f1676072e2418873158504ae297852d06de0c2c25e8529097e0c8c7498b35052e0a8c55c8b1d1682085c3aa8a4714961d9c35e824f0256072a283c52d0a5e141c59c8b3f06de08d4125830b16222a84150829705460c7c0c58ab9163a2d0459a86611599141e296852f154a062c1b7830b0a0e0a8414b82a3063e2d54556824716962cac56d8661157d2ab65698abd16462d24330c129042e339c12745078a0e2c4c1188b528a0f08b41238b168a0b3a64284850704b239cc1a381f505b62ab458684fb0a0a3abc5528ab11d4a1984561ce971ce12ac657b8e988a0b141c2848259068e2c3417a8aad1ce6141413e8aef158606d45584aef8a5212fc29784af1d4a07940cf81131d01141658682750a0e142412c834705ea2ab429484bf0a5e12bc2828ea503ca04540cf45058a0e142412c8347161a13ec10382dd03ea39cc282866115de15dc2f8861d0ba12bbe5568e990b6a2bbc57646618a5a14a4427887b10e6198443a4b0d955a2c32110c567044200aa581cb031542090c59f4e819d02358c15485b504453abe294852d0dee2d1a736c2230551358e02f805b05512c36283850904b20d1c16e81f51ce63a647368279160a16342da8223003e358a556c5090a0e09641a38e731d3214b429482ef067a1bdc5a38afd161a064c11d8aac84b714242828529097e14bc25781e303ca3a5c0cf81470056096c06a80b301553a5e2848505022a3a5a582caff16722c0c1138b1095ff2c1457f823916252c161168225160922362c1888c9d5b16d4755c05f04452d762ee825695932b4c1168ac896ab2d741238b549d531bdc57e46d782b61b5a54dc24915352d5e01a841e95df2b9c1168aee96332d5c1168b1895ef2bdc1238aee954b3aa45528aaa9d5309241228b52953b2a745888aa104522c0a54eca9d044a08bc54d4a9d953a08ec57f4ea78bb617ea679c42f19e52a96123824915493a96294852f03c53a8e1bb8aee9d430bfc0b64e9f81de015403a4e999d320d2c1a8852d0a5e2654492878113013a761b9837515f913ee27d84af05ea0bdc3a64e9b8c7e0ac274cc529133e14bc49381a50a5a3a544d14e97822625bc12d80aa9d2b1af40e54e93897a14b425f852f06de0a841914e918a5214bc15d81e49cf7015c73d4e8f8792172237cc52d0a521be2746c5e104ad3a2e2f082509d1318fc2d185c89d0f03b40614e8580b239ea741c05904313a062d7852b0a5a178c32986329cff355c10c4e7d8662068273dc5ab043123ae2f088ea9cf318042bb4e7780b216a410c4e75834a06da739c5090a0e0b541a34e718a5214bc0f248eb91d60aba737c03503f539b67368b53167208f4582454389ce150a736ce6d167e09045814e6d8472091c5844183847a090c5d14173830605ca735ca8f0bf523ae47582568e1b0acc38680b09cd3139c0ec878a9ccf139c0ed819c9c7700fc0868e3a9ccb178c3044e5980ba060c72c46218c420edc21e472f87be164402283a88207112c081448989121cbc6964e6389a6113429a4497892e129c29a87118e2206f2730c4d90b8237ca72fc4e3010a05240cd4e5d808a16441ef83a69c9331cc625864518d92e5e1dd85ce92ff25fc2e0897c97172e5c11e823104922e2a5cbce49048608ac5cb4e499c922e3272dc0150185396602080929caf004400e81509cab194c6b34e53913e02bc4e34e518b32353a727c0af02153936194866e9c9737840dd4e49846e31fa337c4d50b8619bc2484e47844a045a722c0a31c5a0302721c74502a9390628c84df0a8538fe2d886a89c7b012c71dc0a1018538e60268051091d38de313866a9c2f13546c8ce17092123be3d787791b210836270874b041a1a0c09b88ee976f2edc3d944ed8e721e4c39b8527019e0ebc25584ed0869384626e8e109b2313744ec8d9102f923be34d88ee9c6b096413c41a3834633ba490c6bd0d66248436f4e3387f200aa718c4e1041938be2f383fa9c5b011c025848e9c57035406c802a947b012451e4d8588c636124edc9db1a250ba62ae82e89c5314442104e25896a130c1f44e23928a111c4a340c5818a0862710c69d17591fde0d387f69c3f00fc061416f8d0625aa0b5c16f02d51c3e22d83f1075e1c3a70ec4e507d51e9629187a49a871a1c6a14e158a3615123fac69b0fe938163438c7c9aff057c6bf4e03834a36526e6c4e50a8d36e634c8d4a9a87350c2424173825a05ca108c04d0b3a084204bc15b012e365269bc04f1a5d345e2d985b1098d2ede3c3840c947b166413a821092eb1a6449846d98d7a25d436c49c98d321a6c51e49b187162ee2498c4cf11e71a1c6e648ef82be25aa475cd370ebd1f6634d8d4a89eb2f045b680fb17d5074616581d109e91ad670a83e289eb0d2c4e441d183a20b2c27a81d51c4a23d446988f3034a1a1c35a875311ed1ad634d84cf02c2149c2398ce90e6a1cdc68587af095612141d6838911de23ac27283e30b7e1f6435a48ef875a0ebc1c588ef11da05e6312869482af0cb4036817882a7055c00a8152914b0cac49744f5859613d445248f391e62392452c34b11cd1f0e34386b289eb) (ReplayFast.packedGroup 6 0x162c20f4db198ce36c46304edd8bee1a1c63b8eb118f937ae1c58edd1bd53b8e71680c28813102477186d29e3f0e6c3e88e2d1c72014a12ac2550c4a13fc280843d09821baa6f5c4451bd53c761c9808b07cd3c6e1c984e11e3335b404083e49e2f02f40924ed38b82113c7694b438a362d0c34a4f1589ce15026e1c39f162117f63688c6a8be3370c3da42638aee17f41fa82630be13c4634885110a0219dc1cf8f109e271444280874b072619dc788c59508413c3e0678db789b21a6c0b084ed038125fe3768e148937126c6db470192fe1c02786c6ed0a8d1fbe22d87ee9e17022c15d8f0993a60492783c3650de93c161608d6e94cb13e41f88a649dbb3b7459b4f0387162cda780ca2f0652265a749ca39065226825a8ca6b1d2626823f7c38b0b821fba527c98b0b86293a59bc4cf09092aee5a88b3701f22aea4e8c6a713a13bfe3e8819e9dfb0d8437b4efb8b2e0e8a3f7c4d90fdd3be61e7806b03313b3e1638ece9def0ec46674dfb899e37ea728c0cd1ca11fbe242879f1a16346c3f287ee8bdf17bc1fd479588961e52707ce0f0fc53bd625087a69de70e241e54ef18faa1942554c4df15513bbe27283b107c935b61c28d6c9b831e1c2a78dc082131c540844eed89be38b476246b58762139435a8e329dd717045054ee998c63ae46304ee78c52199a12ac6ed0c4a151412a853e9dcb1bb446d4ee387121a0c5884ee18e1601da76fc2f1068d3b763c9879e9db71584347c5730d1d3b660248e9c9daf157c2b385d09d5f15647574ed58abe159c2e74ed38bae3182768c5610ad21742767c08b024937662e18c7080a301446ec4ecd85f23b2e026820e9d9301b436b4ec78ab21aa2762c4df155226d456644b583de07cc13b4323896612d41914ec380da170c0884ec18b86194275fc6ef18b525fe31a85c312fd3306267897699433284660864119753af62cc820e9d7717a43044df78b1e37dc2e84eb98b1a173c757c5630c110b1637882c506f92ef67578bbc9d6f016c0464b158d7a2c5275ac69b0d32261a694c59d04de34a2759c31f05d93ac675785ac9987056c7034cbf9946330c31f8cbe962b2c545b54e718cf239c2757c55d0ad6182274cce9916ed33fe67f896e9d530cb43594ea59a1625da4b5c69b065605844b54ea381be048274ec59d041d3a661ff88028b5b1654346407d861e0c4416785ad00f913de39b84f69d2f0cac34d87af0ed627641878683059a0c126ccc6291b313a4e2e3838b04393a46073802a923f0d3c48f4e8187fe39f64018b6a9ce708141404a7d8bfe15da50ec44714f9155e3488a1d18f90ffe2a78d0b099e1a1c24283ff0aad343622c838b1a1a14d2738c59d0d1d28763438a1c87ff0ffc3694e6783de0c025b9c45916e539562df83ea9ca30fbc21f4e4d9ae61efc3924e3389ca154236bc4dd0dad1c9e32887270fb536b6357896d92da1b4a6d4c69b0d3228ea6d1c6871421274e05980b9005525a6271814313a50876267896880d3036410e80689b3b0b6c6b44d7d8ab6158c2ea4d6982c604d2262c4b3098933fe0fa81f10645339e2588cfe80d30ed40344ccf87d60f945c5c5911a5d155e23987a680fb1c0c2ab407b80f6000403e46b182d239f224cc6b109321ae25acc6291be925a64b486b896af0c24180867905d92d560b3808303352d4e31486c4969b17dc2e0845b07e20ebc3254b4b8bee24f25a4c38b1a852d0e25885409683037c3188442967f150425884b5087e144c0e44b3b8d363932490c69912412ce626e8d68966b13746d64b2b89a636a2088c4dd022108860f88220830709040c14b23899635f2339c4dd1b4511d623a86729587166c5614b1d8b5e39520b9c05d02e52b3626f8acc84230bfc1084b19866605a47334b17888611041dc8e329607076c7204ab995720c22418c383070a159c2af84e1160520be41785f710612c564018b138a9e1b4a588c4df0a321d12586c387070a037c21f4b0987060e1c6ce4b0587060e142b3855f09ca2c0e2e883e295ff0e0c2b8855f09c6123c3a2814b0d1d2bbe6668ca50c76333a169cb8b15de0b4c641823b17392bf61c1838509d20fa257bc383070a022c27483e495df2e2c5d38c8b0452325a56dc86b071621ca569c0d707f210fa326c4630c992b3628c848e959302bc49b4ac389160ea255fc259040e09da55ec3090b2a2ae618086790d1922be0258597115d1876311861d0aed2ac6343899c825704ac1654aad83ea07cc1a340cb81960b3a555c05f011913ee27d8b02954b01247284aa18b2634a254dc671059d1be611e81168cc30c64756452f8b2614260218d4e8a0f1d1c38580748a0b16245ab412b8256141457e412b82560ae415e86f88a0b04ac15c8e9089f713ec555823b161113ee11e8a9a839716d4257412b83963a7409544bf8b6e088a25ec421018512be32f8d66839704ac0e58ea316b1072e74c81cb065204ac1a5852d0a5228b469a8a2884b702f421341cb86a204ae09585290a5a3aa2095c12b0a0a14b4297836f06623a92095cea50a0a072c25d84bf0a5e12bc095881d103e12f40cf8e710282096c10e80d900d112f6297881f103a14240c5816d1585072e296852f06dd04ae74c85050a0e14b4297812b06de072c25e84bf095e0c8c0f8821d0cc2067c0a084fa8cc312fc25e8323043a07c4284818b02da)))) (q (q (ReplayFast.packedGroup 6 0x1bec26a8527034a12443da87af0aae1a9463e8eb118ee17dc51c834513411a963438a83146a2cec4ce455789aa12443da87af0d4a022c27486b113fa25bc2ab46a589aa12443d98ddb06c21a943438d0d07fe1af453646a595063d04533440f8df6244c48d8edd122d0efe26a817f0a4e103c3528b2b146229c40b0869b08e61a1c59184910f621ed45c485b90f5e0efc5314b2b89aa12445958b898f66342c3d888c9034a135404584e91e8a3ba40668137037625dc0b08a349657135424887b50f5e2cac3438d0d145e0d144cb4b2b89aa12443da87af14ce2be651a86b99bd22672352c40f09aa05fc0b486a514e206943438491141a1ec43da833111921ebc4b98d6b14c61abc2e389988d4b05a426a86b90d22368c2488c7d15f21ecc37b8d0b0d4a2cac04584e918ce066c3ff8447026e25dc53c4b2b98fa1bdc1b08dda8d7305a426a833112e612443da8b2b0f5e1ae2595c99d1656265a35cc4d502d20cc44b984910f6223240d286b91b2a376c1b086f71ad631f43578241048e092c6128c4f1712167402182c71a9d376e5228b2b147d36561988c5b09321bdc2e38ad386c228fa35cc68714ce116452283610dee31a2207c4d502fe1fc42938913122e06943438b2b19d624443da89030f5e3cac4708361068a23fa1e8cde91b0e29a42df840e82ff05fc37d83d10d7227f450987f109aa12443da87af11f625bc4fb8b3b12f525be0b4836112de0c944b98f43141525be4b785c312f51ae61e8817f0df61ae453985f7133e31dc2e18eaf1e9d1ae63f8817f1da61bec26a86b9064a2b4c0a5819901163d0c7804ad389221ec446481a519d223fa3dbc5970b2a1d1235cc7f102fe0f4476986fb0d720d946d4866f1ea2266235cca21167626221e8c17f1492285454384d50fe2246c6cb8a391b220d94545417f8d72365435c8a1302fe0c9435c87f109aa12443da877111f6138c0b489730342282c0358a0d107a20ec4bd84590f6e171c6bc83d1141e0eb4569417f8d7205fc6caca1315f71fc426a84910f621ed446487af11f6069419b8afb011625cc6ed8f4495f7282c4bd8de913ed05fe35c8a130d72135424887b50f5e05fc39686f712de16fc4bd85c71416022c5c483e704863574612496f9e8e1ada396c36113f905fe6ca817f0e591ae63f885270d720c947698f5509aa12447798f070f6a1bdc6d48afb1eb6138c0a581ab033a0664774815909863c0425583af12de364419489a292df21344278a3315a625ba7adc8ff1b2224727aaca371e970ca44cf4f078fe21ae476983651de7288419489889da7365c48c84d509221ec43098f4b12051ae60d28ed30dee316c7798d970d7228dc3a98a888d73052c6cb84e309aa124435c87b51dd236443d78a6d1bd2268a779c7f102fe2462769c3651da51ae626a84910f6a1dc43d787f111fe28c4271814b13063ba451784590b8e1ae435b8683094a3bcc2494ee98f6223240d2808b1e8a066c6edc0cd1bb53b4e6ca8d97148e069426a84910f621ed446487af1442058434d81bb0d6e262406685c7058235bc51f4d958fe2240a023c04702a11fc60ad8f55034a3ba43c584df1b2a0cb43f8899c9b2b056c6ca8f551dd21e2c26f8e150dea3d8c25889d717663b4c5a08a789da73b4c5334ee9834a056c77487f18f3a1fc439080ad1ebd3ba67b28f551b2a3d747ad8a710bee3ba47838dcc9dd329c453385c108b63ba27b3c36515093d966ca815b1eb63d8e5418bb3065a26827b0c6bd0d3236b27afc06b0f32200408e4f5b84a63d565538d4d1eaa2a226a6c1a502b635327aacaa71dfb0d945234d9582b63d6c0d28d951ebe094c4bf8f549b2b06947ad815b1ebe094c77e8d951eab3d847aa8bb29ec32a143a98a349b2b094c0d286ed1e1a1b1c6e68c6909661bac3128d950e6a342c3908a7114ce111453c4f5f954e3d6c51b8a47034a1d4c1b28a889eb706940ad8f5b04a63bf41b08f5f065a35344d14f5f834a056c5d98d4d15093bf60ad8f5d1dfa2eca7aec25314893d6e55381a502b60da45448d4d8d7a35327acc0bd05953d5e0dd8d75819a35d27aac32d1ea70cac4c14f519ea226827a0c5f70b8231dc75c8c709dfb0cb44c4472d9dfa316a0bfcf4102fe2a9c39689129ea3117c634472d834a149c3968f2b89aa12443d886130dee247457d8c690d321af436f844709f2185448a83ef1be905fe4818a41064a135424887b50ef21ec4464817f0df629242fb8c771d5e292479589889e9f359c638417f834a056c0dd80cd02fe01ac7a2cf450245102e1f8840a9e9b1bec7a14f478d32285a7a1c5d718e217042e389a09e833d047a3833d09aa3d0c22c85350f62184c7a5c361154e3d265b5891c9e8f2a9c4884f45858e0b2a7a0cf41147d3d0e489857913313d064c48579120533fe40287af0d5d131619881690332131467f4f3f96d6104c6604cf782b633dc0dd4f3d8726108a79dc68905b13ce602d802a8f87133c3e14f378d0e1fba6f4c4d91bd13cd626786870689367632f8278835706ac6ce40e581ca108a799c07f13a60482798c6cf0f4d3cbe345839f09293cb634486809e57359c6ec4f298bee27ca793c6f50a8d3b7e273878a84bf05040a38ccf098635b40d0825f1dbd3c961c4821c9bab13fc6ea454d8bee26fa1a1c33106850b3e167854d083d3c8e37a8e149e43) (q (ReplayFast.packedGroup 6 0x291a242c0d7077e39a40bf84cf0aae29a424887b3147e342c1b08f5912ee1bdc1e743bf8fe20efc2a888fe877f1fc41df891b01ae12144eb89110b8205fc2678687090211cc29381610d361abc6fd87e30b720ef46d845518fe20efc06b848516563852242c7f1077e05fc26780d712321bec1e8c4910f66342c7ac8977079f06d45ea43bf82fe035c3f88527034a0efc28d897f123a1af473e84cf0d0e11cc68587a7090a0fbc1c48f5908450efe48c825f96460e247ac825e82ff035c0bf8e69077e2a0426a81a509221ec43da88c90f5e3d641e786fb15060f44533846518d10f467348a8109aa022c2748c69023a114c0668a79037615440ac84a90b7e25cc19286b6879f035c0bf8e69077e2a0426a84911eb21ed43d783cf14ce2be40bf83bf01ae39a454084d5092206943d888c9148a0d845428d6b17590f3e76782ca877f035c1df8e69079e1bec7a185d714d637644cb43cf81ae39a41e883cf142505e60bc8a7a879f0f441e78afa87a3035c73483cf077e155c26c851d09c6052c3a6848f07121a3c4cf8a3707a21f8c3098b771dfa2a22347c68309b212443da868f0b8e260c4c48d9106ca268a347c7710f5e136424c86af064a129477c4557834a28bc534816109aa12443d888c903763d646ba43bf9c6205240a583be879f035c7348d971426035c2718d9702d2397c1df83cf09b2155c24887b50f5e1a3c4148f470d5d1a3e6cb872c8aaf147434187451aba3d64165840f8c0a0b1c14043bf8e963c741df858f0d1d0f3e6cb8a0a877f138c28e84791c620e4c0458f1302860f9425d8d6d01460fdc79e417f8fe2245c12987f102fe24447a687f1034a246406b817f122213642488f590f6223241df88ff02c23d5a1dfc0d70fe224640bf891109b212443da87af077e240c26c87f1079e171c47043cf8fe21abc34c836112390efe3688903059618141b286f718ed097e2128605059505fe06b851d0fe2205440b8e31072613847ac8f3d07ee23ec0a2814d1e3234ca06bc7f10a4e05fc1df80d7122629c42398687099e097c53183cf14ea17042078a3102c21a6c35787e30c2616e45bb83ad075e29dc5a08a6e881f139c2a386f506c229021e7c25f14c6139c7868a770d32069450683cf0ea628c21e7c4cf0d0e0d0c4cc81370b8e0ed64b8897684bf1a1c273808b0d4a28c43588a0c81af0efc0bf840f01ae0f3c1da8687099e097c2ab87ef14721a6c7498b4884bf1a1c27385d90116140428186a504be339c72a86b884bf213451089f704be0b2a35ccce703320f941928f248d4b022c267847309ce149c0b0869b0dfe209c2df896e8aaf0ed406b83bf14d617dc53586870bae265c2e18c6f1d6231aa1dac3cf077e28d41da8a67133a37a43f18613148a2ddc7b343b5877e28440bf840f077e139c045887110e61a940a38141199e0ed42ab46a58116066c5aa81630aaf3c2c16543cf81ae05fc20784e702d2155c1dd84d90d4a1a1c3f7838b13422d4424285c7064a1e7c0d08d1b00d60f3a352c17f081e139c06b83bf1e4e0d84522455782fe103c27380d70aae3c9c267868709ce05a4569808b12e6066c192813712ee342c3f2849906c229242e189888aaf05fc20784e7077e299c04586b11421035e0bf840f09ce0efc78680d71b521ae434386a50f1a0e2c6fd85c7034a268c2ab89828d4b133c3438da909ce149c04581a5104e1f941ff86bd0d49209e04586b30d5e0c942df897309863872352c4cf0d0e11cc6d48527134628ec1a2832902c21f8c3528d428f1b29b451781a50aad1ae65428a35034a2ddc0b0880510121ebc14f81bb0f1a1ae4533478d819a3c1206bc17f081e139c2a084ff1e1a0efc0b4878d01ae209c5058a110716285c34c8dfb1053171c4bd4827811625cc0cd8325026e28447a3893081af1ac41a1806b010a01fc04581370282219426c8af112ee0e2c3cf8d1b14ca266c06b83cf0b8e20a4413802a879f13646fd84a5079d29961d784450799266e53f8a6513352bc626c887310e22a144ce802b0d32171c06b86af14f21fac2228d1b1af129962e386991bf521962938a6710ce219453681a508e6133c4bb802b0d7a1e6406b8a648f1b05fc20784e70a8213fc78683bf0a4e1a1c6d1887310e22a144ce86b10686069435e806b010a01fc045814114ce00ac26c85c701ae29e41f884451af21dec57884f881af035c6c5440f82fe0efc3f889170d0e103c48d85f70fde24442ec84ff166e23fc34d878d122a112468685c311c1343626786870d5e36b43f287871a1613cc0da8976966f05fc1df87f1122e103c343891b0fde24446e68b2b8dea0d84481462587ca16442e8440f8d0e1fc40d2840f11fe155c48e86ed1e1a37342a284b31222140437586150c4a37ac48a45578a4e1af474c440f8d0e1fc40d28527081e2cdc1c589111b9a1bb448e86bd1d01103e3cc861312060d847a443bf84a605fe0bf83bf1502133c343847314e61fc448c8527081e28dc0b0869b0aae022c27486ff0b7e1abc4b7cdfb0fc61a961c485b9075a0f922abc69b1502133c5398a691e962d22207c7f11232103c534808b09d21ac4509440f899e1a1c1c584850f32184c523836116d62a221dfc17f09aa0efc2078a7514e21a1c24887b10f661ed452086130a9e1ebc7048a7706c2266459d8a30881f1fc40bf83bf081e) (ReplayFast.packedGroup 6 0x3262013c147066a05540eb8171004e099457b819b026e0dd46e68a1b066627e434d83251261066e04584e916aa066c0b189d284cb022c0eb82c30249051e01381d701160b0c687819902c6059c57b89d3023638ac0a38d7482ab075c04582c3004e2bdc0aa816702c63c220aac08b03ae055416180b9024907367578d6682ab0d5c0e6855903ae25cc1998335011613a40cd817102aa00741118265058604dc26a83fb034a219424880ad0f62046c46480cd037d0fee49182d31aba0f9a132c1d712e60cd4199808b09d2066c0e6855d0ab615641618f1702e23bdc09b85310b2617342c6858f02aa0074010847f025e088c25d884d024a02b41fd85310a3e145c366835b04ca1354410426586b6099225dc52d153a18cc3798b4716c22d8c5af863b134d07360eb808b09d2066c0b882c31e2e34dc0e683b307c907360eb8973066a083c16181cd04f22bdc013808b09d2066c0b88155025e04c478b8d37004211fc1998ef7026e0c94298851f0d2214d42ff8ccf07ce0fec2bb84bb0b7e145c3a886bb09aa131450f89fb11e514d62e8860907d2179c2f284bb0a2d07360eb8973066a0b0c0e6826d0a6a35bc1ba8818904321947114819854e19a229ac1d701160b0c78b84e9033605c469b85d107cd09966ec8534839b083c0eb808b05863c5c76782811d762caa013c17103ae022c1618f1709d2158400b80271a5e099419a81cd02aa066a0e6c08b09d20732132c08b09d2343c0e6c4c307c905c616181d7011625144108ecf1ade02b406681711a1e06640e68159026e052c132881882e320ac16181d71ade033404589451e2e0cd41998357103220cc41f81611bae385c223884502e22102415c2c303ae2084045894504a620ac19a8842905707c40f7882b05a607cc6ce837c904325140f781f10ad215840eb808b0586251c19a8820928f07bc0f885690ac206640a588218ba20b4c410494595ee2512132c1a504ca39d24a2c08b03ae0b0c4b48dd30172075c0458e2b024514d64a2853507e2251a29ac4d50a6a1ecc3c3840d0bee25226ecce7505061ecc29c4dd383ae022c4b482c31d9e046c6e983351c56022c274839b1cbe05242498df71c49375e0d284d51c95374e04581d70586046c4b48199029238aa6dfc4d51af52eee0eb808b17752ede1f884470bee2edc29c4c5f83a6176259fcb3f18bd36c675e827d041127ee34c869b13f514ce26a85c10a66099e13386ae9b5b010c6d0c593041d32ae6d08cb10c7a32aa6d0c6410c7e33426cac8070871363e17f8eca9b17064c0464d759aea0a6c13b4d75809a3af414d827c9ad7115429c4ba589c62e92692c1db03a10f4609b83d09a230bec74e4d0d80be024a684cc87191e08c46404c5f982e30641238c1e967f2cfc11e823918ad2cfe6238241188107360b281cd1a1d12762308538886304bc0a741c9893a10c43d340dd81ba2cfc0e984ff0a0610fc26181c8984b16342ea4bf58de238525e3c01500220bac2b28222975b04f404b46dd8dba0c125d0c0c718bd10de0c088c9086d2cfe0e98b3e97131a846ef4b5589d22d52477c32b11dd2d6623c8e4496a313646f24b49899a36821e0c15f07810836195820c89db11442764b4189b237ca2a4c4cd0a911f7e26887de8e47111439148cf82c2233a59bc4550a7207043d84b2b84fa3af413b4afb8f7e05ea57ccbc701f62fd23bbc6310eed2bc626b8d90919f1a7467a41c18302232406781c1037e129c4674ad38b9a2b4a3b1c76305652b4e2e58576958711ec7094a818c0a109a36ec6dd060129ae0fa8e6694d3020c688477781be299a38ec71d0eed299e1f9844094c714ac69243a18742123a50ec3f316b126d60678dd282df38c43a5813702dd267e1c48dbe81c7038c748499b9446385c5284437819e10da4bfc32d0cdd10de21b84a7087125de34386ae92e30fc44b7c0cf1bad21c61d8817e8be311342f88e6290cb342473a484d857638d2414cd170ba1209e2618ccf009e0f9222fc45f1439186e3a8861a902b170c6c347f182c605040cd44c989ba0cb42e184c91a251fbe0da8410892b1d3424a84e11a891e362cb8d2e8e5b23ec196897a8dff111c63446b9984a089461b46a5809a0552347c04f1585155e1f98d988aa3123c4da874c898b1a646c741ab828206aa242c4e902923c7a1e8c68315510efe3208c54877b081413b425f845e39ea0b8c3b1168101a6040817100d105fe06f8de282f334745d040d78a4e035c0bf83bf1cd205e437d825f150e0f4451b81610d3639a4267868708e6121453485c10d5e37ec3f185b9077a31a2242c4cf0d0e022c274868e87a3035c1df8e6904be0d74523425f81ae0efc73481790df605fc26783d082f3035c1df8e6902fe133c2398551090a097c2628a370d3605e43f18de9133d05e60b085270c2616e45bb83ad075e05e454444c581ae05fc12f83bf1cd2284c06b817f04be154424283bf1cd2133c34384c50fca155c1b08a890d321abc2e3899e8aaf0efc06b8e6902fe097c52344c59cd221d42678d0b12ee291c09b836103561bdc26280b5079d154606b83bf1cd205fc26786870a4e022c27485510aae28dc0b0869b0d1f1bfc2df86af0d721f9409b8ea48aaf12045c48cea8aa30efc274808b01ae39a40bf84cf02d225cc0cd8325026e24c44bb86991a161ecc6758a8906c2))) (q (ReplayFast.packedGroup 6 0x7744f78e1510ba215c34689e2905b055450d881b037221642b880250abe007c075882d1606076c42e868d1c0920b642a880d019e006400f8813011e25220aac86102aa21542e08859089e3b546684155960a206c42f84d509221ec446481551c06204a0aac85f1096229458c8155105922960c588a49097218440d8859162a217c26a8453034a12443d888c903022cac5a38a6515ee20344da8e0710c605841aa884a94cb38c442e8a6510252d1e58a885f10c2216422988551daa17046684b2b90ae21842b6855f0c1217dc5db81b5181d2c6640d81b910b2009400f80eb101a033c5f94b1587062b3442e85710abe1a343438c1118fa04f40ed881292431a1c4904ac3959a0bf4588481b90360d5c561477f864a1dfa57fc57910492bf634d815f0b712b6e3a282ff091d2b0e40d836310a52a765cd884e953706d45f2481b903e0d2c40d4a1b89ca0e0c00c8385003e15541f281dd03b602324f4cb0913d2286a547c1dd1b9906fe0d281be94fb091c1208b8c94cb04f46064a2b8b8a35e250dc383070e146c21149ef83ba3902337c32d0cdd27a605e860a89c30e0c00c838700520e142b38e310e961384422814f05fa0f8c257837c93c70e0c2228687071633124efc68718dd271e378854281830e0c00c8387004a030238ec0bd0e39271628e8afe9387181442247c1855a1f024dfc68710e526ee0e982528183146c21084230c0a03024bbcde11bfd25260378b7490df14640d7485990b221ba49fc4e3091d23b626a894890b30d2c42c48a78a322bfa084c4e30211229676b8afc9147134c6c94827819e1c546b047ff82b628aa3d0c60314f91dbe2ca85768eb71dbc3ad466f8cde12a43de4697829638c233ac4cd0b8225da306c0f116cd176633a8ec70d1910d61d7838b07e229946c184348a9b052c5da42e985d2083a12ac0e91bcd06de1138c9e8343123408b41998dda0952084c14b0925032630688a50596275c06480c70aaa183c084819903420d644f341a1815e2f545e986ef1e51066630788a31152229c37789c28213275c06480c70aaa183c08488a3114e06642fb834d17a6220c0d287531aca2c6409b82530f4217c2084c9d70192031c08489d715360d342aa860f034202bc5e985f7139906864eb89c68213275c064855509ce06942a6833302d22c640d08117026e01ac08488270bb213f427f86bd0ffe37d434b86150dbe200c14181b70692394a084c10913ca040e22581028213033c30b82ad08ae0422413c60f13c623b44f4454d93ae1532206c7850819066644f80c984a6275c2738dcd0192022c1bc81a1104e0662452c2cb0c1a22944ef89398de21a4a452ca8f0c1a22944f086ef0d2522960d2860d0ea626dc58c81370f42094c4ee460d859627141ab860d114923c630788ed8bee286a452c9d711da373412986f10dde23c447a88f70d0e17dc58a460d914a183449f86ef1b9918364eb81a51b9a1bc4377860f13ce3ca41298c6313de04f43ce8687180e100c3068c74914b0d444dd8253127222941d549bb834a1d4c6e682530de226ec43e89be8a9b069407680c70ea626e46b28bd50de2183c2a68a1a953703b40638ac9126e2f54378860f16962f4a547c357126927161a589c489e313b425584f11c0d0e5e0d283971a590fee0678451075e056c6e383fa8fbf056c3ef4a398a360992515c4db00de3712452c8a511a5287e49e85c11269286e0768ba093f701046dd473b8e76344a4fccc9b047a324a391c38b0e4526c6609823d185d269e11d8c1283a3373446d851903a125ce0d284d1175906be0128029035e2b0a415c5650ba910de038882a821310dc0844971834a025a01dc03b1a4d23be0948a9a800f0284003480b83b2035a3c9c14b15511cf60af88ee8e731cf440587390f26033c6e8496989ca38646fa4439875e114421c46d9899e1a1c34c86d8890f04f424349498d0e33b2081c0af03361c5408149478a32137c2ec837b0a7d006e00d80c2928b04f40db493180d613841f24795815e1e52479c44b12e110c62188a389183076c2738335029609440cc472b89b21a1c4d84431869628aa1cbc19b0e5504be0ac849b064a067205dc0bb0a26140c7188f3d02e204bc21880b51e3634ca05dc5130a060e5c05d84229053164c41448b98b3a363a432c1a5019e33da426c58d0c11211628e83930841210e13b82ca90832f2c0778b7c907f2b6c43348338b860cb476443db8b620f6c2eb482b88ba0e2c2a44195832a061c26348218c2e36546da47e98302184c3f484a50dbd17c645c834b118115563788dcc82fb057c195817c8aa3134c1d785f08a971f442a842518a321f44762400d83d60944001800d0197152c2aa80cb083d20662c883a88d27139c2a343178bae163c18b82f30cf2174468b84e10d250b3e3aa8a8d0ece0b3a3a8c5b500c91c76302842480cb07e41118065098d1c3e547841e8d770f7c21940138036004c04845e781e62f2a2f2c01b0026023209fc03b027d14d631c8ea68a3f19d433e83068977089c0ff449f9c7a38ec1f244338b2217521fdc4db17550e462748d6d0056020c1f241b38bee0fc430b86bd0a4a0ebc38784330f1e127c3c387a703661032132c1db0a85066e0c088c9034a25c20b8c08b09d214741c98e31090a0f940a18d6d016a369209fc13f0e3a0e420a3c2290476) (q (ReplayFast.packedGroup 6 0x14fc080807b165205741dd83c5164a164440c83a300960ff42138ab30cbe1d3c05885a10b6a002410c8b0e82bb0404018823b03f61d043af87470e1601e403b8ab700ae2c3c2da82a5095e2cbc5968639056501ee080823b0062160432483c900f21724236807700f611bc2d185a70b4a13741f8815d09561e4421d4215953e0de40188635042a2cb42c286f91652090c0fd87490f5a2ccc32e8b2f164e168c74746f989fa12b4332853e86f3189454f803106f207ec593850b096e1cfc3a38d5f0e161a3c55b843f00aa03dc44b889b089e01da347c295051a2cbc73d8b0e8cc316bc2c44625857600d21bcca9f096e12b4121822916522c3c2eb85b50c490abe4108ae8842b13f425686630a7d00d601a802d16422ccc1bc82ca83fb064c5744035963600d437c8b28806b00d47238b0e806b00b459081170476198454f402d805a2c3c10a8b1b047200d43a0875f03fa0aba2c4c47d08f61634706450786ee2cca0fecb1b03fa0a8455b41fd81f22c9a01ac215163608e40fd81fd006a1614596403588f200f401a8b25115e2aca186c3c3164d0856016828b161d05de01f84b7095a0f8c049407980aa03d403b4075854a2cba017c861165100b61138479005a1d1c385802f0b1616142c48581164a2cb45988b29115e1cbc5598a9f006a015c388807700ea0eec0bb868f159500be2838291044e00b43a3870b005e2c9401e8863156608541868b1f03ea141c42b8a9f00ae01e44498b1a909f0454574450795d2218c5598507007e089c0168ab7042a0c3458f847d061611fc175873f1abe0c940fb847910a63a0c2d48d211651141e113802d005e2c9401e8ab700b2218c55987470e161cfc6af8a9f0a0e03d442c4507844e141c4278074842b00b439f8d5f044e0852449ca9f164a12dc2568b2707ca0f14080889280f303b403c8076842b351c10a85ab00b22cbc1538ab690c7229c43148c5836a2b2a42cc8591635229e23c847f036a2b2c0208151114b062c5744863805a00bc592803d0e8e1c2c1138a9f00ae1c4403b8a9f00f30f14593402f8e921eb43a3870b044e11e423f8079156600d401788a510c62a7a452c47d08f21cbc59485a9164e12ec1dd85c90c861ab459685ad166112ee285847909fa12ea450cb3110df1b44596486380ae1c442838075159605d40a8471181de1c42017c227008a013c54f8acb00ae05dc283802f0e2303ec55b8291163512ee07283a480f31d243d687470e16089c23c804b164e12ec594872f10322a7c1dd803100ae01e4388884f82ea213c56548618d5a2cc225dc479115e2cb402585a90c8617241dd86ad1bda2cc2016c02d044e11e42c58585164a2cb44578e6f156500b625d802d006200e454f8acb10bf214c574485985220a4c55b8e85165d215e01f847b08fe028479c4855918a2c9a429c47908fe062c0a8484f88f211fc0234507845200c40bb85070975212e192819e905b20b45ee8cc7080a332241ec50b087920b64168cd508062f8a416c401080e2f8229bc7af0ef214da412c5e11cf634f412b46578cae1b6a251c6871e05072625181c8805f00bc74f417d89ba05f2243c4d1090d094626f8250904304646c5403b8b0e00ea40dc0431a19203e586801e8bdf010c68844a784ea2a92054c0a90bdd01f6253807c901b057c74b43b5899e0ed2403c4cf1a85103e05e840e8ee7147479e46df8a323bb221cc6df100e10e239ccc4f18b608b461b46c98d922e22388c17700f11bfe2ee809d0ee6350412b4209809a0be410443a18a3a0e82120c2410dfe33e4123824517391bfe1208b991926092464d424184821bfc1178231175d1bfe1208ba3046e327a120c22d046a08cc5d341b7848206dc684822d046a322a120c6ff13f208e41208c968dff320463f8247190506de112822b036d138672480eb81d618ec31f8c6a81d7312431b8c4681a331ec634863918ed03063438960814f15744504025817a181438e86670e5e047a007c09b01a2003a00fc81b09c2007c0b080c1109d007e00f881b034a1c443b4401f9036138400f8875014e0e0c40b8025159a2c4409b8683018225ac42740c186ba029a012c817107a00642b880290abe1a340a888730d0e348c192832b1539007e270887510b2206c27081b90ae200942af801f114e1a3440580eb10e6203c34380cf17f2115c2258877018221aa366c0cf10421ce42538e068c6715b42af89e889c30d2c05341af89ce077a0aac32b1a45029e40d815509c218cc0dc856d0ae21b3405386f30a5214ec0d740a782aa214c40d88590de2217c053815510a61bc442f84d5103612443d8863310b206e42b880250abe007c0eb80eb101a033c22a819b10ae271442e868d0d0e2fe2319c15510a6138443186330de234d442f46338ae213842b686cd10c6055440d81b910b2159c43086f30c66185c294886f0ae2157c42e868d0d0e31e2270c35910a50556429881b03722164012801f105a217c0aa80eb101a033c22a8bfa82ab20b442f881b10b205540eb80a79026029c57f8854814f056c26a8825065a029c22388571c9a2ecc09b8e3110b9029e1c1838513b6029c498885c82ab0554416885f10362164425885515ee204c0ad84e10dfe215a270caf71026209419682c909c22ecc42e484b905a217c42c844d18d120b60aa88590ae2157c50d8855105a) (ReplayFast.packedGroup 6 0x1e6285847909fa109c028407583e611f423d85e90b3215da02ac001052e002201dc225007500b6000829d0011002e56e840715a9000600581f5005a0274056850b08fa11ec27e81b515ae03fc02a85e30cc22b64324807507fa108c2cb85770b4216dc563823105661c343b080011cfd01d600581f5005a06d402a866115ae09340568479096e12b403a840315aa1e3477d804507d501d656b81f50cc22b6432482ab08f212dc256807504ee0bbc0288ad115aa0f8c12383c3134901d64f2865515c5015656b80ad09fa027412682ab0a1609f456e84270bba10143238ae313ca196456c857b0bf61f146a08b5c8017002c0da8ace805b015401681b515bd00b6016807500ef06d45634075813a08b447580ff036a2b5a02cc1b5158901560da800b013a2b3c56f8ad11d1a0bbc1798755158a2b845468504805b002c04e80550b6a06d45678adf15b23a3431f8d410eba00b41588ad1047a0bbc5624055836a002c04e847d08fe2b3c56f8e8d1a821d74759834b00162b3c16a824d055602b442182ef04462b44150805f156a2a5c1228d2a801711f423c82cd0dba01540da800b05462b1a02ac1b500b22ad4078809d00162b1c0f58d410eba015456f4059836a002c1508ac680ab0ad431f863b15b22b740e58ae2801706d404e81eb0eaa355c109824d0556002c56f825f152e016456081930552071c02a400b801601661b98ac0801702740f587550ece355c005830b00b203b407d80f1152e2ad456081931a75002e12782d10016154c10d405983d61d64389850d0a1e09341668347054e2ad402c80d303720dbc3738ae280ab044c0ef403b84622c1a01ac0cb059e095a017c8ef0e061d5c0f5402d848e3a6a009c0ed01e2024402d8ab480130024580802d002600bc17f8034805f0024580802d00760bdc5988013001200bc580403b807600b423e84790db900ee009802d00122c0417d8035966200be253886e8027004c2838ae8802700b40048b0100260814165401388f211fc0098151005d004e55988c5114a0024580802d00262c6c17c8b210a1a143c17a8347153e09144c4402f918a2aca016c035156600bc54f8009160201240098b1b1b422ca4124802c805f00245808a3d009236b401d8b2100122c0474e802e80772cb40048b010bde00ea01ac0091602231423c847f0d4900b6594806b00122c0425b84ad1aba2c941f483c712f9004e0048b01002609c4596803b00122c04009826f156622e4462401380122c040098211159634a40ae40139662004c0048b01009a2cc41048d4f1642164c02a401380122c04565801316522a840ae4013959600245808a91164a120c0098a9f08f212dc25685bf078e0fa44ee4013805a2c840048b01006a22e459880130a5e01563568b288027002458080351172004a01ac00916022b2c01a826f02b900ee3688b30806b00b4590800916021424297859d005d00b60048b0100863444598802d0a121664437402d80122c040218d1100272cc4138886e8013002403b8aca80132ba40098ab700720154594800905162c3c11585a900b203140fd4009805a2c84004819300262adc01c8055165200d40fb8b1b04ee08f401f811503f61cfc6af8e7715562c3a009c055001200d40168b2103ee016c0098ae903260a440bb8276802700b4590800900262cc402d803908f201146f683bb055e01545948581163608f40fd874900f21eb45878e8900e9004e00480130076044c574407b808a1e3201dc013007201545948581083e1d1c100807b03fa2c94186803a83fb002401a850f0a1611ec23f804500f22c3c0f8805f13a62a4a03dc625002700e402a8b290b02107c39f8d5f00262c940fe807b161d01e602a8b290b5208ac00480450e921eb439f8d5f006a07dc23c8b1b1d062adc10a83a9077601e43248b26842b15842cb885704f501ee02a8b290b5208ac03d8e83156d01ee004804500f507f60048045005a2c8402f81fd011901e62c0822b0b521722009c03900aa2ca42c0841f0e8e080400484830eca00ec1dd83fd08f2004c2f8405580ee01545654013802602bc70f8ab280ef0024020885e80ab2c9c03b8055001211e43978b25006a07dc23e8079163609dc10a8ab701f217c4241868d16610856004803f00ee01ee0168b2103fa3ada03cc035001211e43978b25007a162c20f87490e0a1d1c100807700f201ec0aec1b5156501ee28584fd007e09cc05084bc80f32c9428584b709fa10fc0da8ab304e62cb42108401071a14d41dd8b2f0cb6215203bc07715d207dc01a8009023209da03bc84f0011015e1dd809480ab16342c788a0801301e402b8b27153e01dc55b80f700aa12dc285843f001200c40fd889711321d1c2268ee080af00d402b82bb163501de54f805716360a345878229006201da03cca9f04522c3c02b828b163501de0fd873f1abe1a3a02bca9f006208ec0fd87410ebe2c9c0808057165e19041594057953e2c9c018823b03f61d243d687470e16015c59485810c920f242e480790b522adc1528b0e80af2a7c5938101006208ec0fd87470e1611e42d7807b0b1207c400b8b0f00ae01dc1dd83c510322c9203dca9f164e0404018823b03f61d043af8b2d0c8e0ada004c215153e2c6c018823b03f61d243d687470f2e1c2c69c873f1abe14c454a850b08e211e427e84ad164e))))) (q (q (q (ReplayFast.packedGroup 6 0x1161ef80450ba612ec72c83da85631d6c30c400385621d843ae8a8d1a82000a2dbc75b0b6d0a9608a8e1e80c3134c152405d80ba0182387c51d00a91c362c98d5a8e171a542588cfc8e131a1c00d43a787760e9a0ffc3df0849000e746800303fd14262cc82710a111c162cb8dca8e0700fc75b46f99b32037c31484430dcf13fc258853e8dbb2204488807111c11b362fb895c8d8f0fc435246b9924e0ca44a646ad8d0e2912352c5270f4e1cd43c7896e8d4308bc642469f941a0e2c50545438742150a34ec2c7017a0482347ca5114c23cdc52b467191fe202c45946618cc2224403988be8cc301bc03689968cbb1bc446d430788920c1a32dc73d100918b63418687174a10a2312cb3b111d187652a8b3b1319185e063851d16b1183628e8ba48c0f01542e845fb998e37bc5f045e99e66048a2eec1cf1dbd17262898df48817102c566425193f609421cbc44b072d16ae2d586188af70b4458b41e98af607a22dbc63d19e5066e225819a880f076c4e341cb880e072a2d6c2f71ce10e8627183a080fb129403e45a989ba2bf2012c2c70049169e19587f48b4b1114395459d88a21ffa27ac4f5108203d43064589857a1606302866682af13743d787791c020f440ab426387da1874131400982d20022051c0a3084515ce34f861e8ac31a2c6e1455386da1bd2003c2bd000d150e422852f87ee38c41c981430721145e1c9842485c737e40d682e28a1f0764129450d83f20b4a1d0c1490741141e21f801e886b1334222843486f71c744eb837a8a0b033422144ed8a362a02262c6290d2912f62918df083471a740d144b98b5e0aa225bc69d0c2e068a257c17b01fa2512085c1b5021512b634e852519de05844634483807a004a1e9c5c507a511c63038e78881b112c2064237984e311c11b8b7c88df09e416f827c88db18c400f862c8387070c28b4429803610a42368a85003628d43c0896106c62912236c36506f110ee1ae8a4488530d741bcc01b14890bfe17f80730e121e0a1adc1d71271006e1a5835706f2254c3c0835a8023004400d440d815e0fc40cd840c836711240d9440988ba00121e4c4570d990d6e1a88a2686931404288842283530f240d48a4506a2289c1ad8a5a83530d241e481a9144e0d4452241a9948a0de442e885b1c2e254c0d485f116ee388440484d30e8629346b58d0114b10f261a583c906c62582202c0bf1ce50f261ae834b06ca28d470b8a84877b1c746ae840e86f734fc2074373817e0ef21a4c349148a0d241bd837306be14c40f187250f6a1de44b0815b01ae17c459c899c86930dcc1a9834887872ce4254897e86930d241bd8aa712a50e8e300825d04f90d261a4837286f70dcc1ae890a86e70dcc1bd8a45146a0d8c1d140b5816a36021d1c9610e4a1ec44648cee86f70dcc1a58a2706f60d5c4a9437b95e20de61ac8a5c86e7242c48b8373069a23621b9c9010f02247a1adcb3b131d0d06538834b14a505e6227832d02f20bfa18dcd4515b50c362e386bd09b21312185c51909be33c402a81ea860f185c35e85f707e21fa43c287f308110bfe26d807314550bce26f8bbd0f6e07aa171c51b14c50b7e0248da085ab157441542d1870a0e1c21e801e859f0e141c38dc9003d0ade16e833a856b0abc33442b38cd216bc33642af8c52007c30e42a7834a056c39d8944854b11644bb428b847632c213dc5730d4200ac171868084cb1ae4627425f9a2e175212dc2ab020203d457c424d865a25ca10dc19d02c62d5a10cc0211cb5059e0b38a68842b085411f82451915085664f823b191d084e37a8544842324944c08ce31321082619a830483fb0774129417d8ef2203409b817c83f718e43208c4883ef34cc71841eb96221f8455441e98c6e3a9a0e5c583006e0e320bbc17701f204045b6417796fa03dc5f5415d988a2e0407d8bce82a3094c1bd87cc81a73d4c47040cb813a08a441240c585be1a02058c31b098d026e2c985d080f31a2c3a6407789da381a03ac60504b5016636389fd0d8e016450286c706b625040d284d509221ec4464835519d227d202cc6c70a021bbc02c87cd11f2054c3488a030d0e04f460840598dde099202ac5910b1e1d1201dc015012100b60e785428027161438785fa8017161473581e680130cc40cf4001801600b4000800903e611f423d84b70972004c2f4803b00b20a5c02a85bd0ede0c2202cc47d08f216b4183403b80020024005803b0025015623e847f00a900ee2c6847d08fe00ec184830700ab0d0418982ec807711f423c868c802700ec00582ab015a0a0408b400b815a015403c8013036a002a009c02d00aa004c0da8adf152e2b7431d80588027010c05684fd00aa142c03c8429007600b40da8adf15ba2b545608583018a00dc3e387c90eea34e41c683bb00262254058811301362ad202cc0ad00aa01e401d802d036a2b7c56e805915aa160c062405981f61c143b14055800200241358117007700b40008009096e12e402a8077045e016401d807504d616f429781b5152d00ee000800900b201dc01d8225045e2a6423c872f0bd202b428584fd0846213432f8b0a80b301dc112805900ee08b406581b515a1032e03b802d05de0bec0568079019606d456e40cb83d206d456f8ad5159e2b842d585db06fe160c0628671143101de02a8076818b18ec2ed84070bf5) (q (ReplayFast.packedGroup 6 0x1b6450444778db2243a233c023002e07bc0f984b50186181413c443391aa22144a58ec312ad0f3634c883287871f8c3098b7686ff0d2c05a82eb065e2812175c0b506b20d2c52f8a290f020b261ab8954857f33943df83c28507144c281842304ea1082097c73b025e2de41248c1e84770be424a421b97fa08c460241478476086c0a386a0849f133c490423b84362e541128b9e84372ea40a38c8c83ef007417541818d321af40c041ed8cae1da20c0c68712da1f0a0a2c9a912521e044c2413b84622dea097c73b047a08ec5c140b58696003a034cc61185a08c4622406189ae056c57d8724801f12bc00780610ed201a43d84061801e0d5405a400f86b2086c31a8351027607dc27181a5001e13543b4824f0f621ecc3da88c90302184c14187af00c204bc23080af11e634b40a286cf0da217d42fc81ed0ea60d144ca41ed945a212442386990db61abc2d186190f9e1d9c0f688ca825f04bc4584061866a04ec0a581d7177615344cd815900c1086e1a881f7057e1da43d888c90f660b243da87af0506135409d84e3034a086c23080af1a5a051436885f70f2e10c20a2c54f0f0e13cc3e9814485930cd409d81d70a9a05646ff42bf86a2003c30e8a24849f28943a98a5683ef0d640fb421b8c4a22ea0fbc351154e01320a2c787026e124c1c487ee801f0d6400780b59a6a2822007c0b50276052c718851d174a1a0c30b800f028a1da43da81f706b21dc43d785311336119c5a8821083ef003c05a813b0ed21ed43b88145034a1354271851d0296123c1c4800900d607dc2338497079907de05a813b02960d547188d3514a1051609d814b0a3a138c24783891c622e94341861712a21da423387b51682171c49240b5801e05141a883590ed21ed43bc85310c2e01340ad80b4828b185c09d88d5028a254410683511295051630b8578827f171c52740b596720842026c90f0f0223f2019c6050e3a19b415983930865003e26a813f09221ed43d787b30a9e1ec43098033001e013409788b11156183405a412f9b220d6445e40b589aa0d5445e86990d7a1b6c35786d30c2a0afc6cf404d89aa12443d8812f00d2075c09d84e30a3a0ccc68f8143009a103c4d6400f89aa04fc24887b5006604ec00788bb1156138c28e860d029638c424788b70ebe1d92007c13b02ea120409780b5028a135424887b50ee21ecc14187b107fa281c41a8521106e27d44ff8a090d36058400787771401051609d80b503ae14c41aa85d70de61c04638412f83ae135424887b50f5e1ec4464813b09c618340a5812f1bfd04fe09d8033138a185c4428941066a052c535821a816b1d2c76d817080d314841bf403380662a9c3b487b50ef204ec30b806912960834339895100e62492034c6170ed21ed43d784d502760d544ac86990afe1d2c3418ea9124900ce30b803309aa235443f806906b2093a034c8f90592185c46a81a51022204c3b487b50ee21ecc3d8861309aa04ec1aa890f0d7a1b6c2ab8615121207240348905089a239c302871d0fce199a034ce3100d205140fb80b507ee1dca019c5df154e14dc48683550e09003e2298dbf09aa170429983af0f4a228c34283cb08ee04fc019800f1ce9177e30b88d50c2e255c09d85df1c6204dc33789248bbf185c2bfc9510af315e449245378c2e15fc30b87690f6a14c426a813b06a2093c0ad82110a6e0cb43de81371c62288c6c88a50849f093c487457f9a6a256210dc1d70742138c3ac83350296153410d81630bd2353a290cdb313e9049e140827d040e049a01dc01d007513e634d867482770d2c09d437f86b2282209dc4af00360d441ac84cb092206943da87af0c2e14c434384f916460dfc26584910f6a1ebc3d987b1108e04ec51644f9868a0842257c6171a6a0d644ac4475827a1cd439b82830ef212ba127cd9111f907a619487c282771a6430984cb08e6148434388ed0db62c8c35e86af0276168c2bf84f903d2177c3e287290f52093c23a4797868a264a3c8c72111cd185e1b686168d2f01c451543d380e20f4a0f6c1ed08e914be34b852e8c2f0d5c69a8363149514be274851d07261d2c29784231e22270c30b478f9e7e28b23c1c5d709d220a23b7c6371951013645c8d5d009a390a1e7c3cf18111d961c48e608ec70cf4182476186ae0b2a0f4c7690f6a1ebc3d9854f09aa148434388ed0da61abc0d883ff03d1189631288b08e0b23f459d88de8a97138c2a5452f870e14ba381c01b12c1136e086870287031074382407d870201f2007c0cf001d0bfe26d82fe85e71464179421b8686086a297c3a10a5d0dee129837a84f715c413d420982960822070c0e9003e03823afc46b08ca22da3aec7811451115622a8a6e8eb3052c3ac460d8d061a1c306801a8eb7091c1168c2e8eb3147479747579dd628523a7c38b088a3172391c7cd00351aae26687228b3b04f447d454b8316152a278c9e10f0226da1fdc3af08a2148c26e815b019e0fec2ce8daf0d5613c225ec4bd0f3105ee268813d02f51d260b08e068bd30aec71585e88e8713646984741834a253a39dcb7d188e090c60b431d88ae0702058c31d016102de1fb80b709d91cae5be8c43078e311a389c0f901fe2d92388c0fd178517562218441096213fc2a045d387761752283c15b09ae35ea25dc44b08c229ea1edc385070e141a173c01505cd) (ReplayFast.packedGroup 6 0x12040d0811703a2076c34984e7018e12040d080c905961bbc37881bd13e63cdc3c589e6837b031c24081a10192133c1658781037a0eec2e08a1f069a27320edc4e70596031c24081a1019226cc1a7834d138224bc0d281db0de210c479b878b1371076e35e8525018e28e474089b883a30b2c0ed88e51366074434c834f1381074606387211a161f9424081a101920b2c6a58675064a0cb40e8843083b7031c24081a101921a1c26782cb0d36076c4ec834509f21acc47a832503a31bc40e841db8786031c16581db0fca342c3c887211c4d076e063868713b2389c47341d19a920df20d0cd25059503ae30b82cb069a272a063c209018e094c0ea82ca818f082406382cb03fa220c44f80c703fa0d94454878106a22272063c761018e03ac26f82cb03b603241dd81d11259031e16581a1019203ac28c81d511a624d432e893d04ea24dc2fb80c684eb08341a8892e818f24f4076860f126e031c564846317bd093632d8b76834303ac0d088d305960d3447341a189be14640d040eb81d6045e1a882ca81d7084408b80ea83a31e2c46041178596076c28c840709be045c3c089f30f1623c44f3411783b603241dd84df0f1623044d540eb842203ac47289c10d3207442188833022d074616584df0a321bc40e881a109e103ae10882cb09be14643c088f701d627cc378853e81d7146426f873d0e6e363406682110f02069466189eb0fae0cac16580ed1c2213c46838d03128e279c063861501d61932108c3590595082600d82ca827f0aac09f814883c30f5c1ee84c683bb09e4165417d995632d466e864919ad05ee0bd8ca5195a18e4657417b82f6190c31e8cb282f71dbc653414995de19043238cda827f18fc3248cd281d703ac07880f917b103ae5fb80ff1789010627181491dfd003e1a882eb001e010407581dd0589003e1ab800e804f05ec701400f86a2010400781fd00360d64013834b027e0cbc79f813d11bd04fe09f890f049a256209fceb5130e238c1958d4a804f003c1ac834b008207f47348027003604fc197868e801f0d441ac834b001d057e3618f3a82af019c04d830882a338e47168280828b1a1c1da40e59a7e108413a80e48263133c0de400f801e057a026c30902620c0a020c351009a01041a5898080830104026814503aa0d640a880eb02ae0c3c4954157809a0d641744151809a01040a281db03aa237446883590f02238a0a2c357009a051405a8928828b06e40268151016a05120a8c04d03720d3c108404d86a201040f0834b009a05f40ab81d502a2252a0abc04d064e05f40f08359069601040a881d503b608240ab895882a306940a8420983aa076c37883cc82fb0d2c458804d03c20d641a5804103aa03ac455817d117a13dc442404d83c20d641a5804103aa076c02641e186ae0d4402081e1016a0ae41ac834b145203ac4aa8329140a27240b082c31bfe1cdc3d7876b04110b3640087e28587003c514832906ee328a0bdc15b0e6e1de40bd404186a20b0c07582eb00820ae41be86ef059a0d2c4c080eb05720df43778357132a0c3e5bb8781100a05f449142cd91ba238c5bb8809053e33bc468834d11bd010607582eb058a0b0c1ac834b05720d5c0208431009a22c4156832d1881010617580eb05720d5c1a58359058a0b0c0268327059a01b46208b7f008202542f28bed13ae387c0788bcc859b137416687e3102a22ea166c8c90c26380c5bb888885931f4475b404196fe3adc26d8041179a06d460042c386a20b24166834b05850b261ab82cd0696252c1a582cd05920ca407582c51d7e0c444ac42c98696003c16482cd859a0d2c1ac898105d30d2c3c08994859b03ac16682c506960d64174825300360cbc51642e9859a0ba41874311865e0c3e129801a859b0d2c00780eb06b2272415c8a29001e05841948dff18821cdc3d7876b140a08261878311059a08c46c38499099e1a0c104801a85d31a1c0d284cf05d10cbe26786d9037a0ca42e1843085d3383c1a2424f846a309a0dec6990d0e33fc5b5415182b62ce438f81bc81d703ac0a8837f03fa006c0ee834b064a04fc46f824f151e38544c5898d0fbe0b0e1ab8924849f1bbc6dc8994827f009c1ad8e691316264c79b898c81d705441bf81fd003604fc197833503ba0b0c1a5832506b203ac2aa8477027a1e3c6dc85a70b8e2942075c1dd05d2175c199890f121a093c0c085f301d50ba60ee89d705d20cce3ec843110fa28b2174c90f121a241c2fb8180827f05441bf81fd00360d2c192813f06760d540fe88f9003636e4504413f83ba07f41a5802706b6175c348813f13bd0b9e17382e882bf25543ae8a5e82a305440af834b13020cbc4bc415f866605441a5832506b226541a9815f1766006c3c0892503aa0dd4720435391be0cd44bc43338696054405a899082a30ae41ac837f0696054419788ab06660cbc192843306a623e40368a0912821a6426e86d7106621942df8a071c362802219c333065e1bc447c8a09140e1a64419835312810546249834b06fe0d642478335064a0dd41ab804d02a2055e0268db90036137c28c848d02ae236c39b895119de288a0a8c325145a25640b08bb302a2006a1e6c4950d7a013421981a5119e0f34218404d809a235224aca2d121e3b0c530449386960d6445888bd06ae1e04442448f86760c941ba8b030036))) (q (ReplayFast.packedGroup 6 0x94175414f8de21c8a096c327059e0c340ed812d029e0e4c34881530852368c14e414f864e0bac04a812d03b60cfc39682c106ee137c129839f03be25ec5518529017e02dc0d0816b04be2ebc5c782bd030504b61be80bf025a0af416781db067e0c9c0708667053206dc4bd412d859e146c210850b064e0bac294837f029e054c09684df0e1e097a1bfc1db067e2b341bb437d859e146c210850b064e0bac29484e513aa0a9c33280e103b606a44fe43278a3614a46ae82cf064e109421082df1db2142c588837d09ca0a9a1bec1db067e0dda1bdc2cf08490dde3968691012a368c1608bb0861b0af414042c18cc21b72153c3e707c624cc260805c81a72334069429d867e1cb42ce8c0a82ef06c466040f181e205dc5e080ff17d505de07c85e681eb05dc6228bef01ea2e0201dc6c5007615ea0d7c53f035e151212dc401090506666228c490802310a06ec6d90efe3cfa020c629053617540208b53033203740e78094833318a414d835b0de206640d4894e833318a414d844102a218a414d835b0de206640d48a4a82a306940a2c3ef027f1a6435e852716d633d477a8802808318a414d85d506b61bc402081d9027e06a4481413f833218a414d8a67088612c422084ff0baa0d6c378804103a60b0408f8b5307720fe412d842d065a04fc14e8967091a36e4214413f815a07cc15384290dbe06a410889fc808318a414d835b0de2175422083f909fe110c1dc8a6716a606640f9813f064a0514448899713320ddc26c800500de23840e78ddd0082249c09b8ab1133a06942444145864a07cc18681df02a23774020813719c20a1407988c30be21a642e38144861b0d9c0e788cc827f18a414d835b0de2299c5a9819902a204fc12dc1a9131105460d48a3e827f04fc1868a76827f04fc18688c2827f01c4204404189863774020815081e704fc00280f304b62dba162c00516e203e45d140f781ee03d464e413f827e0b121bbc99708ba26621bac6890f250dce5bd8b7d044a2de21afc1db03bd0d6e22186e708810d5e0d6834684b7096c38943558c2e28da022c5910089024e1dd8092869f08e45d340f381f203cc5b4413f81ee04fa162caf902021c42121c215058a090c64342c788fe00aa162c249042903c66228bcf01e22fba14ec95f10e2256a126c63508be114c537417b86320aa20a8c1430055052609a802a827f096c57c80ef17ad00961ab80250de900ce0bd813f0c8a0522012c0db058e0d3c0e9830303b6009469f803306da1bda012c0db058e02f41818393004a0b3c09cc29d022d049e17c82ef0fed00b60ed8a8b1a6a2a2c09382c50272259437a8a490a3200b448d84df06be093421840b582a202d2141c2830169039607280b486a7119c05a4351880a02d203ac075016900ce01980b4816f02dc05a434f8d3a02d21a6c58101690d2e2c480b485730ae405a434586f602d219ac4ed01690cce23780b4865f0e8c05a4327877a02d2188c3730169009601280b484fb09f405a430f938602d2181c71d01690bae20780b484b3096405a42e9957e02d2171c601016909c613880b4840b081405a426984d202d2137c26f016909ce13980b484db09b405a40bf817e02d2135c26b0169097612e80b484c3098405a42d18bfe02d2163c2c701690af615e80b4859f181405a4281850202d2165c6030169081e10380b484ef09dc05a40b3816602d205cc0b901690b160ed8a83058a076c545896513420cbc1af8a48858b076c09cca8b034a1d4c09c8430817b02f405a400f801e02d209cc35d1491049e0ed8a8680fb06940ad84dd0d32149419588cf1b6613dc3b6897109de1b0435f87e3027212ac35986b70afa01f2007c00f024d038e00780e28587003c2a14263801e098a15dc00f05c50ae6007847084ff003c30d427d801e1e8205dc00f017505ae007816a84f3003c1c84275801e2b4a12cc00f13a5084e00787ca835b003c0d64211801e34ca104c00f07d907f6007867a83af003c68a41d1801e15da015c00f0055070e27d80648353096405a41a183b620ea075c4b50169038613c80b48053076c50a401f8a0238a200cc1d71425003e167801903b615b42b3855f0c12003c2e7886710d621dc22d85c10bee3332007c831001d0066007851d138a076c00f852b070e11ec1c2801909be1a5468282cf19fa1e2c31986f503be1b840e1401983b621d400789c5102e0f6c06686170a0e207a007c00f0e1226fc007c01f01d606a40e8800f03b621aa007c1a1101e007c00c856d005215d41c2855f0a362c24682860b001e038437a8213035e33f20e8c1d1035206842b8855f0d1a15b44358609001e1bbc4178cde83530ff40d4820903b607f2104c55f0342007c76b86b483fb21cc4338f3710ed06a60d0801f03320b4430a81a903fa1bc4439887b10ce1b6c20984a283fb06a41fe85710abe1a341c1856d199633642008cdf0c22003c41f41a9803e068416883db07fa0e0c2af8eef0d6a38ec32986591059068616781fd03b615c42af868d0df621cc30b81a918fa23b40f281a1153506a60fe8687035107f643a81db801e02d20e8c01f0ae215d41c2855f08da1a520dec2bb0169068608783da822f09f405a40eb8c520b42064c27f0169031e1fa8d53084102d606380eb022e031c05a89bd12761e0410889f0816b02d416540c7818e) (q (ReplayFast.packedGroup 6 0x31220eac1a50e91060e5d78183171d068630b89188287076c19b4029803200a2051c44b03b9020e0f781f301c1011e02388c301061e0444340598a3200640148059141e07546bb88ad08ae028c50681dd12860c1c1b68a16814714642428479034214a44eb8e3107261d2c0a1818b07ce09e42c783f70cee028a0eec0af072e066c09b8785081507563e6850f1416016450788ad03aa27dc0ee80e51285077600c855283ab00641b486f480b300640ea84df19fa0e840d084790dea016415d89fc83ab143c45684df0a3200640148529141a118c05785f703aa0ec424281dd17be030c24f820a83bb11e43db8d551cca17220eac50f115a00640148a0d0bee118c3ab82f3061633320e5c4e70011071e071857a838b0c0400c41bf897629ca0dbc42f0561069e25984c107ca222a0c0c5ed0bc603820b7c05b005505ae37f81ca8037006c48b404d809a00620a9c3151d55054640d82a8828b052c49f4139849629f2096c3090031039e1dc80e7087d00660ed81390032283400386f7025904e61b289fc803327f41ae812d0032284c3768a1713ee27f41b187811285006600c86171285006600c849d0f6223240d2813919d227da09cc35d13f904b60968145142504b600c8007141a02bc09686290f9a25a45088a0b0d3e11742fd412d941e04b40038a0d0032236c28c8a1108e604e40a7c1a5081a1b3c03a412d941e001c5068a0b02720064081807112f5006600c812d03b6035c09cc94306c627f200cc12d03b6053c509801903a6250c47d883913fa0d9450b807d0271053e0ed814593fa076c0a28365142d05160ed86171286385c09cc35d13ed04b60ed88ac815302a471780e081ef0eb422140f388d20f4a074c44f0d2d03962288f0e818f36c413b401983b2006205dc03d1e4102de0fa867903a101de28c870280eb112c3634025889e0bfa00fc0e90c520d6a003c02500ea007c0ba800700ee0c340a7808386c622d203bcdb9065a076c4484075804a01d46a6801e80eb009434c851b0ffa007c2948075085211e426f89bb103a250c2b08927065a12344ad816f041a0e4c3a580bb02b22534063868913a2074203ac51b0ffa009400f807506c636e4196892680eb146c3fe807518be253a03ac48102a5009600f8007036e146c0ed88c3068a0c0c0e9896702b6268c1968bb30852137c1c9848d14d9007e0ed8007036e007c0128e69110e230c3c0804791660d7445a4025803e001c0db851b11ae220448e815100e9007e00381b70a36177444080251b11001e0038255003e001c03b85dd13ae03b41b18095008d007e15e801e808f06040028a3f08a2290a00fc007003e051403b85dd008d019607b8bf6808f0d9c076833d0106034c04a82c4803f139400385dd01da14a4167812d057a0d4c00f830f0e9607541fa868904e9007e0db800700ee177409682cf057a0d4405b80ed06a605ac4ea81450a3614a402385cb0b9a196403281c506c60d9c19e80d3038e03cc26083d503f235b400f80c7055209d413480c515721a0c09b80e481e717744ea8367038e0cf427280ed0a3614a407984c7082a0c842ec83e5060a395c49940f38a5207141b381c703f901960ff80f2808f0b3c15e866702720b3c15e86670c4606dc00380770bba04b41a880b701da0d4c0b584e5028a146c2948367067a071c1538395055e011c03281e104820d8c4c440478982176433e81bf060a069c02341d588f2145c1c982a6838f0cf40698aba837f0f8c20a81fc8303240c0378a3e828b071c00340e5885228843cd8902817f26241968902810703b4160407783aa2fd2003c07701da010450e81db059e001c0a280e10106146c1f98335017e039423c82cf19f6167c2738529098a18a4261825f06950516076851b035d001e1f9851b1bce18a4385866319f6109c025800681071bc431481df168501de0ed8083053a03b40db8077028a06041868371123906060db81bf150a06040d28a3b1b52058470387370f5e07a44d141bf836e21e406780ed0a5214bc53684511b6e28ec0c0c35d149505160db86830d0e285c5428793061901de041829d019e0694076851b0a521af434c8781028a1a0c343830d09ce060416782bd06a6077422884d900ee10e40ac84a10c2a1a9433383ef066a108405f8591103211e43c98d1713fa27dc364826283031a0c3a586ad06ba28d20a2c0830f020a7406786bd034a03b428d82cf057a06040ee81450c2a1b6c404829f037d051615e8353059e275c0ef82c30f021a6428d834d0b7e05141c48dfb087628d20a2c2cf034a051421041818d32033c22883af09b201dc21c84a10c2a1a9433383ef0b7e10841c4818083bb28fc0d8c35d145d020e07681b70a3614a4193840712be259c40e89430d32020c4b0852f0eb21e4c0a5895b0d061a245668451075e0abc1c481810b7e0d2a0c0c4d91bf9020e0db851b064e101c4b3869912be148c4a1881d09ce11cc2408687059e02dc15e8351129e06ac1ae81a9010625340ee89270d7203940f4897503020fbc3f281b11e610c9e076830d064e0d660ed88d6864f0eac19681db124d0c36214814f03be094a14ec29d05d7076c519835d14850a760db87810533076c53f4083805609e46b6808307120fac2df8dfa836f0d640db86ed0a360db40d741b78dda1f3428d8ee502a70c0c69f82ea804b) (ReplayFast.packedGroup 6 0x71a06bc56f0ad603842b182b904fa156c13a802104a61a3406b82190e06075c343844918cd071e0e38c688307373475c401184ee060c00880e10ac605ec0c08223042a39b2111c2770306004407082d10ac605ec15382231ace0b4a0c1c2e301c105ee1b4818104ee03840c1821502f6038415381810ad615bc2b1827d005a359c06285c3192232fc11c8cb0842b0b8c71d41838ad6158c2b7836901c209f401680c5054e359c2e18bbf0516324209cc2a7030604e410a834f17250cfe2d985af08850cf66318c650c76311216cc687085109361f481b0838f093416c8449038d06860d0835884770bec11d4035813e00d219bc8b90502165419b433b824203c4023411b823613d402343238cb21c3216bc29d028607e40c6851f03290b060a0833106860b5c19140bf858202fa19cc3c703610cde1408ebb04ed0cd61d881b0864f170c153432196760a9a121c4e50361010646d81b0804300841b2802c802b010400a40198d0e1a646fd83b5071604f40d7401580320054121431f839e3c520edc1db0e8106860ed81a080b3076c02c431b83b60d52069c1db01a50c4e0ed894285fb076c50b42e583b6258a126c1db04990b860ed8a4685b3076c53942cb83b61ae2164c1db0d590b060ed86cc8183076c060427f83b619c213dc1db1b5104ae0ed812a84cf076c43641e583b607920f1c1db03c5097e0ed833884b3076c51d425183b629da120c1db14dd08660ed895c8413076c51841ff83b621a20f7c1db14f107ae0ed891483af076c4af41cb83b628ca0e3c1db14f507160ed8a848387076c51a41af83b6244a0cfc1db123105fe0ed88fe82db076c48e416783b628820a8c1db148105260ed8902826b076c428412d83b627da062c1db0de9030e0ed8878817f076c4b240b783b6253204ac1db129d023e0ed896680c7076c1b7404d83b62a2201dc1db149500860ed8a48803f076c51b4019857a006400a8ee68033005400382bd0c52010408b80190d8a0ec42728871093d00660208629057a07bc00c82c1055100660038015057a010408b862903de01240e3802101be030a00ac01909fe188400a865f0ca625a4612401983b6005432f853f0962007c0bf81ae802b005415e8e1a802b00ec331804d0caa0254289808f0b32006400a83b70542110a00ac1db076e03ac2de86a7054e090400a8337040a071a00cc08f0076198c026859904d602541fc85130a2203ac32a827d00c60a9c1208015038e081400c401583b63b3400a820f1a220bbc0b68d690ec5018e05b820500c600741118ea105b102de0ed89fd03ae0b841728bc700c700ac031857a812b076c331804d01d6195401d8621087a110426182cb04fa02dc28a867f041227f41908205054e025417c8135038d02de3108663009a03ac32a844104fa10f4260803b011e0a9c00c809505de0bec340409585420902047c6630642013601d8663094e013402dc2a705420b4a026c4a7007638cc32a8663088611042ea83b9076e13fc288851307f201340f88aad05a6208a026c1db04fa130426184a704da0b2c16883810cc6001c02d80b904b20764026808f03d62b0c13f89fc811f023c062827b0675023e34882fd016e04d2026c1db009a0a9c13f80bf0305016e13e84b1094e09b41658663000e3b8c670805b011e071455e8d510259023e192809503ae023c12f82d3054d025619281ff0626023e0ed842912061ab4133405b83b6130c2588663033e016c34889fd0d920cda02dc4b10982072c0e182a68077001c01d803f00b6198c32a808f1c7608641a9857a811f043408a85d480b70c7c01dc00702a20b44165803b0f9a1ad402d809509ce1a4c29f8193031613fc09681c50c4202da02dc03b0a12386a01dc327008619541658151000e00ec02d86b5011e36f41dc844280b7001c28c84df00b60c6c128405b89be146416486c480770c9c021866301d61954003803b04a614640c981850316152c55481671bea16b428983f9029100ee19380430cc603ac32a82cb02a2001c35a809100b600ea0a8c3350df2198c32a826b10e23a8c06f81d902a10cd637c83278cc60c860208276863f09cc70d408b811606c2187c1db067d0c36119824519290c2e1f381b08613076c521430793ae06c2182c36d05fd009e70180270e6a0f14685848686070ab4153419b8336209a180c3f31bea06c217fc1db000e3c8a179c1db089e111453a40d783b6035a074c4d91bd2347407442d58f820a9a162c4df0a320b0e24682a6858335f416a85b50b2607420bcc5c7054d009619681790952009215dc071054d0ade102828082ef342c0bb83fe8363076c0d8895b06c628fa0d8c1db147e06c41b28a6c8363076c0d842b196720a9a0d8c78103610a9e0ed82b70562260c3c082a706c6249a158c1db05610ade0ed89a306ca0a9a158c35d13110a9e0ed8988853f00fc0218280853b076c19e427f816e075a0fbc31503ee088a13cc1db13f906fe0ed81bf08c211520e1c47d0aca070c169427583b61bea133cd7f1441098e2e184d504ce14e212fc319063e071212ac3b50851090e15e80e0841b0f7c2eb420b8d8615ca023c1db008e076c1b288b483d3189c0f441ff85c20ada0fec27f0dd5060e121818282b30564425849a82df00fc050816e83eb16dc10b41e9857a19a20f0c1871a2d077e62681dd8da2)))) (q (q (ReplayFast.packedGroup 6 0x45419b40cf81ba01fc06780d502a20394224830901be0d6a072c06302ea0da40b3829d065632f206ac0cf015a01fc0e98085026a035413c40dd80fe02b40e98063010a137c28c813504f2033c06a81510bee06f406e81bd02ea0a9c1968ca106d20a7206ec63500c605d4757836902ce0a7419582a70c0e170c64f86411971035626f851908f20ce42b08acd0e8a035434481bd017a0cbc08f81d106d205cc0ae40cf80c60b1404240ad84a6021603f808503a602b40108007002a1bb40a8830918d2151c2228242815b021403184290d0e02b41b5832b02cd02b6031842900fe02140e9830502a23cdc2fb824306d6059c4ec80ad0fca13ac5894085885202543438084815b1a1c239869b13b22cd440387e300d60f041c485a9075a0d12042c06301ae348a029ce2d029a1f4471c834300a501fe1b6809500fe018c21482c906e101fe031817500eb04941294063829202b4170807500420054184806300761bb409a807f06d2189c15e836d02ce082c04a80e503d219ac180827c80eb0524031803b00fe033c0a885f700ea0c241b6840d012901d60a480ad05c2033c0a88063007617dc03a807f064e02140b380dd015e01646e0836d0e6a02540ed816101da06ec19a850481db17dc0a480ad05c2136403a807f0d3602bc02c8dc11b35037603186310075033e0a480ad05c2018c01d851b063e025406784d90b82037418483f3010a059c34d816103b6016435782cd139d03760a4817b00fd033e0a480ad05c2018c01d80dd061201fc28d831f012a0c743cc8715019e115c0a480ad05c2146c03f8279020e33040768428820f06d41818106810b018c04240dd866a18c434a4075829202b4170807f08c6112c01080150611018e03a86d500c6052405682e109ce05940e7825301ba10a203ac0ad05c2042400380150d7a05441848211085211cc1b3814900fe02540ed80748423052405682e100fe028c1b380948213008415385c30212052405682e10852133c01086d509ce03141648f610bee33f40a841098daa052405682e109ce1464062853e815b042429880ac821334d401d40d581aa036410840db837a074c06d812280ff042401d807f1a6a0b82084c07f05c202b626a82e106da0da404a873302cd02161b4803a80ff0a9c09c84e700fe04d404280ad057a011c09180a104f202e406c87f1005502b612984e70042170c13c86b102ce1a6c19483790592095410e81370712339c1a24085827204240a8807f04a6021415e8015008e0c2405685a506f1042609c8ede810b008422d84e71e6e09e435881671bd21f943c3854f0852052c5668059133d01fe13c82a701160214035807f02720464089811505c2134c24887b50f5e1dc41b7815108b20d3408483a70ab215742cb800e821304243418b90869b11641bc834d0e0e0e2c0da8bda86df134c1b7830907e6379c21f87ed00410dbe45185510b8a0e241bd802080ff022c153836f05c2134c24887b50f5e0df4042807f06ed0df66cb8de902cd0dde1bb837880ff0dbc1708135011601fc232844d00420c2406f8de680ff01fc04281bd017a04845e780d5036a00ac0a08c0286ef05441a68b7286df0dbc04580851e2a094c34984ff0a360de40a8834d0e9e0c2400a89cf01890dbe045806b019a037c78a82530612146c1bc843502a10d86372806286bf0af4010435b866a110a1aac1b117160d120aec28b02b90d4e19a843e81db0ce40a2409181da0242046c0ed0119015e076805683cb03b40f2412581da0d7a023c125008d047608e80468243048402341238246011a043c087008d020604080468117022c02340bd817a011a0dec1bd008d046608c804681bf037c02340db81b6011a0e9c1d3008d0436086804681b3036402340b38166011a05cc0b9008d045608a804680ff01fc0234085810a011a06ac0d5008d044e0898046805b185c01643518b263b32048c3bb01210d3e1dd83a8869b0eec1d2434b8776175a0d8c3eb03610d1e1f181b0868b0f940d84343873606c219cc3930361021e04381b086430f5c0d8431b87aa06c2180c5cb03610b8e1cc81b085b30e740d842d58b9a06c2169c3d903610b461f081b085730f7c0d84081810206c2044c08903610a2e1d981b08447134423a400f8106003a0b8c1a9068d00b616982b906ca06941ae802d05a22a9c74a82d5018605b446487b10a72398c22381b102e20a2a016c2d304460ae41b2802d034a0d7443881b109a612443d888c905ab3a54674825885a7088c15c8365005a06941ae80471d2a2cdc12c82d119d218a446487b1093a1ee4180825085a30a643c081ca85730d9469a808e851709443c0820884470d941ae83211a6a096202cc05905b10856047816d065a348a0ecc36102a1073618d80b680b314643168058838f373c214411f823e011a0aec52d0d46131a07ecb7d02ba03f45e5418388ae118c120418187ce0ce207bc61501ed05f60ad84c9054d05ee06782d482730764023410f841609f2008c25d0021035e19682a680b713a40d840118302016c154856302f63aac0c080e10ade15ac2b182b904fa004401081cd02f9004607085630ade15ac13e82750ade15ac0708563057209f40e6805b0022048c0ec817b053a04e202dc0e104ee085402d85630ade09dc00880db01be043c070856b04fa008415c80d70306) (q (ReplayFast.packedGroup 6 0x30b2024c3bf18b100060148039001609dc6d6804306a200046d6812b06960b44169808b01620a7201cc02f007200a2021c02f0052010c01cc03916fa2dec052822d094e0b7c5bf8b8505f61b445c34043801600bc01480430cbe196408b804909b60aa2024c0290016197c19980e1053e045c0418659005e04ac1548d63021a05bc42b809102c605040d582c105a20b4c0ce84c7024e0d82021c02f04ca010c253802900920d441e7404398ee01242f78042801700bc005803904d201a4052cb6716fa011c07f8b8080d3002c017803904d201a46138bc901f6011a034c22f001600bc01c826900af03f4023403986e6004e0098229045e305a009c02f134e309a005c02f005201a404c801309620b440058c29032e0d2c02b8265005e00a432f8659185a0a046188c3309b602f45f484431cba10bc61584010481002e014801305a212c403480cf032e0d2c02b800b044a02ac32f86590502308405284db017a036c22180a8801700a41a5802f00160992009c069005200e406380cf01aa305c622800b06960ae4621803d0b1602ec3a38201071a0664201826d1795002e0148c170c6a197c32c82811892312c2ed800b07fa39740cc400b8052004c005803d17fe310c0c78e5d0572015c05e40d58052031c0348039044a307406a80210cbe19641408c211846176c07680f11cba306c2c184010a6a1f143d585ab085a10bc5f381bf021903c605e80f905362f9a06dcc23183a397471d8c1b17ce110420080da81db1964611865f18423074376825305fe00543978c1b1c7610045f380db885e090206ac6410c8e308c58e8c20819f02646b88c18818f01a4055c02f04c900e6034802f04ca00bc6168029005e309c01c865f163a00843208c32807300a40348099005e30a46098ae715ca309c0f98281053e30c405286470042196461985db00720a741098d170d76096c615403995ce2b940c7818917fa345c01c86bb002610046154099805e02646138239182502661168227182d01a6134829b06750126017873880032bac0008aae80871b4463e403586ba00ea019c03f02d2084c04680b2805f0354014c035005200bc4d88033052e0382019c035005200bc4d8812f052e09dc019823d182a30743248021059e38ec5f381f50546308a019c029025e00d401789b1006630f4630831905463aac63682a10b4217843208bf1036e085a017c231044a307a014c029005e010c13580da808700bc02182a3019d010e0178297022d00be0198035005200bc03485ef00920262017c0690bde026425385991d9a086c135804304622f4461e8c53013a00ba021c1b5179100a601a803305de02ac03485ef0086026475e8028813330d41188c6e805300cc17780350052045c024831503520b9a024c5fd04621b44618402980660bbc01a8049041e1564014809900d301a4124813a813315742ac81f680d330bc1178b82805300d40198153005201a4323864918d500d60198c47006a08dc613822b182e17bc0218c4d01320bbc75e81dc813300cc6238035046e309c1158c170bde313404c826b006600d411b8c47184e08ac60b85ef03bd026661f8c3903ba129c2cc8bcb1d9a02740178bfe806b00cc01a809901570c541778142813300ec01a803303520a8c15080ab18921384014805f8da20bec6264035818e311c019812f06322ffc60b803900be2bac5768eab097e1594625803501320bb40998203032e0a7204ccc17035230e421580991d1500d65ff8c17007230fc0948297054230e401a8bea818f00cc063812f031e0a7418c8032818f0c64766855905f235740fc8eab04be1cac0c8824c80672cfc07680c7188e31041258b7d008600cc2538ebd179609ac0da8bff05ea036e01d82a10155031e59f80c7094e03b406d82a1024103b6076875b18ae08c461440ed988e093c62040db967e036c06384a7054203c206dc2971872311c15082a317d6312c0fa8c448067031c6238c41046a00cc61340c7818e091c11880331851031e62b822d185e00ce1518032815707c4253811b00be010c0638357035a1444055802b0356023409040cf894e00ce01980ce81ab00ec1ae8ead054203d41ae82a11d5a048a067c667004102b601085c50696015c5c14095866a0d1203fc3f306a5018e13a8c68807700ec03182e10c2e2a9c04a403b81aa01fc01d8699015a033c03180db06ce025419386d681b7035c03140d582ce02b40678063064e0442067c0cf01aa0252067c07f00761a6405680cf085205f403140d580d6035406d40e5818a151a06ec2430a81035606a8062819f02b431a807f018a1f32056c063015a033c06ac06d054d033e010807f007602b400a8309000e054435e80cf07121e543c286131b55033e06784df0a32008400a8309000e054405680a3012a018c3a28683166a0d9c0b340ad815a033e0318429027a01fc01d80d712e902b6010807f0076001c0a8801506120fc412981d3012a076c09f408589ba1ebc3bc8e0107a235ca03fc08500fe008437687cc80ff021426f851900c601fc05682c3067102b603f8135010a033c26f85190e8a09e42b0868908d901fe06780850f9a1b8c37081350c620c243158615015a18d403f806302a22d342fb8449037a0354304846d04f21a24796815f1552059c178832b1975035626f851900aa0b8c1858acd0e8a) (ReplayFast.packedGroup 6 0x4e401082f30b8a0d2c012c03501a60a7465c4023854e009c00d842d003e00dc09c802b007e00840128022805706f402682a7004e007c01b8139009214f429d8039008e006434583a715b600aa02ac0390189011e00f80370a7614f40de8027054e006c09c8049008d008e01181ae809b02e415b4047875e148c00f84d90b8e006405a848d16220d640d78389074e06941f884450796105c02a8b5b1e621df200cc5c7085200643438214807f06f433682b30056081c2e9402b807e0382013c0390036009c1d7801f000e008422780bd0a3600ec0de81a905d20c4415385c500560d3c02387cc805702f40d481170be609dc188832f01d60d242118283009a0fbc1fb81710c960b6c30a802b044203641544047803e001c0624027803e007628d80410076007c00383650189006e00f8037027200740f580270036011c0b6847301be01241ac84cf00760d7413f84ad01ee068a023c01f002a008406f89cf0c620fcc1ad8f37035d009e01c801f006e04e400e804703d5007600f8039003a009c023c7cd002a0312013c0390092075c133829900fa0baa00ec049003a075c0f7803b13da0d740e5401d8092007c00a80df00420a9c00e81bd023e02f405c803100e6009c002401d81be007c00a80370232045400e8243010e01fc1ad83350c5e011c1a380510f1a0a02023cd6701360a0200ec03702320454075801f01be04e40238093003a039c2bd85110a2617ac317803b009b03ac174817105ba0742023c205008700fc13b402788b6086401383408063090c19a8354805f00d41044023804207ac0d9803c802f008c00b8e8701d500b614380c8803f00d40268031005a1a1c267802f0086016c23981cd003e149c0d28ceb11da2c8c3d887b30f6a00ec09b83890f5e011c0f2808b06ca02540ac827b04b2072c2dc86bd039207b2023c02d0d0e0a9c00082bd037a0084235804704c50136016804d19d61ed43d78f35054d013601882e5034a1d4c01d8365009900c630b803080930d8c01d4043805a1a1c266804319d61ed401d87af008e05e435740478d321a6c022c36506ba0962021c2a7005a171c17083650262013201fc1a9007500de15381bd000100be0178037007b05b401cc365007500de017802d033e132c0d08d91006700ec1ae817e805b00b4019802d00760d94026835d0f02007a016c03b005a10a2017c175005e185c0f182a700020af401082bf037900be017803385ca00c61b182e0805f05d40dc81e3054e00040de82a705560af4010802f05c20d74761801e805f1c943dd871b08d601b408580608053001c120401383ca04941218ddd0361003603f83351c15000e006800318a90036017873f1a820a9c00080370026307461d8227185a0a3c632828d042e2fba001c02f0e8e080415380030042004c60e802918ba162c01e85c318c20d2c1c7800d0d0e319a006c013183a00bc001873f1a8200dc61d8af315ea0c5c0068c50805f004c60e802901763172001c013183a00a462e858b006e30ec31a82bd000231140708c690caa000c6324029802600dc0198031005e00fc014402f81c2107413b4029802600cc60e80390eaa2a34014827318c6079c3688c0318ce122c47440298066004c60e8af5179e06d41538c03008a2e04014802f17dd00e60188037187600e420e8bcf013a095c2f0829318c900e60218c62806300cc01b8013183a39745c08031007203846318585083e1cfc6a08043806e30ec5ae809f008d00e60198e5d170200dc0098c1d1876002c1398bcf00522fbc1468c2d01960a5463240338016004c01b82bd006603245e78043007201ec5c08029008f0a445f740438066004c01b80c918c20af401085c108320374031403398c20af401085c118d200cc20d80dd04e900ce15e827318c600cc0258d2f0073094c03140338b3600ca009c00b006e30ec1378271179e318c01c801318c2010c31a820d18ba0d2c0b54043802631840058021007f1994634401380160a9c1388c6304de2f3c01b8c3b002631740b585c51119004e00582a704e2318c0218c55046a30b4147801318c900e6005826f179e2e040148bef00723154005828d185a08cc1534039801609bc5e7804300720d4401f4043801609bc5e7859f1d9a00fe0da8c02807331845c0818118b900de142800a80671b44633402f84520a346164029819a03bc08e40138c6e0d7a005c2a7000300bc000806b0026002c014822f185a040402380b9094e34440198c30805300a40008013001601ac02b84a705be017c62440338da230d2005c001005e002c11782451851002e000802f184e08cc6204001801600040708043004200a40198323067a07ec625864718e500ce005800101c2010c01080290e1a0342000c04300520d2c0008043004200dc15680b3007200fc017802901023b441638021055a022c2c68b1d0ba20124019812b061d00de00084a7013200e401f80290b1a010c5768aeb1882311401b82d10ba216c468b803300ba062404640338116020416885691a2e00cc14e4037800200a42c6803900860084005802f08d22e5c08684b8800300a401c804300020d2c0058c391796027401482770572310c6228403006e3a3458e8c4a806f00dc3aa8775071a161c0da8c4d11722ffa000c029008600841568001163a00bc0218021009301241168c330c82))) (q (ReplayFast.packedGroup 6 0xcd40d883450b22174400f801904860cd40d885af087a13fc02a853e8017000c00880490015001e00180110092001c005c1250015001e19280030032004400f8331054e001c00686ed0002061c0c9853b0036009411d8ac31a320c6c286402584f6007c00a8011009200940168781038a09440148298805b070c10481cb005311cc0a74025803e0054381821903ae023c3e185230d7a05dc3f2401b89820cc4121818d03260d140d88e3f06ea014428f400d8032007c00880030662001c1538017048601043e685470a0206340c9800d06020b5400d80250c3e147c374827d0cd10096102805105de34440d381fc8037004400c80030662001c00f8243054e1f342a38193001a0b5418080410a02005c00d820500a20bbc68881a70d0209f415a401b8032007c121800306620a9c3e685470326003402084fd0a52051c16b8e3f0ea1003618581b100a21432003c2a7003e14a40108059055a170c01d8365018a32dc6588b45014e23a471f80671c820a2c0ca4003800e00340018389003600440248029015e00cc38181d70182133c2258bb8800f007c00380190a360154020400d80320034001801b00a2006419a801f002a090c01280310362012c16c804f005a356c1ad402d803e005400880490a520a54143843d019213fc2858541024a17440f08abc804b014403d80251c7600b2012c335003e090c21f835b09fe0fe41448541054a0322001c01f0032090c0018025057a00d419a8345068e00340d781ff011200e421f833f09fe3c540c58036807314a414a80e3087a11fc0b1814109fe345c78a80378326055a01ac01f004a00a428d801900820af402a4029857a008400d801100920d0410c8241034a0f24153825100521f8c79a81d9041100a60088049043223240ea802e804b0aac0248025057a0a9c01481d707e200440108463015e0ff402480bf1b0a1e1c3ea8ec08053009415e82ab003e00641218335068a0d1c03585bf0022008423180af07fa012405f86510faa1f6c3c387191b0a39440824025855600a400f8019048600440128033002a0cd40108345068e118c03581851c9e1c6c3ee801f002a00442df802108c60cd41fe82ab0a52194432785f30c2a0d6c21e8e3b050e142c3c180c880670aac008819b015e006c0194025855600440cd80af0036007c012803383de0af401082a708c6170c34385f71b823bc2014c0030022012400f812506b2066c01281ea80370044024801f0a32006c0a280748037006419c83890556004415e8021054e170c00d803b009208641ae82090f020d94128401b815e118c2fb872708210066008801f0036146426f8049054e00640008125028a052c03c8029074e0814716804280330044153801b009200cc0a58125003100ce15e82a70036007c26c8acd07122aa43418011004211a40798e611a3620143fc87eb1bd23824022803a80530a9c2e3801f000e00841a58469055a329200dc0110092007c00d87030052005400381d7043202bc15d86aa80530a9c0108011055a171403884690092006c381801f1e6e2d2434382190fae152432883890be600ec4d7802701d2075a00dc011054e01c400d8021085200a423482ad16921c5c085401b854e171c008807100561a1c21b801b08a235640e0877a8057007c00380150682040c0f7402988521a1c01085c108d2069466082550f321e7c3d184a9094a232468d8731037616ec3a140238d321abc01d87e306ba36cc104401980e202b415e80008007006400f8011009205d40928025015e000c011844b034a075a012c0150042118c0014023803e094c3ce8428803300440248175024a007c00c8243060e0864011802504820cd42a08dd501c90096008804902ea049400c801f060e08640ad81a51c0e1cdc3bc82b08047056c0d2801f060e005401482530006381c111834080330044024801f00323844010800700360fec10c401b8036007a00cc011003e00ac1fd80190042006e00a80288033004403781750092049431a80ad054d004600d80d7003e006401187cd004a008437680330a32090c008874d026e012404781a50036137404b40118046006400f802500420af43e686ed0066030c01c82e3003600dc3418689055e004417b80350cbe0c040e8803b0d9609846d38170806b030c15e801f0486199c13e826b051606c40358113166a0aa410f82588023008c34486830032007c0128021057a1f343768033018600e4171801b048600440e8828b060206c40358b35006a096201cc51904862c4456d86890d1600440e8828b06020d1a019c01b01ae2dac00f80190046006c28c8243100a1cf4042802b8076009e024835d016d009600f8635004601543e6401b803e00dc09c80330092007c01b813906b2069401187cd00360084376875302d9006e024801f006e04e41ac801b096e00f2011c01f006e04e4214802700921a1c0118219035e05540174023807210a400d804907e2009439087a30dfa00ec0e3835d04b202dc0d28022804b00e400f8037027201241ac816d034a04fa011c4730e421af425e4019854e008c01580250cbe00e400f87cd004e00dc09c804900310096015801f037a0a9c013801b006e04e4024803f0a7a14ec37680190b8e12340d78445004900fe00f80370272009c02487cd0cd6189c00c402b854e009c00d801f006e) (q (ReplayFast.packedGroup 4 0x23c3c485f30d7a1fec3694007801a000400d82a6800300340088007054e002401080190006001c005800d054e0044000801f002a001400b8243009214a423c8519028a0dd40a587930f9a1a2c15780130dda199c0c28321053209f426387810d4e072a004c01f0146053c239800e800b003400c83010b7e000c00382a7003e004400b80050012003c26786870042008c12886ed021e07a2010c011003e003400a8007054e003c239814f00760d941ae82990f0200b2007c01f002a07bc1a0802b0896053c0cd8245169d0026006801905aa0c04001800b003e004400b82430a5211e428c8053028a0dd40a587cd1cba09f40e8800f055e0024376825d1d0e028435487510551001600680190602000c003800b003e005400880170486012410c81d708960084381807700a605141ba814b1cba09f40078009000a3a1c05082cb00c9008600682a70902006e01d8365004e0d741948024801b006400d83350016000c1538001001a06140c58007003e090c294802102ae16bc41e8d16804300440108003054e0ab42e180551961006e0058003054e000400681850316008400882ad000e007c00c82430a52060c59e85c3194a345c0ab400d8042004415382ad000e000c0068183000a3274125830d047e32942da809b1911003600f80190486) (ReplayFast.packedGroup 2 0x7600041b282fd06c60c4c1ae87810259000600c801f003a000c00f800d000a000400382510dda38da003c049000208643c0802e8003000c006801f000a004400b80150016012400081d7000e14640a283750f261f343458389055e1a0c37687950cce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23551 : (runProg 6 (evenMask 217) (s23551,get4 s23551 0) p23551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h62 h64 h78 h84 h87 h95 h104 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u14 Z1529 14) 30) 62)
  have u32 := (R u62 (R u30 (R u14 Z1535 14) 30) 62)
  have u26 := (R u62 (R u30 (R u14 Z1538 14) 30) 62)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23551 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z907 u26 26),(R (R Z5601 u26 26) u29 29),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1955,(R Z7178 u16 16),Z1955,Z1955⟩,Z2770⟩,⟨⟨Z174,(R Z4741 u32 32),Z174,Z174⟩,⟨(R Z1147 u94 94),(R Z5774 u32 32),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2155,Z7401,Z2155,Z2155⟩,Z2942⟩,⟨⟨Z372,Z4996,Z372,Z372⟩,⟨(R Z1354 u94 94),Z6298,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2316 109),Z3322⟩,⟨⟨(R Z591 u16 16),(R (R Z5352 u29 29) u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6773 u16 16) u104 104),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2526 49),Z3656⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4262 u26 26) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z981 87),(R (R Z5653 u29 29) u32 32),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1990 u104 104),(R Z7303 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2819⟩,⟨⟨(R u65 Z221 65),(R (R Z4803 u22 22) u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u95 (R u87 Z1191 87) 95),Z5984,(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨(R u43 Z2218 43),Z7648,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z403 u104 104),(R (R Z5193 u22 22) u84 84),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u95 Z1399 95),Z6410,(R u95 Z1399 95),(R u95 Z1399 95)⟩,(R u45 (R u43 Z2383 43) 45),Z3433⟩,⟨⟨Z616,(R (R Z5378 u32 32) u84 84),Z616,Z616⟩,⟨Z1775,(R Z6812 u104 104),Z1775,Z1775⟩,Z2575,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4442 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1004,(R (R Z5709 u29 29) u32 32),Z1004,Z1004⟩,⟨(R Z2046 u104 104),(R Z7333 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2850⟩,⟨⟨(R Z294 u78 78),(R Z4862 u32 32),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1237 87),(R Z6170 u16 16),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2238 107),Z7763,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z488,(R (R Z5236 u26 26) u29 29),Z488,Z488⟩,⟨(R u95 Z1503 95),Z6484,(R u95 Z1503 95),(R u95 Z1503 95)⟩,(R Z2483 u104 104),Z3489⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z5453 u22 22),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1841,(R Z6885 u16 16),Z1841,Z1841⟩,(R u60 Z2645 60),Z3771⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4540 u29 29),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1077,(R Z5749 u29 29),Z1077,Z1077⟩,⟨Z2064,(R (R Z7383 u16 16) u104 104),Z2064,Z2064⟩,Z2879⟩,⟨⟨(R u87 Z340 87),(R (R Z4942 u32 32) u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1293,Z6226,Z1293,Z1293⟩,(R u107 Z2270 107),Z3239⟩,⟨⟨(R u43 Z531 43),(R Z5271 u32 32),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u95 Z1611 95),(R Z6708 u64 64),(R u95 Z1611 95),(R u95 Z1611 95)⟩,(R u113 Z2510 113),Z3547⟩,⟨⟨(R Z825 u78 78),(R Z5480 u22 22),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1883,(R (R Z7026 u64 64) u104 104),Z1883,Z1883⟩,(R u49 Z2694 49),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z930 u84 84),(R (R Z5607 u26 26) u29 29),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1964 u46 46),(R (R Z7187 u16 16) u64 64),(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R Z2781 u126 126)⟩,⟨⟨Z182,Z4783,Z182,Z182⟩,⟨(R u87 Z1178 87),(R Z5782 u32 32),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2178 u46 46),(R Z7428 u104 104),(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z2982⟩,⟨⟨(R Z378 u16 16),(R Z5005 u29 29),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1359 u94 94),Z6332,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 Z2321 109),Z3339⟩,⟨⟨Z599,(R (R (R Z5363 u29 29) u32 32) u84 84),Z599,Z599⟩,⟨Z1731,(R (R Z6778 u16 16) u64 64),Z1731,Z1731⟩,(R u49 Z2531 49),Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4276 u32 32) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R Z5658 u29 29),Z992,Z992⟩,⟨Z1994,(R Z7310 u16 16),Z1994,Z1994⟩,(R u87 Z2823 87)⟩,⟨⟨(R u65 Z239 65),(R Z4812 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1197 87),(R Z6008 u104 104),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2224 43),(R Z7675 u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u1 Z414 1),(R Z5203 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1422 60),Z6430,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 (R u107 Z2409 107) 109),Z3439⟩,⟨⟨(R u109 Z659 109),(R Z5411 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1781,(R Z6828 u64 64),Z1781,Z1781⟩,(R u49 Z2579 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4471 u29 29),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1008,(R (R Z5713 u29 29) u32 32),Z1008,Z1008⟩,⟨Z2052,(R Z7339 u16 16),Z2052,Z2052⟩,Z2859⟩,⟨⟨(R Z298 u78 78),Z4872,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1247,Z6180,Z1247,Z1247⟩,⟨Z2242,(R Z7829 u64 64),Z2242,Z2242⟩,(R u109 Z3150 109)⟩,⟨⟨Z500,(R Z5243 u26 26),Z500,Z500⟩,⟨(R u95 Z1599 95),Z6496,(R u95 Z1599 95),(R u95 Z1599 95)⟩,(R u49 Z2490 49),Z3496⟩,⟨⟨Z772,(R (R Z5458 u22 22) u29 29),Z772,Z772⟩,⟨Z1856,(R Z6918 u16 16),Z1856,Z1856⟩,Z2651,Z3816⟩⟩,⟨⟨⟨Z139,(R Z4558 u32 32),Z139,Z139⟩,⟨Z1127,(R Z5756 u32 32),Z1127,Z1127⟩,⟨Z2068,(R (R (R Z7387 u16 16) u64 64) u104 104),Z2068,Z2068⟩,(R Z2890 u104 104)⟩,⟨⟨(R u87 Z346 87),(R (R Z4956 u22 22) u32 32),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1302,(R Z6242 u16 16),Z1302,Z1302⟩,(R u107 Z2277 107),(R u95 Z3255 95)⟩,⟨⟨(R u107 Z548 107),(R (R Z5315 u22 22) u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u95 (R u87 Z1616 87) 95),Z6719,(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,(R u113 Z2514 113),Z3559⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5490 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1887,(R Z7054 u16 16),Z1887,Z1887⟩,(R u113 Z2714 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4078 u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z5611 u26 26) u32 32),Z934,Z934⟩,⟨(R Z1969 u46 46),(R Z7292 u64 64),(R Z1969 u46 46),(R Z1969 u46 46)⟩,(R Z2785 u126 126)⟩,⟨⟨(R Z190 u84 84),(R (R Z4789 u32 32) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u95 (R u87 Z1182 87) 95),Z5798,(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z2204,(R Z7482 u64 64),Z2204,Z2204⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z382,(R Z5012 u32 32),Z382,Z382⟩,⟨(R Z1385 u31 31),Z6356,(R Z1385 u31 31),(R Z1385 u31 31)⟩,(R u109 Z2325 109),Z3378⟩,⟨⟨Z607,(R (R Z5368 u29 29) u84 84),Z607,Z607⟩,⟨Z1756,(R Z6787 u104 104),Z1756,Z1756⟩,(R u113 Z2551 113),Z3683⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4356 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R Z5664 u32 32),Z996,Z996⟩,⟨Z2008,(R Z7316 u16 16),Z2008,Z2008⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z270 u22 22),(R Z4838 u29 29),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R Z6040 u16 16),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨(R u107 Z2228 107),(R Z7681 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5211 u22 22) u29 29),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1442,Z6442,Z1442,Z1442⟩,Z2435,Z3458⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R (R Z5437 u22 22) u26 26),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨(R u107 Z1815 107),Z6846,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2603 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4514 u29 29) u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5724 u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2056,(R (R Z7347 u16 16) u104 104),Z2056,Z2056⟩,(R Z2866 u64 64)⟩,⟨⟨Z318,(R Z4921 u84 84),Z318,Z318⟩,⟨(R (R Z1276 u26 26) u29 29),Z6194,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u43 Z2246 43),(R (R Z7836 u64 64) u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R Z507 u78 78),(R Z5259 u29 29),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u95 (R u87 Z1603 87) 95),(R Z6546 u104 104),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,(R u49 Z2495 49),Z3517⟩,⟨⟨Z811,(R (R Z5465 u22 22) u32 32),Z811,Z811⟩,⟨Z1862,(R Z6927 u16 16),Z1862,Z1862⟩,(R (R Z2676 u84 84) u124 124),Z3823⟩⟩,⟨⟨⟨Z160,(R Z4566 u32 32),Z160,Z160⟩,⟨Z1134,(R Z5762 u32 32),Z1134,Z1134⟩,⟨Z2102,(R (R Z7391 u16 16) u64 64),Z2102,Z2102⟩,(R u49 Z2902 49)⟩,⟨⟨Z356,(R Z4960 u22 22),Z356,Z356⟩,⟨Z1336,(R (R Z6269 u16 16) u104 104),Z1336,Z1336⟩,(R u45 Z2308 45),Z3310⟩,⟨⟨(R u107 Z558 107),(R (R Z5319 u22 22) u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u95 Z1656 95),Z6738,(R u95 Z1656 95),(R u95 Z1656 95)⟩,(R u113 Z2518 113),Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5502 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1892 45),(R Z7063 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2731,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4202 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z959 u23 23),(R Z5621 u26 26),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1986,(R Z7297 u16 16),Z1986,Z1986⟩,(R Z2810 u23 23)⟩,⟨⟨Z194,(R Z4794 u84 84),Z194,Z194⟩,⟨(R u87 Z1187 87),Z5970,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2213 43),(R Z7511 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z396,(R Z5016 u32 32),Z396,Z396⟩,⟨(R u95 Z1391 95),Z6396,(R u95 Z1391 95),(R u95 Z1391 95)⟩,(R u109 Z2356 109),Z3397⟩,⟨⟨Z612,(R (R Z5374 u32 32) u84 84),Z612,Z612⟩,⟨Z1771,Z6796,Z1771,Z1771⟩,(R u113 Z2555 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4429 u26 26) u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1000,(R Z5668 u32 32),Z1000,Z1000⟩,⟨Z2021,(R Z7320 u16 16),Z2021,Z2021⟩,Z2843⟩,⟨⟨Z285,(R Z4853 u29 29),Z285,Z285⟩,⟨(R u87 Z1229 87),Z6124,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2233 107),(R Z7754 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u14 Z460 14),(R Z5216 u22 22),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1462 u124 124),Z6456,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3464⟩,⟨⟨Z724,(R Z5446 u22 22),Z724,Z724⟩,⟨(R u107 Z1828 107),(R Z6871 u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2616 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4528 u29 29),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1070 87),(R Z5732 u29 29),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2060,(R Z7359 u16 16),Z2060,Z2060⟩,Z2871⟩,⟨⟨(R u87 Z332 87),Z4931,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1284,Z6214,Z1284,Z1284⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7842 u64 64) u104 104),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z512,(R Z5267 u29 29),Z512,Z512⟩,⟨(R u95 (R u87 Z1607 87) 95),(R Z6568 u64 64),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,(R u113 Z2506 113),Z3524⟩,⟨⟨Z821,(R (R Z5469 u22 22) u32 32),Z821,Z821⟩,⟨Z1873,(R Z6995 u104 104),Z1873,Z1873⟩,(R (R Z2680 u84 84) u124 124),Z3830⟩⟩,⟨⟨⟨Z165,(R Z4586 u32 32),Z165,Z165⟩,⟨(R Z1143 u94 94),(R Z5768 u32 32),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7395 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z363,(R (R Z4980 u26 26) u29 29),Z363,Z363⟩,⟨Z1347,(R Z6286 u16 16),Z1347,Z1347⟩,(R (R u45 Z2312 45) u46 46),(R Z3315 u124 124)⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5341 u26 26) u29 29) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1669,(R Z6764 u16 16),Z1669,Z1669⟩,Z2522,Z3639⟩,⟨⟨Z899,(R Z5593 u26 26),Z899,Z899⟩,⟨(R u109 Z1931 109),(R Z7161 u104 104),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u62 Z2751 62),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z908 u22 22) u26 26),(R (R Z5602 u26 26) u29 29),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1956,(R (R Z7182 u16 16) u104 104),Z1956,Z1956⟩,Z2773⟩,⟨⟨Z176,(R Z4769 u22 22),Z176,Z176⟩,⟨(R u87 Z1175 87),(R Z5775 u32 32),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2175,Z7406,Z2175,Z2175⟩,Z2946⟩,⟨⟨(R Z375 u16 16),(R (R Z5002 u29 29) u32 32),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1355 u94 94),Z6304,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 Z2317 109),Z3324⟩,⟨⟨Z593,(R (R Z5353 u32 32) u84 84),Z593,Z593⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6774 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2528 49),Z3660⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4270 u29 29) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z986 u84 84),(R Z5654 u29 29),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1991 u104 104),(R Z7304 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u87 Z2820 87)⟩,⟨⟨(R u65 Z225 65),(R Z4805 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u95 (R u87 Z1192 87) 95),Z5990,(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨(R u43 Z2219 43),(R Z7651 u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z404 u104 104),(R (R Z5195 u26 26) u84 84),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1410,Z6412,Z1410,Z1410⟩,(R u45 (R u43 Z2393 43) 45),Z3434⟩,⟨⟨Z617,(R (R Z5381 u32 32) u84 84),Z617,Z617⟩,⟨Z1778,Z6819,Z1778,Z1778⟩,(R u49 Z2576 49),Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4450 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,(R (R Z5710 u29 29) u32 32),Z1005,Z1005⟩,⟨(R Z2047 u104 104),(R Z7336 u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2852⟩,⟨⟨(R Z295 u78 78),(R Z4867 u32 32),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1241,(R Z6172 u16 16),Z1241,Z1241⟩,⟨(R u107 Z2239 107),(R Z7767 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z489,(R (R Z5237 u26 26) u32 32),Z489,Z489⟩,⟨(R u95 Z1504 95),Z6488,(R u95 Z1504 95),(R u95 Z1504 95)⟩,Z2484,Z3491⟩,⟨⟨Z752,(R (R (R Z5454 u22 22) u29 29) u32 32),Z752,Z752⟩,⟨Z1849,Z6889,Z1849,Z1849⟩,(R u60 Z2646 60),Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4552 u29 29),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1083 87),(R Z5753 u32 32),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2065,(R (R Z7384 u16 16) u104 104),Z2065,Z2065⟩,Z2881⟩,⟨⟨(R u87 Z342 87),(R Z4951 u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1296,(R Z6230 u64 64),Z1296,Z1296⟩,(R u107 Z2272 107),Z3242⟩,⟨⟨(R u107 Z542 107),(R Z5272 u32 32),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u95 (R u87 Z1612 87) 95),(R Z6712 u64 64),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,(R u113 Z2511 113),Z3551⟩,⟨⟨(R Z826 u78 78),(R Z5481 u22 22),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1884 u104 104),(R Z7033 u64 64),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u113 Z2708 113),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z931 u84 84),(R (R Z5608 u26 26) u32 32),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1965 u46 46),Z7255,(R Z1965 u46 46),(R Z1965 u46 46)⟩,(R Z2782 u126 126)⟩,⟨⟨Z185,(R (R Z4784 u22 22) u84 84),Z185,Z185⟩,⟨(R u95 (R u87 Z1179 87) 95),(R Z5785 u32 32),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z2201,Z7429,Z2201,Z2201⟩,Z2992⟩,⟨⟨(R Z379 u16 16),(R Z5006 u29 29),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1360,(R Z6346 u64 64),Z1360,Z1360⟩,(R u109 Z2322 109),Z3357⟩,⟨⟨Z602,(R (R Z5364 u29 29) u84 84),Z602,Z602⟩,⟨Z1742,Z6779,Z1742,Z1742⟩,(R u49 Z2532 49),Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4294 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,(R Z5659 u29 29),Z993,Z993⟩,⟨(R Z1995 u104 104),(R Z7313 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u87 Z2828 87)⟩,⟨⟨Z244,(R (R Z4827 u26 26) u29 29),Z244,Z244⟩,⟨Z1201,Z6012,Z1201,Z1201⟩,⟨(R u43 Z2225 43),(R (R Z7677 u64 64) u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u1 Z423 1),(R Z5207 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u60 Z1423 60),Z6432,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 (R u107 Z2419 107) 109),Z3451⟩,⟨⟨(R u109 Z663 109),(R (R Z5431 u22 22) u26 26),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1782,(R Z6833 u104 104),Z1782,Z1782⟩,(R u49 Z2588 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4472 u29 29),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,(R (R Z5716 u29 29) u32 32),Z1009,Z1009⟩,⟨Z2053,(R Z7340 u16 16),Z2053,Z2053⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z299 u78 78),Z4876,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1253 u84 84),Z6182,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u43 Z2243 43),(R Z7832 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z501,(R Z5247 u29 29),Z501,Z501⟩,⟨(R u95 (R u87 Z1600 87) 95),Z6516,(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,(R u49 Z2491 49),Z3498⟩,⟨⟨Z808,(R (R Z5459 u22 22) u29 29),Z808,Z808⟩,⟨Z1858,(R Z6920 u16 16),Z1858,Z1858⟩,Z2660,Z3817⟩⟩,⟨⟨⟨Z141,(R Z4560 u32 32),Z141,Z141⟩,⟨Z1128,(R Z5757 u32 32),Z1128,Z1128⟩,⟨Z2069,(R Z7388 u16 16),Z2069,Z2069⟩,(R Z2891 u104 104)⟩,⟨⟨Z348,(R Z4957 u22 22),Z348,Z348⟩,⟨Z1304,(R Z6246 u16 16),Z1304,Z1304⟩,(R u45 Z2304 45),Z3258⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5316 u22 22) u29 29) u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u95 Z1617 95),(R Z6725 u104 104),(R u95 Z1617 95),(R u95 Z1617 95)⟩,(R u113 Z2515 113),Z3575⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5493 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1888 u104 104),(R Z7056 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u113 Z2719 113),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R (R Z5612 u26 26) u32 32),Z936,Z936⟩,⟨Z1975,(R Z7293 u16 16),Z1975,Z1975⟩,(R Z2786 u126 126)⟩,⟨⟨(R Z191 u84 84),(R Z4790 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u95 (R u87 Z1183 87) 95),Z5819,(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z2205,Z7502,Z2205,Z2205⟩,(R Z2996 u124 124)⟩,⟨⟨Z384,(R Z5013 u32 32),Z384,Z384⟩,⟨(R u95 Z1387 95),Z6364,(R u95 Z1387 95),(R u95 Z1387 95)⟩,(R u109 Z2326 109),Z3388⟩,⟨⟨Z608,(R (R Z5369 u29 29) u84 84),Z608,Z608⟩,⟨Z1768,Z6788,Z1768,Z1768⟩,(R u113 Z2552 113),Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4422 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,(R Z5665 u32 32),Z997,Z997⟩,⟨Z2017,(R Z7317 u16 16),Z2017,Z2017⟩,Z2834⟩,⟨⟨Z276,(R Z4839 u32 32),Z276,Z276⟩,⟨(R (R Z1224 u22 22) u23 23),Z6050,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u107 Z2229 107),Z7682,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5212 u22 22) u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1445,(R Z6446 u64 64),Z1445,Z1445⟩,(R (R Z2456 u46 46) u64 64),Z3460⟩,⟨⟨(R u30 (R u14 Z679 14) 30),(R (R Z5443 u22 22) u29 29),(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨(R u107 Z1818 107),(R Z6863 u104 104),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2604 113),Z3759⟩⟩,⟨⟨⟨Z87,(R (R Z4516 u29 29) u32 32),Z87,Z87⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5726 u29 29),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2057,(R Z7348 u16 16),Z2057,Z2057⟩,Z2867⟩,⟨⟨(R Z321 u23 23),(R Z4922 u22 22),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1279 u26 26) u29 29),Z6196,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2247 43),(R Z7837 u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩,⟨⟨(R Z508 u78 78),(R Z5262 u29 29),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u95 Z1604 95),Z6552,(R u95 Z1604 95),(R u95 Z1604 95)⟩,(R u49 Z2496 49),Z3519⟩,⟨⟨Z812,(R (R Z5466 u22 22) u32 32),Z812,Z812⟩,⟨Z1863,(R Z6928 u16 16),Z1863,Z1863⟩,(R Z2677 u84 84),Z3825⟩⟩,⟨⟨⟨Z161,(R Z4568 u32 32),Z161,Z161⟩,⟨Z1137,(R Z5763 u32 32),Z1137,Z1137⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7392 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2916⟩,⟨⟨Z357,(R Z4961 u22 22),Z357,Z357⟩,⟨Z1337,(R (R Z6270 u16 16) u104 104),Z1337,Z1337⟩,(R u45 Z2309 45),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z559,(R (R Z5321 u22 22) u84 84),Z559,Z559⟩,⟨(R u95 Z1657 95),(R Z6742 u104 104),(R u95 Z1657 95),(R u95 Z1657 95)⟩,(R u113 Z2519 113),Z3632⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5505 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1918 109),(R (R Z7067 u16 16) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2734,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4212 u29 29),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z962 u23 23),(R Z5638 u26 26),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1987,(R Z7300 u16 16),Z1987,Z1987⟩,Z2815⟩,⟨⟨(R u1 Z195 1),(R Z4795 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u95 (R u87 Z1188 87) 95),Z5972,(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨(R u43 Z2214 43),Z7526,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z400,(R Z5017 u32 32),Z400,Z400⟩,⟨(R u95 Z1392 95),Z6402,(R u95 Z1392 95),(R u95 Z1392 95)⟩,(R u109 Z2357 109),Z3399⟩,⟨⟨Z613,(R (R Z5375 u32 32) u84 84),Z613,Z613⟩,⟨Z1772,(R Z6800 u104 104),Z1772,Z1772⟩,(R u113 Z2556 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4430 u26 26) u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1001,(R Z5671 u32 32),Z1001,Z1001⟩,⟨Z2022,(R (R Z7326 u16 16) u104 104),Z2022,Z2022⟩,Z2844⟩,⟨⟨Z286,(R Z4855 u29 29),Z286,Z286⟩,⟨(R u87 Z1230 87),Z6130,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2235 107),(R Z7755 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3105⟩,⟨⟨(R u14 Z466 14),(R Z5217 u22 22),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6468,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,Z2477,Z3465⟩,⟨⟨(R Z746 u16 16),(R Z5448 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,(R Z6872 u104 104),Z1837,Z1837⟩,(R u113 Z2617 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4530 u29 29),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1071 87),(R Z5739 u29 29),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2061,(R (R Z7361 u16 16) u64 64),Z2061,Z2061⟩,Z2873⟩,⟨⟨(R u87 Z334 87),(R (R Z4937 u22 22) u84 84),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1286,Z6216,Z1286,Z1286⟩,⟨(R u43 Z2251 43),Z7843,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u43 Z519 43),(R Z5268 u32 32),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u95 Z1608 95),(R Z6653 u104 104),(R u95 Z1608 95),(R u95 Z1608 95)⟩,(R u113 Z2507 113),Z3525⟩,⟨⟨Z822,(R (R Z5472 u22 22) u32 32),Z822,Z822⟩,⟨Z1877,(R Z7016 u104 104),Z1877,Z1877⟩,(R u49 Z2682 49),Z3831⟩⟩,⟨⟨⟨Z166,(R Z4588 u32 32),Z166,Z166⟩,⟨Z1144,(R Z5769 u32 32),Z1144,Z1144⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7396 u16 16) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2930 113)⟩,⟨⟨Z365,(R (R Z4981 u26 26) u32 32),Z365,Z365⟩,⟨Z1348,(R (R Z6289 u16 16) u64 64),Z1348,Z1348⟩,(R u109 Z2313 109),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5342 u26 26) u32 32) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1670,(R Z6765 u16 16),Z1670,Z1670⟩,(R u49 Z2523 49),Z3652⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5597 u26 26),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1939,(R (R Z7162 u64 64) u104 104),Z1939,Z1939⟩,(R Z2757 u22 22),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R (R Z5603 u26 26) u29 29),Z926,Z926⟩,⟨Z1959,(R Z7183 u16 16),Z1959,Z1959⟩,Z2776⟩,⟨⟨Z178,(R Z4773 u29 29),Z178,Z178⟩,⟨(R u95 (R u87 Z1176 87) 95),(R Z5778 u32 32),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨(R Z2176 u46 46),(R Z7410 u64 64),(R Z2176 u46 46),(R Z2176 u46 46)⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z376,(R Z5003 u29 29),Z376,Z376⟩,⟨(R Z1356 u94 94),Z6312,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u109 Z2319 109),Z3328⟩,⟨⟨Z596,(R Z5358 u84 84),Z596,Z596⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6775 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2529 49),Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4272 u29 29) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,(R Z5655 u29 29),Z990,Z990⟩,⟨(R Z1992 u104 104),(R (R Z7306 u16 16) u64 64),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2821⟩,⟨⟨(R u65 Z226 65),(R Z4807 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1193 87),Z5992,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2222 43),(R Z7673 u104 104),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z405 u104 104),(R (R Z5197 u29 29) u84 84),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1413,Z6422,Z1413,Z1413⟩,(R u45 (R u43 Z2394 43) 45),Z3436⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z5382 u84 84),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1779,(R Z6823 u104 104),Z1779,Z1779⟩,(R u49 Z2577 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4466 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,(R (R Z5711 u29 29) u32 32),Z1006,Z1006⟩,⟨Z2050,(R (R Z7337 u16 16) u104 104),Z2050,Z2050⟩,Z2853⟩,⟨⟨Z296,Z4868,Z296,Z296⟩,⟨Z1242,Z6174,Z1242,Z1242⟩,⟨(R u107 Z2240 107),(R Z7821 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z495,(R Z5239 u26 26),Z495,Z495⟩,⟨(R u95 Z1505 95),(R Z6490 u64 64),(R u95 Z1505 95),(R u95 Z1505 95)⟩,(R Z2485 u104 104),Z3493⟩,⟨⟨(R u95 Z753 95),(R (R Z5455 u22 22) u29 29),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨Z1850,Z6891,Z1850,Z1850⟩,Z2647,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4554 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,(R Z5754 u32 32),Z1093,Z1093⟩,⟨Z2066,(R (R Z7385 u16 16) u104 104),Z2066,Z2066⟩,Z2884⟩,⟨⟨(R u87 Z343 87),(R Z4954 u22 22),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1299,(R Z6238 u16 16),Z1299,Z1299⟩,(R u107 Z2273 107),(R u95 Z3244 95)⟩,⟨⟨(R u107 Z545 107),(R Z5273 u32 32),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u95 (R u87 Z1613 87) 95),Z6713,(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,(R u113 Z2512 113),Z3553⟩,⟨⟨(R Z827 u78 78),(R Z5484 u22 22),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1885 u104 104),(R Z7036 u64 64),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u113 Z2712 113),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4008 u29 29),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z932 u84 84),(R (R Z5609 u26 26) u32 32),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1967 u46 46),(R (R Z7282 u64 64) u104 104),(R Z1967 u46 46),(R Z1967 u46 46)⟩,Z2783⟩,⟨⟨(R Z188 u84 84),(R Z4787 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u87 Z1180 87),Z5789,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2202,(R Z7433 u64 64),Z2202,Z2202⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z380,(R Z5008 u29 29),Z380,Z380⟩,⟨Z1362,(R Z6348 u64 64),Z1362,Z1362⟩,(R u109 Z2323 109),Z3373⟩,⟨⟨Z603,(R (R Z5365 u29 29) u84 84),Z603,Z603⟩,⟨Z1754,Z6781,Z1754,Z1754⟩,(R u113 Z2549 113),Z3680⟩⟩,⟨⟨⟨Z35,(R (R Z4328 u22 22) u29 29),Z35,Z35⟩,⟨Z994,(R Z5662 u29 29),Z994,Z994⟩,⟨Z1996,(R (R Z7314 u16 16) u104 104),Z1996,Z1996⟩,(R u87 Z2831 87)⟩,⟨⟨Z247,(R (R Z4828 u26 26) u32 32),Z247,Z247⟩,⟨Z1220,(R Z6028 u64 64),Z1220,Z1220⟩,⟨(R u107 Z2226 107),Z7678,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5209 u22 22) u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1433 60),Z6434,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 (R u107 Z2420 107) 109),Z3452⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5432 u22 22) u26 26) u29 29),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1784,(R Z6842 u104 104),Z1784,Z1784⟩,(R u49 Z2591 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4474 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R Z5719 u29 29),Z1042,Z1042⟩,⟨Z2054,(R Z7341 u16 16),Z2054,Z2054⟩,(R Z2864 u64 64)⟩,⟨⟨Z300,Z4879,Z300,Z300⟩,⟨Z1254,Z6188,Z1254,Z1254⟩,⟨(R u43 Z2244 43),(R Z7833 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3153 u126 126)⟩,⟨⟨Z505,(R Z5248 u32 32),Z505,Z505⟩,⟨(R u95 Z1601 95),Z6544,(R u95 Z1601 95),(R u95 Z1601 95)⟩,(R u49 Z2492 49),Z3500⟩,⟨⟨Z809,(R (R Z5460 u22 22) u29 29),Z809,Z809⟩,⟨Z1859,(R Z6922 u16 16),Z1859,Z1859⟩,Z2666,Z3818⟩⟩,⟨⟨⟨Z158,(R Z4561 u32 32),Z158,Z158⟩,⟨Z1131,(R Z5760 u32 32),Z1131,Z1131⟩,⟨Z2074,(R Z7389 u16 16),Z2074,Z2074⟩,(R Z2892 u104 104)⟩,⟨⟨Z353,(R Z4958 u22 22),Z353,Z353⟩,⟨Z1306,(R Z6248 u16 16),Z1306,Z1306⟩,(R u45 Z2306 45),Z3298⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5317 u22 22) u32 32) u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u95 (R u87 Z1618 87) 95),(R Z6732 u16 16),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,(R u113 Z2516 113),Z3578⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5494 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1889 u104 104),(R Z7058 u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u113 Z2720 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4082 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z957 u23 23),(R (R Z5613 u26 26) u32 32),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1976,(R Z7294 u16 16),Z1976,Z1976⟩,Z2787⟩,⟨⟨(R Z192 u84 84),(R Z4791 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u87 Z1184 87),Z5903,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2206,(R Z7506 u104 104),Z2206,Z2206⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z390,(R Z5014 u32 32),Z390,Z390⟩,⟨Z1388,Z6376,Z1388,Z1388⟩,(R u109 Z2327 109),Z3392⟩,⟨⟨Z610,(R (R Z5372 u29 29) u84 84),Z610,Z610⟩,⟨Z1769,(R Z6792 u64 64),Z1769,Z1769⟩,(R u113 Z2553 113),Z3686⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4425 u26 26) u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z998,(R Z5666 u32 32),Z998,Z998⟩,⟨Z2018,(R Z7318 u16 16),Z2018,Z2018⟩,Z2840⟩,⟨⟨Z277,(R (R Z4849 u29 29) u32 32),Z277,Z277⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),Z6102,(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨(R u107 Z2230 107),(R Z7686 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u60 Z3076 60)⟩,⟨⟨Z455,(R Z5213 u22 22),Z455,Z455⟩,⟨Z1451,Z6452,Z1451,Z1451⟩,(R (R Z2457 u16 16) u46 46),Z3462⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z5444 u22 22) u32 32),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u107 Z1819 107),(R Z6869 u104 104),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2605 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4520 u29 29),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z5728 u29 29),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2058,(R (R Z7356 u16 16) u104 104),Z2058,Z2058⟩,Z2868⟩,⟨⟨(R u87 Z329 87),(R Z4926 u29 29),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1281,Z6206,Z1281,Z1281⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7839 u64 64) u104 104),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3211⟩,⟨⟨(R Z510 u78 78),(R Z5263 u29 29),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u95 Z1605 95),Z6560,(R u95 Z1605 95),(R u95 Z1605 95)⟩,(R u49 Z2499 49),Z3521⟩,⟨⟨Z813,(R (R Z5467 u22 22) u32 32),Z813,Z813⟩,⟨Z1866,(R (R Z6931 u16 16) u64 64),Z1866,Z1866⟩,(R (R Z2678 u84 84) u124 124),Z3827⟩⟩,⟨⟨⟨Z162,(R Z4572 u32 32),Z162,Z162⟩,⟨Z1140,(R Z5764 u32 32),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7393 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z359,(R Z4962 u22 22),Z359,Z359⟩,⟨Z1341,(R (R Z6272 u16 16) u104 104),Z1341,Z1341⟩,(R u45 Z2310 45),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z565,(R (R Z5322 u22 22) u84 84),Z565,Z565⟩,⟨(R u95 Z1658 95),(R Z6747 u64 64),(R u95 Z1658 95),(R u95 Z1658 95)⟩,(R u113 Z2520 113),Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5587 u26 26) u29 29),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1924 109),(R Z7112 u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u62 Z2742 62),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4214 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z979 87),(R Z5639 u26 26),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1988,(R (R Z7301 u16 16) u104 104),Z1988,Z1988⟩,(R u87 Z2817 87)⟩,⟨⟨(R u1 Z200 1),(R Z4801 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u95 (R u87 Z1189 87) 95),Z5976,(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨(R u43 Z2216 43),(R Z7646 u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z401 u104 104),(R Z5020 u32 32),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u95 Z1393 95),Z6404,(R u95 Z1393 95),(R u95 Z1393 95)⟩,(R u109 Z2360 109),Z3417⟩,⟨⟨Z614,(R (R Z5376 u32 32) u84 84),Z614,Z614⟩,⟨Z1773,Z6801,Z1773,Z1773⟩,(R u113 Z2557 113),Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4432 u26 26) u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1002,Z5701,Z1002,Z1002⟩,⟨(R Z2043 u104 104),(R Z7327 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2846⟩,⟨⟨Z289,(R Z4858 u29 29),Z289,Z289⟩,⟨(R u87 Z1231 87),Z6132,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2236 107),(R Z7756 u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u14 Z472 14),(R Z5218 u22 22),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6470 u104 104),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,Z2480,Z3467⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5449 u22 22),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1838,(R (R Z6873 u64 64) u104 104),Z1838,Z1838⟩,Z2626,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4532 u29 29),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1072 87),(R Z5742 u29 29),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2062,(R (R Z7377 u16 16) u104 104),Z2062,Z2062⟩,Z2875⟩,⟨⟨Z335,(R Z4940 u84 84),Z335,Z335⟩,⟨Z1287,Z6218,Z1287,Z1287⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7847 u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R u43 Z521 43),(R Z5269 u32 32),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u95 (R u87 Z1609 87) 95),Z6680,(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,(R u113 Z2508 113),Z3545⟩,⟨⟨Z823,(R Z5475 u22 22),Z823,Z823⟩,⟨Z1878,(R Z7021 u64 64),Z1878,Z1878⟩,(R u49 Z2688 49),Z3832⟩⟩,⟨⟨⟨Z167,(R Z4736 u22 22),Z167,Z167⟩,⟨(R Z1145 u94 94),(R Z5770 u32 32),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7397 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z366,(R Z4991 u29 29),Z366,Z366⟩,⟨Z1349,(R (R Z6292 u16 16) u64 64),Z1349,Z1349⟩,(R u109 Z2314 109),Z3318⟩,⟨⟨(R Z588 u16 16),(R (R Z5343 u26 26) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1677 u94 94),(R Z6767 u16 16),(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u49 Z2524 49),Z3653⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R (R Z5598 u26 26) u29 29) u32 32),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1943,(R Z7174 u16 16),Z1943,Z1943⟩,Z2763,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z927,(R (R Z5604 u26 26) u29 29),Z927,Z927⟩,⟨Z1962,(R Z7184 u16 16),Z1962,Z1962⟩,Z2779⟩,⟨⟨Z180,(R Z4774 u32 32),Z180,Z180⟩,⟨(R u87 Z1177 87),(R Z5779 u32 32),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2177 u46 46),Z7424,(R Z2177 u46 46),(R Z2177 u46 46)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R Z377 u16 16),(R Z5004 u29 29),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1358 u94 94),Z6330,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 Z2320 109),Z3337⟩,⟨⟨Z597,(R Z5362 u84 84),Z597,Z597⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6777 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2530 49),Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4274 u32 32) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z991,(R Z5657 u29 29),Z991,Z991⟩,⟨(R Z1993 u104 104),(R Z7308 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u87 Z2822 87)⟩,⟨⟨(R u65 Z227 65),(R Z4809 u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u95 (R u87 Z1194 87) 95),(R Z6006 u104 104),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨(R u43 Z2223 43),(R Z7674 u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z406,(R (R Z5198 u32 32) u84 84),Z406,Z406⟩,⟨Z1421,(R Z6426 u104 104),Z1421,Z1421⟩,(R u45 (R u43 Z2395 43) 45),Z3437⟩,⟨⟨(R u109 Z657 109),(R Z5404 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1780,Z6824,Z1780,Z1780⟩,(R u49 Z2578 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4469 u29 29),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1007,(R (R Z5712 u29 29) u32 32),Z1007,Z1007⟩,⟨Z2051,(R Z7338 u16 16),Z2051,Z2051⟩,Z2856⟩,⟨⟨(R Z297 u78 78),Z4869,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1243,Z6178,Z1243,Z1243⟩,⟨(R u107 Z2241 107),(R (R Z7822 u64 64) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z499,(R Z5240 u26 26),Z499,Z499⟩,⟨(R Z1517 u94 94),(R Z6492 u64 64),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R Z2486 u104 104),Z3495⟩,⟨⟨(R u95 Z758 95),(R (R Z5456 u22 22) u29 29),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨Z1853,(R Z6895 u104 104),Z1853,Z1853⟩,(R u60 Z2648 60),Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4556 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1125,(R Z5755 u32 32),Z1125,Z1125⟩,⟨Z2067,(R (R Z7386 u16 16) u104 104),Z2067,Z2067⟩,(R Z2889 u104 104)⟩,⟨⟨(R u87 Z345 87),(R (R Z4955 u22 22) u29 29),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1301,(R Z6240 u16 16),Z1301,Z1301⟩,(R u107 Z2275 107),(R u95 Z3246 95)⟩,⟨⟨(R u107 Z547 107),(R Z5276 u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u95 (R u87 Z1615 87) 95),(R Z6715 u16 16),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,(R u113 Z2513 113),Z3557⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5487 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1886 u104 104),(R Z7053 u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u113 Z2713 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4012 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R (R Z5610 u26 26) u32 32),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1968 u46 46),(R Z7289 u64 64),(R Z1968 u46 46),(R Z1968 u46 46)⟩,(R Z2784 u126 126)⟩,⟨⟨Z189,(R (R Z4788 u29 29) u84 84),Z189,Z189⟩,⟨(R u87 Z1181 87),Z5792,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2203,Z7448,Z2203,Z2203⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z381,(R Z5011 u29 29),Z381,Z381⟩,⟨(R Z1383 u31 31),Z6350,(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u109 Z2324 109),Z3375⟩,⟨⟨Z605,(R (R Z5367 u29 29) u84 84),Z605,Z605⟩,⟨Z1755,Z6783,Z1755,Z1755⟩,(R u113 Z2550 113),Z3682⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4340 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z995,(R Z5663 u32 32),Z995,Z995⟩,⟨Z2006,(R Z7315 u16 16),Z2006,Z2006⟩,(R u87 Z2832 87)⟩,⟨⟨(R u14 Z262 14),(R Z4830 u26 26),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R Z6038 u16 16),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨(R u107 Z2227 107),Z7679,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z5210 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1440,Z6438,Z1440,Z1440⟩,(R u109 (R u107 Z2421 107) 109),Z3454⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5433 u22 22) u26 26) u32 32),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u43 Z1789 43),Z6843,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2602 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4476 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5721 u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2055,(R (R Z7342 u16 16) u64 64),Z2055,Z2055⟩,(R Z2865 u64 64)⟩,⟨⟨Z309,Z4885,Z309,Z309⟩,⟨(R (R Z1275 u26 26) u29 29),Z6190,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7834 u104 104),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨(R Z506 u78 78),(R (R Z5258 u29 29) u32 32),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u95 Z1602 95),(R Z6545 u104 104),(R u95 Z1602 95),(R u95 Z1602 95)⟩,(R u49 Z2493 49),Z3501⟩,⟨⟨Z810,(R (R Z5464 u22 22) u32 32),Z810,Z810⟩,⟨Z1861,(R (R Z6926 u16 16) u104 104),Z1861,Z1861⟩,(R Z2675 u124 124),Z3821⟩⟩,⟨⟨⟨Z159,(R Z4564 u32 32),Z159,Z159⟩,⟨Z1133,(R Z5761 u32 32),Z1133,Z1133⟩,⟨Z2075,(R Z7390 u16 16),Z2075,Z2075⟩,Z2893⟩,⟨⟨Z354,(R Z4959 u22 22),Z354,Z354⟩,⟨Z1335,(R Z6256 u16 16),Z1335,Z1335⟩,(R u45 Z2307 45),Z3300⟩,⟨⟨(R u107 Z556 107),(R (R Z5318 u22 22) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u95 Z1621 95),Z6736,(R u95 Z1621 95),(R u95 Z1621 95)⟩,(R u113 Z2517 113),Z3613⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5498 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1890,(R (R Z7062 u16 16) u104 104),Z1890,Z1890⟩,(R u113 Z2726 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4084 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z958 u23 23),(R (R Z5616 u26 26) u32 32),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1979,(R Z7295 u16 16),Z1979,Z1979⟩,Z2795⟩,⟨⟨(R Z193 u84 84),(R Z4792 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u95 (R u87 Z1185 87) 95),Z5962,(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨(R u43 Z2212 43),Z7507,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2999⟩,⟨⟨Z393,(R Z5015 u32 32),Z393,Z393⟩,⟨Z1389,Z6384,Z1389,Z1389⟩,(R u109 Z2328 109),Z3394⟩,⟨⟨Z611,(R (R Z5373 u32 32) u84 84),Z611,Z611⟩,⟨Z1770,Z6794,Z1770,Z1770⟩,(R u113 Z2554 113),Z3694⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4427 u26 26) u29 29),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,(R Z5667 u32 32),Z999,Z999⟩,⟨Z2020,(R (R Z7319 u16 16) u64 64),Z2020,Z2020⟩,Z2841⟩,⟨⟨Z283,(R Z4850 u29 29),Z283,Z283⟩,⟨(R (R Z1227 u22 22) u32 32),Z6118,(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u107 Z2232 107),(R Z7687 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z459,(R Z5214 u22 22),Z459,Z459⟩,⟨(R (R Z1461 u84 84) u124 124),Z6454,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3463⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R Z5445 u22 22),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨(R u107 Z1827 107),(R Z6870 u104 104),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2614 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4524 u29 29),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5731 u29 29),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2059,(R Z7357 u16 16),Z2059,Z2059⟩,Z2870⟩,⟨⟨Z330,(R Z4927 u32 32),Z330,Z330⟩,⟨Z1283,(R Z6210 u104 104),Z1283,Z1283⟩,⟨(R u43 Z2249 43),(R (R Z7841 u64 64) u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z511 u78 78),(R Z5264 u29 29),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u95 (R u87 Z1606 87) 95),Z6564,(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,(R u49 Z2505 49),Z3522⟩,⟨⟨Z820,(R (R Z5468 u22 22) u32 32),Z820,Z820⟩,⟨Z1867,(R Z6976 u104 104),Z1867,Z1867⟩,(R (R Z2679 u84 84) u124 124),Z3828⟩⟩,⟨⟨⟨Z164,(R Z4576 u32 32),Z164,Z164⟩,⟨(R Z1142 u94 94),(R Z5767 u32 32),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7394 u16 16) u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨Z360,(R Z4965 u22 22),Z360,Z360⟩,⟨Z1342,(R Z6276 u16 16),Z1342,Z1342⟩,(R u45 Z2311 45),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z579,(R (R Z5326 u22 22) u84 84),Z579,Z579⟩,⟨(R u95 Z1661 95),(R Z6758 u104 104),(R u95 Z1661 95),(R u95 Z1661 95)⟩,(R u113 Z2521 113),Z3637⟩,⟨⟨Z883,(R (R Z5588 u26 26) u32 32),Z883,Z883⟩,⟨(R u109 Z1925 109),(R Z7131 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u62 Z2748 62),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4216 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z980 87),(R Z5642 u26 26),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1989,(R Z7302 u16 16),Z1989,Z1989⟩,Z2818⟩,⟨⟨(R u1 Z206 1),(R (R Z4802 u22 22) u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1190 87),Z5978,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2217 43),Z7647,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z402 u104 104),Z5046,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u95 Z1397 95),Z6406,(R u95 Z1397 95),(R u95 Z1397 95)⟩,(R (R Z2381 u78 78) u126 126),Z3432⟩,⟨⟨Z615,(R (R Z5377 u32 32) u84 84),Z615,Z615⟩,⟨Z1774,(R Z6805 u64 64),Z1774,Z1774⟩,(R u113 Z2558 113),Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4438 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1003,(R (R Z5708 u29 29) u32 32),Z1003,Z1003⟩,⟨(R Z2044 u104 104),(R Z7332 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2847⟩,⟨⟨Z292,(R Z4859 u32 32),Z292,Z292⟩,⟨(R u87 Z1236 87),Z6152,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2237 107),(R Z7762 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z483 u26 26),(R Z5221 u22 22),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6476,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R Z2482 u104 104),Z3488⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5450 u22 22),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1840,(R Z6877 u64 64),Z1840,Z1840⟩,Z2628,Z3769⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4536 u29 29),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,(R Z5746 u29 29),Z1076,Z1076⟩,⟨Z2063,(R Z7379 u16 16),Z2063,Z2063⟩,Z2877⟩,⟨⟨(R u87 Z336 87),(R (R Z4941 u29 29) u84 84),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1290,Z6222,Z1290,Z1290⟩,⟨(R u107 Z2269 107),(R Z7851 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3237 u31 31)⟩,⟨⟨(R u43 Z522 43),(R Z5270 u32 32),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u95 Z1610 95),(R Z6700 u64 64),(R u95 Z1610 95),(R u95 Z1610 95)⟩,(R u113 Z2509 113),Z3546⟩,⟨⟨(R Z824 u78 78),(R Z5477 u22 22),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1879,(R Z7023 u104 104),Z1879,Z1879⟩,(R u49 Z2693 49),Z3835⟩⟩,⟨⟨⟨Z172,(R Z4740 u29 29),Z172,Z172⟩,⟨(R Z1146 u94 94),(R Z5773 u32 32),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7399,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z369,(R Z4992 u32 32),Z369,Z369⟩,⟨Z1353,Z6296,Z1353,Z1353⟩,(R u109 Z2315 109),Z3321⟩,⟨⟨(R Z590 u16 16),(R (R Z5348 u26 26) u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6769 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2525 49),Z3654⟩,⟨⟨(R Z906 u22 22),(R (R Z5599 u26 26) u29 29),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1949,(R Z7176 u16 16),Z1949,Z1949⟩,Z2764,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23551 ok23551)
