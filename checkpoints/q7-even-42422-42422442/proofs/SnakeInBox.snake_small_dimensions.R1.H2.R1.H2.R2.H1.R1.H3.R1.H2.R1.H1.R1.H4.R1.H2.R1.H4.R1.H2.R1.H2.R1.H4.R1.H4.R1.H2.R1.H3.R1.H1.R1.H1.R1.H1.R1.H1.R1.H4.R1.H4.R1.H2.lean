import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s35976 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 97868346441776) (lf 57349)) (node (lf 8191075032088930599054) (lf 1080971125838446656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560226109437932765320) (lf 9371873817837565493278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 882808890184990728) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605869320014209030) (lf 3391829) (lf 130857722298476) (lf 79791760605869320014209030)) (node (lf 128104984289447) (lf 105562780467216) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027448465) (lf 139652204838996) (lf 14027448465) (lf 14027448465)) (node (lf 16175177957) (lf 114358605185036) (lf 16175177957) (lf 16175177957))) (node (node (lf 927828394321764486) (lf 3506559) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098981675118133396) (lf 109961363914776) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8120901717) (lf 9372026976508780085344) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 747687708834709540) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 10603749406) (lf 14295408773) (lf 14295408773)) (node (lf 106115691421873) (lf 16912449564) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 130856045215854) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 16375873652) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 8560226095687728234544) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 1080987068958376032) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15906513093) (lf 105564391079976) (lf 15906513093) (lf 15906513093)) (node (lf 108807751456828358694338600) (lf 720657313635139596) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315267627) (lf 8265042144118633463824) (lf 7315267627) (lf 7315267627)) (node (lf 132506252353681) (lf 9298059838636526469184) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452495) (lf 1044923084010487822) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10035389090457605750792) (lf 1080943082922598416) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3825541145) (lf 7600959361861928157208) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 14966423564) (lf 14564270233) (lf 14564270233)) (node (lf 16443662549) (lf 1044926383753330726) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 1144003926154002462) (lf 1253401) (lf 1253401)) (node (lf 55531042054213) (lf 954876376337989660) (lf 55531042054213) (lf 55531042054213)) (node (lf 942115) (lf 5239505895649074839560) (lf 942115) (lf 942115)) (node (lf 1139548161054572732) (lf 96768029491236) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 13959299128) (lf 11074117765)) (node (lf 1026913085091496068) (lf 83572547584016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 61028331806735) (lf 9298059825442386935848) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789159081) (lf 6567779557548658819084) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 35737416572945) (lf 711652306021744664) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007206549) (lf 9371954901322555981888) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722499121) (lf 12617629710) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844559501) (lf 900827138058944536) (lf 114910844559501) (lf 114910844559501)) (node (lf 16845889715) (lf 9150593950447406153752) (lf 16845889715) (lf 16845889715)) (node (lf 1810587) (lf 1826976) (lf 1810587) (lf 1810587)) (node (lf 1040503) (lf 103365905481776) (lf 1040503) (lf 1040503))) (node (node (lf 972861642219094152) (lf 13826023502) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6912811079) (lf 1144050653250650140) (lf 6912811079) (lf 6912811079)) (node (lf 1876069) (lf 801728703729385480) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 130852890460196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 1071986466303623276) (lf 11208351879)) (node (lf 57728185999399) (lf 1134986279256293392) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712209) (lf 116561655005256) (lf 1712209) (lf 1712209)) (node (lf 16846282987) (lf 8707655913298387664908) (lf 16846282987) (lf 16846282987))) (node (node (lf 43431850270727) (lf 3449251) (lf 43431850270727) (lf 43431850270727)) (node (lf 1466515) (lf 7600770210677578252312) (lf 1466515) (lf 1466515)) (node (lf 1827033) (lf 8855392031758801862734) (lf 1827033) (lf 1827033)) (node (lf 132506789224625) (lf 10738630676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 109964249595932) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 11274616860) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 116011094638640) (lf 6241820701) (lf 6241820701)) (node (lf 136905708437736) (lf 114361827065936) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10478164980977407000588) (lf 16912769148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745221) (lf 136350046027806) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 6494001586253917896712) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 846773498377797674) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 855787295105073200) (lf 1204357)) (node (lf 8191210140077751713934) (lf 1144021520621748288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663051) (lf 9298113863140357341214) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 12617580552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001325703) (lf 3359063) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289417) (lf 123154966773776) (lf 128104984289417) (lf 128104984289417)) (node (lf 132506252353743) (lf 139653010145376) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 134149814779916) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 878285499884830736) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825623063) (lf 131951596797976) (lf 3825623063) (lf 3825623063)) (node (lf 6510288921) (lf 9298276037806919712880) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867109) (lf 103365100175396) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2080579607) (lf 864777994370547742) (lf 2080579607) (lf 2080579607)) (node (lf 106115624304816) (lf 954868679756480540) (lf 106115624304816) (lf 106115624304816)) (node (lf 1585320401457348688) (lf 1827004) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2072701) (lf 8560036937906308562980) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 8707908134668730171440) (lf 2483101701)) (node (lf 303139) (lf 1144037463741677664) (lf 303139) (lf 303139)) (node (lf 15906513037) (lf 123156577386536) (lf 15906513037) (lf 15906513037)) (node (lf 132506789404873) (lf 747685508469276684) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767399556) (lf 3195235) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288637453) (lf 9371846788543219826704) (lf 3288637453) (lf 3288637453)) (node (lf 679955) (lf 8855365002464456196160) (lf 679955) (lf 679955)) (node (lf 1144046262788374734) (lf 10738581518) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 97316511015053) (lf 1134986279256350736) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524816023577) (lf 9150485864056349065240) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007709) (lf 14966439950) (lf 1007709) (lf 1007709)) (node (lf 136905641205973) (lf 792727003643379754) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560988180) (lf 900827139132686376) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681115941660810297348) (lf 1135020364117164060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 7231754255613330292744) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 1044925280483213348) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 12752224318) (lf 13221798021)) (node (lf 126455112851618) (lf 8855121781696298680336) (lf 126455112851618) (lf 126455112851618)) (node (lf 100949364644900102929465358) (lf 8855446054063609479208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855486620552901755048) (lf 8707601870102859120652) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 15944059559947) (lf 3457393) (lf 15944059559947) (lf 15944059559947)) (node (lf 11216124835161333628944) (lf 900803493189877784) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9003002018649834406036) (lf 9298276011418640646208) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510795824) (lf 130851414065166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114910844690577) (lf 1080947480969371672) (lf 114910844690577) (lf 114910844690577)) (node (lf 16845791403) (lf 9298239960631389061144) (lf 16845791403) (lf 16845791403)) (node (lf 1728715) (lf 116011094540324) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 11812470832) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080612379) (lf 14228676692) (lf 2080612379) (lf 2080612379)) (node (lf 15503794375) (lf 7379454321087469649950) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 1044923083607834632) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 8560081975002093977638) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 16376103028) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 8855148803294062952464) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192783) (lf 138551887888456) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 8707664920497642422284) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593097067841052678) (lf 3187075) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16443220147) (lf 9150296712871999160344) (lf 16443220147) (lf 16443220147)) (node (lf 1728711) (lf 9372026966613175435342) (lf 1728711) (lf 1728711)) (node (lf 1085498367919390896) (lf 846773496901402644) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46731190542357) (lf 116561319460892) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575583) (lf 954855485616750620) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 116011094655026) (lf 16980386013) (lf 16980386013)) (node (lf 136905574121688) (lf 1540256) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1302559) (lf 17046986878) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877828) (lf 7600923336363444011038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 8781397851398063046664) (lf 15369543845) (lf 15369543845)) (node (lf 3293455) (lf 8707664936990316838954) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1062952877964492848) (lf 1204359)) (node (lf 106113677910161) (lf 1135017070347386952) (lf 106113677910161) (lf 106113677910161)) (node (lf 1663115) (lf 9298167906335885885470) (lf 1663115) (lf 1663115)) (node (lf 62129454227529) (lf 127552476479496) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 110510650499205) (lf 3490135) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044928033423917192) (lf 139647641436176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16174948553) (lf 138555109113976) (lf 16174948553) (lf 16174948553)) (node (lf 13503584177088541573222) (lf 81373390077966) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 44533509398543) (lf 9664225296) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228276263) (lf 7379562404179991855128) (lf 4228276263) (lf 4228276263)) (node (lf 15101272277) (lf 855758701561626632) (lf 15101272277) (lf 15101272277)) (node (lf 13724936103172250681444) (lf 1098968479770247204) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 253975) (lf 954852741804097566) (lf 253975) (lf 253975)) (node (lf 106115489988768) (lf 1144019866924613660) (lf 106115489988768) (lf 106115489988768)) (node (lf 1013431976714764496) (lf 13959323728) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1711436586065756252) (lf 6567806592340562624548) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 129754184122416) (lf 2483200005)) (node (lf 1351843) (lf 1135039060579942512) (lf 1351843) (lf 1351843)) (node (lf 15906611341) (lf 139649252048936) (lf 15906611341) (lf 15906611341)) (node (lf 128108608430249) (lf 87970325921804) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885804043) (lf 3178857) (lf 2885804043) (lf 2885804043)) (node (lf 1351106279309082636) (lf 9298167898639304491024) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 1728659) (lf 8265096213702441074752) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 846773496498749454) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97317584773263) (lf 734173610880778264) (lf 97317584773263) (lf 97317584773263)) (node (lf 12819341467) (lf 8855364980474223640600) (lf 12819341467) (lf 12819341467)) (node (lf 679963) (lf 14161510560) (lf 679963) (lf 679963)) (node (lf 16980549845) (lf 882798996190953514) (lf 16980549845) (lf 16980549845))) (node (node (lf 88520954929301) (lf 1144021519011135528) (lf 88520954929301) (lf 88520954929301)) (node (lf 13490495621) (lf 1117009263874179100) (lf 13490495621) (lf 13490495621)) (node (lf 1892547) (lf 846754804398145544) (lf 1892547) (lf 1892547)) (node (lf 14093884494345342271550) (lf 936852087592583204) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 13154877508) (lf 2617319431)) (node (lf 26940786663461) (lf 711647907975233552) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967695) (lf 109964048269376) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976939) (lf 6494019602851450667020) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887580933094851559428) (lf 3178869) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 132504104607889) (lf 1080947480969052184) (lf 132504104607889) (lf 132504104607889)) (node (lf 974937) (lf 8855392028460266979400) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 792721505279934484) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7674638256168252850312) (lf 89620801110044) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126004373065121946) (lf 10603446300) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1663131) (lf 14161313828) (lf 1663131) (lf 1663131)) (node (lf 66528440295481) (lf 936846589766008882) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2080595979) (lf 15033983072) (lf 2080595979) (lf 2080595979)) (node (lf 8486430125394151096454) (lf 9297915704756752678942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 6125057697579801018376) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 11140530214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3539273) (lf 127557308317776) (lf 22541666230281)) (node (lf 31339370061833) (lf 92368640737296) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750363153) (lf 131955220676686) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389501035) (lf 882808890453426188) (lf 8389501035) (lf 8389501035))) (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (node (lf 12684927125) (lf 7084306412609045069848) (lf 12684927125) (lf 12684927125)) (node (lf 1826967) (lf 9150666041026793046100) (lf 1826967) (lf 1826967)) (node (lf 7852679219) (lf 12617678868) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981044251920580612) (lf 136352529055772) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139650863194270) (lf 1144006672784883740) (lf 139650863194270) (lf 139650863194270)) (node (lf 794719) (lf 127557509644344) (lf 794719) (lf 794719)) (node (lf 8389615723) (lf 13154648132) (lf 8389615723) (lf 8389615723))) (node (node (lf 10551960982613777367054) (lf 900827140743299136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485861384) (lf 9298023791147809767454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 846773496096096264) (lf 7449927751) (lf 7449927751)) (node (lf 3457297) (lf 1044938479052324906) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 104465416306736) (lf 1335435)) (node (lf 123705863905425) (lf 1080980471888609364) (lf 123705863905425) (lf 123705863905425)) (node (lf 15906463941) (lf 9372026940224896368670) (lf 15906463941) (lf 15906463941)) (node (lf 66527500509225) (lf 6493893502061884063756) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110511187435657) (lf 3375457) (lf 110511187435657) (lf 110511187435657)) (node (lf 1342130965958639626) (lf 9150449830861283524624) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 16174948497) (lf 7822320312737077985344) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735783) (lf 792721504877281294) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44533509398537) (lf 864770297789153296) (lf 44533509398537) (lf 44533509398537)) (node (lf 11437512784544570589206) (lf 8855301930079440338968) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 15101272265) (lf 9127485448) (lf 15101272265) (lf 15101272265)) (node (lf 136905641320661) (lf 801732003874881574) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268893319) (lf 1008913529518686238) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 1080973869248479260) (lf 1614019) (lf 1614019)) (node (lf 1013431976446263456) (lf 1099008065611399276) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139104664527069) (lf 792723698129174564) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 130853829984306) (lf 10000343173)) (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 1062970472298791052) (lf 8855301938875533361192) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 136904835899561) (lf 1098966279404814348) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 3342697) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 9372026932528314974224) (lf 7583703081) (lf 7583703081)) (node (lf 102762089264516544363790356) (lf 9371900858127027437632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 936852086116188174) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 97316510998665) (lf 864774695634100248) (lf 97316510998665) (lf 97316510998665)) (node (lf 12684976283) (lf 9150539907251877609496) (lf 12684976283) (lf 12684976283)) (node (lf 104576584825608356753915930) (lf 122609506451536) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147507) (lf 1098971778305130538) (lf 8121147507) (lf 8121147507))) (node (node (lf 119307817394313) (lf 13087801408) (lf 119307817394313) (lf 119307817394313)) (node (lf 14295801989) (lf 1117024657037197340) (lf 14295801989) (lf 14295801989)) (node (lf 1925283) (lf 738678308946083848) (lf 1925283) (lf 1925283)) (node (lf 1148555360443547838) (lf 114360215797796) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 13960183888) (lf 9597689991)) (node (lf 31339370061863) (lf 927820693310242832) (lf 31339370061863) (lf 31339370061863)) (node (lf 8191291231262545068174) (lf 131954281152576) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960235) (lf 8707628891700623392780) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 131954281685136) (lf 6198817661073102192664) (lf 131954281685136) (lf 131954281685136)) (node (lf 581655) (lf 8855446071655795523656) (lf 581655) (lf 581655)) (node (lf 132507191877809) (lf 855771900063236116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 82814444134824463330082835) (lf 1335324) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16980123837) (lf 1008893184392282140) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 14161330214) (lf 6510321749) (lf 6510321749)) (node (lf 113643491687329514818043960) (lf 114359947362360) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269907) (lf 16107724912) (lf 1269907) (lf 1269907)) (node (lf 40136939708425) (lf 113260301500446) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 7231862342004387381256) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 114360350015526) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79790579942186610048679940) (lf 3539279) (lf 8781713156148537688168) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 8855193839290336739344) (lf 97318121824421) (lf 97318121824421)) (node (lf 12396716465226540187664) (lf 123159530176596) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 139104396091627) (lf 1071960074803331084) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 711647915559436422) (lf 3383707) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103366039732372) (lf 9150341748868272947224) (lf 103366039732372) (lf 103366039732372)) (node (lf 9076798002143725928598) (lf 9372062998708729348180) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 9003056024455457079316) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408787) (lf 139651063988252) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028280) (lf 14227767324) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 116011631607876) (lf 1843423) (lf 1843423)) (node (lf 16980599027) (lf 1099005863165591656) (lf 16980599027) (lf 16980599027))) (node (node (lf 105014166282395) (lf 954868679756505152) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107668971721) (lf 9150485867354883948574) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 96766150443016) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 107763548586026) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 103365904629808) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 1116999922857476160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262138234951729288) (lf 8265096195010743402526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 936852085713534984) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869320014209028) (lf 3424597) (lf 134156391448686) (lf 79791760605869320014209028)) (node (lf 97318121808009) (lf 109960827043856) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085573321) (lf 131956428636256) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980517101) (lf 127552744914956) (lf 16980517101) (lf 16980517101))) (node (node (lf 927828394254614662) (lf 3539327) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134153036398740) (lf 113259898847256) (lf 134153036398740) (lf 134153036398740)) (node (lf 5973385241) (lf 9298276029010826690656) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867123) (lf 765702107344224292) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954846693886673028) (lf 13087522846) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691323553) (lf 17046683676) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 1540179) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089211) (lf 6494001601647080685604) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3522847) (lf 8707800048277673082928) (lf 1089541)) (node (lf 1008911880453079192) (lf 1135030264486920288) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14027366541) (lf 109962437656616) (lf 14027366541) (lf 14027366541)) (node (lf 108807751488355205487591464) (lf 846758103201513484) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7379454313395251101828) (lf 3514795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2885984269) (lf 8855337954478412857360) (lf 2885984269) (lf 2885984269)) (node (lf 8855446076609906933904) (lf 9371846814931498893376) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372026984762366017742) (lf 1062937482520002574) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10035389090457605734408) (lf 1080953530431176720) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8120639529) (lf 7822320290746845429784) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 116009215311886) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028069) (lf 1071947981517602854) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759285257) (lf 1144021518340046878) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734143692805) (lf 1008919572671741980) (lf 46734143692805) (lf 46734143692805)) (node (lf 106994141370981130044981282) (lf 720652915320127496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548160517701820) (lf 846774597486788644) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 15570108472) (lf 13221601413)) (node (lf 1368103) (lf 7084234350616960499728) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 8855364989270316662824) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835670185) (lf 738667308461096972) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624500363) (lf 3342703) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446953) (lf 756688302966538264) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470204565) (lf 9150666030031676768320) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 114358739402766) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 97317584773257) (lf 954870333587488792) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819194011) (lf 9298167903037351002136) (lf 12819194011) (lf 12819194011)) (node (lf 1827019) (lf 950350791846445092) (lf 1827019) (lf 1827019)) (node (lf 16712130803) (lf 1062946279820984368) (lf 16712130803) (lf 16712130803))) (node (node (lf 972865490711134344) (lf 14227767331) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 6912860231) (lf 1144052852273938460) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 87970057486344) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 846770199574429734) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 1099008064067895404) (lf 13355835527)) (node (lf 57727112241161) (lf 1143993478645252112) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412361) (lf 123158724870216) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943819) (lf 8781442889593360089100) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789811215) (lf 3473785) (lf 43432789811215) (lf 43432789811215)) (node (lf 1990835) (lf 7822131139562495524888) (lf 1990835) (lf 1990835)) (node (lf 1777863) (lf 9150539936938691559502) (lf 1777863) (lf 1777863)) (node (lf 1085498367919587536) (lf 846766899831537684) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15944596496403) (lf 116553869975580) (lf 15944596496403) (lf 15944596496403)) (node (lf 8523358271) (lf 864783491727163420) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 122608164405296) (lf 8389369885) (lf 8389369885)) (node (lf 136905708437720) (lf 127555966599272) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1279072873654468628) (lf 16912449603) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 48933166948361) (lf 138549069316126) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 747672308692598792) (lf 15906676901) (lf 15906676901)) (node (lf 3162383) (lf 8707655929791062081578) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 882808892869345328) (lf 1335429)) (node (lf 88521357598865) (lf 954873085252239432) (lf 88521357598865) (lf 88521357598865)) (node (lf 5302214667) (lf 9371900839435329765406) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 107761266884616) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370119) (lf 3408215) (lf 110511187370119) (lf 110511187370119)) (node (lf 792726454291169416) (lf 131951059927056) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085573265) (lf 136355548954736) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826572574799) (lf 720657313769357326) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361898509) (lf 107212047613968) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228325415) (lf 136349643374616) (lf 4228325415) (lf 4228325415)) (node (lf 8120901705) (lf 9372063014101892137072) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867093) (lf 855774099891798052) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910023) (lf 878307491057238046) (lf 1677910023) (lf 1677910023)) (node (lf 106115624304800) (lf 1080969471201902620) (lf 106115624304800) (lf 106115624304800)) (node (lf 1585320401457315920) (lf 14161526846) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 68727732084845) (lf 8781397866791225835556) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 8781695110963702595632) (lf 4630585349)) (node (lf 319523) (lf 1135039055815114787) (lf 319523) (lf 319523)) (node (lf 15906611397) (lf 131952670539816) (lf 15906611397) (lf 15906611397)) (node (lf 132506789404841) (lf 765699906978791436) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1138699) (lf 3260771) (lf 1138699) (lf 1138699)) (node (lf 7315267621) (lf 9298086833846011674640) (lf 7315267621) (lf 7315267621)) (node (lf 1745107) (lf 9150512907644345892928) (lf 1745107) (lf 1745107)) (node (lf 1144046262788341966) (lf 846766899428884494) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 88520417992841) (lf 1135014318145765392) (lf 88520417992841) (lf 88520417992841)) (node (lf 66524279021593) (lf 9298059816646293913624) (lf 66524279021593) (lf 66524279021593)) (node (lf 761883) (lf 122606285127700) (lf 761883) (lf 761883)) (node (lf 16712114405) (lf 801734202898137130) (lf 16712114405) (lf 16712114405))) (node (node (lf 84628054252196339615170568) (lf 954870334661230632) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11953940565910645915652) (lf 1144027563506122780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876131) (lf 76974940848136) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529118) (lf 1062939679261130788) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 936856487249707076) (lf 7231862348606289805445)) (node (lf 1035920284480454790) (lf 9150269686876188377104) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929432590) (lf 9298167911833444024360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150634525732254580904) (lf 90169349013516) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1946263563) (lf 3482023) (lf 1946263563) (lf 1946263563)) (node (lf 106114751733905) (lf 927825091356753944) (lf 106114751733905) (lf 106114751733905)) (node (lf 9002984002601856041108) (lf 9372062987713613070400) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488242360368) (lf 738678309751390228) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7674566190327676371080) (lf 1080971123154092056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 855787295240175770) (lf 9372026936926361485336) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056403) (lf 122608164306980) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 97867272749106) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946378259) (lf 15033172003) (lf 1946378259) (lf 1946378259)) (node (lf 13490512007) (lf 7822176178857304195102) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 1062937482117349384) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 96768163708966) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3211591) (lf 130855037943876) (lf 1122313)) (node (lf 31338833158153) (lf 9150296708473952649232) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412305) (lf 139651399532616) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224444023324234301610) (lf 103363488710668) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 12013838485) (lf 9297870665461944008728) (lf 12013838485) (lf 12013838485)) (node (lf 2023635) (lf 9150593983432754987092) (lf 2023635) (lf 2023635)) (node (lf 1085498367650955440) (lf 96766955749396) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46730922074117) (lf 123158389325852) (lf 46730922074117) (lf 46730922074117)) (node (lf 17114341567) (lf 1008898681950502940) (lf 17114341567) (lf 17114341567)) (node (lf 1810645) (lf 1062965522482430002) (lf 1810645) (lf 1810645)) (node (lf 2056315) (lf 882809991307231294) (lf 2056315) (lf 2056315))) (node (node (lf 10551960965571011592206) (lf 17046683715) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135164195684672269221896) (lf 7822284265248361283614) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 91268592222216) (lf 7449944167) (lf 7449944167)) (node (lf 3326223) (lf 1062942977796014122) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 1071960077219250224) (lf 1335431)) (node (lf 123705863954577) (lf 1144024269602144328) (lf 123705863954577) (lf 123705863954577)) (node (lf 15772278987) (lf 9371954882630858309662) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642313) (lf 129751499767816) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92919001325701) (lf 3391835) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044931881915957384) (lf 7379562399781945344016) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14027399313) (lf 139654620758136) (lf 14027399313) (lf 14027399313)) (node (lf 13503521126143666995278) (lf 738678309348737038) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 26939175837705) (lf 13087408144) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228276247) (lf 7600923333064909127704) (lf 4228276247) (lf 4228276247)) (node (lf 14564368585) (lf 950367282642059272) (lf 14564368585) (lf 14564368585)) (node (lf 13724918087124272316500) (lf 11007164452) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 188423) (lf 954849988058832926) (lf 188423) (lf 188423)) (node (lf 1597507) (lf 927851479636181020) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 1062977069569114216) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1711436586065690716) (lf 765702100364902436) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 130853695766576) (lf 4630683653)) (node (lf 1368227) (lf 1144046255204073507) (lf 1368227) (lf 1368227)) (node (lf 1062970472298791108) (lf 7379562412976084877352) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 136905372803301) (lf 103364831576076) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 9371954874934276915216) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8855392024062220468288) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 7674638246268285353998) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114909770817679) (lf 878288798956634136) (lf 114909770817679) (lf 114909770817679)) (node (lf 16845889725) (lf 9371873814539030609944) (lf 16845889725) (lf 16845889725)) (node (lf 1007691) (lf 116011228725310) (lf 1007691) (lf 1007691)) (node (lf 16443547861) (lf 936842191719497770) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520954929289) (lf 12885426211) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377215173) (lf 1135023662652096540) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 8781289765007005958152) (lf 1892515) (lf 1892515)) (node (lf 115457101795695841518534718) (lf 1044938478649671716) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 1044949475376562256) (lf 4764803079)) (node (lf 31338833174565) (lf 9663905808) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 113262583201856) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315742763) (lf 6567806579146423091212) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940491) (lf 3195253) (lf 9731940491) (lf 9731940491)) (node (lf 105564995911824) (lf 1116976278524887064) (lf 105564995911824) (lf 105564995911824)) (node (lf 729111) (lf 9150539933640156676168) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 801728704534691860) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7674638256168252833928) (lf 107212987154460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1126003272882405530) (lf 864777994168942620) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056347) (lf 14966620196) (lf 2056347) (lf 2056347)) (node (lf 66528306077753) (lf 1044932980823097394) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671579283) (lf 16107044899) (lf 10671579283) (lf 10671579283)) (node (lf 1646665) (lf 9371702681051725103134) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 6493992579054663139336) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 882808892198256678) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 8781713142954398154832) (lf 40133852274697)) (node (lf 57728186064937) (lf 7084306408210998558736) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843385361) (lf 136353267253326) (lf 62127843385361) (lf 62127843385361)) (node (lf 8389533805) (lf 936852085981970444) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124972175) (lf 3473789) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443220133) (lf 7379454317788934766616) (lf 16443220133) (lf 16443220133)) (node (lf 2023623) (lf 9298239993616737894484) (lf 2023623) (lf 2023623)) (node (lf 111830139851395719213236274) (lf 8781532965983954173972) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182981046450943836164) (lf 138549404860444) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581121) (lf 12885426204) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 129756532932664) (lf 778319) (lf 778319)) (node (lf 8523833459) (lf 1062963872007028816) (lf 8523833459) (lf 8523833459))) (node (node (lf 86441664369572064459407374) (lf 927847087293972544) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107132035271) (lf 9371810767442782191646) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 7231916385199915925512) (lf 7449927719) (lf 7449927719)) (node (lf 3490065) (lf 1062952877561839658) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 7674728336952530599984) (lf 1597579)) (node (lf 123708011454617) (lf 1117009268907638868) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624713357) (lf 9298275992726942973982) (lf 13624713357) (lf 13624713357)) (node (lf 108807751488355205487820872) (lf 846754804666581004) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 110512261177481) (lf 3408225) (lf 110512261177481) (lf 110512261177481)) (node (lf 128654337392778) (lf 9298023783451228373008) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353737) (lf 8265042170506912530496) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058063) (lf 87970460139534) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10035244958226898321416) (lf 878307490117713936) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4362543145) (lf 9150449835259330035736) (lf 4362543145) (lf 4362543145)) (node (lf 16711950553) (lf 14966390792) (lf 16711950553) (lf 16711950553)) (node (lf 16712114419) (lf 91270202982438) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671546515) (lf 1080971123556745246) (lf 10671546515) (lf 10671546515)) (node (lf 1630403) (lf 1117002666804314140) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 15839518828) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 846773497975144484) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 127555966140472) (lf 11074084997)) (node (lf 10773348921001831055364) (lf 684626310076760080) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1062970471896088716) (lf 9150449844055423057960) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 128108474212521) (lf 10738565132) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403045515) (lf 3195245) (lf 10403045515) (lf 10403045515)) (node (lf 4362477585) (lf 9298275985030361579536) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632852) (lf 8855446067257749012544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 1044938477173276686) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114908697043081) (lf 864780748853870616) (lf 114908697043081) (lf 114908697043081)) (node (lf 16845873323) (lf 9298113859841822457880) (lf 16845873323) (lf 16845873323)) (node (lf 1810643) (lf 130856850292846) (lf 1810643) (lf 1810643)) (node (lf 8523817079) (lf 11409817642) (lf 8523817079) (lf 8523817079))) (node (node (lf 720660063086346376) (lf 13422362659) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8412670170696942895236) (lf 1135039055815114780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 747685508200841224) (lf 1990851) (lf 1990851)) (node (lf 1148555359906676926) (lf 8781695104366632828964) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 1062977068025610344) (lf 10134560903)) (node (lf 26940786663433) (lf 1008885487810871312) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297806) (lf 136352327729216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846266603) (lf 792710503989641228) (lf 16846266603) (lf 16846266603))) (node (node (lf 17043571204107) (lf 3375481) (lf 17043571204107) (lf 17043571204107)) (node (lf 1080969475564830864) (lf 86871619387416) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 974871) (lf 9150593976835685220424) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 1044923084413141012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403094675) (lf 1597468) (lf 10403094675) (lf 10403094675)) (node (lf 2072765) (lf 1080950779503951900) (lf 2072765) (lf 2072765)) (node (lf 8389402717) (lf 122608164356138) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543862660726840) (lf 127554087092280) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269899) (lf 16644333688) (lf 1269899) (lf 1269899)) (node (lf 57729259986953) (lf 116558836432926) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 8560027915313891016712) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 8781695105466144456742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760533807327459983364) (lf 3293521) (lf 129757942218856) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 9150341744470226436112) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448521) (lf 131955623329876) (lf 14027448521) (lf 14027448521)) (node (lf 16175177963) (lf 1098981672567603212) (lf 16175177963) (lf 16175177963))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134153036513444) (lf 9297915701458217795608) (lf 134153036513444) (lf 134153036513444)) (node (lf 1777753) (lf 9372081013107238862932) (lf 1777753) (lf 1777753)) (node (lf 16846348531) (lf 127553281785876) (lf 16846348531) (lf 16846348531))) (node (node (lf 10268876933) (lf 756694358199435294) (lf 10268876933) (lf 10268876933)) (node (lf 175926223028272) (lf 15033171996) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 116012436914256) (lf 1827023) (lf 1827023)) (node (lf 16980599019) (lf 15570567272) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357582479) (lf 954870336271843392) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107132035209) (lf 9371846796239801221150) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 103363220275208) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 127554758180906) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 1106053) (lf 3424537) (lf 1044931877552980016) (lf 1106053)) (node (lf 8191210140627843104910) (lf 1135012670153392192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443769480) (lf 8855392005370522796062) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 1044938476770623496) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432583) (lf 3490133) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289445) (lf 113259361976336) (lf 128104984289445) (lf 128104984289445)) (node (lf 132505178595529) (lf 136354475212896) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980484325) (lf 129751768203276) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 107215269134371) (lf 1187857) (lf 1187857)) (node (lf 4228325427) (lf 116558433779736) (lf 4228325427) (lf 4228325427)) (node (lf 6510288969) (lf 9372063005305799114848) (lf 6510288969) (lf 6510288969)) (node (lf 66528306159701) (lf 792723705108496420) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237015) (lf 864777994168983582) (lf 1237015) (lf 1237015)) (node (lf 106115557105825) (lf 900825483422728220) (lf 106115557105825) (lf 106115557105825)) (node (lf 12986944728738600517712) (lf 1728700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056435) (lf 747687701855387684) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3178789) (lf 8781587024572645507120) (lf 872488965)) (node (lf 1008911880453079184) (lf 1144037459110920227) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15906611409) (lf 113260972589096) (lf 15906611409) (lf 15906611409)) (node (lf 108807751488355205353373736) (lf 81373255860236) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7379454317793297612932) (lf 3539297) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315218469) (lf 9150485859658302554128) (lf 7315218469) (lf 7315218469)) (node (lf 696403) (lf 7822347334334842257472) (lf 696403) (lf 696403)) (node (lf 1144046262788374758) (lf 1071944681774759950) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 79724190736521) (lf 1080971122617221136) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 8265042148516679974936) (lf 8120639513) (lf 8120639513)) (node (lf 9150593986187708924056) (lf 116011094360078) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139104933028053) (lf 1098969579281874982) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330428896601853558792) (lf 11275624488) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11953868501719538221060) (lf 1080977167783411740) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892581) (lf 6493884492663606050824) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 8707664933691781955620) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 15972810808) (lf 11074183301)) (node (lf 10847144904496058220550) (lf 7379382255796850196496) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100949364644900102929465414) (lf 9150539916047970631720) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579048063176) (lf 846766899294666764) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695639569) (lf 10200776728) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834406084) (lf 9298239982621621616704) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992464) (lf 9003056021156922195982) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114909770817673) (lf 1008913529116033048) (lf 114909770817673) (lf 114909770817673)) (node (lf 16845889707) (lf 9371954879332323426328) (lf 16845889707) (lf 16845889707)) (node (lf 2056415) (lf 950357388916310052) (lf 2056415) (lf 2056415)) (node (lf 17114800375) (lf 1071953479075741744) (lf 17114800375) (lf 17114800375))) (node (node (lf 972865490711117960) (lf 14228414548) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 98531217785703672605851654) (lf 92369580261406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 103364831543304) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 792724797640802342) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 15839232108) (lf 11208417415)) (node (lf 31339370061861) (lf 86871082516496) (lf 31339370061861) (lf 31339370061861)) (node (lf 62127843434569) (lf 131954818023496) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943787) (lf 96766418878476) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794827) (lf 3506553) (lf 43432789794827) (lf 43432789794827)) (node (lf 12685041829) (lf 8264852997332330070040) (lf 12685041829) (lf 12685041829)) (node (lf 2023641) (lf 9298113889528636407886) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587504) (lf 846770198366470164) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46731190509587) (lf 116559171977244) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823350956063) (lf 900812289282998300) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 14161412144) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521933528) (lf 129754989854828) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1279072873654468620) (lf 16913031292) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57729259970569) (lf 139648580960286) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 846767998537875464) (lf 16443547845) (lf 16443547845)) (node (lf 3211535) (lf 96768432144426) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 936852088397889584) (lf 1597573)) (node (lf 106113677910169) (lf 1008916280780783688) (lf 106113677910169) (lf 106113677910169)) (node (lf 1695947) (lf 8855446048566051340318) (lf 1695947) (lf 1695947)) (node (lf 66528037642343) (lf 114358336749576) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044931881915957412) (lf 136349106503696) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 132505178595473) (lf 138554572243056) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826438324303) (lf 846758103335731214) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 26939175854089) (lf 9663963152) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228325399) (lf 138548666662936) (lf 4228325399) (lf 4228325399)) (node (lf 5973286937) (lf 9372081028500401651824) (lf 5973286937) (lf 5973286937)) (node (lf 66528306045013) (lf 1044925284241702948) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 204823) (lf 900827138461597726) (lf 204823) (lf 204823)) (node (lf 869299194305052832) (lf 1116998268757737500) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709890896033) (lf 14966833214) (lf 123709890896033) (lf 123709890896033)) (node (lf 14020088513050675347548) (lf 91270471270436) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 127555160834096) (lf 2483134469)) (node (lf 352291) (lf 1135039058432458864) (lf 352291) (lf 352291)) (node (lf 14832672909) (lf 136350717116456) (lf 14832672909) (lf 14832672909)) (node (lf 136904835915977) (lf 792721504743063564) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 7315267597) (lf 8855446040869469945872) (lf 7315267597) (lf 7315267597)) (node (lf 1728707) (lf 9298086860234290741312) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983758) (lf 846767998940528654) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97316511015049) (lf 1144021517400522768) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819341491) (lf 9371846792941266337816) (lf 12819341491) (lf 12819341491)) (node (lf 680011) (lf 1062965520469164052) (lf 680011) (lf 680011)) (node (lf 16712114389) (lf 93469226237994) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330573028832560988168) (lf 1080971124227833896) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 14295834821) (lf 1008922871206674460) (lf 14295834821) (lf 14295834821)) (node (lf 1925351) (lf 720654014831771656) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 11006312484) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1044942878306795588) (lf 1105927)) (node (lf 126455045701766) (lf 9297843639466133225488) (lf 126455045701766) (lf 126455045701766)) (node (lf 100949364644899552838074382) (lf 9371954888128416448552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579047833768) (lf 846767998806310924) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 15944059559941) (lf 3506545) (lf 15944059559941) (lf 15944059559941)) (node (lf 132504104607913) (lf 954846689523630104) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002017000365523092) (lf 9372081002112122585152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312604388730732592) (lf 747685509006147604) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7674638247921714299016) (lf 1135014318682636312) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1126004373065187498) (lf 9372080980121890029592) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728667) (lf 1044951123033391140) (lf 1728667) (lf 1728667)) (node (lf 1144050661371822310) (lf 103366039699506) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1946378251) (lf 15033720928) (lf 1946378251) (lf 1946378251)) (node (lf 15503843527) (lf 8264898036627138740254) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 1098966279136378888) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 103365233541158) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541129293831) (lf 3424585) (lf 8707908152260916215888) (lf 22541129293831)) (node (lf 57728185999397) (lf 9297870661063897497616) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434513) (lf 116562057658446) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941613) (lf 1062926485121597452) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431691) (lf 3375485) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443138213) (lf 9371657641756916432920) (lf 16443138213) (lf 16443138213)) (node (lf 1728663) (lf 9298167936022699835476) (lf 1728663) (lf 1728663)) (node (lf 1085497268139327664) (lf 9932570644) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 46731190509573) (lf 131952334995484) (lf 46731190509573) (lf 46731190509573)) (node (lf 140200686117023) (lf 1080956277062172700) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980353237) (lf 12617146424) (lf 16980353237) (lf 16980353237)) (node (lf 8523849851) (lf 1071961175657136190) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399830) (lf 17047249022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527523827993837576) (lf 8855301933377975222302) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274567) (lf 846770197561163784) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 882808892466692138) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 1098981674983522352) (lf 1597575)) (node (lf 123708011454623) (lf 1008922875703066708) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893197963) (lf 9150666011339979096094) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 134149546344456) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110511187370117) (lf 3440987) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044931881915941000) (lf 7600923328666862616592) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16175079633) (lf 139654889193596) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735787) (lf 747685508603494414) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361882121) (lf 864770297587589136) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544570687510) (lf 7822284261949826400280) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 16711885013) (lf 1044951121154342920) (lf 16711885013) (lf 16711885013)) (node (lf 13724936103172250566740) (lf 765703206855852070) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268893331) (lf 954870333990141982) (lf 10268893331) (lf 10268893331)) (node (lf 565315) (lf 954873077803057180) (lf 565315) (lf 565315)) (node (lf 1013431976714764448) (lf 15571083368) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1711436585663037532) (lf 846770199440212004) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 4630814725) (lf 3195179) (lf 134152230699056) (lf 4630814725)) (node (lf 1400995) (lf 1144046255204073539) (lf 1400995) (lf 1400995)) (node (lf 990906280788394124) (lf 7822284270745919422504) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 132506789388489) (lf 855771899526365196) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 3228009) (lf 10403029131) (lf 10403029131)) (node (lf 4362477609) (lf 9150666003643397701648) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 9150539929242110165056) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 96766553096206) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114910844559503) (lf 10939990040) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685041835) (lf 8265096191712208519192) (lf 12685041835) (lf 12685041835)) (node (lf 614427) (lf 114359947386960) (lf 614427) (lf 614427)) (node (lf 9298276040563618513108) (lf 1044928582776586282) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88520954912905) (lf 12886237248) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111478853765) (lf 1144030862041055260) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 720657313366704136) (lf 1990891) (lf 1990891)) (node (lf 140204578824383) (lf 1062952877159186468) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 1062963873886077008) (lf 2617368583)) (node (lf 22542605918217) (lf 864770297587531792) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532684431) (lf 116561118134336) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449960523) (lf 765688906225369100) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731940485) (lf 3277173) (lf 9731940485) (lf 9731940485)) (node (lf 131954281685160) (lf 1134990677302804504) (lf 131954281685160) (lf 131954281685160)) (node (lf 778263) (lf 9298113886230101524552) (lf 778263) (lf 778263)) (node (lf 132507192074449) (lf 87970862792724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 92369915805724) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372394033306) (lf 900806791724777500) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 9224371956932425629850) (lf 116011094556710) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164312) (lf 1071954578587369522) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579275) (lf 16107462768) (lf 10671579275) (lf 10671579275)) (node (lf 44535120453701) (lf 105563719991326) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 738665109437841416) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 1044938478783889446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 129756331606096) (lf 40134926016521)) (node (lf 57727649128457) (lf 7379454313390888255504) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192721) (lf 138552290541646) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389501029) (lf 1044938477039058956) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124955787) (lf 3506557) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443220117) (lf 7822176175558769311768) (lf 16443220117) (lf 16443220117)) (node (lf 1630359) (lf 9372026969911710318676) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 9002893894868871446548) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876947) (lf 138551552344092) (lf 10268876947) (lf 10268876947)) (node (lf 35738356228145) (lf 13422362652) (lf 35738356228145) (lf 35738356228145)) (node (lf 1040479) (lf 1728568) (lf 1040479) (lf 1040479)) (node (lf 8523833451) (lf 13959954512) (lf 8523833451) (lf 8523833451))) (node (node (lf 88521357615255) (lf 954868679756480547) (lf 88521357615255) (lf 88521357615255)) (node (lf 128107132035269) (lf 7822320294045380313118) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 7674638242969750470664) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 1098981674580869162) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335443) (lf 3440927) (lf 8560172052492199690288) (lf 1335443)) (node (lf 123708011454609) (lf 1135023667417153620) (lf 123708011454609) (lf 123708011454609)) (node (lf 15906463885) (lf 9372062969021915398174) (lf 15906463885) (lf 15906463885)) (node (lf 108807751488355205487820840) (lf 7674485122781442850828) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 110512261243017) (lf 3440993) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288686629) (lf 9371810759746200797200) (lf 3288686629) (lf 3288686629)) (node (lf 123709085524113) (lf 8855337980866691924032) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735759) (lf 103364831592462) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10035389073414974177288) (lf 900827137522073616) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543129) (lf 9298023787849274884120) (lf 4362543129) (lf 4362543129)) (node (lf 15101272217) (lf 116011094343692) (lf 15101272217) (lf 15101272217)) (node (lf 139104664576213) (lf 103365234393126) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546503) (lf 1134996726899245086) (lf 10671546503) (lf 10671546503)) (node (lf 1663171) (lf 1135017065582231580) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 15972810835) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 8560081973902582349860) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221568645) (lf 3309873) (lf 1540152) (lf 13221568645)) (node (lf 11342749829) (lf 5829855753602429288464) (lf 11342749829) (lf 11342749829)) (node (lf 1062970472298741900) (lf 9371810772940340330536) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 136905372803273) (lf 6272631652368769122316) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476787339) (lf 3162479) (lf 11476787339) (lf 11476787339)) (node (lf 7583834161) (lf 9372062961325334003728) (lf 7583834161) (lf 7583834161)) (node (lf 134704738771141) (lf 9150593972437638709312) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 1062952875682791438) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97317584773261) (lf 864774695835664408) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819259563) (lf 9371900836136794882072) (lf 12819259563) (lf 12819259563)) (node (lf 1810635) (lf 1310803) (lf 1810635) (lf 1810635)) (node (lf 8121147495) (lf 801737501433020464) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969714099905612644488) (lf 13422362691) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630279) (lf 1144046255204073500) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 765699906710355976) (lf 1990819) (lf 1990819)) (node (lf 1148553160883421374) (lf 127554355527716) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 1071984267280367720) (lf 11208302727)) (node (lf 57727649128487) (lf 1080943082922541072) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125265038) (lf 138551351017536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726091) (lf 846773496364531724) (lf 15906726091) (lf 15906726091))) (node (node (lf 43431850270731) (lf 3408249) (lf 43431850270731) (lf 43431850270731)) (node (lf 1466419) (lf 7084261376612771282968) (lf 1466419) (lf 1466419)) (node (lf 103367511432038938879508502) (lf 9371954905720602493000) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856689) (lf 1071944682177413140) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 105564055535644) (lf 12013707411) (lf 12013707411)) (node (lf 16980123837) (lf 1134993975837704220) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 14161362986) (lf 6510321693) (lf 6510321693)) (node (lf 13872496542763149099064) (lf 1310776) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15944730714125) (lf 16644595832) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874309) (lf 123155906297886) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 8781388844198808289288) (lf 15638241445) (lf 15638241445)) (node (lf 3178765) (lf 130853024677926) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605864921497911300) (lf 3342673) (lf 130857453863016) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 9297915697060171284496) (lf 128104447402149) (lf 128104447402149)) (node (lf 15101206735) (lf 136353669906516) (lf 15101206735) (lf 15101206735)) (node (lf 16980484331) (lf 12617613324) (lf 16980484331) (lf 16980484331))) (node (node (lf 927820697673220230) (lf 3441023) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134153036513428) (lf 9371702677753190219800) (lf 134153036513428) (lf 134153036513428)) (node (lf 6510288981) (lf 9150666047623862812768) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 129752305074196) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235077) (lf 10603487262) (lf 117108257235077) (lf 117108257235077)) (node (lf 1441187619047669808) (lf 16107044892) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 122609506680912) (lf 2089183) (lf 2089183)) (node (lf 2072827) (lf 15839002732) (lf 2072827) (lf 2072827))) (node (node (lf 105014166282391) (lf 1008913531800387648) (lf 105014166282391) (lf 105014166282391)) (node (lf 8560262142083443769540) (lf 7822347315643144585246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 1044909887320424456) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 130853293113386) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 1138821) (lf 3473689) (lf 11811618864) (lf 1138821)) (node (lf 8191210140627843072142) (lf 1135014321366990912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443753096) (lf 9150539910550412492830) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 1071960074534895624) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454791) (lf 3539285) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 116557896908816) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858284177) (lf 138553498501216) (lf 114912858284177) (lf 114912858284177)) (node (lf 1135039063399416036) (lf 130851279847436) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9346855575561) (lf 139651063988259) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825623079) (lf 123155503644696) (lf 3825623079) (lf 3825623079)) (node (lf 8120967257) (lf 9372081019704308629600) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415253) (lf 90170691354660) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677910035) (lf 864780749256523806) (lf 1677910035) (lf 1677910035)) (node (lf 869299194305052832) (lf 927847081589604380) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585320401457348696) (lf 1540191) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056427) (lf 846768000416923684) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 114361021104176) (lf 1409359877)) (node (lf 1008911880453030032) (lf 1144037459110920259) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14832771213) (lf 116559507521576) (lf 14832771213) (lf 14832771213)) (node (lf 136905372803303) (lf 738678309214519308) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454317793767399558) (lf 3162467) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7315218445) (lf 9298059812248247402512) (lf 7315218445) (lf 7315218445)) (node (lf 942163) (lf 8265069192104676802624) (lf 942163) (lf 942163)) (node (lf 1080995317913796814) (lf 1098966279539032078) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520417992845) (lf 1116999919636250640) (lf 88520417992845) (lf 88520417992845)) (node (lf 66524816023593) (lf 8855337958876459368472) (lf 66524816023593) (lf 66524816023593)) (node (lf 761931) (lf 1062965520066510862) (lf 761931) (lf 761931)) (node (lf 16980582645) (lf 11141382182) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330573011789929414664) (lf 13087604776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11953940559313576148996) (lf 1117005965339246620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925349) (lf 846753704886501384) (lf 1925349) (lf 1925349)) (node (lf 1139544861982818492) (lf 103365099323428) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 16375513144) (lf 13221666949)) (node (lf 92370185240710) (lf 7600743184681767469072) (lf 92370185240710) (lf 92370185240710)) (node (lf 100948774286038799349235726) (lf 9371900844932887904296) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579048063144) (lf 7231862344203410636812) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 864774695634042904) (lf 62126769446929) (lf 62126769446929)) (node (lf 8117540287063797563540) (lf 9372026958916594040896) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992432) (lf 129751902421006) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 114910844559497) (lf 1080947480969109528) (lf 114910844559497) (lf 114910844559497)) (node (lf 12013887643) (lf 9150666008041444212760) (lf 12013887643) (lf 12013887643)) (node (lf 1826971) (lf 116009483042852) (lf 1826971) (lf 1826971)) (node (lf 16712130791) (lf 1098975076840013872) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 14227767363) (lf 1269787) (lf 1269787)) (node (lf 13893181639) (lf 7084306415907579953182) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 936836692550746120) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 846773498109362214) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 15973449838) (lf 13356032135)) (node (lf 26940786647049) (lf 7084261372214724771856) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523123217) (lf 136352864600136) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846250155) (lf 846774595876175884) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961593089371192508422) (lf 3539321) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12685041813) (lf 8855148807692109463576) (lf 12685041813) (lf 12685041813)) (node (lf 1777815) (lf 9371900865823608832078) (lf 1777815) (lf 1777815)) (node (lf 8892402629997261095088) (lf 93468420816916) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15944596496389) (lf 116553870237724) (lf 15944596496389) (lf 15944596496389)) (node (lf 8523341855) (lf 927833887449874460) (lf 8523341855) (lf 8523341855)) (node (lf 1843421) (lf 14966718512) (lf 1843421) (lf 1843421)) (node (lf 136905708339416) (lf 134153036365940) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1279072873654419468) (lf 17046683683) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 57729796874249) (lf 7379562407478526738462) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 8560036922513145774088) (lf 16443547813) (lf 16443547813)) (node (lf 3244303) (lf 846774597889441834) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1044938479454978096) (lf 1138823)) (node (lf 123705863954585) (lf 1080973874818842696) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925323) (lf 9150593953745941037086) (lf 1925323) (lf 1925323)) (node (lf 66527500755017) (lf 8781695088973470040072) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 92918464454789) (lf 3473751) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 138548129792016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15101206729) (lf 139654083887216) (lf 15101206729) (lf 15101206729)) (node (lf 69826438291535) (lf 8781316789903305113614) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44531361898505) (lf 10939924496) (lf 44531361898505) (lf 44531361898505)) (node (lf 7986470969) (lf 139648178307096) (lf 7986470969) (lf 7986470969)) (node (lf 8120901657) (lf 116007603994632) (lf 8120901657) (lf 8120901657)) (node (lf 68727329300565) (lf 1062939682751217700) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 188435) (lf 954849988058570782) (lf 188435) (lf 188435)) (node (lf 106115624206496) (lf 1135012667535654940) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709622460577) (lf 1062965523690389572) (lf 123709622460577) (lf 123709622460577)) (node (lf 1711436586065756268) (lf 6494019616045590200356) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 8781713125362212110384) (lf 4630618117)) (node (lf 417827) (lf 1135039055815114819) (lf 417827) (lf 417827)) (node (lf 15906414733) (lf 138549740404776) (lf 15906414733) (lf 15906414733)) (node (lf 136904835915945) (lf 801728703997820940) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 7315169293) (lf 9150593946049359642640) (lf 7315169293) (lf 7315169293)) (node (lf 1990867) (lf 9371873836529263165504) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 846770197963816974) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059465) (lf 107212584484888) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819341483) (lf 7822347312344609701912) (lf 12819341483) (lf 12819341483)) (node (lf 1007699) (lf 10738098232) (lf 1007699) (lf 1007699)) (node (lf 16980549861) (lf 103365502828586) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330573028832560971784) (lf 1116985077504344104) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15369576645) (lf 1080980466318344220) (lf 15369576645) (lf 15369576645)) (node (lf 1990887) (lf 6493893499862860808200) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 882808892064038948) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1062957276816310340) (lf 1006706695)) (node (lf 1384489) (lf 9371630615761105649680) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 9150666016837537234984) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150666052578913616040) (lf 91268860657676) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1946296333) (lf 3424627) (lf 1946296333) (lf 1946296333)) (node (lf 132503030800529) (lf 1008889885857382424) (lf 132503030800529) (lf 132503030800529)) (node (lf 729159) (lf 7822347338732888768584) (lf 729159) (lf 729159)) (node (lf 132507192107241) (lf 765699907515662356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7674638256168252850316) (lf 1144021517937393688) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065187482) (lf 756691601501437980) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056395) (lf 1062965521542905892) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 855781796473192498) (lf 2039929) (lf 2039929))) (node (node (lf 2080595987) (lf 15033172035) (lf 2080595987) (lf 2080595987)) (node (lf 13893165191) (lf 9150341752166807830558) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 10738532360) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 1044926379994841126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3457353) (lf 8781695128555888640080) (lf 13745036271621)) (node (lf 57727112224777) (lf 9371657637358869921808) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192777) (lf 123159127523406) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194667) (lf 9395699724) (lf 7584194667) (lf 7584194667))) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443138197) (lf 92369177608216) (lf 16443138197) (lf 16443138197)) (node (lf 2023647) (lf 9371954912317672259668) (lf 2023647) (lf 2023647)) (node (lf 8255348851) (lf 1062952876085444628) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182728842672787832836) (lf 131954482479132) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 17114325151) (lf 1116985074618007580) (lf 17114325151) (lf 17114325151)) (node (lf 2072797) (lf 116011630624824) (lf 2072797) (lf 2072797)) (node (lf 8389615731) (lf 12751994942) (lf 8389615731) (lf 8389615731))) (node (node (lf 10551960982613777399822) (lf 900825489529700416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135754527527676485877768) (lf 9150449838557864919070) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 792708304966385672) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 936852087995236394) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 12617908272) (lf 1204363)) (node (lf 106113677861009) (lf 1008922877850550356) (lf 106113677861009) (lf 106113677861009)) (node (lf 14027415693) (lf 9298239963929923944478) (lf 14027415693) (lf 14027415693)) (node (lf 62129453998121) (lf 720654015100207116) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 8855301925681393827856) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 7600959383852160712768) (lf 15101206673) (lf 15101206673)) (node (lf 132507192090831) (lf 765699907113009166) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44533509398541) (lf 864780748316999696) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437512781245633052694) (lf 8265006119719660945432) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 14564368537) (lf 1062965519663857672) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028083) (lf 792724804620124198) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671562903) (lf 1008895937332641822) (lf 10671562903) (lf 10671562903)) (node (lf 581699) (lf 1008916274136809500) (lf 581699) (lf 581699)) (node (lf 1013431976714698912) (lf 1071986467847127148) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067245805) (lf 8707628904894762926116) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 12617924658) (lf 9463472261)) (node (lf 1466531) (lf 1144046259834699888) (lf 1466531) (lf 1466531)) (node (lf 1062963874826322060) (lf 8265006128515753967656) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 132506789388457) (lf 1062937482385784844) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 3288670225) (lf 9298239956233342550032) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400632900) (lf 9298113881832055013440) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 882808890587643918) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520417976457) (lf 13087473688) (lf 88520417976457) (lf 88520417976457)) (node (lf 16845873331) (lf 8855392002071987912728) (lf 16845873331) (lf 16845873331)) (node (lf 1007643) (lf 116012436684880) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 1062942981286101034) (lf 2023543) (lf 2023543))) (node (node (lf 119307817394325) (lf 12885450816) (lf 119307817394325) (lf 119307817394325)) (node (lf 15369674949) (lf 1080987063388209180) (lf 15369674949) (lf 15369674949)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315)) (node (lf 1148555360443678942) (lf 12617809956) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 1071971073140834384) (lf 4765048839)) (node (lf 57727112241189) (lf 900799095143366672) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297862) (lf 123158187999296) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960491) (lf 846770197829599244) (lf 7449960491) (lf 7449960491))) (node (node (lf 79174300680324) (lf 3342709) (lf 79174300680324) (lf 79174300680324)) (node (lf 131953274978448) (lf 1143997876691763224) (lf 131953274978448) (lf 131953274978448)) (node (lf 974919) (lf 9371900862525073948744) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 103364831641620) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422773267) (lf 107213658325020) (lf 3422773267) (lf 3422773267)) (node (lf 1581245) (lf 954849988058529820) (lf 1581245) (lf 1581245)) (node (lf 1810525) (lf 1062965521677123622) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466033208) (lf 12617777208) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1302683) (lf 16107044931) (lf 1302683) (lf 1302683)) (node (lf 57729259987013) (lf 109961766567966) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 846766899026231304) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 12617826342) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 130855843250256) (lf 40134926082057)) (node (lf 57728185999369) (lf 7600815242275805528080) (lf 57728185999369) (lf 57728185999369)) (node (lf 12396644407632502259728) (lf 139651802185806) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13429788193594314408036) (lf 1062952875548573708) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443023509) (lf 8855193843688383250456) (lf 16443023509) (lf 16443023509)) (node (lf 2023575) (lf 9298276022413756923988) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 114359142055956) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235091) (lf 139648916504604) (lf 117108257235091) (lf 117108257235091)) (node (lf 1441187619047669808) (lf 13825064988) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 1826872) (lf 778271) (lf 778271)) (node (lf 17114833147) (lf 1071984265401319528) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615247) (lf 954868685058244672) (lf 88521357615247) (lf 88521357615247)) (node (lf 128106595131529) (lf 8265042151815214858270) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 8560081958509419560968) (lf 16040927463) (lf 16040927463)) (node (lf 3391763) (lf 12617859114) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597587) (lf 3473695) (lf 107763951239216) (lf 1597587)) (node (lf 864779649745617040) (lf 1144030866671910996) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 14832771269) (lf 9372080983420424912926) (lf 14832771269) (lf 14832771269)) (node (lf 108807456308923179341512744) (lf 78074720927756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6198790635083801870468) (lf 3473761) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288686605) (lf 7600959357463881646096) (lf 3288686605) (lf 3288686605)) (node (lf 132505178546321) (lf 9150485886046581620800) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485263) (lf 936836692953399310) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10035389090457605750796) (lf 1008913528579162128) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8120705081) (lf 9371810764144247308312) (lf 8120705081) (lf 8120705081)) (node (lf 16711885001) (lf 14161117196) (lf 16711885001) (lf 16711885001)) (node (lf 16980549875) (lf 936839992696242214) (lf 16980549875) (lf 16980549875))) (node (node (lf 711652314142883974) (lf 1135014319085289502) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1613893) (lf 1144024264971190300) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 16376389748) (lf 942183) (lf 942183)) (node (lf 1139548161054703804) (lf 8707655926492527198244) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 13153894456) (lf 10000375941)) (node (lf 15369314469) (lf 6198790635077291409424) (lf 15369314469) (lf 15369314469)) (node (lf 1695823) (lf 9150485872852442087464) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 6493992581253686394892) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624270987) (lf 3244399) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 9372080975723843518480) (lf 7583703057) (lf 7583703057)) (node (lf 119311307415701) (lf 9298167925027583557696) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695729) (lf 1098981672701820942) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114909770817677) (lf 878307490654584856) (lf 114909770817677) (lf 114909770817677)) (node (lf 12819259547) (lf 8855446045267516456984) (lf 12819259547) (lf 12819259547)) (node (lf 2056413) (lf 1728672) (lf 2056413) (lf 2056413)) (node (lf 991351) (lf 96767761121328) (lf 991351) (lf 991351))) (node (node (lf 972865490711134356) (lf 13423370312) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5302198343) (lf 1135043453861691420) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 792721504474628104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9408965512754617893054) (lf 129753378816036) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 15570796648) (lf 13355786375)) (node (lf 31338833174537) (lf 1116971880478375952) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092016033906830) (lf 139650862661696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726059) (lf 7674638245168773726220) (lf 15906726059) (lf 15906726059))) (node (node (lf 17043571204103) (lf 3424633) (lf 17043571204103) (lf 17043571204103)) (node (lf 1378164161560985618) (lf 7379409281792660979736) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777875) (lf 9372026963314640552008) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 1098966279941685268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 107215269134364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1144001175226662940) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 14966669354) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238745) (lf 107764757299268) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1279038238836817932) (lf 16912449571) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120437257) (lf 131951999451166) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 90169080578056) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 792726996664057898) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869319544422404) (lf 3375445) (lf 134155988795496) (lf 79791760605869319544422404)) (node (lf 97318121824393) (lf 9371702673355143708688) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948559) (lf 138552693194836) (lf 16174948559) (lf 16174948559)) (node (lf 139104396091621) (lf 107761535320076) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927828394321764490) (lf 3473791) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134152365310100) (lf 105563317338136) (lf 134152365310100) (lf 134152365310100)) (node (lf 5973385289) (lf 9298240000213807661152) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 130851816718356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295441557) (lf 10940039198) (lf 14295441557) (lf 14295441557)) (node (lf 175926222979120) (lf 16643981340) (lf 175926222979120) (lf 175926222979120)) (node (lf 1826975) (lf 129756533588076) (lf 1826975) (lf 1826975)) (node (lf 17114816755) (lf 15973220462) (lf 17114816755) (lf 17114816755))) (node (node (lf 105014166282383) (lf 1080969474624847936) (lf 105014166282383) (lf 105014166282383)) (node (lf 7969930299079227113608) (lf 9150512888952648220702) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 9127264264) (lf 16577847527) (lf 16577847527)) (node (lf 3326229) (lf 134151828045866) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p35976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc8515207895e1552902c5fd0c91480e6ec8020a403135c1f751ff8ace12542c851df86b2477a8fec073034d47e62bf91f8a3cb1db48f28e46a3f714142388584a3f30da484651f78ada13228fac8f911ee46328f9c55d231146c6427885711f2228c40c88a1236207b288dc4ab223547c68c48189114a07b4411c85b104547be2b384970b2521264708848a3db15742849189035247ae44e91e991c220128f3c7470e8616fa8f2c1c5231545268a481eca3c723c44778792a3c31db48c151df8efa1e828eec4dd100223e444451db909e215c47c88a3103222840f6852b0b0d460e1b19183231945168a288f6a3b3213c1bb51b98aea15748dc51d78d3a115a8eac57d06da080c2a987b8a34f469c40c51d388a21a9a3bfc7810efe16fa8e8c4af0efe1bfa8cec5d70c912086410919d06f5473e2be878306de1efa8e6c0f308b1472e255856b0991472625584c8a38f0eb426251c58902103421a51c38ab615c4427889911da0dec2c486c10f2547062eb8686a37f031c0f251bd895613128ddc8a3114146e6284919f0b0d46de0f191b5901e200a84cc1c9031244fc0f640a9a13206a2053c0a7000a02a28abc63322ad1f3e2fb85d70f9d46ce34486caa363134c2c351af8c161d9a8d6c71b0e5616fa8aec169094a45728d5c6950d3216fa8d4c523037d459e2ba9166a34f23e444c51a58e6e1d9a8b3c587113223e440c88f722cd45fe2ba917ea30f15e48c351a383aa03ac100516b8a0612948b551a1a10a467e1bc88a1233b228c42b519b8a3e18f43b351998eda42148c591979132465647c88f6a327041c0f051918efa463e2b786830f4546362ba874106c61eb28c5c5750e820d9c3d651898a12161a8c3c5150aca16528c2c7ad230723dc47c884f06f146061b2857722ff156c8a1916f11de1344478889b0b0d45f63a0836322dd457e2bc915ea2f70f1c2025179a14e1e428bbc8f111dd45d68539084910723844415173894a13f425d9171a15e42128b7c5750eda450c3d6916d91de23c447d516b897606a48b4c88111e2200a8b3c1ed09b61eb28b2c7830e8a458e2be836b0f71458644088f11035457e28d914ea2bb12ec44188e11022078a8adc5f70f6d45663c88587214f429c47751578e8a15f431385bf0f021a543db515589561ca433185bea2a71c043c847238e2e1c8c2df515191462082407c8f1101d453e2b48594a29b228445188e4a2970d84847914986f2451e40c914591f2213a8a1c76d0f2145060e4908f227f078c89ec81911f2203289dc1972119437e2bc90dea2731d1489bc72d226b14543b151338ad60eb426351318652143c0d6512f816e4382415c07d105623a43e9512d8c0e181427c512b8cca1a92894c8e5224f228c40451258bae191a891c12901ad44262fe9108a243180c352443d8c06199421e824ca23f17f414090f6a197138c27290caa23b17dc352511b8aca132288cc51f0c861d9288bc0bd053544562b687a087570e541d54865912e2192412c82f1049444e20e84310aa944462168554a21f0f2c01043a9872a12d41d448d78bb219223e7c6cf0c911da63e788d68ec31d842728768916b236445a510d8cb21a1a885c1db03b20082884c06104991f7e47587dea20f15bc3d0510591f2236a881c5b50d491f063e08002a203018414d85ad04991f0e3e18002a1ff178c34350fd8d721872879d0f3059143ee1ca85d1096a0eaa41fc42b08321552405c8e9107d1f463e8880a8f4f153c21c479f8f3e14fc3d350f990c6235646088d48f93055437888630f921ff446a8713064a05c287bc061049520be474882a8f8b1f1441748af8b461f3c45750f58736018c22a860107a1197632d865d0aa943ce41588e9107120d64758834a1d309e411890f1048216942d390e8a1e30014003824b0b5a0a6a877c65f05351e6e3cd868690871f2442150ed873201242f483baa1d720b4420c8eb108143a6125843d801e0a6a21bc43d0a7a10da873c411087143963f0886191b22182871c231009217a412050e18cca0a6a86fc5650a22164a86ec22d00aa091286dc8f9103104062ed864481ff03fc0078100a1b301442f78244a1af0a4c14585dd0c8943560618554a1a7180c32c86aca1a31cec3ad90cf86fa433646f88e110a5432e2bc858f0f6e153c22b50c9919621ba327c5790a3212742c9464d8c9e169432650c7858e2c22862c5790956144427c50c384ba09446ed50c18af2146c2ca50bf8af211f42068458a14315ec85050bd816e035a85dc6650d4d199e333829aa1730d4c85bc7870f0a16fa85ad0930412101e0ea80208803101c27184008cc7198c3308554a16714840e050b18a42070a857c89b0c4b23c444046238c4a166c31150ad83aa0312855c88311c22042854c80f214f23c444d50a582fe070226ac4db09aa1eb2851c57b078e103423d8458a1430f1c22e509f8f061eea84ec579091e159c2c8509b881a10ca355c36b17c91aa635585ad0d51426640c88f91001425e29181c2869b1eb40e2c821114624020ddc1c509ce06ea1a5c34d0aa60d2a84ac5eb0cae1a4a849c19b03a60822848c67d0d0a16fa847c57703924222846c1d70405422e28783250ead42261b08e46a10f1adc359905aa10b15c427e85590b0d391e0c881ec9bb302d405c85549b53376401680291b51376672380251bb1) (ReplayFast.packedGroup 6 0x1bca435c8e110d5225e47088de911723c4445415991e2056241bc8f1106d213642688c2912b213445c487d909a21f2433c84d10cd21ee44b887a8fd3225c3f447d9912e1f623fec8c10ff922464748890878b23a41e247c191d21f02449c8e911791f8e47487e28de7233c37945a39156168a448c8a70b45223e45685a2911b22a42d14539912a14e2445c8930a71137644784dc90d7223426e4869912213723fbc88b09b90f1643483c48f9b21ac1e241598fee0562001c7cd00051f1e3e380028b0715c42c152f1832207b62bb81ec8b0b15c42c251c78a2615ac8e347b18aea1ec2845c73f211542262bb9088a2b715f48ad51ef8af247ba919c21d246544ee2bf913aa1f700cc87d51098466442288bc235222d43de11990f6a25f08d489752ef8c0642ea333c2350ccd427e2be909e87770e641dd46ff895e1bfa0afc4b102bd09061188240849b08cc12645978af2165a2cac5790b29164e2bc85928b2315e42c8424b8466092a124c2330491091e1198246899b12ac26644c78956131a265c4ab099511662bd84588b3315e42cc43d187360f4214dc2350535116e2bd845a88af15ec22b445d8af6117222fc57b08bd1efe2be87be8f6f15f43db47bb8afa1eea103c57f040d08062bf8200a11b15fc84642038afe080a102c57f04091ee62be87b88f7b15f43de52718a3249c2936c77724d947463a491d0a23f08cc88f509d8a324272849c57f21254bb60ca81bc841315fc10452eb83d614d422352e9881a10e2973d1a300414b969148756a5c7051405352e1831a0c628adc74b22b5131630c84c4a5bf19e491252dd837e070c0bb922ea34715fc8d152d5873e19b421b52718af2159c2478592a3ff15c41909270a3e707248f25189910a23d2450c7010ec122062bc91fe90df177432448098e8a1d8c3b3871b22ad20162b891891142227445188e111ca201495647598ae247ca0d5c0770c3206aa262c4ab00ee143c19592d509b6135c0d688071012232c451886f11ca0fb43ae839f0e0213120d5c50f02d249043ac888109b623c440181aa8eb3143c385924124621d6296dc0eb01de0082920c50f0ac64902956c50f065601dc30c92aca5b3065c90745878ae2161a96bc3230e7e1d5a477c8ef0f214b56255850f06561864969875b09b2238c47288cb114621bc40483ed034a0e7c0b084c6a5a7143c19580770c3206b4894875aa5a3159c23e8432a59f15e4107913aa59b23743aa52cb8aee06240f6514582c24722882d14506ed21ce8828872a5931dec3bc85bea58f1204219486d91c221b2948d2910ec149ae40288e110a60de242dc72724d5205e42d8816a58b15a490852ada55a06b2961c56924414b0617a81be91f31d6c46d88f791f215d447b87aca29f15e48a752bfa29a1d6a95ec7270ec5459e8b384d309a20d3295dc7270ec148462bc8213242147362bf83c7090e473295cc323256f1cfc3ad44c98a2e132295ac0d5004112e625284b8a5671df41ad918ea56305a48b552af8ad24a128a3c577228d4ab626d875aa557203c42852a9877e0fba953c16123ef14548fb52a586c24a62951c31b05860df2950c5230ec54a7e11882faa53b1d9c2fd84f8a5371d143b1528985f64a2417e47cb8006225c3e552998aba07248f8c57723e1132639884c8a52f0d2c0ed90e1846a438294ac5d70b7d4a4e0c481a89033226447c8819211d4a46367879ea51f05840f14e478aee0d9c723528d84ee377a945c4a502c212ea944c0450481475e1e391d69bd3203c3f74885914622123fac85b0fe937767078ddd04ae37a2943c8f910e54a163be835b0e4e1e82941c03701ad4a062b490ef8af2083c28e8594835f08d487741a5835e134c0d2527fa32a231293ec5370a52078a93dd1e910a547de25591f6a38f12ac8e35133895644ca93cc04301ad49de42c837ea4eb0d8c1bc48c991962322939c4e709ee1d8a938c18d23d949be2b7879ca4db15f43a287b8a4d71e7c9358762a3ef1c948fb52178a06485a264c4ab0ada1322933c1970afe082c10081c3037e03ac933526b8cfe19e48f352698ade1e8a933c175245d499645088a310ae0dfa931c485214149860b481e2a29315dc8a4524d89561322477d24d11dd497e8bb8850869b15d41a6524f8a1e493a92ec50f0ac612940b4870b0976496e9188756a30b15d48c25241894a05a49205259830205e401052578c260fba92ac56d0f49494e2068554a4a3154421d52138ae2156c3b69212a49f06a48948756a49b23c446e524b902a228c47a52498ac205a40c4916aa40348043aa434d869a07b2923c517037d486e2be921aa48b14fc2a0834ea4871294920c70b097548fe30986caa47b158c287870b22b9451e0f6914706f948ee22880fea47345141bd52378a2e472a91ac099216148ce2bc9210a463189446e522f811a0214010522d85a20e428b7c73b22dd45662b885070ab64562423c8f9108d48ae46e8756a453465446d5227877e222647c888909b948963a4874b0b7d488e29b918aa44315e424d85190b21216642d8858a43f23fc43bc8cb10ed48760b4870b22d5486e3bb87b8a43301cc0d651158e62445290bc169035147962bb836723c94856283855d0b0d484e3d691970b0d48462508596a41f15fc1b7908c899305fc264520d8a16482e309875a8b0714142378582a413)) (q (ReplayFast.packedGroup 6 0x221e3458e86902f06240e4850302d2158493a84bb10fe221c86d8817232607aaa19c1690ac20d9c470400390ce000aa18c04101ad22ee05e88baa85f175c3b0542982d250a2a16c493080150ae32f90fea8530c949155427a6e21122a12c53d0b21508e1ae87270712506c3cf54218e02225c845541fa6a62262a0ec47f08b5506e36e8760a8330e742aa54178bce1cd2a0ac2cd0711504e1af8388a82346ec84251fba3f6503e8a69084a81b15642c2540b8d3a115a8d3d1a72109502638091de838b07143d854078e164ce2a02c5f70efd44a603986132251500e3bf87b68cd319a4061829aa803212c4249151244723f491153ff8e761d5a31dc6310c7616fa9fec5df0cb216fa9fdd14d21154fe64478865074d4e5e071939704754fde07181eaa7eb22748f48899108e06340d481ad02c201ac17e829305ba090c18b53f384820014125501fa03e12d477553f18d421a7c2df53e98f6e1ee4344835f27d211229f7c1c91c8d4fb60e481eca7d712dc918d2310ea94f5e436886b07de06149eb53e990f2208c0f753e78eaa21a643488e4a7374e6c0f553e59046239a9f1d3d127c342a42c353dfa376161a9eec19901454f6e05980d6a7b313cc20253d780d6070a9eac3c708ad4f4e8d188f0a60f203c8bb9306a7a307240f153cf811206649d152df8cfe4b7a9e6c4990dd94f2e27b81bea793154421c53c7808617941dd53c58a4618fc3b353c3812e0b3c14a53c181e200829dfc63f0ec14c4e98984baa77b0eec2f08438a777018412653b98c324ae29dbc77d276b0d6c3d2509b88fe426a9d9c09703754ec63bb93af8e8a1eda9d6c57f09e613a43df81f90aa94eae27184f503814ea63a0930aa74f18e42df51b381b204348d9845ea40321b444b9200a74b06140f553a38a4607029d0c4f703854e7e43b889ea73b065c0e1539b89b2111a9ccc68b089208ec26c93978a6a07aa9cac39f0e0246f29aec5130ada1a0c2489133075a4d729c9c18d064a485a9c8c5f70d4d496e92d84baa42b01cc90a538f8aea06343a0886912021eaa9c6c445243e1eaa9c5c18901c6069c9c4d1e9267534be6978888a70f13dc1015385877e038c9c2933aa4eb49d425d538590da0fba99bc86d07d50fc62868701099a0e7c1f8933707d54e0e26c81aca703153c21d537f807a02829bec0d904114d0e9a19216a6f7016405053798eda4da639d9368a6ef0dbc9bac7830f714dce3dc87b706be1a240f8823b26e321dc40f536fa5921552945c70125154db63b687aaa6d7136c3ab53698d161eaa9b3c4f30ecd4d9601e8037086d4d8e2a7843926c310cc02183baa6bf02cc93c535d886610dc208935b807e035a9acd091081e10ca9abc5330f554d5629b87aca6a7436c8ca9223a446391a9a8c4dd21920fba85ac51121694d3e8ee81a68827104c34b8456a69b1db49a5c73b0f554d261eb8754a68f0d242aa47f7a31648a484543bd894a101420083bd073e1fdc31284b6a2534ca489492b6a68b075c10453438fa2240a9a0c03708694cfe2d78734a67b02f4870533b903a21d484c5339a65244a4845533789b21d4c0d652158c26485299ac4d907d548561f883ef073e136426b81a70eaa058490a53338cda1b22998c73b0f5945163809144a56f0c9495b532f878e1162996d2c90f414cae2088434a653063419281aca64f1cec9095325877e111a991c88d11654806385861324014c862ef8686a63f103c2aa531d8a36166298dc51b0b214c660c481c903d542be2ac870b210a42bc25b53178aba161c0e493159132436c0f553138c4a226c2c353118972189444d8584a4af0efc92b530f83360082986c73b26171db43d6530983ae0802983d27d0f2145ce28f864322e6100a982c60b0ec94c0e2068456a457140c385855f097645ac31284db24554c0639f8503094a1c2c2af908b11b62374444862507b212da97fc535088d4bf62ac870b25f7161485784baa5f3066c0af52f78cc61a9a97ac35f04114bce3bb87baa5d71f2c44743db87b6222296ec50f02d2490493ad169034d476e095808f11a5475e44b91d723b60e7c90ac70109991fe63e087f8a3f71c2c84551eda29a162a8edc6130eb9475e43688970c260fa426b875aa3631ddc3db517389e61d928aec765073e182c1f45155881a1162880c7c30fa943c601c803d098d017e02f84f8a1b30edc8de50c38e02058426550b58aca1642852c71922a942662b992ea91e3145c96e48098a462022475c57123d923a62b891da91c315dc84c48df8ac2457246cc5712361234e2bf90b4919f15648b948cb863e49d2242c48523ad230e2b891fa9183158c8a148bd8ae2485245dc235220122e62e683aa887b08d421e48ad84b6430a455c26321b1228e11a90f08f67145c85246ab86d21aaa0f7c57703dd162e2b8858a85bf08bc16f42458456091214cc22d05310e9e1ca83a6874b0e541d244478ae6111a25dc4a5097512de25284b68b1315c42c447ad8aea1eb20f9c57703e507ae2bb81ea83e315dc0f847af8aea1eba3d5c5750f5511362ba87b2889715cc22644498ae6112a222c573088908ee2b98448845308a411d4869914621a23f9c8a30fe5205645188148faf23643eb488d91d622323e1c8eb0f8522a647588d290bf23ac42f47fb91d61fea413c8eb104d229e47588ba8fe3232c3f846f391c2) (q (ReplayFast.packedGroup 6 0xbc1d390e501a1019e033806108b154a632f9116a3a7196430186d123a5549e2b78554aa4b01f4a91c8670fb5548628e821923dd547e1df8463088d547628a856d0e4a46f234dc69b079a115aa8dc56b081a11fc34083b7086542b607a90aca6df15bc9b743f787ee176c01e83baaa33148ca8bc17f2395545628284630b09535628294d4aa2714142c5550980c253229cfc4690d1654243d584d109ae16149cf8444aa1323fc4808877237611142678584a9f7145c046817d037953e6282846f11ed536672e8f9b055e40427d1c6390ec9399e09b814508690b761ac82dd0eee49a216ec56f05b937f60b491fe9bb70d641c5497192960c944b84a1b94363ea47c4825f1bb5286e50d825304d6379a50dcdfd04aa3f3a16ed5091f4616dc00d829b05b925c650c894b256225ba16ec77706b21e8416e892785da0d2a16ec3592a123e8c336800d00360b741c580d7027a0e2216ec77706b2463c2be95091f460e7490d84eb0aaa1e841cc85b705ba1d2c27b84e50f7649b421a84611cce51e4159838b222a0bbc0a4892708fa1a9a493c689298a070403589d129b2249c50d89710ab213f406794faa9b3141ca6c8a1912de2494a0680cf29f1536628394d90b155446464889ea9b3536444f5509846a0d6411b834a9bc3002c00c80d696cb2e6430a8b6496db2db43098b649ba7374c134825d04ea37426e9cdd304de095c6f04e69aa12405a6e9ce691ba554267db82a91cf93f9e7d98e750552403a7d1c3590eee54242b786850f45399e7d18fe70546399aa79d4f31f6d543e7d882a31ce554360a48f68aa130d6490d87770f7654249125297aa1a4a5c72b82a51c894a5e1539296aa1b39dc7da82a31fe5542e7398fef054e4152a84c6590cca530c3d15507a9861e82a82c007002e060aa81c6cf224902ee0fb80bb01f154060da809ea9ff004c00a9224a9fb178c12052fb89fa4beaa7dc58529f3048c854c7f51149394e1918e5285bb0b7485454f7a9e63e9aa7ac47d0b2153ce73e94f185463fdaa33c21b229d4afe7d88e730552403294bc2af1f2942a61ac87770f764a5c1a74fe99bb24d6a7dfd0a903c9392e7d08e4b055a3efa7d2d4670eb53e4604480209cd3098c7c14e538a0e185495f85869c83394c72082a5054639a2720cfa5054e3902729cfe91f220abc72953bb9bb2528406b41e78c064eea0efc1df0a56079aa77c047004153b62838586a9d708eca74c5270b09539e27391bca9c713d40cd819d29c61162a72c0f729c703d401054e18e02471aa6fc50908e201cc2c591eb26514c8e991861ea9bb011402484c6a9b716c42db86a6a99309343a586030f7d51761af8689213d516e0c8873f0a0e0d9ca2e941fa83e161a905c89723d253228f6c50708de47b490551338a26471c899870102c2516a117c22b045e0c5aa6cc8c90d91535e2968444a9ab156c2c254d3903e21dc40e857701c60efc43594d18a5a111aa67c50f0351533628885650b2944a62879128a993143ca64908aa99714cc22254c9a28a06a2a63d1950f55516e39f945aa98b075c11054c38a7e15041a841c586ce07149f754c1893e190420254bfa25a0932688c573031a1cfc28783bf00e6521c68891dca97b105401054bb8a2644caa5cc5ad0c89528601f8043098d4b6ea5092da89bb21dc26e54b78bae0a3a96dd2db080f52841038205033a101aa5ac08f010e0082a59c0b301f952c62848586a2c71e0c8b151a7832207241b391a703d90e361088369071952be2a78432a95b0da40eb834ea957075c10254a989ce13d420154a7a34e4bc2a52d08b229a1d62078c3cf01e21162a3fc09b28fd528e3a09212a943074c0cd8202a627156498952f983a64be2a4fc3690409527630f807d29371f6445b549983a61552a4bc18d11d55256380924ea9271a2c3d8530f833a4c3aa45c567291552460b485030153072405453878a02142c59151d5a70e165427284e723a921a6434875aa70f150429f836d270e0db43dc52278ae6489aa2cc56728b14d462b983bf26a1523e3098f7aa56315840c692b0a91b0724965548b892e165aa44c51909361662a43c50f00e64ca2a42c73b24b9520e03583fea903509c0f9538b877e4e2aa3fc641093e1002a3cd479290251fc7f05481853a0aa472b547f85463972a3ccf9b28f23e52a3ec29d05563fcaa3dc2a5202151e614f8e4487f3141c1fc40a9831202a4965538b80e64e2aa3bc5290b0d51d63d89473a32e16121fcc5010a1e2cd21f9c3f907e613e22fdc5fb0bf213e2592c4fd0a0613fc5924ceb9672142467554718e8223de47b8584a8df06340d4546d98120d9c67d546ba312450a972c76d25ca1eb2a34c75728cf45342c254658a1e225c8f4875b09b606a2a31c34f0cce0d2aa30c0070535517e2448596a8bb14ac294834ca8b706349275459892a165aa2bc3e51ee1385e70b8dad02263a62a2ac4750b11514e28393e0a7a315749e8545186c206444748378a5bf1ee43dd874925be46ac9b1c72f0f3d4b0e9618569092a1a0c9b1918ea89f1a0c84d544d86ba1e7aa25d1b7034d512628d888091ef23dc44c543f8efa50faa23c56f0d0610caa22c2cd28870da41c4544182d223aaa1fc359231d50f63858756a877147c31e83fca2af455c3b054398bfa0932a1bc499029950d644883d71162187a8c9c0070141) (ReplayFast.packedGroup 6 0x320ab16c2df21d622aab15c3030bbe1be2b14c70b0f21478e428853723c52106416884105bd1efe3a587beabbf436c8ca95deac4f026c20256258c060a4ab11d12d049558862d485b10c8d1d362d885bb0e9a2db2b0fc5a90b621912b0ec5fb0c89586e1459109052956662d8839b0b6e0e74acc525b8a02496ab0cc2832c05585e8ca87b0ac2b1d5c46d90db232a4d54965561387f61932b08c0b301f10196123824900ca44b2af9c36b2be6165257ac32515e9583e280924295eb0c8c57a524f864a493ab06c0e3088d582e02c809eab6f1db4adb56098b4e581e2da8734ac0b14042878b36ac07179caad55ef851a57bc14a55b7ab6e4c32b00c4e10aa957fe3129242a78303b49e052d385a20e3a5fbd2d317ed57f6246845aabf7177c39a4083862a0c6416f85f50105488e40e9222abf30dac84f55f786d60e2aafac36b071157ce2729374a1ab15f43c190d506a157c61929292abdf017412655ed84620be2af5c50f035a1d6c03595e98c160a4aaf3c5e70f49579633687010f49578e309861514e945ee002800701f1120e28c848322f5578615d837ea2930d948a485372309577e99885372595577628783290eb54f2e31586370efd2db61cd84ad09f12d965b2861916d94bb628b817725d9057e170819502bd411e27293ca9dd3402c80a84b51dd13bb68238eed207f12d481f55db80b200dc05155d992ca25a401045a382fe4eca041c8430b450206040800101054cbe243932eabaf138c2c955658aea4654444852f26615406245859309c6139c22c8551040151ee2ae941e9ca71cfc72953398a1e4ce2994d565185500e601c9500a5f7156497d52b7853a51ea675c3f919d542be27e90ae8de7143c95b44a98a1e4ca20acc4a902b1129e25386f2878b0e5c1e247cd872e1f32ae0c57d2b8156fe1ae95beaae31794ab855038eda4632a7ac5f72a0542b62b394f4882b105485653878a1e4e1aaeac51b253512162be8484917300bc45c531189fa156498855c9832e5722ac1c5112b05519e28e9466a3ab08548ea55d38ad24c6a88ac77d06b644528e8c2e323a148762b1921caba30c7c8a555cf8d16532c3d755cd8eda0d948b354bd88ba116c1e794bcab97160c237889f11921b32ae4c20d23f1571e3a587490efe46ac3dd55c588c60efc22246f986060be437c8734aa4f075c2bf877d2a4d570e10581970386468c91755c1895a0e6c291874509f156fe393879eab7b025c32455bb893210d2adcc74129f156de47d91770f194b461cc839d25a156d62888565237956b61ce85b7073616c424595ac9f170e641ce8567092e10ca6eec399073616c42d48519093a0ff41ff809b0c8d374e6e98ddd04c609bc7c555b38a36159c2ca55b18926567aad7c39920df145c0bf84c6a0db41b481086b520dd56b63528456ab331a9422f4fdb850609027ddc5530f45383e4ec8de78d1627b26e9ce0f1fb609547dd48ad9ba656644568f8904ce379aad5c3990736148420154a9a95242c2a87d50f1fdd56a624c9446ab4f0d0c2aa55a58efa1e8aad1c77d0aa9568623f944787320e74a23559f87320e6c04c852107fd5676246959b873a0e6ca0555999ba637dc7ce82551f9150ee1cc839b2875565e2ac8fbf28195656142957cab27065c8d455918e4e148c94d558f8652533aac5c0ed082a1162ac1c565098d55c626183baa74f18bc9d348df8a06237a3cac2bf0d911e3e3c785290f291b2633986c8a5fb141c97e55558a5214dc8f84d63877610ca6adcd632b16356a4f0c9e113ca16fa9f9c5fd04f217749f94d8d85d60d3a3cdc79b1b1135de11b823506a5357e05b81ae8f371e6c1b985790afe357cac18d409abf35dc3cd83731a82359c6c69571065e55546af82f1053a354a455c22b115556362d6829aab170a746a55589808253f2ac3c5a70481561627e941eab0704f41125581a35a1d92abec5dd2ab7010412055558af213c42bf84e12afa06fa694cd5f054634823cdc79b06e615f42bf83711b191e6e3cd8d411aee15e42bf8373044a04c4694554d826203faaa1c5fd049154e637882de9b3f003c14d479b9a821e6c1b995429b3717741438d95807609023cdcd210f3636346bbd54d1acd346e04b822290535604414479b86e6556c08281431b1254e46bb802d06e6346c135804f2aaa01e43ea882704520abc15185c10b92174c6cd8d5f1b2a367c32f86dd0f3555562bc857f2aa956063ec8078aa73354c1b9857909e215fc2709538aaff1f8c0734a5b94a2297c531945b14b555f61128137038155ee3458c74aaf3180c12455778d162ddaabac061048d55ce5ea8c5301c62a0284ac441212955c62bc857f044555be01c80a2aadb0174125556b80ba091aab4c05d2acf17f412555658af615f4618868b1849558ea2d8b4eaac3041c0278078aabf20bcaa24825904a5512aaec5051931556e2bc857f044955662ae8505283d555e3b69166aaab0684111555380a254faaa8c27f00ba553e301824aaa9b0dd46bb554b8af615f435455498d72551e2f5861eaa8b0154a9f55438afa15fc1b8554180aa0912a9fc5f3048954f602a85ef048954ee0e4855d03c154e617881c1044554de3b387630c4e46b2a8cc72d2a31503627e940caa6b225441955338c0643daa98c51d0b2954be2918766aa5b147c29180a4aa570bec26182f8a1cb)))) (q (q (ReplayFast.packedGroup 6 0xe9cb6dc85f11655b660719396a6671a249995397a72e136422456d78ce65b5615f86ccada71c2c3aa53d5881a11ec9ea46a1881a1a8490354e9903e436c43b889929d2111ab20c57b0d36481aa8dd51b2c810ebe23f840d0d3615ec1e38413240e1a041d7909aa40f16fc85b9206a737038c9cd54eb903e436c43b889929d5502e206847f281512162068484ada35714654515188c64544a8a56c588de5b129f1c55d27c554ee30995caa7c315749f0953aa46348c425d56cf88d2325a901c4ed0332480ab66c3cd09f14e8627293a0a573185495c56cb8d162e1a8c7c777231d4d660b484ba8e3b05a49e8463b8ade124c04d91c7075a1c74200863126b218eaae3d5c70f715b261dc84ccad8f103407856c588c632a29f3c2a51e5d4e968c293e706f10ef69d283bcaae3011cab856c3857a0deab5ac2af1e855ace15e8b08ad5711bcb5556b188de162ab57c56f07a94fae46d93eb11c95ab62f483baad572264a8956a9909a20ca9efd3df10ad23e639d88f882bf05d40af569581da428aaffc5072bfd5a4e0c8836103e1012e290817d00954a3e94791c8abff213c42b93eba32a46ecb4a53e790a2203c93e53a586b63da29cac731223549560b692ea9963096caa94c9986b63d5a61ac237046a0d2a1f6c73124a90f5634193b6877b5ad4b49857707da129438585011932548461a8cb11976064439f83bd0902124c6538c9b077e184c9f343bdaa421404385855f094a0ef464d86130eaa4fac46d888907aa3dd21dec5010e16157c04c85210779490e3548f7e9963326461a96ad03920fb4280870b0abe5a4c84290af11360e7c407862522ee46fc921816127661e3c336843709265aaa61ad69307da5ab461a8c992a42315a61ac49903921c2c2af8c3521090ef61de860b0eaa06ec46e81612bfd329603080209933522cb4996b319322c641f685010e162c5cb2e889b22ee59ca64cc3ed2d665a4c563945903921264280870b0abe2c5cb2e8c35a15e226c1cf880f22ee46fc9ca843687db5a4c2bb96af2a420fb46588b890a0e156c0e4965d1132226c86d880f237e30d46598d3d274a32642378f75090232941df96a8a74b124c04c814b01b207ac0c29234986b5a4cb57952107da2e240e48cb10ab6141cb2e889b101e46fc44e88971132436c24c93a5193206449dc81eb186a036404b814aa74b226c40785212d624e921f6d6932a425b04628856b0a2e168c0bf91c9098e0e7c62b87010a165a4cb2e889d07da186461043ed90da225c285875509ae0fb2b60c17f29754bb69768020a3571edc8e891aaad7f17842ef91bcad6305849e856afad665ac29d2c89b101e226486d856303920264b5781bd01b24e92b5ec03f030521e643c882303d55aee2f0868690d3143c192873f10d1589e27984e50c82589ab5cc56b0aa95ade2409154ad575aac62856b5ad263172b59c3251eb95ac6b498afead5f127c8df814aad5b5a4c5b956ab8e9e19347bd86130c3230e2b54c73f03222222b53c5ad0d0d5a9644b8754ad4716e434351f18ab647c2a1ec50128794ee628593b8ad431404b4d569f8932054ab4ec5010e164b5ab4dc70b2c655a663098ac8ad2f1a24aeb52ab86f64aac0f25695a8ee4cc20afc1d902bd5a4e18f8f5ca77b4ef421a563bac762a3ab48c52703c95a3e049968d82f606ea8a3c3610322451ab45c2c3185d5a2624b90dead0f22444685587808202dcac3829aacdf31d40718a8eacc7126421b50ebaba259bc425c5072cba229442c889d112e226442390db0e7e0c7c1b081911096598c84483190eb60df40f88703039e01542f7825d05be43ac122568588e2048ab37d66f16f50ede39983b709994b5696a878ead0710342408438a8cb0584a3256819f023dec3a98f5cac9f1474b27567f90b20deab37d6592cdd59f615a82bb057a29e2b3dc2bb06f559e693d837eacef033c0f25675857a0dfab39c6730f1d59beb37967186523d72a6ec09b02a543c6898881c80970ed487894a129ba012ab37d5d1158959b641081eca197432c34e84890a7a14fc22b84f30f6d597e44c965f069959ae283965cac1f157cb07566985820dfab33c4e90aa9575e2b3847d2bae4c0ab30c47d0b254cde1db95b4a2a34cdc44e484b8e7e064418a884b23764544b3056658166054ab31d63311b6239486d91bb2cc34224b2fc52b0b0d59762ad8586acb70d7c9ba54698a0e51a293bd27711cd59662b39530acaf595c23684731641595e5228465148d2cc65938b3108ce29229b5c4d326d558f6163963cacab0ca494948f3919223cab29d0c714810fa6309850b112e0fa426b920caca30acc37248139192204ab27c4a10b3159363b69184a8a3141c18f9450ac970b1c64143ed87da01ac0dd472f813a42ca38fc72f0e3e16fab24c0e31605591e24490b4a7d714049f556458f8a1f82b21c2c706fd590685b8554a61b0d9498655b78e1656dab1fc6130de558f6429837ea237144488d510f8736443a9cac66d0f1d452639d91488ebb1f7c3ea43e9912e21b43ae939507d158ee1638c8cac2b214c1be545f8652143c39d83652c29432e34e848928be432c2c856398c821b9ab1bc613192d58d614e8fb6ac671cfc18f8756ac63175c322562d90a644c6194889723d22124379908b2b1e44c418a83190de20554b16482b91560144415562f857a) (ReplayFast.packedGroup 6 0x5f061c083831ed14d8e135825f1f0d0b761b582dc8cff19fc9b15481877e119c0719480af7f11b4a7557bd84164b62a98c5230e8a065c2bf820f2a6214ec29f854109f24ebc87a8200af77083c2cc554d83fe5532a4fc215293d5d9e345976726f15ee62849212acc3159cb3056ef8ac65bbab8ad71511e95ede192920caf6b146c2b4835d2b7f56fc393942f2f55216e291885aa64f141c99357b3a7be0deabd8c76d2f515ebe98f85beaf5b11f4b7a5477aeae22629aac84f28ee23648ca84d126a95eae3d087610ec617e496450b18332022c85841a9831a0c940d457a9863a460abd3c73b06524612bd2d0652f473edcb86c2a51fed4b0e24a86830ad21e8c3cf92c30a9e5c32bd0c6810b7d454628283bf22a150be395942ea7f30e549fc579f8e8a1ef2bcec5fd21ed1c562e88714af37176c1dd50f987be0e9a2ccc51d0b311c5625a83a921f21c52bccc4b5075243e438957978d66110423c57958b5a1922412c82504515e4e007800701455e467a48ea9021238eabc7c00f000e027abc6c25304515e2e7b48f6f07023d22a37c31d28dd127624e97898a321642bc3c2192a6148662869218a21f1484887802101160ffa1b6c36d05b95e160e98200af07086ca98550189165402bc0c199041603bc100404b813214842b583ad2976124c02583ff02ee443c069932aa7bb06fc9ee81baaeff1b7432647fd82e21ff41d5416f82aa05babbece0907ca4142bbdc011002e03f2bbcc6b90d7e420298ac1c9262a1622bbbc23104660a2a7d2c5071f495dd62839316aee7085c04c81ba8c9f084c3275771a152047a8a9d15322355dbe15a8c28aedb0dbc0eb9375213e13dc99e8208aed7171c1f280812a47548c1d3514d8a0e184c2c1914d0ea95da68168753206941c6838902d0d6e409a838c6bb0d7241c2bb3d21f08915d960278025020e01f2bb1c5c30bde0f9c35e861eaec3171cba388aaaebf217c41654d9800e03f2722d4d91c890fbe26984d907dd5d760eb8783239e4cf41a8575b842647ba6c6c28d05e23632a84d4c92a120674104524d8a2e493269cd14f09ce47e269bcd371a721552bacc5070b155d5e943919504755d56385945eaea7143c1948756aea3115c22d83cf01f15d3e02e827b01495d367cc8fa904ba3e12a6cd74d29b20aa473b574d855e0aac72e4e459f6a3914a6c43198e820c629cdd28721b64e6aba5c20f032e4c229abc373077908ee224823b09ae4d5aa80c0f32a02084c29e854108b213d4100572d913a1cec0c68363226121e623594eb11325cb443c444b83e207bc26c84db0a6a14dc225921f08995d263c187b6ae8f20b442f83a6ae8b00942e1974387ca0e9aba0c1052dfa326c2398cbaae7f0d8c91c9502ae7b0d840c895c3839259b298ec4a12639499e93381d32b855cee3a293c4ae730b1c9329454ae6f1c048e55417a82e0bf2b9ac55d0b0d5cce385915887e305840d183f0a7af4e3429693d6adb305a447044d586ca465486d84d4a9d74a1c86d96d8899f207ca758877099e112243cc5890b16149c43c57318ab616229cbc0e321b64a1c97f835f0f7a1a249cb5371a5fe22649b850d98e52145486c550184265402b79c4fd2de5589e24f9626abb70494aed53d78a164f5a905c325241546ce08791b2a77712ac9dd520189fe4802980c18d260157362ad95cca2670c9489954d388ce534aa03c501280d49d62819274a14b42948e356bbad7610d2b97c6eb08421b92335c40f0cd55ca6035864308054d9e27193668d4315f4350571181c631cab06c1912e214dc6071846b2e52162c2958527099e07bc9b8960c90f3134c43c572d8a56162243cc0e310f208eab2fc69d2cbd59feb3f88a4ae5718cc3b244d583de07c429b84d4ae5311ac2c492ff11315c9e1b38c5e8c5b18b41e483fcae4b18f43b057238d021bb2a74c0731c19426623580e30a0a230c1df889929d24a1c84c5721a32a470aa3bc365109e215c4749195237651dc26a571f8c2e572a722c2ad1c895c763a38766ae371e143c393a7216e1d1c3b24eb38eda1e4a222c6890889387670e81131d6530fe53d8073187d450e3809142ae330c6c1be5687ad0e1c42b8bc7b109ae573ab8ad1bb2cb95c4e40091e921b62274b8956cf80d645cab62d6cf2d8a3272b67c46f2d9d223e038888eae2752c429592ca869b14240c483670e82507caaa852b06995c463a0834cae1f14548e5488f864206b2387c7070e1e223ab86c5e50865599e00a801b073603e422c52ffa50e436c07181f103de136497f565f8af6103423f966726054fae28393eaabbf55540c485070e76577cb2f570b863e0d841be570981b2547ab83c411018950662569418ae0b1a74a0e5703836a0a4aa0bd41705f1585eb0b8898ae032a4c2358c96adfb5bf4549847519395bfe238846315295bf6238846f152d5bee2ad9142adf31a0c2488432abdb08dcaf656f789025bd6206845aab1f0624ac750a7a14e1e4a3fec7fd10c55bce2ac84b6ade31034b33845eaddf19cc3c956ed8ce64192b75c40d08fe10e2b74c06b03815b9e32083fca83b1034a0e551b895615ec206847f0d36546a929c57b24a55b961dc84c6a92b15ec206847f0d36426c340867b240d4e660719398a8cb0584a4a51d78a0e184cb58846f113a51948eb56e38852107422b56e1a1461912b6fc61f2dbb)) (q (ReplayFast.packedGroup 6 0x36b478288d510c60bcc79f88b91e8d36b66de8dad049e3da42e68e971c5660d274bd8411e2536f61278dbd1ed217340b882a130824374b6e824f0b9a188474b8f0505e63cfc3a98f469d2f3c4c715c2791e361d4c1798f249b7738ac6dd82791b7138ae13f82831e0136f62e697469b5b186c0b882a70542610443188d50506389c749803702724f6a46acf051c5a3a6401d984e90c736e46df8da31b5a1f2602091228ed322dc3ed8621064a01fa30dc3e500565d821d4c0330b9a0ea438a979910ca19cc2cf88b70c351c4e1308c448c3b1d4c2e6802b04ee0e9c431886511aa22dc38886730c4505c6797861d1e6217340b883d330821c4c78143a980660ea2389c76905e200cc767461db0823c0c8718f2d0e2636f413d861d1e291c4e79698411e061c4c79c82f31e5d1c4ec208f030092438c127817107a619b43898f1504f209f4c148f291e6a609c35f87531e5e188c17888b71d9e1f6401381a330851c4ec208f030c3b0c1c79582e51e5d05c6c208f030cda18746de81710e260a1413c8f351e2a3cb47158f310f9201242f496ad1e721d4c1dd856b249a3b3cb8781a316520f9c799842330620b9474b56ad85da3a5e1838f2a9c5705c4c208f030e260a1479a861d0b863cbc6de83e500561da245cc7530c421ffe459885f0b951da617882f31d9e3ce43b483a88e2718746de98411e0619b48718f310b9a00ac3898f350bba55f41209831008a0bcc7678f390ed243ea389d8411e061c4c3e4c2f11e5d1c4e30e8dbd30823c0c8718f3107ca00ac2e6866d1d9e1c4cc188e2b2e8a1da61798f39096a1f22389d0e31e621734b018f39096a0ea43e48f2e82e318746de98411e0619b4c148f29304e3cbc0b8957d21c63cd479882f107ca09d47678f2d0376068c5794171b0823c0c79782f102e1172e015974282e36104781866d3052609c0208f2f05e63ce42e5861d1b7a3b3c01388b91e625ab425982e51e563cb40aa86f1034605c43ff83070ed23c54389827d305d22e601398411e063cbc1798f390b9612d445c87c99e5a1f241728f2a917361047818f2f05e643ec79c461db0823c0c336803b1b363cd42e188b930523ca4c1386bf1e5e0bcc79c984d049e09ec78a8f2d0bde1d4c30e88b1105e550474b984f824a4f6ac26c2f31e72438c79882e505e23cac7678f2d006612d4c25c7c921f522e6c208f031b363cd42e1803b0cda3f6c14185e70bd23ce47989845306238ac17282f11171611609c9844b0930284c23c00f01ad6116bc980d6a40b0a04902553982aa54e2891c0b32245610e03f8081009e04149ed8e96b0830a9479d583f9e0e0a94796583d90ce1f6c03f5831b06238ca9f3d3e71ec95f762f797dc91733b3c7958f2d096a00bc3e488b89fb700ec7ed583b9e760a8c78958399e5e0a8c7845837aa6a1882c1ad6dd0c4160ce1428760b0633d941538f2eb05f1d4c79a582db05a38ac14e8e26b05b0aa414f8f02b05738ec7a4829f1e7560a6c1482ad054e3ca2c14cf37053e3d0ac13ce2d1c6e0a847155097812e425ab8cc2c12e31609639f9130ad23038c0e480cf0576047c3f687ef2736203cb48582384320ef2c10c85310da47a41f7c3ef2431607e0b4922aa417438c265481f831a482a11dc8231206207c43b80e30d1608eabf2c21b2fc9607678b8f0504aa36faa48c227044a065c9a247c186c20c74a4845a1a61e13e20f9c1910e820d9c0f94449877e119c2244159872a17441d3885d10c6235438885a10de205643e05477a8ee5032998c50708c66074a8f928710ee226447f85850a524cc2c0ec5070e7614cc29388f6b037005400d80fcb0331404972c70b0e764b92c0bd3fb29d9605610b93b2b027157406782bb2ee160460b484b88f3b15b425587252a3a20fc3ce580f84460ef2b0bd6170eb160363859312b0171d149ba5809843a4302c03c16130094d1e1a39346a6b315849ac40c981921f0442e83aab00b1cb4b8758038ac205a40f058018c865f8abffc46726495ff63a29376aff749648e457f98ada1552bfbc1c92b99230692588c0afeb061486d93ecafe708648af57f183ae065c1058202afdf065c1059308afdb148c93357eb81260702bf4c72d24990c9e45e832724c95dc6bb88588afcf0364084820906be0deabf2c3572bed5bee04b81c0ad0b01ccb4256158e025beaa09d1e92c294b2e0e4941325955f8e28f8404afc3114435457438b8e5d0abefc1d70f060dbc1a857dd848a54d430e57db8e761ec26d4c02b1b511efe12495790f7d5f661b7926cafaf157c385916eafab06540ba91a8afa70d7439890b52b6a10843cf519fa33e1d628a3c1c9228d5f4618f9182af9f08dc11a835483e7534c0f957cd858e2a32b3ec2b5185530e6b3e97cd18720afc53957cd856e0ae454b40bf817e03f2be5ce2d020e36fabe4d7c91e093e3e1538f8ead4f1694b5357c99e520a8c71657abac124c82901c19524054c162b38590a55305840ef4807877e15cc28684a502d2158493a81a70e022004403888921921cdc98292a8a34b182c8d2547d892a42d295bc701210f15a43be835b0f414186830908720a61ac482a5061a0ae417435e90609f6b04f409482009f373e6ca3e92b71fc13e6e7cd8fb505423e52b07c5150ada5eaa8c4d1892c1d5f1e81e8fb704a63f5abe2c56f1bb15f0e834875320bd) (q (ReplayFast.packedGroup 6 0x376e1088dda9cdb152c2a284f8812302440a94e55957230640718ce89c87390c72a82a51cd93eee2a08fba823b079408e937d838e4df2769c1891da5509e2b4859080bb194402e54118cba4702a02c1091d814ff60228240a713322c8af8c8ca70b13fc30996d29b4704246d15323800a5362990ce5b1c860a7472a52e5864a4b92985d30b15de01cc611530b80e201d458051eb831a0c94a6791eb29d9491e0bf9246a49f06343a0924e89a35974268930aa63b1a2c7bf529f84223da2944d29f251148e623097baa3fb26fc23189c0a3b30c847ae51b58c2a11a47d25147851650e414a513d849a435a893c2cb070d425e0cb90969bb70da46ed510788d21a2ca3b50c9859e18fc3765005a82224027e7d82510a53cc616383631e6247627e2c2d91cc93de6192818d0e7e0d8cb16837c9eb31cfc18f82c7241a4334b854f53877e119434594cb2695238e039861308e6483447188e52192449c1f74f5184a640127a6c6a920653d2e9ac98110ba25a1a227c44f0d513d1e0b0958e9e7f154421943db831a1cfc37983db0951128625090de9e7b0c7c8a34f3985a63d0279ac17b27553cb62368f2c9e671cb488d4f31a32a4a1c345846d2e2d3cbe1b9821e9e5b0d94225c68b0476038c2254f2b85b23d22794d2390f5d3c96194981e9e431c3438293229e3f084c98e4f19877e1a2c071942727ed3c56a69886b0a624fda788c50d23f93c0e0718467077e06249c492189dab159cbc14ed38a1a3b4603993849d9f08cc118828c9d9b15849304ecb863a4ac246fc1c911bd3a9e0e493d1227a07b274dc4b129313a662b7944e9d2f3c841368f009d2b1d1c31387669d271d1c3a186ed27fa1baa745d1b5034d37be6f78de304a2375271cc779220d38c61688211071d38be10b922c9c57026491a90b103760654a774e29aeda0d6cbef4e218c6a5c8a6f2c015003e067c5b64dcd831a0c74a0992189b933f3c1348fc49b8f4d8c6f24dc3842e4b4a0f5c1eb1132134c2c24dc1892610e26dfc7452f3e50143dc4dbd84324c726ddc5091b7306344474dad8ad6546a302c2492af218143de4af38432166246ac5612db1218e0e49480906b01cc40347fd8a16534a199c5d70d9e1a1a198c3310666444a310c6590da64c820b8d75101fd000ec208f1300063dc43fe8171054261047a482e521c60a9c13c8621106a108c7188e2f060e38a241acf591ea20c1c78f4621a1c609e414282e50c423d4c7ad83071e41188687182790bd23f6c172824f05e60bc435e86211b7638ac7668f251e320f9c31188b1101654e2310c24f0c42370c4318dc08c431884bb147fd800605c4150866d30623d7c7a08f570bd2438c7ed824f050a09e46e28f631e3a01442118f6107ce5d8c45b87d9060e3d341758ed70f93068c013807e82ab17bc0aa46538bd6187c310c8b1075320bc45541558c3e54d486e405d8d6617cc22080e70d2621343f54003b0823c4c02e80031ed20ea417882f31ef23d6c0158edb034605541728f5282ab12d42e68154875301740158f690b9a05c415382a105e218847188e2103460bcc1728e39075238ba310c2f100561734abe82f3050a0b9479f8ed11e8e3cf40d183a9896a05560aa87fc80bb000c7b48171054e0a8474b805d1b7e368caca8dc880bb366c7ad82f31ef20bc41728edb0f923d4a001cf6902e20a9c32982a13082000c1e983e507ba01741788f051c4e36e4310803f01ae4f6c05597931d26093c6dd80550bde09144168299906a0a6202ec00307ca0f4c7b48171054e0a84c2083a91d9636d476a8e211da20a0c01d813901460b9402e8ed3060e3b32431c3071b750ea6c2083a91e251c4e39b88888753000c1f283d31ed205c415382a105e60ea47a38dcd0e2638e21d4c00307ca0f4c0b882a705420ea46e18f3f1c621c4e141803b30890ea625a8f6905ca00cc00183dd07ca0f4c2e68171054e0ea4389984b1c5d1c4e3a984b5008218843e48dc10506028c05393dd00ba06648d485170e263c623e4c4b500661734c254621827205046e343a9896a00cc2e681710542612c79e40039ed205c4150984100063c1417982f11e8e3b443e48f3e800718847b481711d2e0a9c00182f105e6388471c87c91c61000e118860b0b9a0e7c1ca822d0082580c12082f105ca16a446a8139025205040dd886308020ea40588dc31eb23b547a5802b009e000a46ac60b05a60e04b40876127b62a346338863080e428c45cd71117c1000e87c815500050ea61d48edf1b9a18760d1827715e50ea63a983a91b6a3b4c378861c90c73a9c7458e9b0f931d4c1d446219ed217340b882a73082093c3e48023005600cc45c8dbb0bde218c7138db91d9604e4c1f93db1d26437441988950c421d4c17a8f1090c722e46dd85ef049e173415382a105060bcc6e188631b9a43743a998369173093c2e682a705423c146df82f304f623547a38f171e7e1d4c2f7983721b91f267b481710542610445c859f0bde1f247828f1704f60bcc79f8dad1b7d1f2645c85ef0b3e3da4c208dbb0f9209e478d82f30c3a3c923e4d84102e20a841538f6911721f242f78dbb009e167c12785cd307e0e9c43387db00fe068c76582f50c3a3c423e4cdbd1e2617bc13c8e290f923a526dec59f1e0a235443182f31e7e36b630e8f469173093c7b485cd02e20a9c15098411b7a) (ReplayFast.packedGroup 6 0x5a1c2c2889d23d2226c3128899232a16dc2d88103044e45943518369001a007c864818307a60e742569527073226c4345975701b2038406e9345030a26344ba9845143a3bcc0d393591b2201bc29b8158936314241cc8a1f12f205a49ac818d23fe1c040d396cf136134ae51b918d1401255e4a9851f1a6e0e7425695270a12270423585810732003400f839b2d0e43242c28183113222748ca91e9131626ac4b78975031a36ec4ab8643080601ac0d6831d12be45944c68978935734dc28f850907320e6c0b49845143206346dd89ab0c86100c03581ad063a27ec8b294ef131b1a2c3a0936c93172704bfe94db1c1e3b724a9c1030b022704006801f0036005407d9687219208840c1898d0a3e34dc6da8953132a05a44c58d2b0e8a37926dac0e31d512636284846b0b0a226486d800d003e060c2c08221002a02844c6818927ee42640e48960931b26344a98995133f01cc4cf4d918d161d043d54d37892250ea4cfc1691b69266e1af93ec9317268c4e085b70b621a8cb56899a8887118c69b4103820616044e096870886262cb91897906ce1d044cf876d11ee14149cf499f8b025a1cac2962c9317110c08189c11316267c8fe8a38933f1604b4381c906ce51ec9a9834d294e141444c97112b6254724c5c4430392040c499d1e513d9110e2c096870206110c4e0857312a6268c3a0913b1316267c3b6952d13365b4c24c82d1131a0efc28284632a2a23dc6c8889906be22246f3818d126554b6345936d120246ec3ac8583126656c44c6499f933e47f62b79284a2771d042c0968706c644ecad8898d077e14142319515242622644cf9287232a56a4ae7899aa277254c49990c9031a0c74a208994a1930e6428a856b0e5a46f2081c783073216dc2d893af0d4e5b4c24c81030da6598c09e91fd1ee9040e2d885b70f064ebc35396d30036110c00a810330160d7c2c0968713824324ae081851306256c9f690db113254544df50c9893256a43c1980b06be00543a291650afa160400684ad044653b40a781512a5a432488981c7126e260c94c91f112e9379e10b838e8887270422197fd073a12b4a93913b12b616dc2dd85b10b525cc46f389e0ae632824ae48369129e53bc8ff89b129d70d5c8934de78e821db44dc83692b9224dc3ac8899232a1eac6f38e3113b14e7e4b085092b6224ba89dc39d095a549cc28913b2f6227b289dc39d095a549cc2885812d0e616484b95b122760d7c4f694a30eda460c282831b1351110e2db85b129d6110c3a286a7239d367618e9440888753ac108820b0b025a1c1ce84ad2a4e27042db85b10d4636744af893f140e2824500985d0a121db423484429b3b0e74256952704165cc46ce8a31129a25d4234868b0eb241dc44c8493250e465450895c50a6646326ced7310b02082cb43876d2e865c8c497896f0b121424221c68b273e22646ce975708864e3aba1d73104161604b43985730b95cc610585812d0e5d0c4bc894f29de162428495bb913a47a4a3754ebaffa12641cc821104161604b43839d095a549c4e094eb1412257c49f8a070eda617444d880f22ee1e4c33696630866031c2b581df02d227eaa75d7fd0732082c2c09687073a12b4a9389c129d6598cadd866d2e62617444d889d101e45dc8f498611d661e4c4a794ef24f961864a68a1d0a12617e0b4946eb0bb1d64b8857318b025a1c4ba972312f25cc4c2dc76d214d53aebfe820b0b025a1c1ce84ad2a4e031cc2c94eb12ea5ec44bc5859929a5c444a7985791324654a8154eb8eb2226c40781df02c205a4a7798052f622872267c1d7293d07ae2ae81c908d6038c26794eb03d5615610e94cca4c3157493058538c2a417ab10c52107320e6c1fe83ff013a5882c28c5b70b7616c42d489e0b09f1c2c10d8f80b09b1c2c50b584b8d0e10caaddc399073a56eac22c16102d252ec50e55bb8ad656eac21c9430e162532c20ca1f0e1628e2c1fca190e1628c2c1bc70b142160d66f38a36b063383c75256e7858e0df224dc46b08d2249204fc399001a0e6c00a85192dce126c04f582f841648d60cb9234a3631c2c4e44869831a21a27bbc3990e6256d2750cf771d421a2c071892ca29f46c48a7582993ba0ef44c158278426522ac12c20b2765607e7fb901705424192c06c56b2b5d027e04f83fea3631394a6d91b0af3f084cb445799ab060bdcada52cd8f2245dc96656e787320e6c28c849b2dcd5d86006839d0036159c440909d092a144406b93bcaea303f41044fbf819e3efaba2c94d00e62842a77c39902c205a4a778a1eae87118c2348a132da628da969c5b70b624b4c353572388c611a44b096d312dd5c3e231891cab57027432195aaad0f5c3c4b585630ac25a1aa8ec39914165474508570f8ab65c3ab2cc20f2cb120d641a89f0ae2f08649d950978416425ab88d5150b12250423084692876252ab87c55d0ab258b2b85c1972b815b7624d943aadb3512484e8a0eada7127ca1d5457a8ae3deab43c3992d0d5ab63458edcad0f288ca8e8a16ac5b0e64006801f00360054aec951d12e9563e1cc872d2b6954d60e491b72525546e3be9418a9df145439684caa9db4ddc6f254d9892a511aa65c3632945526628b84c6a83315fc0eb9418a903141c0b0980ca8ef1594ad7544f8af2146c5b654398b620054a1c53e7a7ce3c22a1cc2cb0495))))) (q (q (q (ReplayFast.packedGroup 6 0x25acaec806f0a0e162c44e91e907320c9481f81a892d725a40378759113a47a44b59393150d25ae1ab806f001a006c19280d7019e39aa4b4c94500de0e7425694e112861c2ca93894c92af12d47124945928a24dc037836903ae471ca5d895386ae0584177834f0f0652949278978928b01bc49b892f923e01bc9fd9084923f52944b44907873a12b4a9385bb00de1d3c2d48735125e003400d821112120d5c06b80cf1cf51eb60b493128627260c4dc87ad13da0c4c48f87ad00de15fc3a789070a2625140cb874c928b251444c966b117a25d24a2d1952a0625d44a6972d1179241e18987ad0afe01bc3a78907032e145c3a649078626247c48389be923f15b4a8d4907938201bc2319513113246549438f53114a216444e8897113645dc39d87ad0b6e16c4356895b30a224dc4ec855d1d660ca4aee837f0cda182cb284313862650643b5951b13ca2724b99806e8627155c3d681d700de2704205831313ca1db48d89158862716ec3a785a90e6a28244838a1f147261044bc8905032e3e04189820b1259223e44789059412287c51c89791e4a253a447c5b70b7616c42d489e113725ec449b4887896a3bfa431d8371415208ea4894aa8f5b208c3c194190aae01bc28385870f5a227444b840b001a007c00d801512be25d4b5095d88f5b1eb441189c8906b422c86181a890471e0c2b594188f5b1e0ca0c855700de141c2c3889d23d24e4c1b781d70036005441187ad127d208e3c194190aae01bc2838587113a225c20588072d362532403c36f03ae006c00a87ad832e5ef4ba8470f941625849c9894088170e742569526878716dc2d886a72bf103862b392332ec101be03780e1130507ce3438f8a81c327741e1851b0af2270407081f30e1e28243a2980b2e92102ca2794ed06be1a24b6e81851b7a257c4f8886312351c3e4ee916503e60f0c4bc806f1382003400f801b002a159cc04978301f624b44a7958f01c653bc0c18e9083e70f0c2b389dd0786146c2c8849703e62704070891b01c60054037801b01f60f0c4ee94490f5227042db85b114021a8c3458ec883e727741e1851b13826024bc185912b1e11840f98969150e250c0e481892892427450c8f19141507ce4ee83c32f0660244e081f31216038c485892f002a01bc00d80fb0f520f0c4ee89c1001a16dc2d89449213a1a8c4b7896101421a2c0398db283e70f0c4ee81f33012244a0f9c00d07862774bc1801f2b1e060c28d859108c20054037801b301203ec4e080e303921ea41e189dd0b6e16c4a24909d0d461c3c4a084ff03e51c3e071850302d24e2c747868b2db11a3e2bc839d095a15a4ad1440b93ba16dc2d887450d4e5d22070c3c313ba03844f6895b0b6e16ec2d885a9211e208c4819503255e2782070c9dd078616dc2d887452e925124353406f80de274407089dd0d1e102c38794492ffa28da387c20f0e1e51244a5470f8e1e51244b7470fab1e0c740c694491432485c40091952a061c3c518440b93ba1a3c107958f01c2102c4e097fd0f5a1a2c4038a871212242c1b18741063a06349a187b0900f083c22389368f5b563c4968979143e253c16394ef0a061dbe18e967928dd1c3e2b4951a8d1f56cc4ee44a7929a111e18e8f3081c3102c4ee8447094e1a3c070893f2892003400f895f2b1e27ec0c1816913151a3e48d89c128922804236820f127e563c4af818d13f6427449f891b0a3620d2253c01b002a03f4267444780de27f4037896b13ba459451483692b92102c48f89c1001a16dc00d85b101ae033c2239345094e28843518886894f13dc0c284e700de25ac4a2891f13ba27048cd8a0d08ce01cc40390c9142d111ec0d840b80de27741d189d0878701bc4e843a38ace084c86043938e8a5d22081c357071103860cb801b002a0e4a037c9dd0206244c4e089dd0206160403780e107460f0c2059687088e25e40f598351a6e284c0c89098888f102c4e0846b06ce4dc2205c0e113050f0e8b282248747270407083a3002a040c00d80fb1d510e8e071898281c3040c4e0801b002a065c070839381fa4c22070c39d095a549c4f2970b01c227b2189c4fd08d616244528859113645dc3128899250e12dc97d87910f1e00cc29b85330ee21dbc2e695972fce547c22383c327f10386b8595c908d61604b438589113645dc44c91950afe148c0cb8b6d0e6e0e643b687ad0f560d7c34594911a56036469b80e1231a27ec2b596152379038623584fd094a1db42c096870b1222648ca87ab0d1e1a343d69287113a148c2b98393231a24144f883bf2a3e22242058313031e064c070931122a205660b096e881c30e841d187cb25d61c3c253406f926e27740378509138211ac2c096870b0a00348648103002a02844a980e10d5e128c4e4815929d225820acc18d113a47a444d880f113246540b48f1128de27c493e91651b22284a070c00d002a0284284846b0b025a1c2c2889d23d2226c31288990ae6003400f801b002a063407095d912c212941df97fd11121d044bc40e1831a14242b980e102d2282c1df80732ffa53bc3a08d19111103860c6888f1e22283c50589a926b218fc450406f873a12b44ee89532a4e14244e0846b0b020e641cd851f1a6e5a1c8648585113222748ca91e900de25bc4d5818d111e069cb9489ac80df14244e0846b13ba16044a98d3712ae) (ReplayFast.packedGroup 6 0x7ce04b93a283c30864b2740e189e65f8a066c561019a05b40f0409f856a0c9a037c06f01c226e2037c06f013e57444ad40fb858e3cf2070c49b01c2027c4ad81c912666142070c0e1013e2704afc868910f2244cafc836b01f6085c96940e181c2274207dc06f013e126c4ad80e1039203ec1898a2323ca28a207dc06f013e126c4ad80e1126e143c07d839922c613944e888bd113a225c8f4883481f707cc07d893683e7610c0f988bd113a47a49c989c883e7613451140fb900e247c50b40e1893601bc3a785bb0b5207cc39a98550b76126c2d4806f0e9e07cc1cc87352b060584a3b85650a221c0407083c30b2216dc2d886a312b6027c00a81e9003603ec0e4849b00de27040068461091e02842c5891d124a24b42858613071a1cecb52458b81c61ff42c5870f0d165d146d9458b9296162c50747fd9426253c2c5c50b0b151c3e0719767047613649fb41f3a13a0e64ada809f12b6072424d806f138207cc3878a1d23ca5f9450f470f92b62704037809f093607cc2b984a50a021c3c1df87fd0e7e0644435881d27de5f9451c47fd80de027c24d895b1382613c0f9470f83922844bf291e5142507ce1cc95b5001a007c0c181f31282218c5058169102e3b7c10e891c83e70e64ada870f01c24e1c006801f03061d3cc1f961f0c2611943fe8943031207cc7688a8683e716dc2d481f28ffb1c2c4a681690b163b6c10e892a8e1f00341cc95b5003e060c3a787fd01c2587c387894d146205a43098ef88e1f00341cc95b5003e060c3a7961f0e1e252c0c4816925ba3bd41f28ef88ffb0e64ada874f01c22864b0f870f8c2641fa2c5c4672715126e24d89d100de027c2c589b905ba0c4a24dd4d909351a3e28e821e8b17126ca6c89d1013e5144037449b813e01bc4e0858b0d1e1c3c16e8907144228041de892509361ff2483c70f05ba1a3c2c5809f00de27041de890713fa257c48d850701c624260c89316920f1c3c16e868f013e162c03783bd1382244c23689d10ffb0d849b8470f80de027c347831313a11a3e2c5806f138216dc2d8868f0d461c3c3fe8907263a25e2483c09f03d201bc4e0801b002a241ca338a090d160ef407d891b01c63a92483c00d003e3ddc0c18907141224fc4fd868b02d23b72483cf770ad2477c380931d129e287c403c32524911ff62b48a0128ce477ca66870112e11c3e2db85b10d46027c0f4806f1382006c00a870f26ae03ec49280e330611c3e04f83730b6e16c435181e900de270400d8015077a03ec84e8373077a1d3cb0f8ea10c26284c796891c8d1f453c2c5c06f013e1c3c2c589d10d1e071c3a7873f06c2422418f881d21b6225c42787fd12de5b9c906890b1bba25823fec06f013e57442c5c70f0b16027c03789c113fa257c34781c70e9e15cc39f81910ffa246ca908ddd1eee24fc4f889fb270e0efc25291dd27251ff69fb909d0ffa27c2387c58b013e01bca2889b88b17027c03789c10b6e16c416e86a3100e141c48389090936162c44c90db250e1c3a484c95b042e0b743a7800d0b6216a448482cb2872050c12086471c1e374c4d349098a0e5cd444c90db06b24b2c49b490785ba27b2482c0cf023d201e2db85b105ba1a8c1ac877d013e24144038a290ad2519c10e89790f423ddc4a7892d0e02205c50f4905944215a4a33821d0f423ddc4a5896f124a1c0440b8a18900f027c0f489c1001a007c00d80150d162744a33821d1eee03ec0c18ec91dfe038c484890b02d22a1a387c49b13b24e6448944a78c2a0ae43654313a8b627b204fc3131306075c00d8015120e241425389c100de260c3878807013e075c347893f140e257c39f832524ba53344fd4907938201bc4c1870f100e027c27391ee920b03f4a4f44a7938201bc4c1870f100e061404f890703ae1a3c1b9874f073200342dd801f0b523dc4a668183120a1cd47708f81096a27942538942910f420c443906a920f260c403888f89ee4dda04fc4f7030a075c3478213042a07f44479375013e25344a7873f063e0d8cb26409f87320ca404f84a7120a560cada873f28c9129e39d83632a0644c447e409f801a00544958a39094e0d8c518809f01423444508488f842a075c3478399127e281c4af873f064a48744fd958328ca56d2403c98300360054403836f241e4d1410980fc900f260c0eb868f0e1e15fc037874f0e9a13ec28c8511100e223c8fc908d127e281c4fd8a0906be4b92447c213042a246c49f8a0713f627c44af8073031a4b72403c06f0e9e260c2bf874d0a221c3c1b9898303ae1a3c447806e8e1f260c2bf806f0e9e065c38783130a3a1d32189c31313a11c3e4038982871b21d447e8f528627260c18995c90719102e39f818d11110e361c6806f0a0e16042bf874f1382006c00a836912d208444a98525125e162c44c889d23d203f49a289070e1e061427b8975081601bca76984092eb0efc28385730e76222425289c8925f11acb87490792a625a4037892f120d254e4b4821106d2075c03783990036005407e934509ce15ac8de84c70e02254c49b496b85d60bb4266496986d225161ab838a871b01bc4a28369042252ac8fc84e712d21d3c2d885a906ae449c32382d1071925a61cc839b07fa04bc2014945928a1c048e3894500de27044b4846108d6126c54394470e1624aa4b4c969128a003400f801b002a)) (q (ReplayFast.packedGroup 6 0x100c211840493b3172412b85ef0c3d27461e980a69393175c36d8648937f1b4c4dcc6590d4d269e027810d00f9267e26f96009053095401481a310525e3202ec10b00b9260e2f9954512eb5aa4349496f90621fa40734969a02239741538fe092b7256c15482ad053e3e5a4adc95b1c920a7472c495b85420aac71e494185520ab46a749378b4a169c35240f9802a006c07c491387ba4162229c57b09d2114c2aa45bb83fe04c41c1821f044a1474856954c8b530d14ad344d5804a045403e405d80aa02b402e448982ba060a106d64b151107be99081ef1f320a7c7c941ef85520a8c7ef411fb05a5f22050c06f003e11fc08f89d1003e16dc2dd85b10b5202840f789dd287626fc2388489122507be00f85b70b7616c42d4820d03dd028600f85b70b7616c42d481ef003e25d44f6811f13a202844dc806f07360e7422b868909aa2774a1d89bf30ae535226ac55b0a0e51cc9a640a18142007c2db85bb0b6216a4244c1ef00de0e741cd845901e6260c00f897513da115c34480d9023e27443b6820d13ba50ec4df850512b65cd498b889909b6531a106c11f13a2007c4ba89ed00de0e741cd84570d12141c9a6890123765cd44ad40a1803e25d44f6806f07360e7422b8689023e274405089bf28762774283896913ca59748cb934c8143244c08f89d1014211c47ba40a19282083449b895b023e274400f897513da01bc1cd839d08ae1a242db85bb0b6216a43ac8899232a02844df943b13ba4d340f7d44713c1028608f89d1126e244c006801507a611c403980a11c19047e00f944900de007c244944700de007c86589ed13ba0e6c1ce848908ae1a244f2876d269a23ec8bb81ef13921c2c2af811e83df01bcb23801e823f1e34336896e803f01bc00f847d0ace165c037801f08fa0e641ce8567086a0e6c85f800d0036049c06b401f93b201bc1ce85b7073616c44e8801f023e26e40f786a5131a27b422b80d901e6121c4c189bf09aa5aaa0f7c9d1003e01bc50480d901e6260c4d3806f003e2824079898301b2274408f89b9133e27641ce839b12b60724ac889dd305222f4bba81331132227444f84db08ae588486d889711921a244df81ef08de184c90683750d95282600f806f073a0e6c2408458933f007c03784811431047e00f89d100de0e7408f8983133e121c997959f01b2269e49b850903124c5c4ad499f93a226fc4ec846f023e260c00f806f073a0e6c240845912b603640c88a08823f007c03780f304220da4a55401f803e269c4ec89d11226047c4df893f113e232445287f5113a11d44cf80d912b6241615f8904933f26341b6916513ba0e6c037839d08be1a2422c91e910da225c4df89d90b6216a43a7899e934f16c42d489d913a2244c00f811f137e24fc44f88c9113a47a4436889708ea01bc1ce839b0036005407c894108be263434482dd22ca27744cfc6450c261b2c4cf8a13301a24da4cfc9dd0c2627942dd85a913921cd43859201021a3b1208fc9d912260afc4e8891313b211d403783990736047c4ee851f133e0364b438a11114a1fd4090847b2905047e4e889d9122611d403783992eb2229444f87f51192267c06c811f018e11ec9ea9333086d267e851806e803f27644e889131372007c4ee895b0aba269c4df899f126e0ca4b9c49a793b227444898475003e2774bac889f1192283c037839d0736184c3658689143a115a4cfc01f00de11ecb10401f803e43244e4401f8966269c4df8913001a007c00a895b143e24dc0508183044e267a50fc5b10b5216dc4ec85bb13a226e44d389bf127e22648ca90db073a12b484789832e1627b4a81952713c1269e4e889b913b243244e490851132229486d885912b6287cad589a7211e4a8c4c183632e1627b250fc9b913a243244e4908512b622748f484fd30be24da50ec9d913a2244c4dc89dd143a27942ad831f2e7128763be89d908c22744bac889f1192283c037839d0736006c00a856f283203e423d845f137e1a2491f4a1980de0e741cd845901e6260c2d485b713a203641cc984b12b615ac4e484fd1211284e230850f00de11ec2b59215137d28462c489d0941f26e44ec82c712251c561b29354806700cc38a4a0d86de5d72505c02b2ed528262ae9314940f143caf849fd804a55823d6c4fd0f5906a628781a893e3140cc0849c18b9a43e24d8c2151a710cce32c8332935b01ac6d449ab8a064d624d4c03b2e9d25061ce8940931b5664037498bab5a01ba4bcc56b21b125d6acd806e92e35674037496fa5a201ba4b4d5a100dd136687b85ad222d020e26c80828d431a7c35049618f0646aa4afc5012461254e39d9564929f15ecb78494dacae2cc24a5c1db21a9250e2b796f89283599c037493f8a0a5ac2499c09b298124be3d5921f089124b60e49676925706447534925806e4f6a48fc037016e04ec06b491d85e6482a485cfa904c63e12483c2ab055a389a403d81d120e201c780490784b609646f748798ad65b92431d01f2069201e1328f1a8ffb201c3fe974d04b209847ce4807900e3724132826d1f91201e7c28f8304e63e223fec25104ae3d42387cdff04aa3eb2351c57f0aaa13b41014407846a001c00d80bd080d06f629080950379162e7409075055e3ee224dcf7f1eea1acc7be43c397e22fac3858bee864f5a242b392711ac50c4e90784f7239d) (q (ReplayFast.packedGroup 6 0x46ec3d89493127e1a2459193d5165d062e1b1850906f2062cbd44f55960a2de42b7928518fa5024a524f51869a2f6a79bd76d2fbd3c6606781de9e1f4a1416e8cf8911f0b7459e4611a50a33c21f5d43f166d069678c837d031714a49ef4187911e483a064d64310aa1fc442991e9058e01cc7879219034a048c1f58611030e062c0b380c89e470b1cb3f4f1b8e7e34da78cd18d063a4412070c49101c13c3e039982106fd3c362b485969bc7095c6f14f07871a1a2c1df93d69e0b05f46cb452da71a14b49c74f01aaf6325277cc56724a5114e03184e90aaa114c05f4ef5ab063bce21190b49dc338247db826f20bd3b7e73e90651dbb0a9c7fb4e439c6e0b3ca5a81509a4f349c7f58e4305463eaa747ce8f1f613b6e12e8ed1a1e654f2762c0510bde5272754c4e309ca1822753d769200d3a963be83529c6f0e7471b4ea18a7a15040624e97853e3fc2748c3e516d938fe80b86939c7e3fda2cec59d0d253a3e7f7829d20193a167fb9635202d115e1cd839d08ae01ba246c39b073a01bc2468457267a19a422c4e77a8c20902735c62b0b7d39661ac95a4933706244d5887f0712436c4cd4e51806a17544124e37873638dc0374e49a02a39ec14f8ff49c7f0a7c73e496992d238fc724829f1ced39267f98e3f855a0a8472b4e3d89565fe271bc48d08b1389e0018e371c4e3d0a71bc0031e6d389e14e8f0e920f389c4838f0f055238da713cf052d6a38b26a2c0f32bf9256e4ad8d449c4b15b42664dd38aba374a6f3cde71f41383e32c86cf223935166a28e0f055e3e3a707ce3f054a39426f7c0170012035a6f3cfe5054639926eed031055e39926e9d45303c937261598119021a38726dec2b31c960aac1548e849b6b169499f4db39b663a5c78d4db39b663d6c1298f0c9b67095c1308f069b5305fc0dd4d99a25a55b2018c5d300624baa2d7c5af2205205647a881503bd365e10b808d0375364e39f95dc90871e0c8ad46ff85c61bfa3e5c56b0a2a46f23e3d3a3026e46a218bc73f294a0c9437981630952013c3e387cb108620c4a9c88ab062d363e3c195c69b17085c4a240e1a33618f40704d7585a25a7a6b9c3691c6135c620692c69adf49f43c94d6b813645ca6b1c55d2cee59ecc0981c71ac535a68e394bb0e02058468b4d6381b24bd26acc36328e1355e0e081bb032e08926a8d2292699353e28d90ac9a9b1e0c1aa4d47857a59f26a2c95b1f3e3f8c1518e6091df157c3b683290e761c2c477943c9a870dec42788571a7346548dd84d09a6f0c7c93b875a9a5b0a6c33481db0aa934ae7aa8f6d06223c8a693ce43054e0abc7c94d2392960a6a68cd3a70ec1345e2b193069a2b083cac94d138a464af21f5c50d10da47a49c183ea9a23173401783a69a1f02f407e4ceb99d62bc418f8af899d70c741928c3a988b1b5c36c840496db098c4154b418e2e1bfa598c56f087120ae012882a95eb04a4a594a378dae5f0451b812905b128e628a83ba946f5f0436b82d50b760a1499e8a319e2638ec1518f3a945315ac9294a238bba0a1432446478bba0a143234a218ade10d21ffc51f07fd287e543912917e90fe667583f909fa140c5a043f188de0fc48eb4a1d95ea31f250cd3db000a52ca509c32520792846a6993f6941f5e0497340f9873601bc4b880f90d3a117a4fec8992e6927b628384fd19ed230e2ae88c293cb0c748cf494184463da2451c375207917663a2851b2baa17643b341e38ac61dac29f880f22ee078c8a287908ea7178ca5b44ad88fa10349b092e884d330c41b38bc484cb0d8c647423984720aa46a84251855a35fa11ccd8504ca08e414f8d5d0566031c2a684e909d613b426f82f3055a09441348a1f095a1824a94827b03820d6c1ab832f28560824a1b821f1a7d09a61348d92895b13a427588a284a30ab426f826505e613ac3b2829f1aba094411c84ab09d212b48718c450ea6228e2f18a1f0482228c30447539a5a366425a8d8e895b0ab4179829f1aba0cd41328251047212b46c98d2d1b2e35ac6cc8d730b8a284445b87d9060e355c45d827b1a4e345c0d189fc895b137c13282f309d61d9414f8d5d04720acc063854d095613a42768a1f0c1254a413d81c106b60d5c197942b041250dc10f89e514d62a1c5258a990f82297a134cd990ea635ca132c0c70a9214ec1328a210875099614f8d5d018e152429d8a1f04ca18ac36d90e30869099614f8d5d28560d6c6c2425184ca094412c8d4704ca097412d82591a1e366c6b842659ab20a7c6ae89ed04ca17f44a08235095e12b450c426593da283c13282691ae1283e5098d4c93db2874507829f1aba287450f824f1446438c4f68d1294470a7c6ae8a1d143e093c13890e313da35ba510c549095614ec87683f50871287e11a84af095a197c2f185be943b17f450e827104ea35c250ec5fd143a34541398d0e943b093c2d28d949433197c94a4a0984ba54f211ccd75053e35743328a1904720ab450e829b065e0cf40078d7f1ad228241838d54943b0a7c6ae8a1d0616362a50ec43d1ab1286614f8d5d14320cd417f843d0552350c17483071a8928661548d48942709cc6a34a118bd609cc3a990fc941319b432c8a08941f09ecab64a09895e12b41198603049616fc11f82ff0bbe353a4f6c0c70a760e7c2a4843a93cb042469149e1adb6187a201c4e909be) (ReplayFast.packedGroup 6 0x2ec23ddcb7918f2086c11d8495260a13948b1943f07d70fac7c28b3a8c23335c8f98cd487d70d5c509423b98f208542b387bb07d6223c11d8610911f4a14603423b87d631e43dd856704764a145d8423b87d631e410d87bb213a087454385670392287c59c888f1646353c723847304762cba50fc0cf057e4a147878cd300e611cc9a987ed02450fae3dd8c79213a087410a821b01ca0fac3a78a1f18090fae10d821d150e0d642b3877d0f421c0484e8cfb07d633447adc073267133ee10d83590ace1df43d1866d213a08745438cfb111e2c8c9a9861308e62314b6a4e93a252335a67dc21d150e42748948c608f7731e410e8a870436159c07287bb19f62b345d68baf17662ec48b2851b213a353c98d8bb5172a2e84230876d0d16038c76991a5125d33ee3dd8c79042a33ec6028cf319e245947bb4cfb98f208545ed87bb18f207247ad821d150e085410d8567167633dc7498d4f263633eca368ce508c2112a7adc21b1eb62ce48b28f85a3e62cf27adc1c91d263d6a7c1d1f319f13a4e0c4821d150e45941b587830f724274272873719a642b42868a1119c51eee63c821d150e086c3dd8acd175e44a484e8b948f7731e410a87bb1d2630146798f77a3e633d2749cc79042a2f6c63c87bb0e9e0874543821b1eb642747494f5b8392479464047bb86d61e0c3dc87bb213a13943a590ad06ae1d3c35385a72c1240f432297c29eab47cc6774f51819e38ea791d0591d82044408790171c120b340534cb5972a184c65a4e93967633dc718d12919a923ceb7788f30f2937a60ef8de90245388647d88fd22ee225cb778b3b19ee58fc66a4a1f984e287c6034dc3a02e0e0c8244d238d1624ba65acacd16ae2e547698ba098f3039463c4c45843a522a613cb35042a2b8a5d6cbad042a2d5a5e5d3c12145287616c9016940f03cc03749c5819e0aec95549959e465152268c53f0a9e10d20e2c0992b7903965bc80e5038a27142684991857e5dc242bc67b2f4113462ae84d11322315442b8bdb18f631f4bde831f2e722a1a42bc9950ade1df41ad88570f4126462688c55132226545ed8c7f18fa5ef4b35831f150e229442c95e0932b320463f8c7d06c64c9a4c8c56f06b61a0c8c793b710af1c046408c7d06c64fac283963289a326448fe8c5510ae13445038a8718f6320463f82c7143926465e597fd132226544044bcba5663154291855d09a218fc6408c7f06c61d048be92130e0214143b28c6109e6124404e980089a3320461383630636134250ec3631a85215ebfe8bda89a30de44278857232a46ec2688c7e940f425c5ed49c5838a271407249f98bba179c3b249c5938a315484790db113222f463e49c593f231544e28f5b18f5271629183930d3a1a6434a929b00de27148d649f9940e0d6c4fc4a07940e31542ae8c7b19021c541b296c2940f46444fccc5519025fdc63f49ed844a3da24b3ce6906fb357c74241c581ca0df40e2896706fa157464089ed150e31f445e889b101e24b24f6c35706d6085c4f6912718fa31ec7298c2693db0dac6e141c5ab9207145ed49c7892258e24b3d5c917b507162ae81c9038a507c8f289ec838b50fc2ae8741283e516c0e2850519e21a243458cd327aa338a1bec37d138d258e749876086fb57245ed91fd0aba07241b391670eda31fa0b9c4692ead03961be8b0501ca05cc5bc47f981a64ad20e8c4f709ce18fc3b2417398fe1d644528859113a47a444b8899232a05cc0eb818d0a1207443fc8c55063a06b41bf8c810f0654244b186f32ffa31f24b1c2b300d6182c13a8293184d1fe61af836f13ca32e20e8d50318a905ce0c6850913f2258c4b38bb317122d5cb2e831d06c25c4c44c9293035a47c486d8027039e0744b498173009e1fe24fcc7591132436c5ed908f18a9270ebc7928281cb2de458280e506ae270c4e38f3713f127ee39f83252bd527e65098cf893eb59dc29b96ee938f459464049c38eb2226c8bb8c7f0eda270cb778c7a93871d6444e91e906d2040c71882cd150e36ec61340e5960a1d6444e91e9112e2264423818d06ae14247a889f513f24c5c06c8c7b1902270c4e3916518fa1cfc19297b7299e31840b383172146039463649f98eb2227444b855d06ae14242c08c0518164594603873f294a0c9472986f30e022f2c30593f5059608847ae49f593ea1d6444e91e9112e2264423818d0a1227e498b80d91902270c4e3970522ca50546368c7d143a0394a678167062d27e661a91e9112e26546059165282a301c9ba8d8f213e2f2c95684a909ca13cc6dd8bf500d62a1c2498c451c4127d61af836b2532302a49fc211224d0df67aa837d16f106961b1831d0a1206921bec37d127d062e18e818a86fb1d64452885925660df418e967518f50df61ad837d0ade27dc4fd8cb913ea5f641b797df196a529438093b70d0a19f49128a0d1a4613b49a249f593f227d40c68759113a47a444b8899108e14242c0822317d64a6498b835f24da32d450383bd02ce2a1c06d831686fb06343ac88a510b222748f48899232a211c284874118aa0c74a378363231a585c0d6831902c60c541be88418ee6096c4209552927f16045668b150aba4acc59b893f167a3d6c57197d907f22ce42c38f6d863e229442c96749eb7157446cc36103922364b61493f962a4acc59b874106c65b0c4278857232a)))) (q (q (ReplayFast.packedGroup 6 0x12cc1c993750d9e1b5c07c835f1012002c11882352f36389c11281c92cc6031c7cd81e505ea2034bfa87c695e7148c3a28e9525421cac38d874507264ddc34a80f912fe16fa00ec3f328920072052c3610636468200ec3f3014a007438081e907261a5434c80f9235a237c49a401d83d212cc8e880f9003a455a07cc39d01f124c634e806e814b02941f94807a2f2597200ec23700160074118818305fd02961c9869d00de1d149ba835f06e64ddc11186990d2a466c59280a50ec246b449887b782d2302a052c74523360e4c34e806f0d321a549bb86330c7e1b5cabc80a5235a2582052c013001608c44bd80a5100d0fce6138cf90f6e2bcc2b083f319e30724847881b101e59da1f9c3f317bd2bce29d8a8a8f6f309c67c852307e61d143b3860b0f6e1d14ba4980b06be0b1c344837b10aa2324365846126091ede29d8a650bb30af4b9e453b8e8a148c3b385d92baa08645799787091614fc2a087b722b607140dd8cf105de42ec1a943f38a461d142be81972a625eec877853b09f20fcc9b34cf99a4633e4bfe8d2e9adf1dfc9d74cf99a4633e461397fd2b2213f42b085871132436c8478d6f113645dc40789f517c535be8478a649aa3400c804830b1f8d348e67c97fd041a5cf45ee4cf99a4633e461397bd1a5f13f42b085871132436c8478bde9a4733e427e85610b0e229442c874526ea0d7cb614d178a82080267ccc270a461d143b1872b0ece33e43c1915b038a58bc3a2937506be344c68b973d1821345e1bd88510a461d8c3808d1702c207040c295c317b933ee0a3843699f3148cb8589cd24cd33ce925878e98db0d840c8966c984f31b461383732ffa087cad94cb5863a51bc93d9642984f32d46798c26947b423c51e4cf7858e5cf2679ccb518da2c1c1b9822703ae1e0c1b7950909fa15842c388a510b2594c1bd837f06e60c2c16c8f16996b32d4bfe87c117b933c617a95d499cf03ccb7b4c6daffa31b2672c0f32d6d338e3398cd499af05a4281856128de3354401866d0c4a10dc1cf89f099ab05a4281856128de200c40791771add31b66688c6d184f309c56d4cd386c2529a613c1c906c2309a636cc6d19a3146c667c497260931b63e08c6c996b06346ce4c6d82d2140c5ee95bb0eb1318639395d4984f529c5834c0b863a49aca374c0786be602a229cc7d160a2cbc2298c7d160a0f2c5978c79180e30263c1836f0f7213944404c0798124b1454382bb06520dfc42988972d5e1c046034c0999025ec463f4c078a1e58ca602c35b25bd2ff62b9850f290e119c1df8801250e53442054bf58ac6143ca4383bf1002200c205880f0a6259da1e5cc7b01f731f41e5823b165e31e428e80fb2a422a1c5fa8bdb041e320418f8f312cc231b25facb2f04760f2c63c80fb17b62eb610792d881f7608c07d8a868f770dbc41143cb98f62c1463e8b2f18f20f2c229898f0e7e063464083631ef244c416388fd150e5f6ca8087ba931f075c2b4857906de486c84f84e509d61d2c85692f688a72f6c0e4873f031a42241b090f0879731f45828c7b18fe2cbc194823b18f22eb45438b392c86214c44b91e9131e5ec437984a90c1601ac5fa8a872252075c2b385790f060dbca0c97cf18c214642478401080a0ec427a83cb08a6234a4fac56313e92fd684e8e92975b0ca45d6982722965ec46054bad8652452c5ed8b3d8426061a59dc5730e7e0c943098465241a0efc46d8869250e535a4c9c473071a21b459b498f950e08ec10f898f132649c45fa80c988e6032259cc1e9043e43aa59bc50f00e6495a597c23b18a92c8e92f9674943f086c1c54a13acca0542508cc031eaa33b2497c17b1b2d223e7328e1f02223a023ddcc8118da1a2c63d461182c223aa225c54f0aa20d3a1aec35d0ade56fa1f5c0e3077e119c9f4423b98f2159c11d95f324e251641f5844b2a421474a3395c9150e164c3088c0518162fd4604847308fa184c2ba873b0eda3c1c5fe444b87d608ec63c8567089626c43be835929163c345ab87a3150e10a47a8444b87d631e411d945924e2159caf9861108961cfc5668baf17662ed45ca97b70f763542308d45924e256cc2b395f319ee33c467c8c0719a61db48fc84cf09ce03643a091ef0b262a1c23e8d2319c5112e1f58c790476516493895b30ace57cc22591f9099e139c0c280d923de164c543847d0c2233cc7188b3a8c23184439f93870eda223c6688ccf1c424de2447c575111e2cdc67083bf064a521c6978800911f348c8948b2e8c2333d47498b3c88971cfc9388ae3180a302c5fa8c092f6e236c44b9195071a4d34b4b8bfc87d731e411d945924e256cc2b381e907d6519c3be835929163c343d18a8708c211f42148e3b019e2ebc65a8bb087d731e411d945924e256cc2b395f307d6548428e8a870b26118423e844b175e2ecc5d88bb5172a2e843dd876d0e76038c497444b950e18442258f8319ed112e0e481e9111e47cc679946d08963392447c50b0e7e339c0c88a1087d731e411d945924e256cc2b395f307d62b345d78bb317622ed45ca86130f764d3447e88970de51eee344868b2bae2e821f5cc79047656cc63e8c790476159caf983ea847731e4072821b043a0854543823b092a42743dd8bad184e2fd4067807306ae3c8c73e89251c111eee63c823b092a4c142729163287e51243dd8cf71f06) (q (ReplayFast.packedGroup 6 0xc743a083631b2e200440191e911120e542e88847232a189418c822f02ae0c524c5c01f2566262a4e7c0c72cc5262e00e8a2f13162c34a81890123764214583498b831a5ec418e9441190d23ae18e831b15f923468af851b06e60486667821e803f007c9578120841b03ccbf7401f841a320c00e8c8f210a229442c84fd0ac2007ca0f8bde803f048400f89d5003a23ac58485232fda2a2c00f89d504ca5c644688c2a91d7274c4eb801d191e1e24787420d91d6007410690851132436c4c5908f17c9272e4e597ee91d704843be835b03ae35dc475820d003a007cbf689cf1317421445288591315273e0cb9085114a216444d880f152211d46b149cb940e5fb2106c12111d600741068c890a46007c4e68bdd06ca4d4c42792a311a230a2106c8eb003a083464448d194561c9c2b793b70d0a424433e91e70c5e1d92106c9cd003e5fb4544820d11a123ae0908789003a158451788eb06c62c1c27e96b32f6523ae0b4831d031a23ac4e789cb1e1d28be5878169063a06344758c888387066404281c294571df43a182e3168107762b791c482430484646801d03ba04845478c95058e23462b089c4895b159c2564885a5160be2405c47d2605048600e81dd0242323c29c8a8a8cab47cc5ef453985765cfa090c121089b0af4b9f4121803a0774636844d15220b1c090973d17c90486163851b259e5d2c0cb820f06be03640e1837b00d621543f892390241113600e84a5196a3bac6868b49145e28ac2ba888482af17d437885030aea15842528f4b0e221dd4468844d1016195416f81570a713c3e2ba84a5110b0634281874119aa20044448363063a211c18c85f51d960c5437888030c4a46542b0888523193bae65a8eeb161927161b1837b138a3c36427853723e93bae0ee8cb5003a32547758f07858e3bde1b18cd5063a504a775ca4d060b0d8c1824cb583ba007465a8e93191d32d60ee8e931969205606788152ddd3a4ebd896532e7d32d60ee801d15222c3c0b48503196931b600e81dd18da3234749801d03ba31b46438a8f06c615844ca4e93803a0774636801d192931b663695032e7e24048dd90850419338e163973e99af615c8424c6d991e3224842889b131e2a425e8c31d149e2d1459fd455131e226a516c31b17a1235e18d91828f831d8c46b8766897751ac25d47b18bae48120eec1dd0f62086400e8b3f192a1f049a9884f2712262e1b196c28f83262c3e08a2d2fda305a3e0cbe30432146ca80974b212e1aa4780968b1e8a04b49ce47b1803a2cfc64a8c8d003a07743d88c6d0f822c323d8c74106c6540478087b111fa47a45868cd58a06617a636c363060a2baa59fc1dd167e47cc28d95212f625d6c56d4b3f803a2cfca90801d0f822c3a59fc51b167e262c5f289e92fd92cfebad8b3e96472c8cb774b3f9832338c57641dd803a0772442c7751e9507760ee8561110a56140e4962f18d922160e48cd3191107760ee8be506c61d045ee84fd24262f8a3dbc31d1eb91e2e5728aed29962baa2eccef71dfe1aec77541dd83ba12ce2919097032e5fbc105815f01d603cc91a81c300de576c096922f046208d408f41dd83ba09941828b4909662cfa182c1690a06302a0eec1dd0f160c14842889b101e4984586876d161d0c1618285d90a062d0a3c5c78b210a226444d9195101e46349308b0e8f17221468397a9168517661828d0716860d8c3db43058eda2d1466a878b1d95077629b81dd04ca0c1425991a1063a2d22259c4fd2946468418e8b4a860b3404bd48b3e83bb14dc0eb856103ba1c04259830501e6339485184f504120d7c7658b4d168656e459543058d523c0483382e905ea40e477f9045057a0c140b48f29169907760ee8ce509c613cc3b141dd8a6e0dcc35485d91e023dfc83382bd206604f416a8e8703ba1d848228eff05020b9c7ee8307207117660eb92730bb20d7c44284fd2342528c18e8b0e910b338c58345d98412080c099812719ae2c1c27e965d113246548c68b0e896715848be879111ea46ec442908513562d120f0c1e11915121660a8e1f2e790b0e18d914a83c30b0c616401d890a12cc00e85d903c238c4b9e8bad17c1176624284b3003a2eb42ec8c8a9d035cf45f045d98bb22f82732c4e509ee5bea242c01d090a391e2b08c8509fa161c44c90db180b423c5f04931980a24c49794e1faf9a322a451c8a32091121600e84b32f7a387c1b78a8d032e4d1406c8c85302611ac2388c73090a319a718c2bb151938860bd97ea9c3f0074645801d0966065c1b793450f8e079cbde85611c3e1144be68c85151a13f4bd984752e720c2c7ec4e1f86de4dd43a587c7032e4d14bde878306e642ec35397df06aa196416c8a191b3b0b944ad49f580e6119c70644b3803a12cc585498f901e45dc4fa44b38966263a448c8910fa5263e00e87c117c112ce4c78c090965263e259898f1b3934be9bb8d2f0f8d367600e8c91003a05a4281831d256251bc66a88030f1645dcb778c8a896700742598b0a980b1e0c60244b382d2007425983f90ac23214add85869b2f158490b916913e134be3a590ba9a47061c1138cf982620fca613ced71ebe12d47b347c786de427a1f9d37706de13dc9a2435586de075c1aa401d87e651241f987c700392c9620b84270aa92bce11293dc8f8f2bcc0f48745233654bc95083730ac2) (ReplayFast.packedGroup 6 0x4302161c44d058602fc00e83a32fe62a1c5ed853b2ba6118428d90ad2d22338229dd7f319ee2a1a1d1c0bf089a2344161c44d017e00743518bdb074631fcb9e82c30ac647cc8a08cf5188e05841639717150d0e8e5ed853b150e0e8cb9e46a3803a1a8c18a8b048d4702fc00e8bda889b113488a898e889b02fc00e844d0d46546439487a911d51ca60728cef142e285440446a38d461ea43c587290e5a20643d48a108f171a8c3d489cf0f6e1cb45a087b72f621ea44e791c70f151ede63b8ae28d471a8c3948a272272341c5a283610ac6601c470472981ca0c5459a46a397b61a8c89c8a2b15d91a8e39689cf132e26643a2872912c1113605f801d089a1ea4351951911d51a8e35187a90f6e273a226c01d089a546463c444d817e007422686a38d46289c4f4444d817e007435189af089a289460f444d944a1132394c5150e525caa40cd1c710324a945a6955916552066bfb881915752d060c58aea8f172b7c282878a942328440e4914b063a47945a249cf95ca273c609417d82fa21e23dbc44d15d6069460f444d86e6088c3db8ae7089a2bb2513c55d300e4502512c72d23a21e6c28a87451bca1d9456d8745144a17dc3de835f13c928962ae85150eb2226c4078cd312fe132a508c315168527a618a8b06935f02fc5ee498f803a31e2475c0e514211a8e07289af18060c5618e914a817f02fc957831487470b1c63d4315803a0c5405f86a30aca43bc35183a311d65124586963b0e5a56d454783ad06c6373463448eba89223aa49ad77b212523ae74983a290830f3485f46a3874631fc29c8a8687475ff41d18c81041e461a1d1cc6d28920e8cbfe86a32ffa2c3a351cc950e5a446c0b091c70d46337c286826518151a8e18e86a1ac86263c428422f8a2a1cb4bfd40bf803a02fc3ce8c78817f007463c9519003a02fc350822f03162c32117c315017e007463c81d70afe5ec4b9f822f2ca62bbc050893516811a8663c9519190e5ec458344f98db2416205fc01d18da1e7405f44cb895625e42b584b3a16e5eba05fc01d096602fa1d1d7fd152103263a391e7216e4c7a05fc01d062a31b405f95190191078e25585350812078c2aa4159a4a61e1c85b91e72d9903261d180c909962d2c4f4816102b1132e2ae9739063a2f445a640c9944a289c6808d07168a0b1c2b18bd106fe03244288d6919b90e8e5598a2b149d02fe28a84ab03ae15fc1b987450f760dbc3c191cf2f9e0e8c1b987bb044e02fa1dac3b5099502fe1b7908d033a075c3c197cf0e8a473c86480be8747065cb8584f90c0243d42b590a4817f25e42b586a30d4202fa18ac3a311d6007463c8cb50f3a0c54618884106362bbc89b8b0d06c61db4a8194a3232a14148e18b012c4e2c22420d1e116190c566188b06834b1d6444e91e91132465442385090e820d8c18e818d034a27a418c918d2c2e0c540d681631081334e2a081c7251d32d6475818b003a23ac63c874106c60c74bd893a502c247dc6434c7786c60c74bd891b919d931b6bfe8c809863065c105817f235128b622c806e87670ecc26548eb874628b23cec57f03ae1df43ce44b3affa12cca8c88ea93d30c74a4b48eba192075c2bf980502c232244f48b4111d6525c5874b418e5a15ac4bc8515095618fcb8d87650aaa103c8f34a2d803a28b4bde951909652aee2ae87590b0e1414596462d892618b2516c01d2ffa12cc5878c8914571d6444e91e90a12601ca3749c58cba1a1a4d7c0e5166912ce0728cee82b3601467a415782b2046a00fc2bb138900760ab8105003a007c2b08e311389055e00f8157151a548425948d7812e4e720abc01d003e2c2cbd88156910b033c55d481b910a0bea259c81b0966007427e801f0ac20d8c71897b29037206c00f8e46903712cc00e90851136203c44c9195003e0d8c0c5918d234249f418d81611616082c0cb815f041a06ecc1291a300de26bc91744b3803e321200ec01f003a324a00fc01f2892206c00f84b311ae28ac8f991a70cf2321a515c5611682421444d880f1132465433c8363234228ac380917f17c528ae33c83732a064634516927d03a205845154b418cf20dcc1b18c11275245f48f0831b11f65cfc3808bcd101e45dc0e88a2b1d66058415681de9037235c259801f003a206c33cc77d0e4e344c95d835b250a18cc948879f0a8219e436d8d7708ae479a40dd44910352bf68f3953690372f940e4881b19a6341a40dcbe510362bf427e88192cb92bf61618c4c903707242b08373211e450440d8161101e45dc0f28a2b03a21c043c782ad2e7928ae29196fb044a46a24e7d7b118211a5e0ef839f139d12ce00f88d70d2e12ca42dc2af1c651a5e95d87270efa075c1ad92910f3e35dc36d845710b512ce46b801f0966065c10790ef0a820804a448f1f0a4634549ce80592ade4efc17a8f68896712cc46b801f003a28ac34b4a2f86c64aac786837a945728ac84288a510b2335c54783632cf528ae643973f140f0aec54449d58142008234bc9d519121a5c64a84fd2cba22945488859140d1a5e0af89e90142065c291863f1c425394206847f0d36507422c869709e656024eacc8913aa3252503cc31063659a24eac4fd2cba229442c889b101e065c5488c7708d6358a4c5c2bb152112ce25988d7803e51244c5422f8eda235a0abc5750a061294765818d19aa))) (q (ReplayFast.packedGroup 6 0x1ca600e873b0e511f4626d801d00c602fc2298501003e2924309831f06c6594c8684729a41a4334b3a431983c215a418c978709b61ca40f080bf00c60f2c56d92b71d951ca600e81e106320c7c1098c9889b74acc0f0431983c20c644c582bb057a29944878a8b07af0dbc498431983c20dcc1ad92b31439078640f81e0841f00740b483290ac2136c280873b06c63bdc9c9818d0e5220043e889531b2e23f442388e7231a5f6c18c875b0eea1ae42f5825d07ad07860f0820f2cb22f8a1ebc3d71e41078603180bf08a6083c0f083051619083e0f0876d2fa200720f6d0cf2771078600e81e113320dccc11820e83c326640e488c503c20d840c881ed103a47a4586801d0a0205a4b2a420f841e23145474999918a083c64a8a8f167a2f8a462c81f118a07841078885133254844428999175a29924ccca41167a2b6a4cac31f06f22a445f2835f2fe1260e3398cf30a75083e40f820e890b10449de420f83c2260c1078be3020a3024b1d8bad003a0c7c1bf885323d24e4c586420f83c2260c4cc820f138212144ca49c18a3a2202107c01d0e16083a4ccc88513322b6a4d7c857086526664428c09218e265600e85010e16263e39f831f12c1136e8b584db24b5260e64a88c5918a078400e870b17ca083e28e8197041e3e049608f6892c349dc3ab48c583c232544428b0e83c302fc03181e08d971a2c36588c5250e46547a94063a22a018a49ac363119606347e7438d871a2c0a496c379219a5d4a492c457297905de069817691af082c46b491d8e563e8a475c12727b52386178891c91b31adc84a48d184c65d8a1aac78306a91bfe3c286fe824b049449248859e4a007243cc56113e120d601589c0903f574400e481984762e220bec51702f91ede45e801c817f1d3c05f474d8d321a5434e806f0b7d135e09a923a8107135c0414729831a44c21edc50f07b51c9628788348d471c94b074327892e0c9a329c2630ca51a861cc8e2a8b4713c4901440b8a1e102a2b6c4671da514ee2b1892c8943385cbe5810d1b45018e03194cc890b0b1c5ef43e9a9760bd48e3401f86c6007418f873b003e14a48c241e38882260a090c1db0822481a031d47d003a0484ae88063041e2f7a090c063041e086409081e3058e007479e8be283c70074536963b1e790486090801d063e1a82090c063041e086400e95d114c9018e090806303c632340f18511003a42b458683290d523c0482241e383c62c2400e8511215a4274bd88ce919be15cc5fa41e3803a1444856909d216a11840f1831f058e1594288837f10a60fa45908f311659078e163801d0a221594194837f103e214a090c37300c60b0c10f801d0a22427485681e3149a2adc5558abf154e0ca409041e39516007484e8511215a075c85a84610aca15e42428a47149e2914345873b0eda4de41df938d03c623ea242c44d0a220074856909d03ae42d423085650af212ac19484a106fe0acc4e2848489431594288884f10a646541f48aa926f22a7a242c01d065212143b68b22890b262c3399030824304841c642c38a22333a031c3730586018c10f42c384260074ae88adb003a5744288831f0aca207c429967517bd04862b2851108ca0fa200ec12100390786229851d11020f2a090c2c303c204843be81050aca14442bc837311024eec15d80cf1f890c5617382e922350b0e16181210aca43bc05f8c910242078408282c300c602fc18a80bf23c2324a031c1d70aca12ac3c1836f24a624d42bc85650956075c3c18555081e10441b797cf283214441ea930f00424d1403190c529fe11363999336858711340f08105017e0b0c242444d817e07841638e8083c3078405f8a8d2f3e048218ac31d1615078609080bf062a07842508a8c83c30c5405f844d151a048410c80bf2e7a168c0f04315889a02fc18a8b0a8943086425043d5830221e21bac7f902990b0ea3e8120834b158c40791772552454a0bbc49921cd04860bb801d024206940bf94bb017e301463390db0a0a27f20bbc1a50586048400e80bf0f361ea40bb84c90aba38c405f8a2f2e7e22120bbc51703ae065c0bb42c3824202fc64981a52f7a0dbc0cb934501b2007416181d70f0602fc546981308d631cc2b5965e803b02fc00e8c7c834b02fc58581a5003a02fc229856d05861cc41ea41a586ea069405f8d052f62340a1d1c2e105c652d429d437586ea048405f8b0b0eb20c749324375874602fc1ba836117c10dd605f89dd06e90e8e09080bf13ca2c2a1bac78306ea0d7c09080bf0586075ca848b0b0a121d640c6889d23d206b403583a28a775f3c14986371cd50e8e3c181d72f9e0acc05f82b5185a0a4c31b8d8e858702fc64582c30d460482161c53b0586048400e80bf07960e8c394855d017e0d8c4ca8a8c8e53075c28b81970afe05de3a697ef04161ca4bc080eb29f605dc4ed80208f175c84a814729832e082c0df453b817e0b0c090853b19161a8e2ae88d9089914ee05f801d079605fc28b87832eda5f7c1aa82e92395113605f8be0858702fc585812105861d6444c90db017e3012161c3730586089c05f8e1f1e550e8e05f8c92858702fc16181211616069605f81a519250b0e3c1818726ee0fcc3e3874b01e604c409386a721761964bef8d9d06a9048664280bf889a512422682c30aca5fa405f844d05860dcc2b2851b0242) (q (ReplayFast.packedGroup 6 0x274a02bc5f500ae09124eed5291d81276e22890ba93af5b2c5c849d3aefa417a4e7cb73058e294a4e6c6a920ce2706abb8b82937b0ef456949bb950601dc538431986c20c624ccc0e316ed2656b4c8ad2931f0a8c73e498d96fe262e1928ac492a72e34385881889b7136c5214931a07a3edcbe3826b2aa23822365c2bf0d950e8eada83ad073e328423980730a1a21b48f483a2922306346dc81a71e2230f403591731945243e0018f64921b0aa4784485b9eca216c78448f1806e6122473c437086a15444e248c1ad7e2712442c8c10a75207e2338eb88d4725e435147ef81a623c40ca81990ff11fb60e480e3120a1fb43f7939b101e149cb3b47b7a27e4c623b7c217072118461b3960c8a5b007462944db89b629cc03b8a9289b701cc0388c32888b31643458c5287474cd4788437588ca0996286874104c90c4e00e8c54860b007462e42658d160efc296420f803a316205fc01d18b5027e00e8c56811f158c8b74063803a317a00fcaff003b0074031801f03420dcc04782232ce1023e10787b7114a216444e801f003a0ca40eb9675233e0dfc1af82650f06542404f80a105760acc6a3808f1515027e1328783003e0074194919f06be075ca8497cf0f6e229442c837f01420acc04f889d23d2225c44c92870f36068405f94a519aa364c254870108a6182c03584ab052615ac8998dad062615546118c25268a1024b84426583ae1edc00f801d0652467c1af889d23d21e6c0d080bf04ca1df41ad83510cd238f49c9845284cb02fc3db88a510b2007c00e832906fe0aec159919f2cea22748f48897113645dc44c855d0ae206840c58cd51b2609945488c9508a6182c9e6866d0f2644cc29783db18d5083e1ba87a90f36007c00e850f0342018c05f81d70f060c14643820f06b658bcbef876f0cd205a471e8452860b018c1ba80a103ae0dbc3c197cf2a121e6c00f81a1017e221422984ab088a0accbb7962f140e15ac2aa8669081e10441d18354811f075cbe7850f0652225c8f48305011e57a2222c01f034202fc44284530956007439f878303ae143c194806306fe1dbc69b898f109e214c0b08701250e47a4254856b2266494c8e5855518c631bc2728409077e0f9c22291ce86eb007c00e8063126a322218cc18d06523f3c1bc4313803a007c19484e7030a18448e4408f80d6023c04381ad25b606148ed43058e7e0c7c3ad41ed8e021c2c92683ca837b438cb31401f83da1edc44c90db211e007a07dc40d090203c41ba401f803e07b43db88a510b200740de830517bd007e18981bd01f60d7c5f2801f06b630d4498401f803a0c7c0f687b7113a225c00e8507037a007c5f1873f2c6650f438087d117b503ee0f687b7114a216407d801c86270c640f6c81f00c62f740dec4db0632136c00f806306c600743d4819703ae057c189820b23461ca4bc089cd00420c7c0bd968f037a5dbc61481ed18c50c4e0318363003a1cec5038a89063e033c18991848e5301bc0798e371319136e00f84db0f6e229442c801d03d21ca408297bd13291ca647381d70f6e229442c889d112e0074283890d25b20dbc3c18e292a121ca418f801d06fe0acc547873f2c661d6ca1e87010c162a1cb8192368e531edc4528859003a0aec394490d8f6e229442c801d13161ca20abc0cf02ae077a473c01d0f6e229442c809f0e520aec53848cb8c3233623a4d4fb25d9136e00f84db2f7a018c503801d06e61d2416c831f200d1d2626d836f0f06075ca84837300c61eec503801f003a232c3a48a89019e239c18f8e5a91cf0494059943105151d261b787830f7213941b980630f76065c71093db003a0c7c1b787830f721d240eb97cf0f8e5db4369874d047e349a465c37300c61eec00f8063003a0c7c1b982d3140e2a240678e5b024a28649ed8f35281523162b593ba903b15ac1e547d18a2e545a394c31f06fd1216003848489b7018c644420f991227341eb8c8683c3126434186e6803f0dcc03181e10446007c107801c871b1db4b7741e1803a0e341b181e12bfe232a1c6c4db071a0072294ccf9030d136e0318b07161e2c243db889d112e007404f8507003e25c41b980631a460dbc0eb87832f9e542400e873f063e58cc3ad870115de182c49881d72f9e007c00e80bf161a3634149943d011e021c22992db2396139c8ed401f803a007c1c6c1e11eda1eda182c31f2ce9007e00f830486331edc452885911960072189c529145d0c1618281e10f6e226486d8a3d03c215746788ada860b018c1b98227161e2c2452087bb0626348c34e82bb019e286471641738d1605ca107c3bd15b507860318b06830306042b596c881f70c7c1bc4063903e018c18f801c80c7018ca9081e106b60e343578373057a0b64801406386320c1456d838d0d5e02fc03180fb06320c144c0897d041d0e361c689c106320c145ef438d80c602fc2298319060a136c573838d06310c160f0928103c215a4394864f0fa20c1403180bf08a626f44dd820e8e53018c05f84530fa21ca47838911121a083a3e8c30503c215a400f864f1601007e00f8a408e531ca403180bf08a6136c1c6472989b607842b48305164e193c00f8a48860b018c05f8453003a0c1419484db0e520e364e989d7041d0c16182950109b60074584831f0e76483444b838c860b1f4403180bf060a114a365c6130d95) (ReplayFast.packedGroup 6 0x4162115cfb700aa419c00086dd09b23f5c2fc8ff7054639f4214842f20b241443298e09051208aa329c5d5006a095402883df2e8e54fa2fcc00100aa3edc26c8fd720ce54a476086531cfa02bc01683fb01a21f843e297c72a890fee36e8d851b12041c0858e0920b23da414483fb13924b8cb0981b9036617e494e46539abe01522dac04f021e039a213d051072b10bc73e422b82720b5a02ad0670002419421385b51fee0a9c1528e7d1f6e0104aca961905063f6c82f90e30b4a170402a956d16010156828839520ca419c82f9069027255b47eb822b009a01540518ec127aa52ca2dad0650b6a0a0c6cd8fdb21d2438c82f85a70b82179c7eb9051222e41a41ca8ec100aa2b8c115c22b0d6217ac328953f2fba20b4453888d0e0619da2dad0651f6e0abc02b8e7c884f419c83280011c12109c2da8ff7054e39f4aca905f0b861ac43298abb0755194eaca905f21c6108c13c90591fae0f9c32945b59c124194328800121d23f5c459905f0b861ac413183ab0b6a39f44f8866913b927c601282630ad6107c876905907a6045476249dd800240f48748fd71b0a36242d4896f86164122459c00121d23f5caca82851cfa438c01284370dc21a447608107015a03443f087c510de5512348c13505ad109e704906720ca19440008fb70b9e0abc73e86911fae0954213905f0d6222c61d585b5884622c482c81e31d81109e833825500a241941528ff7055e39f401485cf084e20947604427800236246c288b1025202dc81e84270b6922c602191228b6b41648329051106a0f7c433935b0fb61f247784427a22e16dc2da85ad0b4e19a40948235016e1b8421382d90b5212cc1c580d7000a02ea348d0651f6e0a947fb82af1cfa173c833869120be3b8435888bb1d820eac21190592dea1b8c4f843ab9c120eac8284691800213661409542848b09fc02c8af527aa576a02bc139006e42f2000cd851b12405c02b84d913ba41644b78a0b0076178c50a905f0d860904127827b1fae0004828842b085e106473e8693022e4cf47608691141100062f786c30b8e0f7430f88b1116620bc42f824500020e9a50aca0b1b36015a505c96709b125be4ee905909b2015c80b90670d76259c01d85e30482093c13d8fd712de3fdc71f8657141525be2f1803b048209ec7eb8d9b20be357c73e81172a523b04220896e93bb136402b9017084210a48288e7d005e277401d85e30d26366c120905f04f63f5c50a9067267a3b040568109142e282250ac05713ba13642f1803b048209ec7eb824f085239f42109051005e405c50a8ec1015a0424aa28a17ac8a034250ac4d908522c8480b49dd89b221ee2148e6889b3405c83287fb13fa21ec4ee86ed20b2405c832905f0d7e191c02b90670ca2607c26c8fd704ba282e0f18869824a3b0226cd06720b209ec26c886893bb419480b805713ba1fea4fed12f303d277648f981e90f7015c3238287202e55a47eb887b00ae191c1438b608dab0fec36a487b84b240f2434cec12dea27c20b7c2ab1f6d015e80b8e0913ba05bc4fe90590232188c73e86930cbe015c82f827507ce28543eec025015a5d943ae80d080af382480b89dd02de27f482c86231cfa009434981191b06361c305887b1fae014412d8a0b20ce1b3c199933d1d82053405680d10fc21f743e287d70fc6015c26a807901ce21a42328463156a574c5564a0b8c4639f40128119196220b43ef80d1015606ba43dc65f0bc609f473b4623823210bcac49051049e0f7c43d905f0d86172c5058865116e188c81e97c303460bdc77849fd884210a48288e7d0d2600ac089865f13fa419c368933d1d82013c05680d10fc21f7443087e30b96417c2fb80e7087e1a9a4fec65f085239f4089842120a200ac2128a1720be1b6c8e08b231fae014412d8cb110621f6403c877d0f420bdc4fe4b238cbe47042fe827d250a4492457d0a30d4d21ee015824f04fa3f5c028884d80fa1f4c3ea882f10be0e9c2cd824482df405c832816f0ff70ab473e43e384fa550a0b7d06513ba405cc0f912f1c120f8c82c81190d82419c0b7842d0836438c12787fb20be170c1f38a2f116222dc417887b19625e5c7eb88bb1d811fee12781191b0a362413e8fd719621a464178839059216a445143e38846291c0b7d0510b9a38240b7905f04ea0eaebbe85cb2db628ba0b7c6510d6a00ac2e683952afa09f481e8fd7045632c42f9882d106622bc45387fb10be213433b83a707561a4438383e30abe41a425d82ed034605bc81b49dd9c12191c73490171f6e099c0148429085e416482885d507be0e9c74288670fb6269c4ee4647a02e3edc155906480671e241428a230c8e090487183d30e9e1c9c022905120d200cc7784b21aa521a4a582c1311ed12c067eb8ae384c240f255dc277207921be12f903c8dab1b544374aab82663da2138c27120792aa63618ed0954f1f5c03d4a739c124144bbe802b0b8e269ca4d9548948f44bc8334a3d8b4a092a517c6b12a8d28ae2f18fda944f02b40858a10944b0454872496f815a282402a896e943b0f741d3486f8bee0a1c4374a1784ea0a7c7fb865f07ca171caa488b70fb25d9450ad1171d8128461ee85c721c902be05780ad13ba3fda503c1271ed127f677881a3207927c62208ba493d309b481e49cd939a2df24f2cd5f2b123a122fac283050a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x457a8ae31b3640f4be185e71fb52b8e3578e7d1fae41940008e09004a2b8c82f85c321c6033cbbe8ec495c71b845718049086d2bd60678a7a95c717741204aadaf8e3f5c4378e091b362b8c82f4aa79fb6366c2f3876093bb19a4354912b267a2772512c5150a3e43b23d3c53f0f4d287629f9380942f15049e44a11832e082212ac255142244bc832906705ae04a40a08ec120b219a422086b308b631c250ac56f1cb128465088129028204e48328fd71fee3b0482c8e09054a3edcaca90e320be170c13186bd2efa0552508c25505ad0816113820484ab284489780011fae419c00e8255025205041688ec120b219a4220845b18a50956897906720ca02dca1880d71f6e010c01b85cf20a2382412a83ab20be1b84329905894235e94aca80011fae417c00e8a1102720b447048abb1841284687190512b2a417c83294310456186c3718e0909225e4a505c41b222127c662b89e9803a2dea4f0d12f2bf12776300845893b327646e38fcc93b3276412a93631f4d27666eb82531bf5273e9b3980093774c2c4dd8a409393272482683e71c0127261ee83df1c092346468905a916722cc82a48bf8fae22fa4bac249048e1694002824092df3af470d82af1d5524c61238249001e5632468cfb3054a3fc245bd66f17c522ce7f782a51f61229e0878eb090d32b5c0398b9e8e33273c5be46fb8e3244d223dc6fb08f521764a98b8e901717dc2ff87668fc355f4120872b0ec116862bf85a08ed30c9458f475d8b4a1ab237dc119022639ca303c6fb1cd901360268e03022236c22fcc28d0c0657ba2fac80b09c642b22f9c02500f917be27184e50c12500a23dcda7022e3832122c073188102ae2ea8035074e5b6c4ec404d8232043475c4033824e0e42016c5f312ea554a00dc235216d0006000802d048a1b4c32c801b1456178c70486870066417c026824f04c609047eb80052a9d0136000802d048a1b4c00d85e30cb21a1c019905f145638240558e7d015e00940268fd700a211ec2109059022a0f9c068875d00f911ee000802d048a006c5158e090da6178c32c86870066417c02684f91fad00ce2fb8032815728ac704842f2b2a5624828905f04f217d42e3802b0b963f5c81e886510ce01442f78768803700b400089311f6e091401680010036382423d905901563fdc4c795511fae3edc09c81251d8217e482f85ef0c0e5d7c86e45f98da60a2416b40ab848a00b40008d851b1254a46af81af00ce3b0473e80ab0ade10ac085833320a2284482f447b848a00b40008d851b1210a42128e7d29e2019e32c86d31a5a1df43c189370d0d006e7db8001048a01ac0338fd708f6416400d8ff7131e0144014842f20a217541ef83a710ce1f6c03e810f00aa3b0200dc245005a36146c482352a52357c0d786691d8239f400d80c10bf2175c2fb936f066511ee0358fb7048a10a473e94f1048a10a473e8425005a196400086d31b0a3624a9481af1a5a3b04060877d282217e2033c06b005a09140008603137e103423d8067049911ee0008245005a180c4df86d30852474c23d8e7d1d821ec42fc424590ba00040169065048a417c11587e11c120a0c434888da1c610da434c283028e1b6416b47e1848a417c4348fd7000200b4832822b1cfa00944468ec1015a041c3f080d0911b00040169065048a417c1158e7d267a3b723f0c7e10f8a22aa434c001005a217413c957890bb3edc000802d20ca091482f822b0fbb0abc73e46778db2135c4ed97e10bfe4dda115c22b15763824aa88b00845708ac7db912f1fee170c33b8e09027255441418fd721c6414416b86af0db241641ee815510d119de1158fb7009a3f5c33b9059060e40f233bc42309f3186c828430780a223441f388b70fb21f241838ef105d640da026c06b0c0609e4a99824b21c63b0402690512efa172c01588670fb601f4082810f09f20b5a2e4c42320b10916000802d048a39f483285c91f6e17741428edd0c3f199473b45c9800200b41228e7d055e4192122d0652b2a3edc115d12f2e19015681e8f690b7625ba016c00120ce01540168a2b1c1208ac82f82451fae098c1fd8e7d015e009430d955320a220b421087df20b2045406843fb8bd63824214842f20b24144bbe86b70b8e27842e542458456417c0008055005a28ac70482792b12438c73e90512efa02bc2e390e5144a041482c86df05ad08ae0008055005a28ac70490672b2a39f4057822b1fee195c1228fd705330a64416886f2aa5091601680550002178c1428241008a3bc45158e092b2a39f401280af0dba447c9028ec107a6013c1fd903d01a2068c55387e0845700b402a8001050a565473e86dd14563824a9484d928563b047eb856f250a0fecbbf83d3207a097c3ee402d80aa419c7db822b20be09147eb802d1d8254a47fb82a31cfa10a4217860720b2414443286b707ba22dc4ec402d9f6e08ac82f82451fae095c2e4805520ce5514416885f0c0e39f401688248c0f1724214842f20b2414401a8a1c848b419c115905f0bd63edc2e480550002181c7fb82a31cfa10a4217905920a21adc01a83dd074e21744328893116e236430f8ec1048a3b82303c22b20be3edc02a9067000254a47608d5f0cd239f42fc827f2ada181c22f867720b211044f48b668cef1b7c0a382d68bf3417c7048ee1020e1f741f3977d0842) (ReplayFast.packedGroup 6 0x417c59580328453093c01982851f6e00a452390672aa610844169051104e17541144a478bae17dcb7089be8ea70a2c1658ec11c12291c82c810f0ea6417c4e7936707ce2a8c550846922aa2a7a3a9c2cb05660004019866d0c16190c3a94a4780660a2c7608fd71c12291c82f8b2b884213e2523c2cb05660004019866d0c16190c2148e7d020e1d4e5448a8b15061574ae5428b9d82093c7eb8e090002007401990170ea6043414590591162419c32c8aa920be17dc70786a722ca5b82458c6bb16550a2e7608fd7202e38240198753049e36246c28a47051622c48338cb110621f644d396312d4e15bc21483e30d25269e1e983f5134e00ac82848b18cb217dc45786448517405c0508a47006618bc145977711622bd621486929163197c4584a479fae405c704810d049e00cc82f828f060e39f4415c82b08425df2458c8b1285525d613c89748e2f272438b4a3d8cb24482516d42f23ce466a50ec65f0bc639da503ceaf05463aaa33bc6771b4d1f762f187dd0b7d22c610787231a31229e750922e904b330c00e8bb88f3354942e544558a7a1e6422c84e325350ffe32c85f70f9e1a9c22a83fe8ff757b48d647dd8e3e38e238bd0531c060f94825403d814e582c28f803d07f919de6f682a31bad042633b81090e2d1f1614f8e72873b066cbc2439b87360e7451646778cee386a38bceb1021640321f1c65f07c519de72e81111ce5191e00791928b9f197c73b45c98bae197c11a862723ce16fc8d686fe8213045c0848eb888f735246b082a91a390f8e3be8d2c875718fc31e80a2860f0a4cac442a59c4639c425a8e7a850f096412e903a845711ec6f88e5d022a4032107c7171c7106f6c1c8e3282ab1c8c9964033806641940aa81bd21d2405c107912f0ff5083e83281bd006608ac13e905f02aa43a480b86bf04f6382400086e5041e0e441c482871d8201843fd428786be04346418a8b06d2085c1438bde841f06f4019822b04fa417c832815521d21b9480b86bf041e0002115c1bd02aa00cc1159064850f4a64584422ba1d2287480b41bd9f6e41940de82ab202d06f67db81bd20ca0554115912f0fb908ae019828120be093c0aa906504560b2c152422b80660a0482f9065049e055411587dd20ce1ac4000801d060e19a409481411d82416422d8441195108ae12782cf054906f6019957902aa3edc832906704560a1c0de905f0d6230ac16882a5860e1f72115c001003a0a1c6104155a0ca00cc0aa97a50456405c35f83e320bd08aebd281551fee41940198279054a419caa1822b20bd0a9613c86b12a86417a143cfb7050e00ca0aac03307560552030c12700c105560aa981e837b550c0194155806641947fb81bd2f4a0554615903d2a86417c13b956b1c110556168815505490a1e81e826b04da0a1a0dec033037a0eaebd28279303d06f60de981e850f417cab48e08837b00ccabc97a51fee000400e8c5920ca0a94aca86e302820b4a030c06103fe5842026c04d114e37c20b7c5a50b4e367c1254155a862556c0078a3c80ab0014c234033837a41941438055202e05543fd8fd720ca00cc1278fd7202e417c35f816f1d820494149416f80020074768810d0222382448f9058806702dc80b906500661ad487090668067405c2e78ec102de00cc5934155b03e01561439065037a093c165805520be05547fb83071cfa0eac35886bd20ce416433b8ec1055e3edc1418e09020e41943398a15151d0eae12782cb060e39f41668b22860f170c89790bd20ce010c01b83aa82ab3f5c0aa86b120ce08ae11582a5854e39f20aac5c30596093c15282a71f6e39f414180410b924f6c0aa8ec0850f419418390170ff60a1c82f9065060e405c35f8001003a3f5c0de824f0c8e1f14c0f8b27024a04147688ec08f8b0a1c183828d0379191e1438307052606f2183d065037a191c73e830705062bd2183c6471cfa3f5c143905f20ca06f43e2830720be419435e90590d5e543416c4307a07a3824000824f019e0c1c82c88252a1a29e2412c2cf15c51f165808647850e41940de864702720a0c01b90bd2f451726704977d07ce1722323d05f1fae191c358822b20cd191e2e1824f0456419c32888b0850f419402a90170ff6419402a9017050e1ad44fe9066850f06f4143863f15590a1e02a901720ca1fec02a901720ca06f412787c50d5e1ad4360906720b217dc21190510c8e0a1c70490d707a6209476089db303d209601585cd2a46269a3e2d0171fae41942e78ec10c8e607c5038b268b9f000400e824f05563edc1438e09054204347fb82c910761f146588a4680ab41940de82851f6e1f740de8fd700aa0a147db82891c1200a483285cf049e3b041528ff7225e20948334b359d7a0a847574b2ba1e632c2593c0b72861229e453900c96472df40678a8a95c72a0400e8a52955b083c5be4a7994ba007454b41bd837a191c80b9065303e287615695871cf9017e02d805e84ab150479f41bd84aa419473e81bd055e2c9c7db41bd837a2ab412a8e7d20ca000450e8b22837b06f455682551cfa41941578fb7154e2b8a0decaad04aa06f45918a79164f438c7b48149086d29e673e90650002287687180cf14f219cc50e926914f92c8e12a8b019cfa419457ac2af1f6d17ce02885f2837b095473e9065055e3edc0de906504aa39f455682af1f6e)) (q (ReplayFast.packedGroup 6 0x8c43ee40afa02e17dc01986590bae38240868061000200741b68645075208d4199856f085210840aa806f03ba246a030ce09006602bc030813305a21b4c36f82cd0dba419c82c905f07ce11e4213952912ea3fdc7db82a307f5109e8338ec1021e1104213447980c200cc09986dd20be2aec704442794ea498c53b413380c202bc6c48d85006604cc23c8ff7084e25d47db82d70252263a213ce0900663b0413380331b0a3624057813308f23fdc2138e0909aa2aec82f44d58266550c05744798cbe05bc34384518ade0f8a213ce09015e01840998ec1084e419c26c905f009e114482c83e711b222fc26a445180c2382405784d920be00cc2148e7d004a0b22213c1332af202ba183c0cf1cf904ce0308033026654a47fb80af04f23edc140905f049e0c1c8338aa1131d0c1e09981e7015d04ce70480331d8204cc133c10f020e0c1a099ce09015e018413c8fb700520a0482f82cb049e04cc833826705933824760804f00661084828977d0f31099e5518a8a82670184057828120be09e47db82cb1c1210f47fb80e7105a4162073c033010310a44c74061815e3824019901701020184099826704ea3edc82f95890bfa1b3c36d8e7d20ce416411580e716423b02073c6cf0db6115cac485e30d5e013c056844101ce1fac43e86930b9211e41e9864a826701840409017015e382401982c91d82166c1c895332f3a1bac0998a708593018404086af202e3824000801d021a114483382c9107620e43eb87e3084e417cb978a72884f013c01986db20b211042134451821a013c3578001003a00cc36886cf20b2417c1f3845109a9166e0898119060f39f4214905880c30c1c0409017015e00cca0a83912a5201843494307849e020480b80af1c1200cc760828b20be0c1c83386eb09f3108453943079d82405c086828b20be093c3578001003a00cc368905907ce0c1c7fb8d5f1cfa5d94228c7d9107a0b22183cec1202e0434019804f049e1abc000801d01620b2441c87e301ce10fcafa90d28453062428493168103405c704822920be02bc000845103ce419c183905907ce046435c8275003a0b246418c651076100445a87d72a9202042e287ad075a08ea183c033015e11440f39067202e3824114905f04ea0c1c80b81e720ce1ae45558a8a88a3405c704822920be09d4000801d1d82043422890670bd61ae453982c9107620e445a889309f241641f384410b3a552227cc4210065114680b8e091d820434114905f015e00cc1fa90590d860f9c5458c6507ff0534217840087eb10f41d4d01704e32bd40194229a02e382413880af0bfa08a41d483f521ee02bc13e961a87eb405c83390590d7600cc2eb85fd1d8211041458c43214219221d4c0330bae0fd4145c03304fa259a114c03307120dac70740af9c1200cc7eb80af04520b4436986df059a1b74833905920be098c1458ec12a523fdc1ff84511cf90a2e0878a70845302bc3578fd71c12000400e8033202e096c114905f0516419c658882f10720b24183c11307f50a2e7eb8e09015e405c114905f04b61abc000801d00661b4482c81191da20c1c760422984b6000400e80330d9e1b6c833882720b102be7eb8229051602bc1d4905e87f70fec73e43ff85463edc87184f8875338241d4869120b2098c45543a99c12098c0288ec10532416408783e709aa0ea43e94299806610a473e8e09020e098c41540af851608a47048fd700661704a948ff707fe419c32b869120b2114473e80af05311146019958922463edc021865320a10ffe01985d71c1253d42cd8e0f10de11441ff8399146e26946df45c1851608a47eb8e091d821704833862320b221bc220810f00a200ccaa988310fb21fa4213c4d501ce0f7c05784268c4721bc2e7c033085239f408380af00a2554c41887d90fd25d9407383d3087e3da40a484a28b8300cc14582290f9e428c2cdc5f7137d0a2e1148fd71c12000400e8033202e096c14590671962209c4199059112a173c82f859b0b821784bbe95488b9f00cc2eb859b80660fd621485cf00650a2e7eb822907ea382480b803305160c1e99e8e85060e1a4a145c0330516188c82c44d58066135403e8e7d005256247db43f59c12405c12d8001003a00cc760859b20be175c1fa9067104e416421485cf9c7e173c734459ba02e382412d8033141220c43ec89e51c1239f4734976521c65df21fac0330cb21f3c2fb88ae86db0f4c12d83f5134e41443e987d5005620bc42f95410b360e9a114cfd71c12000412782290ea60b2c3e4905f06da419c5508e7d019e2c8c54f8aa38d6e4162550c3fb00652a7e704882b905600ca1b6ce0904521d4c3e4905f00660b2c1278fd706da2a1682c88ab87ce014401988ab0c3620c482887d9085e135473e436dafc248ec228836d2d4e26fa3e4c0332a523fdc165824f1fae0144142903d1f6e2a148339553054620c473e87d901664d6c21784291de2414482c83df0f912a1619982dd1c1d1d4e114824f1c123f5c000801d202e1d4c82c8a83904e188c8334827823222c2311d01700664cf474286230d251d4e1149017006610a4590428b8cb211449c842299c1200cc760828b05961d4c1149059021e209c523905f105b0f9c5448a8b150611a48518a84904f4164760906708822a245458a8508de428454142299c123f5c14587530452) (q (ReplayFast.packedGroup 6 0x4da4b1b96d68ebb521c64e4719970a2b1c52a8b8713262e2a322c76d060e157cb1488ed232a4d3436581690c8a2c62365c9d717150cde58e8a9b199233146568993194109d61888495216a427419b8311092a42d40aa909d0bca09d462d45e5963a2a6c650841380e61de219bcb85158e2e3c52a8b8d12a63d6a188c567213a007420985e50bea11f48568597216a137c271821f217e03dc05d81ff0e3224dc77c84ad147a0b6419b901920020c447e545e5882642742f284610d9600745cf8ad71782298c5d58bbd166e0ca443888592c851b2e84e801d08261d722f2d09d082642d400e85e50fba1fa22f2c01d0bca01ac3ee8b9f15ae2f045318bb517562ef436583292c791f7600e875d8eba17923e7cbaf11c62e523aec76d2fa21f3a2f2cbbb177e2f0c5ce8ad514c2264c5d44413a8b2220427187dd043e42fc07b80bb04ce1254209840d0eba42d4bb0801d0ace42743f189771782298c5da94952c821c2c43485e51c291f8e3f182668fbb1d7424a801d213a1f743f4cb9f15ae298c4fa8baa8fbb427400e84950eba1f743f1c76d092a42d43f187cf11de03a23eecb9d15aa29844fa8ba88ebb22042718495216a159c84e875d081a42fc02c937b26fe4d023e7c01d2f522b4a3aec64700d6007494187cf0eba19b43ee8ad71782501c5da47dd8fba1f8a3aec43926ca10dc20783f707761d7437147e3803a2ec449a8acc8fbb1db42af8eb323ea23b23e7c01d177e2e7456a8a6117520ca423390408f930eec473479991ea1fcc091479585e6366c3b2425b8eda00743ca825b15811e561b297a701d10e5600e839484eb1d3c0aa82750e9e0554183816915fd1de60c680cf0e791d4e194801d14c2590c93d84a88e7b140c0b48e8b03bd1ce60b081691e6632e2365c46524011a462818ecd02d23a2a33acbeb003a2d5a329ca67003a2942325cbe7003a2d52324ca93003a295a1fdc76d16260fec93f8d908c8b290c58f8b111626595c36546238ff210da2fecadd077a2c6a2e7c16123121e3a0f6c74f03d9172629d88132dad1706596888515bd16762d394b88b370cbc713452b888a317a27cc4ab118113561f48b84897706240e4856102d246dc90b4479a3e62b7222ac265152911463b6881502c205a47998c5487df007418f873f06fe214c44b920d287a0fbc1b0845087df00741f783e908aa2d521f7c01d08aa2d5a0fdc789003a0dcc59c81fb07de294222ac191084d11465ab83e916a90fbe163801d06e60684194821f16720dfc938885316aa21b48f483ee887f1cfc97041fb803a0dcc0fd8ad2884f19cc15e96c3084e59b221ec01d2f522b12213c52b23c50ffe0c6967924310fee345846d0f290fd600e8b7c87df0ca4309807308e60fba1d4cc5d060e05a45b9439591de2de21b6c01d16a10c1e280870b0abe12ea0b5c3292bc2214c8f4889710a245dc312850f0e16157c915943d02664dac3c784b702d61cf439c8771243219d49fc42c9803a2e0a12dc01d0eda096cbd3428b865200745e1828b16b9045e08881171b410a6608a8e18851706248a44275a8522c7a138c01d16fd099e00e8b8084b70d945a841fb803a2b5459c8ac082ab114c40c41338abe58a2074c01d1589039e2338caa8163000c6e54075816201c403a8b2881632a9403b8a4a815f30fc57c4081803a2d82033c01d16e900ce00080af00c20b52000c0611c12000400e803300ce020405890592e8204541ca8400816300cc033800108520c1a040ce09015e019c0588ec1020a0184000801d01024164ba081151ed239f4113822503f602cc9ad90b281030a147db8e0901623b04019952901023fda058c2670065019e03380af00c22c1416c4067815e01847048001003a3b040338fd70502417c058906701ce416435b83e7088232748508ca881cf02bc0338fd70502417c13c8fb71c1200a412782c8816302bc0338fd70502417c13c8fb71c1200a4760804f049e00cc32c86030d4e10fc21e8ff70162039c82c83e700fa55fc3e94067849e019c82f8e09150a0a6476040679c123b04027824f015e01841428fb7005204cc82c806720ce1104aa288310fb21fa403c80e903423da40f4822280cf3b0409980af1b12361401986590bee05547fb80670666291c70784550d4d055609990591c1202bc1428fb7005200cc027824f054639f4217905107be2132099c0af050a3edc019824f1c1236246c284290b9e39f483382a31fee109403340af815e405c0308e0900020074099905f04ea3082099c0af2a86382480b8fd704b60184000801d184202be80b8e090066166c05780332a5205540999059202e417c36180610002007470483e7193a1004019842f0d250556057910902664164057824f202e3824000801d15063f5a099c0af00c22aac57140afa02e01847048001003a00cc760810d015e417c09990590d860f9c54b83ff193904ce057905f202e3b041278033026613e4833413387ea02bc82f90171c123b04086824f000200740198fd715522cac82c40af849e405c0308001003a02bc833813304fa055482c86bb18b1055643d80328267405c7609067006638240868001003a36246c28fd711624164138865f08a24702057c0af05163f5a057c5f7006619642eb8ec11b123614057839b026608d42df83330ef215bc69641338bee00cc32c8e850666) (ReplayFast.packedGroup 6 0xcdc8e5874d09ca473a228c1a5081615c400e82230bfa22f4a148899113a055444b91e90de612a424c83e90c960f6c1f38d34888f104c1ab81a5044e111c0c3801d15ba194ca1494df02aa0fa432543eb88260d5c22883eb0a52061c9bb83f30f8e5db43a5812701e60d5435382e50cb2256a1f5c1a5081604142b88563003a088c2fe8bed1312261445e8d3d0ce6529444c889d07661c0c384889723d21dc41f54451803a06941138187088e11265f683f50ca5111e45e889d23d2225c44d880f1132211c86d8563003a072429d93d103ca246448a8a4302ce032c0c483172631104e00e8357034a315a205c1e9301d0fd62b18b3e87df158c7df966a83031c04385818104750ed628983b487d7394c379963f095206a4205860d004e014c448807c876f06945bd420781e6339427a82068767429cb3543a980063df21bac51307650cde2b583b6858f0af45564095812a0702145d0b50475096e0e487b683e340cc743829f1ff906960f88567034a3b54bc3825b04eb0074540425b834a14748568ed503e2007462981f104b6159c0d2851d0b2211843f681a50a3a220476a8aac84b70ea40f8c1a51daa2dcc2b381a51daa5e1c571825b034a1474856888104ea2e94163819106c2266441081f084eb0a2c12d82750ace069428e859108c2220476a909d06ea0cdc42782c706c20dea1bac0e30f0620945cc874503220fac29a93728517069476a8b73034a159cbc38a5304b6069428e90ad11023b545bb8aad1e5a2e0a13ac35b0ace069476a978715c60dd41f7828b0ace069428e859108c242b476a909d003a1fb46568275192d0dd614583ef003a159c0d2851d0b22118485688811daa5e1c84e8a79193a32a4071837487df0a2c1d4c01d034a159c8778ed517a90dd61df850b0aee064439f8f1526750a2e14581a51daa2dca19bd2ff28ba5efa145c35b0ace0694bc390ef04b61474440909d07ea0af41f78a611eb22e7212dc1a50ace43bc5a841a5834a522c10e825b003e2b1212dc35b034a333c28d8497216a096c145832988a62ec2145cccf0a361394a458213043a0a2c9ba835f04e22e3446a8bee8517333c28d948b042608741458b8d199650cc5f7428b999e146c138425b834a333c271948b092e159c12d833704b60a2c0d28ccf0a361394a45821d092e42d484e937506be0ca42298b7886531c2ca148329170e2e142b99301280d0ca6194873f1259096e14581a5199e146ca458213043a125c85a837502aa114c12d8bb486eb1c2c1ba88df08260ea45c8441384b60b221bad42916a6096c5af428b834a333c28d948b043a0a2c5df801d19910cde2fa840d21961a7c85f81272d765a0a145c1a5291608741098ccf0a36125c85a833705160e8c272837487ff2ea400e8cac87f7331400e8bba87472fc400e8b5c86eb4dd41af88d517010cde2298bb285170a2c1d48ccc862b46bc2b642658eda0dd20d2c3570ace069428d8595043e5ff40d292af034a5124132801f158e2b5456b8a3b19c62b42132c567034a146c2c88461215a512484e8315003a0cdc1d18649152a2a7453c876d04c90e8e2b1801d0a3642b4a24909d07460fec6578ca30e7232e42b983bf0a1a01cc0c681a7289644dc40085310e250fee84e851b215a51241d1856307f6007422843fb803a159c28d859108c242b4a24909d1966327465498050e5a14340398161226e1d8439b860b031a4d44298944a874700741d183fb0826328a1fdc1690eda20521d1c1690a06129400e8cc7193a32a42ba8073077e06343a0934e866f00742b3851b0b2211848569449213a2a6c6628cad199a328434583bf0a1a01cc19b8cb7300a1cb40b091370ec20e8c39b860b031a21d4a6b9350866f00742f2431594a642740d2851b215a159c5c0859108c20fec18a8b91066e2e7a18ac76d062a5ea41328b8687f70694a248b7c862b2e142238b92862307240c4869084eb184c2e441fb877e119c2b9850f0312038c781856d26761d4478a41a586ae0d6c2b381a504ea0c440fd81a50ace427418a821f299a16540aa84e526ea55cc1af83fb15fe23541ff8bee862b06943c1831103f6159c84e857926ee075c1f987c709ca13ac39b874b0aaa03642c889db081211841aa83fb062a05542248b1916362c4458e8b13270a21cc9924449894a140c1ff8c9f195615cc1df9325031a13721ffd429153632b45fe8ca087f72e145638a55171a44a45c541fb834a159c0fd827588fa42b413a859683f70c4400e909d03f62e6c4128a5f15a60cde163831d07fd07ee0d28311003a427419b8b3903f629743298a3b0c9229643e38689167507ee84e801d03f62b445648995058e142c78d41fba13a0cdc00e83fb03f62d6a1fdc329003a159c84e83f30f8e4ddc06c868909ca1cdc3a5859113b60d541fd83150f9d0fee194850f003a1c2ca1e896111b60b1c9438ba508922e6219bc01d173a2b545308bbb00e61d4a188c1a528b2220413ac21f09ca4dda0d2c567213a15e40d285f508fa42b42cb90b509be138c10f90bf01ee02ec13a8937138a12b20d2c275062242740d28cc7153a332c58f91291945069613a8311213a0cdc3b681a5171a2a646618c9f195611cc34588f2834b42743228155216a118438c81a514860fec58c41a58eda0694324845514f106963b680cf034a200c46388fb0eba)))) (q (q (ReplayFast.packedGroup 6 0x4fbc5ea41bf823e156c5f98b910392029458f951919725c9ca5340a5839252c444d880f1d9a02949e8411f98be2ab45b9811f2a320e341fa88ed11ea46548dd93a906be5fc48428a86823f0e3447a91bb0eb22bfa052c16101476014072401386ae003400980a3104a331c58c8b8b0a0e1db4209870b103a07b2051c00d0ab6317c3b686730766316a009c00d155a14242ad80130ce65c5475940138342332c5c887690e7e49740aa91ed07d2328a006c00d066e004a006c1e70e8a004c00e8373034a11540518523023e5cec00692a12a32466c17a8af312e220244b28951014a255208fc0a308aa079c009801d06e6047c5ae83fb057a0d840c8837b11d213f4a8c8bb2823f0dcc1b68361155a156c15e97b309a6109a051c1e700260074c05835f1702007456285092cba229442c831d06f101962848ac480270d5c03283a3034a079c291973b0e8a4a848cd82f5002600345798971136a2022006c00b001a2022009c74523365cec29181972e1606fc0e088090416004c00580a280cb069462b8c5d03ce1d141d1811f0afa0b541198c210a461d94179850b00ca1ff216dc6730f1e45d40724233823e079c3a2860b04661cb4ba4868905d108ce08f860b07460b6c0f3874517aa08cc3de86892a320ba6556867301ca421444f88c90d8e0ae4610423386be0cb419882331716206417485028467148c0e4823305fe1e540e0818527da436c44c908501c90cc6291817f11c20bfa032c4ed00c90ba629b94a685cf13f4aae42e5832a17ea119c16102fe24aca538818823f069462b83a303ce047c1198231140a27fc2ad895d0ce60fd448b80972eee0a44159860b0c86572c4f7411f8142079c3a283a305b60694172822505b20cc408f85f92bde1ef4b53859a823f0e8c3a2833105b20b6c2be81a50c865bf4173980b065e389c08f833305d10cc629182f10f2a06ea174c33109d25b8a173c4a32ae603fc74f42e58746079c3a2952f0746079c3a282e505e64a82172c1e70c860e8c04b87450a4624741c9833325421c6c17a93f1279e5b148a393b3029204f42c542db8746065c0f385230e8a5c2c289850d2fda0dbc8e7934505b64cf41aa82e705d20b949d18765024a0ccc4ad450d834a315c1d181e7212e1432289c237046a0d52286cb7318ba2ab41fa8a808a17148c3b282f505e64e8cab587fc87470d5c1d145038ab219cc85390848827156c40343a3834a0e8c62b43f388c62fa21d1c1e708aa0e8c5638add039244e458a8c07294d0e8e22a81e707e62e3c1d187591136203c20943f3834a115411181e707e644e428191d916c5140e284965d1132436cc05835f291a03946fe8bc68a035034a8886c889bb11bc2348b1124122c4a22ad7fd03cd114603b8b8488931eb407243f386ae069462b835707e5111e050877e87e70fcc62e441383924f449308161300a32da1f9caff0a12079c1f987010e361cac39684132cba226c8bb878f0ce62ab43a68392882727dc3d6895c87e7079c9df8745223214242ad965d1136227c40791771192104c556867307e61e4c30585370eca145462a926116e50fce2ad867307e61e4c34487bd06be55545ea44138a12597444f88c91136203c44c9287277e1d1488c91d10f0615f40d2836f03ae473ca8497cf0d12104c223860b0c720fcc5c58c9d1966280493093f10a6a5b42223c76509ce42349a28227026204ac1494413a23214543b2860b0c5e0fcc50084ca87e719cc362846f18a10fae28a915d0f950cde0d289e884cf082c0cb924683cf0cdc0f38266866f079c184c35718b9079e18481e716fd0c2619b830925b20faa1bfc2bb2f650c261bf833706ae59ac452885907d6082c184831f2bc22b8a1f5c37f03ce0d5c5b9884b16a10f0e8ac87010fa2254a1bfc1e7076d0cde18481e706ae06943c1833706de075ca8483b70ab6348c2838587113a229444b91e910b22b144c5837f0952364c15a806b0c160a4c5b0433786ae0c240f381a5044643ac5a8430983ce0d5c5b941e7803a0d5c62d8357066e1e0c2be81a503ce0c24bde81d70f76036420983eb078603921f5d66b113645dc312880f11324a1c2b1801d2c5214dc29983ef03ca031c1f5849108fe2a4ca8f8a94878712ac0bf85170ad6472c2aa82e90cd20d52184c1e706ae0cdc20983f306120f0a14ac2f105290f0e39f8507003a59ac44e889709320f0c0bf851707d2472c325870105e64ee43aa8bc70c164f0a1e1d66b113645dc312880f0ac600741e1867522b20fac29b91be86130fcc209850703ce0cdc2b181c92e6a226444d90db101e18948bb93d103ca0584063849907d6039428b91cb0ad61c0417482f30f1e19b450b84390cd235347208d2706be0c249f643f388260cdc00e83572cd6226c40783f30ca6033c1f781df0a6e05848ac8701246e0f0a1f9d66b1136203c1ab801d088d0fae280870b25aa12da0f3c357066e0facbde819726ee0fcc3e3976d09ca0b640f3835505ce0b940e081251bce256c61c833305190fae1ab83370f06007420983eb17aa141c2b1801d03925cd444c889b21b6203c9e8816125e231641af8e530f72399461043eb88260d5c00e966b1136203c1f584478a762a021f5c01d08910cde1ab801d18b60d5c20983eb088e114400e8aff0f060dbc0eb97cf003a50a41929497294a05540b0870123a2) (q (ReplayFast.packedGroup 6 0x40f215bc89b22ee04ca08dc8a50fea226c40780cf04ce0adc9be811a87b307349df43c3859a040a053c7610c7a029a1dfc7590a121cfca52870105fd0ede0c689fa8767047c79b43a382c20c0a053c0a700c10bfe44e8897064a1bcc30582fe83cf16040f343998d5e14aa1cbc0410fc10e4e0d2905e85bf13ac16f4377823e4a221b2c325087d0d8e2e18a2e86c3147c316435b834a287a1abd6c700a90d5608f893e86770694afb4339823e54aa19bc7430df50cd608f83ec865b047c33f431b834a4b0a180c11f06010bf608f82fc8607047c18142fb823e0bea17cc11f05f10c5e08f95ec8613047c6c44307862e06a217fc11f27e905662bd815881070e5c04140c989d60322090c01902410bc608f881a85d3098c76242df89be1d9a006c00d282d0ad608f962a8563003437c429780a220a214ac1a5202d099e2b1967683971c0439881ca83e755d4123819d2689079e0f382b303df047ca2141e782ae047c000d01705ae00047b441d18c86273a000c001207a370c13f81cf86163f5a0e6c7010e5a072e3d6823a837f45b41c64185823e405a0abd29f023f0d6c006411d8c7a4aea052c4a502d221e444483d9034d0036052800d0611029600e800d1701028e5ae816915d500361ab800c813f05a418340138a2a12ac0eb857f0ad625e406486ff0eca189c265400d813e003405180130591028e0068013023d00c65af801d17e5004e051855b002600c4052801d06ca1c546a193272cf60ad45bf9519023a4664543411d86ca350c15991810e0200748cc8b69012e18fc0e8829503e502961ab80a30eda029408e83c3171904768f98030814b028c01891f32332546440c403180620db40ab40a38062028c0d2837304461e6c2ad836d06ca57348c08d4305e6071c0e78eb305560ab4001832f06760cd46998e351e163d3c17886f105be3b644228865141643ec7b540a386ae2dcc1ab811d0062028c052834d02af0d5c0188bd4814b290c56e81571635028e2ad84790eb2226c40780a514ce033c0ef816102d2028a0abc1c907dd04763b680310ab6004c0d2811d06ae088c2fe8d3d1a8234fc284965d113645dc759866d000608d419c833b091a12647ba8157171a102c5a941578c4a203c1ab8571066205541f4856b1b5a1554204888b03920fcc5f3411d80620d5c08e8b53069a2b1a08ec031034a0d5c111801315fe1d6444d880f0c4a156c8bb8eb30cda0cc407282e9091a0cec19c82350cd20d5c24c80a51b5a15ac1f48be708862fa2018c00d00620b241ab8031037d01b60b4855b0eb2226c407862522ee49f40368792806300c408e801d0a72294a08ec031023a60bcbf897ef041a0d7c197806f02ae099c00e876d0ab6019c2828d5908c62e9cbeb8ba082af082c00e8523212e5fb49ce823112aa04b4092831b03dd0476018876d087900c6018811d02fe145c3b681852e6e456208ec15706ae00c40e6811d171a295456394df09a904760d28357044e04743ac82e9113a0cbc44b91e91ede42340e584e707321c9450141cd82ae0d5c3b6855b03ce2e34563966b0766226444e866d112e07320f3c3570ab62bfc3ac8899113622748bb88971d6619b40e6d195002606149a686890de6182c24c86e283970d7c174908d046a101c27383d5261d06161ab8c5b02af00c4a8c835700621cb400981a502ae089c0c28a55158e1d0428497b92cba0d7c44e908d23d207446dc8b62830b06941ab82270e5a14542bf855b023a1d64174889b065e0cec8bb908d118a3acc0e8866d11c20b4c483415786ae2dcc08e85090eb2227443681d706ae00c439684ab0afe004c0068729136a0fa44bc856b1b5a31440648c5308c60efc1f5411d86ae2bfa018c03101ca0d5c3b684fd08261c2c62d406d8cda0cc2018c01303ce00c4072835716e60d5c571855b210a226c8bb8eb30cda22943fa880f113246543b684fd08261c042918197019e077c0b093a300da0d7c196921305fe1cdc3ca406d832e0d5c06781df02c24e8c0358523034a208c08e80d908c211c40ab82b3056e1d043d586890dce18fc31e8c328063079c3b68013034a0d5c1138031158e206452a8509210a528c209889d06be1c048f4908d1b7607445b1403181ca1db42ad84a509fa421420988991136227445287010e0e203c41b917723d21fd4759867100060a5c1978335211a52ac0c284f703a2036445d933d006205a40ef81a7019e466c26d40318eda104c2ad8571148624e449e8af1019e59dc15b87411a56077c15881cb039a046c44485f100da00c20f3c00d066e065c291820b273a5f541ab89b503cd0cde0098d7316e6004c6b980e50ab6421444d91771d6619b4312880f15fe0cc60b4869710f10c766de8ddd1c950bd624c86e90dd6189c42b42f391da34e447a4091893e0242174c55b0eb2000cc2d42c78a82494204fc1a513e1004e00983b7034a004c1ab809e8467333400e8bc28027004c1ab81ed860a2e020f3d1a30e5248ba0dfc00d18bd047e1ab8c5e8027004c0df81e70eda46344818859120246ec1b1818b003a0dcc568811f06e60c7c163837683cf0d8c3b6878a837f00341648012823f2094a8c9085175d004e1ab8013001a047c0df81e717da47cc5c541e7801a004c0df876d023e156c0f386731d6623b48ca918b16a5079e0068013037e047c1c688ed21b6) (ReplayFast.packedGroup 6 0x79c00e801f2fb2317a00fd7fd003d018e099806301ca046c082935d06250396009813300c60c4c290819703ce075c2bf877d1c7a1ea400e94bb238e072c207841105ee1aa4222829b1f823ff4151829d1d0e40cc7da88c480c7046c09980e5210a226c312806301ee428c2b7951b09fa075c0f3801d136a0ebc62c8475061903de099811b01ca421444d862500c6064c44e889709fa0414009819703ce157400e8c53023a316c39d80f718b25abc38092fb25ae05843978c20823b079c00e8c5301ca046c842889b0c4a018c08281330aba1d0407b811d18b1064e0f3801d08d6314a031c4fd0f521574031818f846e08c41784133831e064c25587a903ce0074206952702650b9e2d885b70d4a115a0c9c11b031e0c4c3be810503ae15bc206925309d2064c74c868308fe5bac9af8458832700740f3811b031e004c189856f2a361df40eb925309d212c40c9855d05ce065c186894f268a1a241af874128e90c362ae8587114a1fd40f380d9057300744828c58832710342b7858108c211c4ba0845913de3a6434194e500864ba20c7c313031e1324009418f83ce00741738c55094a0cc408d81e7020a007415c83130aba162444e88971136189444c836518b61cec19689b3136e314491396af0e02064c0c792fb27fe12dc3aa816d061a0e84307933128ea23dc06e868d0ee64baa1b2c67900250cc62c0811b020a128c0f3801d05721ea4354844520ed0c4e3d4820d83ce0074099c9b500c5046e0f3801d136a1ea408d401f83ce00744da801e8237079c009801d041a004c19881e7023660bc571411b80de004c0af81d703ce007408d817b1502065c1058a0e823700742ae81e718b6004c6288c532a2a2b8c44e820b112e4ecc9dc8c2081ef13f42c091070d1611a406c947506be208a031c1e700c6079c00e8c5d0266007c08d80f72d82004a07bc1e70b02041405f932706be208c06c831303ce1604082932706be208c07a80f70026057c050817d00410c4e0f3801d2cd622649438c5318a2547c29a83ee8267046c0f3801d18ba079c3b680bf2cd6226c8bb81330625007e00e81e7003e004c1b28a81032e082c9e9436583ce004c0cb801d003e0d9454e81d70416468cbc0815f245e5a34010436583ce007462e801d03ce004c1b2900501c90d9654097f106be4ea2196c1e70a5908361068a8082370cc4009832d06ca046c1bac1e700c5046e009951903ce007462e801302be148c0f381970b0200740508c5509fa4214a51835f104603641ba8c5301ee03d4010817b1c424e8c610806b02350dd60f3801d18aa421444d91770aba450c0f3801d18aa421444d880f11320dd400e972518a10dd694397ff0a6a099a1b2c33103ce007462c83f518b90cc600981e715c60cb6291872924cd0b860b2925485735bfcb8040bf83ce02fa13ac1e704e90ade11b823105f5090e358902483df08dc2d582310b7a1cd417d41e7ab92004a0efc3b704860d920e5c4ab1451060e15b88bc81c311bc3098fa4814f089c036c11f1ed100f6880807e80270ecc009401f8e52246a009c013007a047c00f8759113a47a40c18453017e44cc3ac889d23d2225c44c8571003a360c1ed8c508027029c08f9191014e00f4036872d003a02844da801280db039400e803d003e11243808759113a47a444d86250a12029c0b48879073e0384666806d12222a72070c03d014e1d6444d84490e0222748f486251132142408f857101c21d6444d91770c4a203c2ae8581003a072c7598c5c839705a40ef866d055a0cc41138f38835b417c5548fd6830700749c98c5a814f047c79b80a681c3007462a818d0e8205a443c80a5034e0e7cb678c50814f00f4053811f003a16040198f69044e04ac04d8145028604dc82c8e3f2d8a2774b7a40a7814e00f400f80e10eb222748f4801d222a0f2c0b491ff272630ea070c03d003a308400f8759113a47a4053879d007a00740c68321242e315200fc03d003d029e00e803d18ba00f416a80a70a12060c00e811f2cba226c8bb80e106de06b20c1c03d003a317401e82d5014e047c0c1903d064233aa0c1c01d0b02047c16a85092cba226c8bb80e1035a1d1450681830f7506b66638c3d0572405a0c1c745239e2834bef8665268a44bc14d84f5000e339485d85a52d4e090472240e1871a2ab2053c01d007a047c2ae8b1d16322bc41fa86730572290cb8f8b110926137480640718142496201ec11f03ce51141b481d7014e079c08f81ef05a200f40708071065a1df40e5911506ee0d443cf82e1035e28740038183060501c654780cf064a0dd40388c2e81c34acc586403d83ce4acc0f380a706d207bc16883b50566324454780cf035a029c0f382d106d231a48cd863d0922038427b84f3007a4d121dacb0d28462c2a1bace6f138637fa0f9d7c3207906b646190a92d09029e0f380a706d20f0a053c1f303ce07bc3ac889b0c4a029c920823b113a47a4168855d302e12a40d48701137605841da837504820c0a053c1f3023e079c0f782d106d230d405080a7035a30b40e68012835b06342c08759113a47a42848321035a0fa60358060814f160411d81690f5a47fc3808c2d023e029a0f9c57f03ce075c1b481ef059a07cc08f8f3707d22bbc191903c87d32c3c08f8c3501420fa427d84fd04762c2c74a833709950fa608f94a3039e))) (q (ReplayFast.packedGroup 6 0x1be051823b00de08ec27e855d002a161c44d9177101e047c0828581019e099c0308e7d0a6e015401b879107562282052d03d039e370a051c0a3003e2f7c1fa801480a7014c2c3406f803e2f940378be0814708ec00a908500a7226c407853a805f0e2c1c4814300c100560298015014a047c11d84fd0aba028c1b582dd282a458c39b8587113a225c5468a8f005e29c2051c23b00a6028c8d38a90814702fc029c015014a0b4408f95f50476014c842889921b60724168811f0146085c1c3835f25e1028e05180530476421444e91e9234e4e4c58740a380a608ec27e8095a8f6324a029c2d1023e57d4029406f8eda060a029d43f05a2047c11d801f0aba0254029892f042e057c0f7838706be01bc4d18c1f0e161cfc0518097302a058497e895f08c2182c5098151194a0a4a051c01f0e1613f45e9940f25ad01be00f932717c5014e04a823b003e028c38587ad15b500be191943c802b014c11d8015005e2a4416e8a8b01ee2a3a029c0a5002a2a32017c01502f608ea00ac015014a00bc08f821704760474029402f814a005403782cb005e322c1df8b08805f029400a806f059600bc1df8b0f05ba2c3411d80f78e160b6a017c0a5002a01bc127823b00a6421444e91e911361894407889921b6072427e857103224bc498b8b0b02d21eb4c0188792882069c01785d1061e03dc070d5232ec901be11d8053210a22748f4889701c20644037873f27262d2c57b82dd064650f45a4406f989e01bc5a340e18476421444e91e90aba0384729939315dd0386029823b03222c2c616806f86425102029c01f17be014c10b806f0d5653aa037c05302be085c497823b09fa007c2ae80950e7e01bc5f182dd1342268c5e992b9064618544728fa501c246ec2308bfb03261a84887406f8e7e007c2ae870b229a394c3858bc92ee619cc2e740538476007c0298c1518322b9c16e91fb182d014e11d8053059613f400f855d00de1cfc1df8aed05ba2bac38590af0b0e45341cf889d15be225c04d87550c1650b2037c23b09fa007c2ae8c1d15d20b742c381691836226c407917724fa5bba029c01f0aba014c03780a305ba394c5e9406f803e157438587ad0419014e00f82b8802b00548d3823a802b029411d801f0aba014c0af8bdf125e2f843a0830d002a25ec04b82cb2eed005610b892f0f522f1404b82cb29d60d7c00a84fd00de2f5c85880212d2a284c5ec84610d1651d2037c4fd08de51d43458bd9278203ea00ac0150b6201bc173848722790c363a087a909fa4ae4191861511ba03847d2862508c211a40c782e717b22f2c5eb420d9ca62b62029c23b09fa15741068587113a47a400f8adb2726014a051c01f01450836052823b234e047c27e820d042e0e2c1af94a285732f3c6fe8ae8841b007c56d91fb17c1029611d820d014a047c8b2823b05a250fc717810306be0ae2178d19b0c7a258a15cc2b90392529a15cc01f05722bb40b483d923fe2f4a15cc01f17c613f42ae8587113209d68ca93a8814b08ec052820da2ca2a440bdd1a7017d0296052817b0476047c10b811d83920474a53417b82f602920e5d41f191d05ee11d90851136203c8b291a70e3a2c3a052c23b003e02940bd81cb133a073639382b68397148c5f180a106b905ee10b85232faa459400f817b17c9064e2c1858517f611a4b4a8c0082f7007c5ef8217038624bc27e87410eda007c2ae897f014200840c9835f11ee53e4234817b17ad064e3b6811f003e15741c394eb05662f141c6867311da5c7c8ca8bd71b2205eeb4a8bd8814b05ec8b2874f0476007c56d8be500a71d6444d862510f222748f4816909fa06340d3802b23fe1eb42e88899232a129400f85710e820294444805300fa1f4c3ea88a90e22167c37783c51b222f7a0bdc23b09fa15742c3889d23d2226c8bb8625101e22648b2801f15b605a40e6927d23fe05ecb778c1882f7063443c839f09fa007c2b894a30e8209a40528d6b17ad04ce110806c823b0d7c1c5411b803e2f8a051c0a315d6306c192949681ef062405240bf803e299204acbe1003f02540eb8013099208343c181cb03ce025400984c9041a1604bde87bb023e5f7c05e80d9032e1e0c0af81d7003a144c2bf806f003e02fc45e8899250e046c196811d026612ac61980f72ffd047604a8013017e05fc28b811c8267004cb608094823b22f444e88970a0e5cdc96b411b8a2e1ecc7108f90803f079c04a8013099208342c097bd0f7603643c181d7003a007c2bf8a99152a22f444c928702365b045494095823a0254031851307ad04761068095023a079c00e8c5503ce1604009820d2f7a1eec08f97df1a1e016405f8197003a28342728c5d2902070205fc01f017d047634e940b09e6473a072c4751321025604a80630f06075c08f97df039634ba04ac01d03ce0474031801302be28040cb85812f7a1eec289813329ca05ec0728521012903960318013003a16040f3801f2f7a1eec1e5855d09fa161c45287f501ca0364b7e82b8826700742c0801303ce007c03197bd0f760f2c08e855d09fa161c45287f501ca0364654846b057104760f380630b02004cbde87bb01b2039423a801f079613f42ae8585114a1fd4482411b8956547c07bc4092d71039600980632f7a09d200fc01f00c604140f385810f761d1408f8a0c80c7018c1ba401f80c6) (q (ReplayFast.packedGroup 6 0x1ccc0108d9505f24a5c1a4856b018506f62d596a282bf06f40e282170a4606ec12793a102be27e49fe41c5925e06f408f824f02be09042ee905f042e093c01e81bd02be438c49782410bba52a46d48ed507ae00540e286170c2a336a07dc0a101f506f61e08139023e093c10b81bd10b6438c1ec41c5919633f20dec03d049e02640e2864d0782085c51581bd2d4e55b46d941bd837a0f0404c8147011a04e42b784c9277906f61e08a2b042e047c09c866903790716050803d0782047c04c808d028e0faca17852302720fb416d81c50ade16cc35193bd090a15242a182e5245d0fb601e83c1023e051c1f58523042e04b409c876709ee491c3b085230ece411c17784ef09d650bc046809907da14f42a886691d4a1f221f6c0a10ec202642918767208e55c4a178a21086a1a1c2dc865f2faa229a1f5caa702722c020afc24f02ca550c0af83eb04da09bc6ff43eba51a3eb21ecc13919f50f5e1278b651772185c5cd43c58142188a1e0c2170723047c1c840c3814213c427685550b46030c94b43bfad8a326c653846519750ede6a98d210552359a1dac863076a0a7c74489571cfd0ed67ff8ee7096a3fe2174ce831f7a0a8c7fd425f89c213bc3b141cb87ce170c174416583961c3c12f816485e70d7c17943af81425a9c34385b90cb235ba1d5cdab055a37e21d0c0031ee50e7e00e89588737075c752438f846a08c4a3c4387814219642ff92c90b7e1bd43d043858a7e52ba1bac42926090d9608f922c86bb4c34a2f88fd0e0247a47a3911a861b0acc186830e869f27fc00e896c8663034c2088b30865b41c4819907d0d8641da040c08118410c6e19e8d5a8627007c4f842438486408481486b32055090e12186bd0d6e40ba121c24320450c3e83686bb0d8241e2186c6b90d8641ca17fcd291aa50bce789978b053a3cea173c14502560e6ca5a42e18e162dfa16dd6a70bae0712162c0bd0cd2199c2aa42b991722a32146c3470cd2267a135ce45217a3e6a051c2ed0145099e0a1826684d315acb5f4267870a00ca129cf131efa0abc71d42458ab61db4179878c841b516c560413386d204ca032c0652cb907be5a18b4d15d6141ca3d41eb94be00ac55741e7a8fa0c6a0efcb4503ce2b5a0e7ca6300562aca0e5cfd11bd609ac7c641a78d7a403a0c9c62f2e39060e0c6927482f74ea447e889723d221240ef416d97822b5c283816c82bb0c0c0ae82fa82db59ac39f889d28420bfa0b2c2531bbd046e5bf811b16a1057e7de904304d63842099c11f070d0476644836717b9046e5bd945b1705024e96b93e525e102260448053012503ee3c1910b06a103e62a592c90c02168207bc4bb14dd03960d28f6881c7116422d83cd225502265b7808916d5037e70a8e0b096a36da06ed22526e903361228a7c814b2f0c5ae834d15a902565b88ac3069a2d3a049cc4d179a2dac8f98c4a8113558c5b84001839200ac08f802f02fe0004a8c8093059a6054afa808923ca0fbc5484093800200bc015817f062e145c00f80bf0e66024c1b580f91b1d024e015802f0a2e05fc05f87012a32072400f80890a0e59ac44c889d21b6225c97892d704d102268f98c92800300bc015817f0a2e047c2c09519012a0334052808905660002044c78306d615f4a8c817f062e145c08f84ab070e1f4439980dd012602240d9809d2992587414682ed248a0d3cad7910a81bb1f443c1857d023e12ac3d984f703321ef48a382ed069649143328d2c814b047c01580bf0e020294283966b113a225c96b8a71130630aa052c2d7014a29ec4c18c4e819b0dac0bf831702be145c08f84ab125e085c6d4838f0386051c096839b004215ac4a54095805600bca8c80cd06be0252066c581023e0e241c582b3042e000205fd20b060502961b587830f7e2a3464582c51aa102560e4855d2aae324cb35889921b64bc2017c581003e04cc0e4802f06be0dac04a40a385d6472a04ad1f123e62c3a037c4331abe10d2017c581023e00ba01ec11f1c5d00ae029943f002b014c16e823b09fa157401581cb002a08ec015806f00a60b7427e80cf27c205942ae80e501b6037c07185870392226c40780cd094a025423a8587113e232444e88970efa047c2b8856f283e064439f89e713d621ac05187c30c1a184c3e6402b803e2f7c00a823b007a007c03780530efa047c5f088cf0e02157427e85871136189425c855d019e039427e8587114a1fd423a82bf0246013c015889f119222748f488970ade1e9495c93930e7e19b4051953b307a172a051c7552bca5b5201ec23b002a01bc02982dd02d205940b6816109fa007c5ef801f17c211d400f855d0b0e226456d889f119222943fa889d112e033c15f80e5024601ac9d592b917ca03644be8981007a2f6420690a32366184c5eb403d809e46549438f5301ba00f2037d1fd00a7005400f805300de028cafc86890d3a2f8c0f58c74814708ec27e801500a601bc8b280a3014a064498b89e313be324464680d9017e428c63440bf832208ec27e855d002a161c44c84a50ae21cfc444931701b6037c309914d07821c34382847509fa15742c3889f1192033cb6a93e10cde0b82052c1052cde2422051c053023501be11d84fd00a6007c2ae8be3283e3252029c11f0146014c1b587832bee57d4a0a87bf05660292029c55d0476005403784fd00a5) (ReplayFast.packedGroup 6 0x3ac0778231018a18fc11e89d504ea1d82062c0eb01de08c411e89d504ea031414f842f024e51fc0ba82f1099a0a9a178c179054f5164292417582ea4eca14fc0eb023e06bc14f42a5823e0a7e1678e3e84eb0bdc17692f8818b03bc06280eb0cf60a6c24c82cf04ea07f420e820284eb03ac33d829b059e10c4101c11f1c7d07f62bf8e9b035b08c44ea83d9053d0316167867b0bc608c42a780c5239a51fc32089330792111c356972e818b1264152854f059e08c406286cf1b3618ac6a28203042e034c075814c818b126415288d7023e0b3c1188105049e031410b80d301d605340a789a903fa405c4518ec1035a4162062c5e30aa6153c29f867b046215fc0f88499054a154c2a7854b0a7e0b3c2bf912d04ea034c07580c50b520822152c54f0a7e010414fc049086909d62a9854f0a7e08c44ea8293014643b49de8e67024a0802051c23100e2028c97c420387ae0f4430341e58b8e0f742f596de81cb053c68d814c819745c4b79409389da34b2000cb7d155a00f42ae802b012607240c8800101ca28cc51a8b4b296208a444c889b113a211c407889723d24f440f2816102ce032cc0283071a1503961b3834d23e6516c4958b49254e2d1a000c093155a00f401585810992000413a8d0d28b63422049caad007a018c5ef403d96fa320c01e809328ce3232049c0e5191a4abcbe989b1210e114c38084a50ac2080c4a4894716962b9c5a387410aea0724308819106ce488cb0287750ee6024c44b888310d612dc3aa85ed0b8e50d2101c81725620c9460a40e5988a248455b89231572519c10389b114922ad40418a68807b320c76a829f007a195410a80e4807b31140d28789019e2d2c2b382a518320da40eb8215099e080cad98e3309ce00f49ed94a104750a9662281e90a76203440890db23d24c6406c8e551a9e428c685948719bd0a7e6228a8a84eb546411d8275005613f42ac941f177909d65db8d0123e633fa133c05501ae071405b835083770f043b2417b9aba358414e8d4882c704e494141338266179c6ca835900c20d6409985e72ab639f41ac816302f63da47fb821d054e0b5c3419064831b417c81e8ef12efa18720bdc1330bce0904003817b0ad206bc72c417b86b204cc2f38d9500c1058e50a813306b2179c12080072ab6055e0d78e3e8267055c871944d0bc609040228e25000e56241ac823b035e04ca057c075015d055e871944d0bc609040228e2506b21df411d8157184e0e0ca834157943a5132099ce491dd20a9414f8ee5096a3fb2095c2f70bce36540dd411d9dd20a941568eef209e12d483140f98cca0242054c0a9188a2dea054cc451912047c62280a9093235cc16886af002a0dcc0828c0f132e0bc41b2901700c204dc0958e691d8226a46cd8fd71db6417a054cc45002a03e40548b0681f3311407c8c11181a0e3408e827511d903e61658211026502a66228c290642014e08f903c805f014c622802f05a2047c1338f68805f3114017873b0152055c0b1801515ca03e41929485047605ec5e6818d22662fda0bdc01502ae31140b18ae5005e02a408e817a82c702a407c91f3005d03e60ab802f01521db46228015159e2d6428780f916d60cac1b387f7303223e4380823b0c32471c5cb40f9988a0054567836702f502a66228c86810707240c4850f0e7615d419283670c224d4c9119401015214bc3ba877311b6058c43587570eb6171404140a1814203e206ec0a101b90bc605082f085eb028417a43fb814228b21fac0a10ff50fce05085ee8037028400d43f1814235ba1f6c0a115f90fae050874887d3028425943db814226ba090c0a1024108be050822e819302840644159814205621ecc0a10ff10f5e0508856878302848f34381814234621aac0a11b1d0cbe05094b485cb02846df42db81424f02134c0a10e3d085e050930e841b02842d1420781425ed20f8c0a1240d07be050863a83bf02849e541c58142442a0dfc0a129c506a60508808832b02849644181814246b20bfc0a10e4505f605090b682db0284469415f814242e204ac0a12121024605085be80a7055c622801500a602440f7800115b5024600a802f041a014e029811f16a231143ac889d23d20fa42544053805e0d9caef402f992a31146448c45002a014c56b81df005e2bb2029c571012a047c04880530eb2007c44c889d112e47a4192913317f635b41ed409196be0c941b480a104221cfc4bb855b06aa4b6c1038b71030203545d59469236a118c5de8b9f05a2024204ac55b296222748f4886d112e07a400a874f000206a48fd908b02c208eca5d856b173e0fc44028bbd012a0b440b640c39392380a05fce030d6e381201ecb4b1a1a50a468540218abe56da00ac01505960f0200ac2171ed20d6410b89452a420d7c0ca803d02be2d84010817f002a312462581bf27510086050821702be00f40ca84ab0a2e070c0618f0522160084134856b02fa4ca44e2402181423c1406182170a2e070c05f802107021fbc18e417d814215ac0be82170a2e070c01e87ef2216071427c954b1a75071601e80212d060e0419786a903e106561b58d8a82ff2dc40298c4c818708dc118817f05f102fe28b892f02fe02fc399824080431dbc010952105a20b2c0af80c302be2d82061c0151851008605082cb042e36a428b817f248e04e405f81952216))))) (q (q (q (ReplayFast.packedGroup 6 0x756a148afe83a751240d685672466316a0d6d449003a2dfc00e85672422220428e836d06322b120cecdd92861045e6a48d7f05563582061c567092a19a403780c3016e49e2061c6690ace125421c81af11021464288848480b7016c70681170185066e2c8868f0b2d028e00e80a314a6548456240c3818636ba051c01d16a22e0c5c08b7f06ba028a0c6c9bd1581028e00e8b7f17022e0c5bc975516a1016e02d80a283173d044868e3282eb117422d84e3284905ce05e9462822f045c6e48e0c82af0eac709412f8c36393a093ce3b1efa0ab47a441179b92045a07cc5f701f10466a94814c822315f433193ae81e703cc35d86c1210103ce83a80f18d6a41da075cc5f17aa47cc62e40c38222042c6d2405b821e016a051ce1d02320a62050c3bf003a030a038c01d1735018e0b489ab21563c6202dcdc91c3a041c72f404980663f6c80b40138012047c0098049090203cc2068ce501e2473427a83cd01c61a9409386590cc207f42a0856b040243b421b813d303d012600980090d51004e009982700120004024801d00c6330402d8065823e419a02dc6890d16339c653404980120004024868919ce2702025c5e3221901265c1801316e601243b680090002609c11881d7009613d40cb8ce516f6156c5628b770a1211a46ac404b8002028c2ad80eb1132160c032820b2f0208048d180d901e61aa4050804b00e22e5483b812f07d5012e249804b00b641da032c00101d6226403240eb8eda46543d7835f04120364079817316ed028ec138b7a8143441cc178b928093609c050801300922e02050d8270012000405082bd023e405c07580a3023e002451580328147047c2b782310f461e7c7dd981f02ae3ed406980d5042d0286050801313e10286075856f0142047c3b587a105da0e6a050c013003e05d45c680eb0ade0024118818b047a08fc0cd848101e65bd42068ce501e2138c27980a3082a0282051cce509c610348e6848101e2047c11880d3031a0f6405190ec8337141c5c880010d962e1c9a5846911fe240443b91bb281a161440c852703de57145c2418d8ade08c424080f32dea103467280f11ae20e1c27180a1814207f20c5c56f21c62d8c0c581dd2b1235c20c5cb9100021b2c5c3934b08d223fc46484a682eb047c2b7801304621c9c4e5820f0f421e7c56380950ef6178c1c090e316c636541b084511c11055e2a7856f0f2e1cc421d8dc121d903ae3349527018b047c6c240139bb6031400481e90152005400986a9042200044e08f7e818b0844004848101e6103467280f101c60e7409381ad09ea345a054c02f0151030e0388ba308ca2e5a038c46f08d22e4a02dc46917410046121830d0d7e0c3a004c00909320044341805b00e20534b3187a721c60cd406240718022016c11884990d060cc400480eb042e01c409b807702ae17a40ba80c3032905d6008815709321a0c004805b01d601dc20d82310662085c0388137066a43b432084032a4d055e24c80110d06002402d80eb00ee08c4198821700e204dc2b78433070a103c9da805b046209a4061c62b02ea078203bc56f21c6090408f83852bcd016e2b7868309320b3c8718437070a580c9da40118932004416790e300b601dc7da958904a901de00882d10012047c16790e30932598c51586dd02961004109820b02ae007400f8c37162e326c03b80c282af047c760905920be41445138e7c80b7004416790e3093208c427384f5033a066c0cb83c529fa28ac36e8045080a047c0c68e088023002424c8231002208441ce814f02a2016c0384011b04e0c4c008407189320024075823100e2080487194fd04a9049e06981d52e0d004611884990012049c10997ef00222dcc5bd8ac503162e0a093c39d029e0544984805b80b60f62038c499029e034c03840eb808200ec0a64071873a390a008c49900e2004437480710022034c34a829b010f047cc0f401181aa034c0048499046215fc2f1843129fa107404386990e9a0d5422384af03fa155400881f91c85021e11894fd042e1264075808703be1baa043c009093208c40fe8011010e01a49d68e4281d7126413e86ea80e35db403840c5813643b2038c499046200240a78211023e082c109814d1b3600ec03589690bc653f413d809b010e03141af81f92e0e27540ab80eb0832049c038896b25f1049e08f82751c924efc0938b8105c22de20abc11f0aae15ac13a8e49277e0fe409389f10b0e229442c885d131a0de2093c01d003e114c0248b17280e32f2075c23113aa4ef40fe80a30f6a0fca062c087212605b417381f52e0d002607580c5035e0024093811f026210c471f412781d603140d7800908620a9409341538c120242093c009018a10ac21885e30ace12646ca811f02a635d436e81d2818b00242b5811f018a049c098966312d2438c876933d138d0316004856b0932031421690e321da0b3ca6e40c58932047c21b81290dd24cf44874049803a007c65f4009818a012400494fd0932438c12084370bba04a4376404981d603bc24c823113aa0f64024803b086e047c0ab82d10dba04c490881d38802074c00e89d316e9074e2008b73003e41447b189131935055e24c823101de0f6407589d5009210dc08f80eb02ad031607780eb018a08f411889d503a615fc25882c5059e047c4b48127121d05d63159624818b) (ReplayFast.packedGroup 6 0x83c393838081df02cc9ed80ef13a9069e13b86c1034d09de82986bf201907ae73a8e97201d073e1b4834a8043073c0f5802b00422ac213ad27121d909b605b932a82a713a42578152834b286c13681a4833b03140ce4269827253ca12dc13d0751095662b801f16e5094611c8243823e39f211cc2ad0467047c832422d844e0ea2079c0f3206240cc3599026843f148c0c9421d935642acc014217846208d47cd41df87fe11940ef42119d7e3adc25a8e8c8417556c103c0b726b60c0a0fcc52307d901de02080768163001c12040038742000c058810f1d4507567e08ffd05463a1a0d2c26104ee37420aad16309ca1d2c0aa800b215a26e4afc415583f206943c1836b03aa27840aa924505da2c020eac1a506d630d410381d483f307e48b184eb034a15f4105878306d657e41ad8211252e530c7f4830284231e0c0d2815521c21594a8283028417159c15b820a841b0ae4760420b834a1e0c1b58155040f06941b583892bf207e48b184f309ee13948ea94c30b221b6426b82d704f20a0c11e806901f507e610e833a83ab0694bd2418f83aa290200cd1650016334416c85670031030e02d858d094100660c7851b034a164406280191f3639142be980b082e16a200cc51b0e8a1d9caea80190bce1c6c0d2851b19a245940c790c10b22031417b80c310860242061c2e50b5a1e0406183f103f21b5404789690082087c10681c0831f353c3c1851b0e8a1d9c00593af22b626e2031c6650cb23e6a00cd09d046a08c428d81a500320e3c1ba8f9a80335ff4630800b0e8a146c0d28019069e018c1cf895d13de158c668891708e642b4103818f2a3227da0c7c9ef09fe245c4c3874513e64e5c43f818e80c725cc00e8a04803316e411a8231003216cc2d5874525360ebc3e08063252e0b2c9ad4207922e27cc4c3893b062a27ba0e6c1cd040d080633286e483ff087403041fd850a0b520fdc11f006507de05b89d483eb047c68e82511ac107be6b282391a3d07b677282a31dc5079e0308a2b29e507967f787c520190786179838a83bb0cfc88941d38efa099a0ddc1c50aa9056e258815b107d06b618483e2835704cca15419b940e386a0b5c5e327f9055684f87b921c213ac4a54111834a15a4ad240f98cd216a207bc10501ad03a637086db1c89039e9d8929b10161a7c0bf40c9a3460e7419740c38f020442051c6b703c9027e15b81ba811f08d407c40758da6291a038c4ef0191018e08f83f480632704000400b80e2018c0d0800b0ace512424a81a5011e00c454c8a5f24420a2c0f08a6b11aa0c441af8075282a29ea018c08f006201c4031800b092a028c3b6809f14aa0a2c0f0870b0fee294204fc00b011e125403180710062028c04f828b1501028e047803100e2018c00581e71252298454d81e1010629b2047c5672466079c0388c5d03a600c4038806303425124a3e8155013e159c919807116e500c6038800b0336159ca24808f00622af49198cca811f002c0cd856703ce2afc9198232806301c403181a10336159ca248031011e48cc5c88c3d0ac60cac0518bf30c9e5e7c65181ab02a9028e1958b910a1e06842b39535097605840aa94bb0a221314651408f806201c4031800b0336125454e8a6314fe0a2c0f0832b01ed00c603880630016066c24a81a500622a74531828b03c20b34385899b14dd00c603180710342066c2b3944924662e440478031039248f4a3e8154811f159c908407183360b24a24827103ce51240cd800b0146079c00e8b8100e25e7c1ca806280e300740058a5280c701c4074806280e3002c0cd8567289212540f381a5188a5e0c44092210516293c51d8a4d149613ec522855f0e161db439d92cd011e18641af9415147d018e0058aff2a422b8a005d45900c6079c0f081ed092a42d400581ef03ea0acc84e806328920784b2c8105034a030c03880e7003a3fdc82c822d08ce07745bf816b1605039e0aa8b7315fe033c0398169035a039c6f4407180e2019c0aa8b11035a2e120fad0bf09c622020f7c49500c65964005909d034a041408488f1009907a687194fd086d002e0d2810500c6002c9ed81f703fe51f42b384950b2242749de854f08960a341a8400b80c607dc00581052645002e24a90b500c603d424a840d0d3604142b381e9001607bca18935b00860f6c25792530dfa1bdc18041ef881a159c24a81a525d210d40d783b121da51e436985f483d310342b3849527b642749de41e1842a5162031c1050ace1254031840d213a220485a84e3217e45ec0f0407180e2327a0f0d3db2779077e5ce801d1941018e0f3806303be041407f8567092a31d49108ec308ce31a20efc105116d062615d8c5a80c7159ca248495034a42d42c8909d0a3a018c45c83290abe2c2c0c48b9b17f205a412d41899172041407f8073103e2e9c5ff80cf03121cf2031c1050ace12542c8851d213a03fc0cd81df00c6075457f828b0e163b0c0f084670b822b220f0cacb16662214570406383be159c24a85910a3a427485a944902aa1c2c0318b5116ea07ec5bb41df8ace12542c8851d28b2041479741dd9742119c5ca40e99102147407441d5ac922b6a0d6c70b00c5066e4408495035a13942b3916326ee066a0d6c567246606b45b981e70ace2204272851d2466484424a90b5035a51240aa81d303aa2c745f8965b11a9)) (q (ReplayFast.packedGroup 6 0x5d60aa82e713ba05d40aa8581007a1aa424244dd8ace42b423e840d0a224ef204ac23100961aa42d788410129136e000803102d2063c1ae86b11d8d135e45b8f011d9113360db9703036244b208dc133099a079c3be84a905ba08c488a84d70d0619f42b7820f23be1c0411d8001023600ac26e84db0405137615f8a8917ba00542518b0689b735946b38d2c89af09bc266c4db026507fe0a181fe83cf079c26684d709b70a0c03044d785da133487484d300c2366c02981f306520aac1308c2c83cf13340f382e689ab07dc00044d385da1d846cd8060899f1d8436e8062899b040c19e8202823f047c38b41a7823e069a108c11f0421083e08f820e8403047c10041cf823e073a265c11f1281066e08f819a83ff047c0ff41e1823e07820f5c11f03d5085e08f821683db047c0f6447b823e11ea08bc11f022d131608f94f68987047ca8541e5823e07920f3c11f03cd062e08f818a8983047c4b741d3823e074a026c11f009912ee08f86768973047c46844b7823e22ca0b9c11f02e512d608f926882f7047c0bd4049823e0122259c11f13a5047608f811c84cf047c13340fb823e03ea05fc11f017d0c6e08f831a84d7047c13544a9823e52b20f9c11f03e50a1e08f82868457047c1154109823e0422253c11f1d49128e08f899a8943047c4b44495823e3a3a246c11f124d121e08f97de890b047c8304479823e30d223ac11f1aed11ae08f8fe688d3047ca874463823e530a22bc11f2489057e08f815e88ab047c7264451823e3e1a225c11f1a95112608f8e74888f047c7ea4445823e39c2221c11f1d6d10fe08f9050887b047c7f64439823e402a21ac11f1ebd10ce08f904c884f047c7e94417823e1e8a20ac11f20ad104e08f9012881f047c7034409823e4172203c11f1cf1101608f8ee28807047c6a443ff823e3eda1fcc11f1f290fd608f8fae87e7047c94b43f1823e3c221f5c11f1bad0f6e08f8f9a87a3047c71143c5823e3b921dfc11f1dad0ec608f8d7c8737047c6bd4395823e34c21a8c11f06a10e3e08f9052871b047c807438b823e40ea1c4c11f1f8d0e1e08f900c8703047c739437d823e369a1bcc11f1c650dce08f8e0286e3047c756436d823e3c721b3c11f1f990d9608f8f5686c3047c6f8435d823e3aea1adc11f1d550d6608f8e1a86a7047c1a9434b823e0d2a1a7c11f1fdd0cee08f8fc2866f047c72b4335823e3fd2198c11f1bd90cae08f90028653047c82f42ab823e3f5a10ec11f1d8107761558232838f047c80b94051cf902ee08f8f69023e53cc08f80330ade03a48ef877d06120c9405d817b03ba040a05dc11f01d200cc2b791df064a08dc380911504760b743be84290d06031c1c1813d06a2015413381c7006e0184a33909d06ea138c05d820b129a08744e640bb817642fa192c11f05f20d2c1c1825e814302845564323844628c2019c11f1d0a047c19283230066522c09e94f2864b047c19182d91d090c8e08f86832f490c8608f8f6084d3047c71f84291f3500ce08f826900650c6608f94f2862b047c8244251823e259a0d6c0c50bc606b41454061823e0182106c11f13fa094203fc11f01fe083203cc1a3005b554c41887d90cae014403f807908ce11cc0164313888216d2070c3df01c10c3e08f86928603002ca1542f5823e55cc74e42f3823e27b2090d0e10c06048215bc11f257d039699e80e484f7047c734426d89861304136425f823e0bdc734811f05ee0df20a9c27b09d6054a124c11f1a9235e46928d811ca23552105c11f20b1081e08f8e84839b047c59a8eb0815f047cbd2912f1601023e08f808f02aa1604005909d007a0734057864d30a5073608f806b011e0e5c4ec80552ace3b82047ced502aa002c84e8001040e02bc0e6851b011e0dd40fb4207823e4274005874f0c9a417caf182bf05ae405a0fbc11f2dd902be76a909d015d070608f8f628333047c6e2405f8332017c0e041c3840e0c320aed12f0dcd018e031876081d3047cbd240cd823e4f9a047c0cd15f5018e074863f2afa0c0c01f815d056e189c319825f24e6023c28a9135066e13cc1e0817d118a018c36b912302720924335806903ed018e08f806305e9023e08f863f01d255f40e18f9b0c4e18cc00d811704be0bec1a382e3011e2c9437441c38c7e03a4abe8303007e057415b86270c661b5c17980b713aa5af4291820b027a070a179c2b705e607e40be866a85e70574b5e830281d3047c07483010c6618fc187831305e64a5c19e83768627047c18086330c7e25a41898e4481d3047c18086330c7e1b84074896906270904022833d05f90c3e187811f0c6618fc36b89690c3e3912187c3010c7e1ba41c1811f086e438c42d4301823e18fc18083890dc20c3a188c11f1c110c3e446830c86030c04186c11f16010c0613782f38c7e438cb3182d285e3047c0af834b03ae0dc2173c11f1dbd09be08f8250834b069450d826f1bc63752137c26f12150b960a483a885c31df493742c982720b4a15cc001054f0a9c83e907b0d6a40b2156c2230026089a06ec66501b90a9ebbc90310d621afc81942a59dfa3bfc3588efa853f13949ec4201840225a214cc5df05150a362b385968327005c334866703b215520bfc19302fd0a2e32f868680df19a40374165ac46059213ec42121690946128901684ef0c8c5b1420f8cfa) (q (ReplayFast.packedGroup 6 0x3114002403984a200f2010c56f011d0016010800501d200e40028021061a02dc94180608073001401080e90af20014010800b0ace00e405b912f0cd20a6c33385f50b5a00fc16b824f26b6015450c80d705f2093402183470492155201fc103022e03e201cc005008900d62d39794800b008401f80051daa002c05180910cbe0a64145829b06064cdca824005804200e44a28005017615bc062830901f1001601c839101121b7436982cd0dbe2514002803f00420c640d7833d068a0d0c49882f905f60c2413695fb095e20fc01a40898072251401f802106320cf414c82fa807300fc01080a30162022432f80392d4e0a648e0830305f60b5c010829b001e001c1268291036a12248e38646807300fc05180b10112197c00280210d020b3414d8061001e00e4bc797932d820ac2058c02104f5028e2b78021011f02ec18480c507c50226048803f80da023c6af80210612001405d842f083a10c401f831706060be415a85df0e4212ac83784c7298a138c272899f138a0fa41a081030c420b3436e860900aa091a01fc08f1abe0014010842f08624d6c6f08055016602d405195c9036a06c40db906f007e0e0c103403f807e0c2405d843101f6031404483c3297e5044148408982ca0222051c2212a0a0da40e7934505de539a047c0211abe02ec21484311daa4c6c85a82b51bde5af201ec18503ba0ffa01acf751ef63c9c7b88f7f1e26095c01a80a2800b00f4010808f000a0b34058942f05165a9c0de817d01860c6421882df00aa0c246ec824d25060a42061c08f000a0a24030409180420c62047c03d000a024431f86810cf6023c76783c12a5d00f6010803d07b60c7405b800500aa4a0c8a340b1800a00843be84b50cfa02ec2b7823523be05fc26f84e107c50256a178686800b001416b800501230084048809508f60c741db8103285e03e42b7828a812b024401080b726b6040c19e82f881230084103400580420014081809106360cf419f834102f60f6c889820281230be417d825f063a00fc135408f82060da4110839080ff08d418c4005899e1c6c01e86dd0da619eca17802100fe0fb40488ea91262091c002800f01ae0c6203fc03d099e008411b8235064a0782022c021061900f6010830d00c200840b180b701d1008601e8045154e008403040718ec21d9c3a3818080430084022800b05ad011601080710bba09040228007035e55f41374071808a00f4010807f00e2287404740718356040c3b0836b0bce090400380710cca0ae2047c2010ec201c42f380b080ff01140109586808b0114005803d00420e5c022806d0462134c03f81cf07060884250942f0cf607e2022c021007a0e5c0368045012a01fa022c045007a008409996a7072e01b484e919d0ec212341c1817480ff134c1a54045807a00841cb82e6807b01b401080c3043600f44e1808f062100f6061802121c65e6411d803d0266011403f90e3094205acbd583b4808b01b4061821b0042438cbcc803d02660c0416b823b21c6037c08e80452a0a09042d3807081bf04cc2f396090482001c03840c3807a01b406181e701be00840d582d704dd037e04a834a81870084ac48b27010e01fe01082d7007b002c010807f0bc600f204ac383040501fe036802100fe179caad809509420e0c2464095804201fc2f38241000e002caad813305da01b48718e770cce5824254822120de115c1c1826e80ff01fc0438b2704dd01fe005806d0042438c118838300fe0104a188267070a1244bc9806080ff01b41c1802103ce0ddc17e834b0b4e0a6c007803900c101c614d84a0807b3654030402181860e440108b27007a030c043403d804210c403f8d5f0bc600f41b480c304620884a1880b5012a037c038821f0a461d8c176815e81bf10c4217906f083a178c06f867b061250c405a8231033a07c42a583410c5613346da82fc81bf43fc32d819e812b129c17691de807b030c010804100fe0dac2c08579047e0e4410d821527b650c405c80b501fe159c84e800b2a0a08ec47883bb007a06b42148375012a137c2fa81550422063c2ec8eed0346037a0d6c02101862c9c04340c380fe0e0c0108b27018610c41d440c38042030c0cfc3090339030e03f80212862076c0618b2707060b343c390ff0751030e062856f1cb21df41849112804301fcbe0807f06d600842bc80c30ace3b540ba97d3040619a40d785a92a0a07ba0bac30104050086010826f040654a40e3402184de19b41c8823f00fe0da408d836b06be08c41108203068a0d0ca15865f03f2296c0b88021150d05c61018669095615ac088c3090aa9030e250866903ea01fc2c08579022203e41c8858d042a002c01e89dd054e366c0b880c309aa2a3a0b8c0bd02e105562aa8797138903fe779979880ff0f0c03f823f02060acc024407f846216042bc8155007a08fc11e89450206086c10a80c5050a01fc4758b2728620d2c23181d303b6427417582ed138a3bd411d90ed095a1aa415284db110d01fe0818283050a251410a823d00fe03fc24184dc80ff040c1428945042a05540ba8567012a17d40d6834b05da60cc0f9807e82eb040c14280c5128a085410d823d047e05542c0803d0af208c40ba858f0b1a0b9c33481930376113c89590e10cca17fc0078d2d033e39b20ddce5903ee117c1e683cf02fa06ea0fbc1f709ad) (ReplayFast.packedGroup 6 0x1b5c03286e104161abc36e82330ca2078c10e806d0b760c2c18a40f181e21b04359841281e303c41c341ad850e111a0c4c27304c20e2209cc38b065609741b3412d870e0e341ee8438815302a4259411f86ca0efc0d1819881cf100408f40498042019c09c812d028e050c14481c10312094c19086130cd2011408b845901c61d1427180e7009106ae86f8274834b080c1db847b07c5067e1e38066833b14640334193af12019a0c7c35f24da045a08fc11f00cd001600282f0831b00141644189800a0c8a0c0c005055905fe00281fc82f7001413b4177800a0c120bac00503bd05be002818c82d700142054165800a17f20aec005073104860028224822300144db410b800a26ca07fc0051369039600282d2814f0014111409d800a329a04ac005171502260028c5680ff001457f4071800a2f52012c00518bd006e2588192802f0d841f5829d06610056456828f0101003632f829b2a52001c00b89248007003433d842f0012000c2a985470a9a15046968202801b002413784230012083437440098006005402180b5001a0024871400d802a010c006805502c9005600680030016285c24c81d7012900360068003001610bc21085e10cf61b7400a90e304f23f6c167801b0622009408b81f3097a43b41e980fe804b001408b81f305ee029a00dca2500e100562a3854d0aa615046968318801b08c411a800d046208d4074400d885e0c62004c2cf01ad000e00a8003018a0c2441f4003802a19ec2f0800d0006002c0048251003601fc16783c1278a022200dc009000601fc00a80030bc200243418319069205f417d83391b69002600a85e108420034001800b004a0b3c004809d2e5e18ac00d8202813b001416780e50405009600a842b0bc210840068003004a43b4002864104621dac2a286830cf60fec08886eb02d6080c99e8121052602743c2873503e605bc44781891d6a042c81341118c820f4c13c8fdb062203fe12182ab0652082c08a8b6c804b005421585e108420034001800b075a019c07f82851fb60094a0d924d000a045c1139680804b001417b84bd1aae009207fc00b0a8a152c101952901f203fc04a4025844e3dec6e783e71ee900560888025092243b400580030932107c062801508fe05d4002924d06120b9c02982c501f203fc113815d022d05d60028111004a1244876800b000612642f4826f1fb60bdc25e80a79aae029a0b5c7b506a9009600181110bd20034357826f04f20a147ed824305560c4419482330416009408a81ca82bb0c7c17a411180060c32006c0050006438c006849908420b4c18e4087876e0c7423d883e801b0034871800306120c34062883e801b438c001831900061e9c00686dd0bc2152c2a2853f0cba08d40d780070692021c3d385e102fa1b7434190e3022236d417d4111875a019c04081170c320ca2043c3c10ece147c51c400da1c600e2001c42d085e04440018177001a438c043813d0cce0332006c003085e108c167800d0bd2176c0ae83da810f199c1ed400d885e000c0888423059e1bb4315801b010d000e2178423001605ac2f490e3001a2c9c04395951fb605d4001872d03a24f1a001c0430eca0a7c876951927b6000a0bac005022e07cc17b8d570459000e002822700062b8a006c16b164e10bc006808682e30014629400d82d62894aca800d03e6045a0b7c00515022904bd48abc801b05ac512811105ee1bdc17684bd094e00320b5c42f0086059685e80e88223031420d842d0221057e16781c28133026403341338802019a094c20304de50ac13d40eb800a03aa08ecf7b1eea0f747b8411b813a019a08bc27101f5044e3be8416820700141de40df8146037c18f805281ff0014508820481f7001462d40dfaffa09c206ec00515c5019e03380dc80df125c2b4806e81bb001462840c3800a0b62058c005044d0206002808081531b6c04740a5870e0d841ef84388147001412a40a1800a088c0c54095800a0bca048c1850226090a047c43f06220f7c1054089800a029a034c0050995018e00282d480c3001462e4055827a01b2024c2991f460a2a022c005014100fe00289f0806700145b9402f800a08c411a803280571f1c1b780dd090d00860028aac802b1cb40314005807e008401781e7000a153c2a8866906a5001601f8021005e046c02a85e3000a50ac1878048800b0154336804506d600fc010802f023600140f3801505a2080c1a18345035e05c411d950505fa1c0401580a916f6128c0e48b4523ca2d0a015c03f008a0da41b5835f004200bc08d8005002a00ac052824517050156017826f008a0dac01f8021005e046c0028369002a0acc16582d121c6000402a843708761184240856b047600ac0188501014901164a2800503fe040a017c021005e561c00282cb072204dc0224055807e00140548c89190e47cc5bd4045807e0182017c005005e096c043802f804200fc00295890862107421782cb0722399c0304021800a00e4165802106d61e0c16e9375213e181423c84f709e61d2c01789e1027204a41a8806903b20f62017c00505a200bc1f9835108c619644df855109025aea017c00505a2438485d84812b1500860178021000a00e41688001061a04f40a080cd225e126a017c00500720b44165806d027a050c186802f0632197c1458095238205bc0d28c2c807f)))) (q (q (ReplayFast.packedGroup 6 0x11c42b78c830d06002484d804c80eb15bc089406f8052118406180e50d0600243208943086e1004208928280cb111411c843880c30e3411c844880bb001c0a3828301c9015609e83a080a70a0c003405182ee2e02027c21901b9011609c8189035a0e32021c52100cd00460088020806b000c26840319456001a014c06d0286001a011d01b07ca408200bd5290405001e00b8023000e00a407381410386030a014c01700520394140824f018606c402940298046015400b402796ee00740b84023800e0c4401a89ad0086008c013805100ba0fd41ad80290062039c23485d7008a07541ef80ad009e041c22083130fce1f943f588610fae1f7c43e83a7074a01ec06884770ba21eb2018c05d006a00a4013831100a20d6c08380dd00c2005a014c0270622014401a805d06b6041c06e8043002e00c4011865f006a0174201844b000e010c07380292381017602e8043000e005c032803101cd0196032802300ba197c0218007238201bc0fd40658086005c03280270622014401a819b020e03741518007087a17544d6801701c211a4030c1493075014601180172a52009c0218035018604c4c1d4027802e009c1ac8043018604c41bc40278086005c0138047820a030a022c0bb2219009e00b80dd008e0c4401a8007088a008c02189ad002e039c1c083df00ce013c06c806309b2093c321845500fa01d43e9955f080d008e0218311000e00d44d680170466011401180e70b1620d41ef88670fb6018402880270982013c032807c80a3447c03180c308aa093c082805100f90186119883510ce1f6c1ef82af022a0184260911f00c6114412785f280c3173403280e0804700d402180170046030a02ec0430121011e0a48378808b111415783f4808700d418680070086005a01ac007002e011401a80438dbe1b7407340358486005c1888035008605fc003801701ce030c082813508860d74748837080870c4401a8007002e041c06e804301ce0524023836d020e2db40e04047802e0374003805d01cd01161888035000e011400b823301ce011c030805d018501860308445084e10cc061810516d901860618105026a018468888670fb601e41ae837104c617ca03ccd1110ce1f6cbb28065849e018a030c12f089101760a48198808f001c02280e7002e1b641198035062206ec0db843f065201943ff8362808b0b9c1198035002e177414280e50c3e010c370824305560194105805d036a0872021c17f002d00d600b827921d2039401a82e5002e001c9f980e6806b005c13c800700c64fcc36f80e6806305240e9402982320f8a013c10f022a0d62003c095002e002400380170042009c0218141027a07ec0d580290bb6106c19340298466121489784b70d7a12e2013c007061a07ec84e82c321d9008e0a48252800f018401380950046001c21785e1002e10841d683b9017619f4033824109920a143988021005212fc0bc809f022e184c1c78031284e072a018c231029606ac16d80448053019c8fb9395022e072ca474027812a008c0038061085e178400b96a7083206f4886868708420eb41dc865b00ce009c0148a2305fe11a40ad803104fa0112018c2db08b500a600b802903f600c420a83e7081100c6010968902625eb401a8117003200b6018801d02b900a60148016804f001c03083b9084217848868023085e005c01380298976103c1208285017e0082013c00700c20eb4033842b0842178420c96a7004610bc00b8047144600b401380290809011ec0281fb0042045c01ac6130725008e00385e100c20eb420c842105160464a9484ab07c615e42be83e301c601141d8400780c210bc2f0808f21da0eec0038023008e10842158419035e00b6033801708d202ec25d83e72d764434174859d006a07543d884c5049e01e404e802d034607b41e8409d86760a8c22a402d805a0cdc1e2811501ba0a5c2e983350ebe333c0fd4079880a0fe403c8450811f1084030842b011d025603080918186005a047d78903f5018600480178122018421780a9002e07ea026c09d003a2e8a00bc0a9009a01840488095011e039c2eb80a5051610c400b849d00cd029604a80610122357c05d409580c20244214809100c25624054802101ce02cc31885f700ce025405240b381ce02a403080b30a32146cb1840b3999e013200bc0a5002e12540e883df053a0fd2054c04d00c202440548067093e076401c404d80c2024406e808f009a02cca18825081e34274033408f80c210a40484061812200f40208061164e4f6c11981db00c203740e6810d030901861198091039e07740ef802101e2069c2fb80d501a6023c2ed979b085a040411981a701e217dc3398217045e1cb41ab819502ea0e1c15e8060811f073c0ef808f00cd077e0ee81de832b065493741dfa13a07ea0eec1cf0122000c047803903b2019a0edc36105420cc20ecc0e728fe55f20e7c499039d074ea4581fa83a310f41ef834e8123024413741cb83020ecc05341198ad207ea048c203012204640e581cf0121072e0e880910396053499e86ea83a30244a94814d0db6073e24b81fa812b082c35d806481230374048822b06c20df41d582bb057e033c11980950397108436d81c2838f124403341c3892212cc0334199a8ae06620ddc3290622098c15541b7801212ca0d8c1b1055506d6098806c8363) (q (ReplayFast.packedGroup 6 0x8400480510ce608cc2eb806e80ef0af4012407180e2001a039c6ed012a00e2038c0ad00d9012e137804b04f5012615b804907ba11aa037c09f0405017e03e802080b7021400940598bc2176c008400180023d3202ac57f0b524d12027d48f022d013605e805901c90056357831d07b60a9c05a92ef002900d61608024803b00740bd40338bc2025a013c20b08ce0132012c01d0065007e058806c803b007c00e8009019e001c028806b0112002c01082bf0ce611cc1198099052a37a43808a2b0745007600f800b0042159c06b801d00aa00240038051018202b43398233004a1194080402580120adc18081e4803b007c02a804f003a01fc02d801f004e034c00f801d006a01c4012810b00be0144ae98083022d017e00e803500e207248f2802480b7007c02a804f0032045c004805100b6072402f923d08a5017e00f802701a642d202dc03500dd015600f80d7006a007c86f800b0ace164c28d83cb022e138c01080ff00ee0074038807f1eea119401390bf00120364028931922c2490201ac035003e02cc06b828c806b00240288089003e017c01a856300aa016c799801d00fe2cbc0b480728133001c06782bf2ce601ac3cc405b80aa00240288563011200d40b0805b00e7007403f8b2f00e6060a01ac03500aa0224380801f08e6001c06782bf00d6038c14a8de905060e8a02dc035003e017c28d80890012015425583d5089a075c00f851b0ace01d402d847d081a06fc0ac405f80be0226078801e80bf045c01a8055003a44a403f405b80a2007c00e807f004e016c00c9129022d016e00e826500490156b2c801e806b03f400f402d8002490a00fc01d011200d400e80a300e202242b8801f00fe129427e90851132227444b80cb003a02240518071000e01ac00f807f00ea01543c480eb00b6045c0d4802100be038405f809900c611bc016808080bf13f40e494a700b6045c02f816127c5017e3c1805e80b7421444e8897113213f4252857100b65a7485780810186046a02fc39506be0c243a2805f06ca5324185836c8197010c29180fb00b6032c061c1910e7e4d2444440b981c201b2016c24f07620dcc1cd81b3018206e46cc802c806b00d4597401f807e007c0d08068812b178c6ca405788c211cc077846d004d0136238804c80a70254061842900ae037c02980e8812b030c02b81070162043c010800701be02540b181250236082c07480b908e2119c369845b0099043e061810d8d5e011a083c00b0ace008408084730415010602080f680af015c00341058bc6027a045c08b0041040e6cd8006810f021c01041018062064a07fc19d0062164a076c40d01d903f6005802080ef013c06b859880cf01dc03340ef833e1172076c19f08b1039608280fc81c704144e840e1820a0482058c1050161037e08280e481bb053c06e408d811a0372042c08501b9026604c80dc81b7126406e40d7892e037206ac48101b9034e24580dc81a304fc06e40c982920372061c13d01b903060a180dc817f051406e40bb828e037205ac13b01b902ce10980dc815b04dc06e40a981da0372014c02901b9003611a800c814f002409440a580120eba01ac01f0069027e004828a80970024025409d801243fa04dc0092381025e0048686812b0a0c0c6409380125a9a048c0090665019e1fe8066811f0eb4033408d8926019a045c64100cd021e31e8066810b026c033407d8c52019a03dc63500cd01e6045806680ef0f240334075873e03fa01ac01d00e20444085803500a2132403f834d253201dc0c78024806b00740388789006a546403a40778b021d6444e91e9112e22644238229032215748f5816b02ce037406d830680eb1604034403580a2001c00e80ff0392160408b850707de374c9f180dd018e05840b58103010a025c0468143028a07142b5812903d200d4043949880df00740384063812e037202dc70b00ab00240284031891e019a017c1a7046500b6813904104b23f62008c6e70021008e02d8013829a0372000c02d0001002603a830900aa357c003803700260374004856f005e1a0c05d8685083a366cac48309018a035c05a97c5041e05543bb811700020afc7534013802600c409b800680371004033801b00c6008c6fa406387ba0f9c6f9401b8802006c0334049888a0fd4154843880630024018856f034a01d2018c007006215e403a8009002615bc0a2859109be0122018c03100ea004c053857f00a900c603a85e30062001a00dd0211bee0f7c80e401380f6002401e80770036125c009806e803701dc004815100f6085c03180d5003603bc01e806f85c201bc39382f7023e01e200dc3090ade006c03d83a880ef01ec004803d00c6034c10b813b00ee0cbc1d483090ade006a03dc06301a606bc031868501a6001c092802f01765624018832f073a522c034407982de00740b240638012018c093406f8ade1df49da82f7276604aa031c0090ade0c24c15839507c50156004856f018a01261f182028063025c6ca4009806200242b7877d082e1b7c1054031818600c4024800900c60154261406380620124172401381be004a018c0310092002418c8429041501262b7877d00ea001c33481af0182267c32f952900c6030c11a814702860a0c04d80970b2601242bf80930191002601480090016030a004c06f00ce00a406e846708e6) (ReplayFast.packedGroup 5 0x160eb853f08ea001c045802100be0014008400b800e002c003802100be008c03a817c8047001c045802100be075c0088475000b037c00080190056094401c8a1d05c60012005c02100be075c2bf80310052085c01586ad018a198a003c049000e002c02580b7007e0044020803c8017001c01f801108e6000421b808f07ee043400882bf0002055c0118115267a39843598e62800f001c0258202800f0044003800b02060f6a005c0df050a002a003c0110122001c0928056807f175c01f404b821a0042024c0010415008603d80208007000c010404782be008201fc6af013d00ee357809c80730f5c0104033a83a0082018c6d7004100b6369802080531b3c01040258c7e008200cc6e90041005631b8020801f1b74010400b80a60332000c0110002011c36f800b061a014c036400b80ba00060038039007608c400880170072366c000806b08c2002c07080b1032e005410180c701ee0494007816d06be048c01287f110aa0dea00bc2bb0049005600880391b36000407080b1032e247c0538015084a025432f85e30da2054c0094015802200e46cd80010162247c053847f009a000c33480e1032e0b1c032843b0412155c1af80391b3600040308011038e0f8401f837f0049004e334857f01f24d1c0eb817300a9002e0058269123e062a005c0110016004c23f982b009a5e42005c01101ee02dc00a400180120144008800b006211f401082bf0ce6000400c81170c2600a421490288003008415f8000802b10a41d4401180120042009c127020a60aa008c0330022036c06a802d0066005c00880db0042035404680d7002601240258015084210a40cc8063030e0282024c0170022036c010808d0102185c19440138022036c01080d7011a118402480810c2e004a024c033002e004406d8021011a013c0088049009702ec003404980a200cc00880db004208fc03b8673014a3d0a019c01101a2036c06480a6805307ac0828060802f182c00880db0042023406b84610027002402880770ce61b3446691bb29aa00fa008c029002601c40088021002e03cc02c806e802f0044038804a802701c421b80330023016c03880110016000c21b8013000e012404a80630302005c06e401380e2000c21b82510406366c009405b8766016a019c2030066004202dc05b00e2029a019c65f020a026c019804880b701c400580690072080c137805b002754a4009405b80c6366c0394011805201c40088003086e09440088071000610dc33d8681040654a402d8e76802301c4010807d065a01c403e8011012626e432c80ed040602a414d401180e210dc18e84a10022438c99e805a80fb))) (q (ReplayFast.packedGroup 3 0x14c08e4007800a00040048003001604cc003811b008601e4040806704960112003c009000d002e0048003000a00040968017002100260008005005e00246af82070012000400882bf000a10bc00d8037086200ec18480c50cb6376407b4009800200440048203267a0422004c00500020cb2003c01101fa007a002c005000e03f405c8010800b001c0008005001600c4981803309ea13a407a8019001e002400880df01d2004c14d8025002a011c2b596068033004414280de8017040c12880af000e09440008018800b001c00280fd0002009c0084005800e0044043808b0016045c0408005006200d4803831f0039) (q (ReplayFast.packedGroup 1 0x400880b106da10d41f8811d01560702004c0070022043407e800301be001400080e70506046c0048437063200b40068026801300040018005000e) (ReplayFast.packedGroup 0 0x22001c06f800500020434001800901ce0a0c13f80fd000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35976 : (runProg 6 (evenMask 217) (s35976,get4 s35976 0) p35976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h64 h78 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35976 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R (R Z7642 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z772,Z4576,Z772,Z772⟩,⟨Z1886,Z5297,Z1886,Z1886⟩,⟨(R u113 Z2613 113),(R Z6849 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z166,Z3708,(R (R Z7850 u64 64) u128 128),Z166⟩,⟨Z1022,(R (R Z4816 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u102 Z2079 102),(R (R Z5576 u23 23) u87 87),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u102 Z2772 102),(R (R Z7026 u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z351 u87 87),Z3885,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1358 90),(R (R Z4970 u23 23) u87 87),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2245 43),Z5865,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,(R Z7293 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4199 u23 23) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1653,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1653,Z1653⟩,⟨Z2435,(R Z6590 u30 30),Z2435,Z2435⟩,⟨(R u109 Z3145 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7673,(R u65 Z34 65)⟩,⟨(R Z825 u78 78),Z4696,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u102 Z1981 102),(R (R Z5330 u23 23) u87 87),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2652,(R Z6901 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z189,Z3762,Z189,Z189⟩,⟨(R u22 Z1099 22),Z4871,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2095,Z5759,Z2095,Z2095⟩,⟨Z2830,(R Z7063 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R Z378 u16 16),Z4033,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1421 27),Z5022,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2277 107),(R (R Z6100 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2982 90),(R Z7315 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z565,Z4250,Z565,Z565⟩,⟨Z1745,(R Z5172 u78 78),Z1745,Z1745⟩,⟨(R u49 Z2503 49),Z6713,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R Z3207 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u65 Z67 65)⟩,⟨(R Z932 u86 86),(R (R Z4737 u23 23) u87 87),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2006,Z5388,Z2006,Z2006⟩,⟨Z2673,Z6935,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1218,(R Z4904 u78 78),Z1218,Z1218⟩,⟨Z2200,Z5782,Z2200,Z2200⟩,⟨Z2856,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z395,Z4088,Z395,Z395⟩,⟨(R u93 Z1505 93),Z5048,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7334 u16 16) u30 30),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4396 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u43 Z1792 43),(R Z5191 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2522,(R Z6768 u16 16),Z2522,Z2522⟩,⟨Z3317,(R (R Z7487 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R Z7791 u30 30),(R u65 Z126 65)⟩,⟨Z998,(R Z4766 u78 78),Z998,Z998⟩,⟨Z2049,(R (R Z5553 u23 23) u87 87),Z2049,Z2049⟩,⟨(R u113 Z2718 113),Z6978,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z307,Z3861,Z307,Z307⟩,⟨(R u93 (R u90 Z1286 90) 93),Z4930,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2227 107),Z5839,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2885,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z459,(R Z4156 u78 78),Z459,Z459⟩,⟨(R u27 Z1578 27),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2336 45),(R Z6458 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7364 u16 16) u30 30),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4414 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1851,(R (R Z5232 u23 23) u87 87),Z1851,Z1851⟩,⟨(R u113 Z2554 113),Z6794,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3375,(R Z7569 u30 30),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R Z7652 u30 30),(R u65 Z21 65)⟩,⟨Z776,Z4588,Z776,Z776⟩,⟨Z1890,Z5301,Z1890,Z1890⟩,⟨Z2626,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z175,Z3716,Z175,Z175⟩,⟨Z1034,(R (R Z4821 u23 23) u87 87),Z1034,Z1034⟩,⟨Z2083,(R (R Z5580 u23 23) u87 87),Z2083,Z2083⟩,⟨Z2787,(R (R Z7036 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z356,Z3976,Z356,Z356⟩,⟨(R u27 Z1363 27),(R (R Z4975 u23 23) u87 87),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u43 Z2249 43),Z5869,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2957,(R (R Z7298 u16 16) u30 30),Z2957,Z2957⟩⟩,⟨⟨(R u43 Z519 43),Z4215,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5151 u78 78),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3158,Z7406,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7678,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4708,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1985 102),(R (R Z5335 u23 23) u87 87),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2660,(R Z6918 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z193,Z3767,Z193,Z193⟩,⟨(R u22 Z1107 22),Z4875,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5770,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2837 u87 87),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z382,Z4041,Z382,Z382⟩,⟨Z1432,Z5026,Z1432,Z1432⟩,⟨(R u45 Z2300 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2986,(R Z7320 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R Z588 u16 16),Z4280,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1755,(R Z5176 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6724,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,(R Z7448 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R (R Z984 u87 87) u91 91),Z4747,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z2020,Z5408,Z2020,Z2020⟩,⟨Z2677,Z6942,Z2677,Z2677⟩⟩,⟨⟨Z249,Z3829,Z249,Z249⟩,⟨(R Z1226 u23 23),(R Z4912 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2204,Z5786,Z2204,Z2204⟩,⟨(R Z2864 u64 64),(R (R Z7171 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z399,Z4107,Z399,Z399⟩,⟨(R u93 Z1510 93),Z5052,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2322 109),(R Z6314 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3037 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4400 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1818 107),Z5199,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R Z6774 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3324,Z7507,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3642,(R (R (R Z7796 u30 30) u64 64) u128 128),Z139⟩,⟨Z1002,Z4780,Z1002,Z1002⟩,⟨Z2057,(R (R Z5557 u23 23) u87 87),Z2057,Z2057⟩,⟨(R u113 Z2726 113),Z6988,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3866,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u90 Z1340 90),Z4934,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2232 107),Z5849,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2890 u128 128),(R Z7229 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z472,(R Z4168 u78 78),Z472,Z472⟩,⟨(R u93 Z1601 93),(R Z5082 u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2358 109),(R Z6498 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4418 u23 23) u87 87),Z724,Z724⟩,⟨Z1858,Z5270,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6803,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3388,Z7584,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R Z7656 u30 30),(R u65 Z25 65)⟩,⟨Z811,Z4616,Z811,Z811⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5305,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2640,(R (R Z6877 u64 64) u128 128),Z2640,Z2640⟩⟩,⟨⟨Z180,Z3722,Z180,Z180⟩,⟨(R Z1039 u92 92),(R (R Z4825 u23 23) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z2087 102),(R (R Z5584 u23 23) u87 87),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2809 u23 23),(R (R Z7052 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z363,(R (R Z3995 u23 23) u87 87),Z363,Z363⟩,⟨(R u27 Z1371 27),Z5012,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2269 107),Z5997,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2968 u26 26),(R Z7305 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4230,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5156 u78 78),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R Z2482 u128 128),(R (R Z6669 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7412,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R (R Z7684 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4716,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1989 102),(R (R Z5339 u23 23) u87 87),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2664,(R (R Z6922 u16 16) u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z206 1),Z3793,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u22 Z1116 22) u30 30),Z4896,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5774,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R Z7109 u30 30),Z2841,Z2841⟩⟩,⟨⟨Z387,Z4054,Z387,Z387⟩,⟨(R u93 Z1495 93),Z5038,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2308 45),(R (R Z6258 u16 16) u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2991 90),(R Z7325 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z592,Z4312,Z592,Z592⟩,⟨(R u102 Z1770 102),(R Z5180 u78 78),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2513 113),(R Z6739 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3236 u64 64),(R Z7455 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z990,(R Z4751 u78 78),Z990,Z990⟩,⟨Z2032,(R (R Z5542 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u49 Z2682 49),Z6959,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3842,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1247,(R Z4917 u78 78),Z1247,Z1247⟩,⟨(R u43 Z2213 43),Z5803,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,(R Z7176 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z404,(R Z4122 u78 78),Z404,Z404⟩,⟨(R u93 Z1516 93),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2326 109),(R (R Z6346 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3061,(R Z7347 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4404 u23 23) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1833,Z5206,Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z6779,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3339,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z158,Z3660,(R (R Z7836 u64 64) u128 128),Z158⟩,⟨Z1006,(R (R Z4785 u23 23) u87 87),Z1006,Z1006⟩,⟨Z2067,(R (R Z5568 u23 23) u87 87),Z2067,Z2067⟩,⟨(R u22 Z2743 22),(R Z7002 u30 30),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,⟨(R u90 Z1350 90),Z4942,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2237 107),Z5857,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2902 49),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4180 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z5087 u78 78),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6550 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3113 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z749 u16 16),Z4556,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1863,Z5275,Z1863,Z1863⟩,⟨(R u49 Z2587 49),(R Z6820 u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3395,(R Z7600 u30 30),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,(R (R Z7666 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z821,Z4680,Z821,Z821⟩,⟨(R u102 Z1975 102),Z5309,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2648,Z6889,Z2648,Z2648⟩⟩,⟨⟨Z185,Z3758,Z185,Z185⟩,⟨(R (R Z1068 u23 23) u29 29),Z4865,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u102 Z2091 102),Z5755,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2818,(R Z7056 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z372,Z4011,Z372,Z372⟩,⟨(R u27 Z1385 27),Z5017,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2273 107),(R (R Z6025 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2975,(R Z7309 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z547 107),Z4236,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5161 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2486 u128 128),Z6694,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3201,(R Z7424 u92 92),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R (R Z7731 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z883,Z4732,Z883,Z883⟩,⟨(R u102 Z1993 102),Z5378,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2669,(R Z6930 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1214 22),Z4900,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2177,Z5778,Z2177,Z2177⟩,⟨Z2847,(R Z7139 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z391,Z4081,Z391,Z391⟩,⟨(R u93 Z1500 93),Z5044,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2312 45),(R Z6272 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3002 43),(R Z7330 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z609,(R (R Z4384 u23 23) u87 87),Z609,Z609⟩,⟨(R u102 Z1775 102),(R Z5187 u78 78),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2517 113),(R Z6764 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3260 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z994,(R Z4761 u78 78),Z994,Z994⟩,⟨Z2044,(R (R Z5547 u23 23) u87 87),Z2044,Z2044⟩,⟨(R u113 Z2708 113),Z6967,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R (R Z1251 u86 86) u87 87),Z4921,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R u43 Z2223 43),Z5807,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2876,(R Z7180 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z429,(R (R (R Z4134 u23 23) u78 78) u87 87),Z429,Z429⟩,⟨(R u93 Z1549 93),(R Z5068 u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2330 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3076,(R (R Z7356 u16 16) u92 92),Z3076,Z3076⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4408 u23 23) u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1841,(R (R Z5228 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2550 113),Z6786,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3357,(R (R Z7556 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z162,Z3688,Z7843,Z162⟩,⟨Z1016,Z4795,Z1016,Z1016⟩,⟨(R Z2072 u38 38),(R (R Z5572 u23 23) u87 87),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2762,(R Z7006 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R Z347 u87 87),Z3881,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R u90 Z1354 90) u92 92),Z4949,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u107 Z2241 107),Z5861,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),Z7285,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4188 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5109 u23 23) u78 78) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6574 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3137 109),(R Z7390 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z753,Z4567,Z753,Z753⟩,⟨Z1880,Z5282,Z1880,Z1880⟩,⟨(R u113 Z2603 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3412,(R (R Z7617 u64 64) u128 128),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3433,(R (R Z7643 u30 30) u92 92),(R u1 Z18 1)⟩,⟨Z773,Z4580,Z773,Z773⟩,⟨Z1887,Z5298,Z1887,Z1887⟩,⟨(R u113 Z2614 113),(R Z6850 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z167,Z3710,(R (R Z7852 u64 64) u128 128),Z167⟩,⟨Z1027,(R (R Z4817 u23 23) u87 87),Z1027,Z1027⟩,⟨Z2080,(R (R Z5577 u23 23) u87 87),Z2080,Z2080⟩,⟨(R u102 Z2774 102),(R (R Z7030 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z352 u87 87),Z3886,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R u90 Z1359 90) u92 92),(R (R Z4972 u23 23) u87 87),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u43 Z2246 43),Z5866,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2947,(R Z7294 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4200 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1659,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1659,Z1659⟩,⟨(R Z2456 u64 64),(R (R (R Z6597 u30 30) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7399,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z7674,Z35⟩,⟨(R Z826 u78 78),Z4704,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u102 Z1982 102),(R (R Z5331 u23 23) u87 87),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2653,(R Z6908 u30 30),Z2653,Z2653⟩⟩,⟨⟨Z190,Z3763,Z190,Z190⟩,⟨(R u22 Z1101 22),Z4872,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2100,Z5760,Z2100,Z2100⟩,⟨Z2834,(R Z7064 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R Z379 u16 16),Z4034,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1422 27),Z5023,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u107 Z2278 107),(R Z6106 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2983,(R Z7317 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z579,Z4252,Z579,Z579⟩,⟨Z1746,(R Z5173 u78 78),Z1746,Z1746⟩,⟨(R u49 Z2505 49),(R Z6715 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3208 u128 128),(R Z7435 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z68 65)⟩,⟨Z936,Z4741,Z936,Z936⟩,⟨Z2009,Z5399,Z2009,Z2009⟩,⟨Z2674,(R Z6936 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z239 65),Z3825,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1219,(R Z4905 u78 78),Z1219,Z1219⟩,⟨Z2201,Z5783,Z2201,Z2201⟩,⟨Z2859,(R (R Z7162 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z396,Z4100,Z396,Z396⟩,⟨(R u93 Z1506 93),Z5049,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2319 109),Z6294,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3028 107),(R Z7339 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4397 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u43 Z1801 43),(R Z5192 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2523 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,(R Z7492 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R Z7792 u30 30),(R u65 Z127 65)⟩,⟨Z999,(R Z4767 u78 78),Z999,Z999⟩,⟨Z2054,(R (R Z5554 u23 23) u87 87),Z2054,Z2054⟩,⟨(R u113 Z2719 113),Z6979,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z309,Z3862,Z309,Z309⟩,⟨(R u93 (R u90 Z1287 90) 93),Z4931,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2228 107),Z5840,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2887 u128 128),(R Z7193 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z460,(R Z4165 u78 78),Z460,Z460⟩,⟨(R u27 Z1579 27),(R Z5078 u78 78),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2339 45),(R Z6460 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7365 u16 16) u30 30),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4415 u23 23) u87 87),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1852,(R (R Z5233 u23 23) u87 87),Z1852,Z1852⟩,⟨(R u113 Z2555 113),(R Z6796 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3382,Z7574,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R Z7653 u30 30),(R u65 Z22 65)⟩,⟨Z808,Z4600,Z808,Z808⟩,⟨(R u45 Z1905 45),Z5302,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2628,(R (R Z6868 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z176,Z3718,Z176,Z176⟩,⟨(R Z1036 u92 92),(R (R Z4822 u23 23) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2084,(R (R Z5581 u23 23) u87 87),Z2084,Z2084⟩,⟨Z2795,(R Z7037 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z357,(R Z3980 u78 78),Z357,Z357⟩,⟨(R u27 Z1365 27),(R (R Z4976 u23 23) u87 87),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2250 43),Z5870,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2958,(R Z7299 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u43 Z521 43),Z4216,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5153 u78 78),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6626 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3163,Z7408,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7679,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4713,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1986 102),(R (R Z5336 u23 23) u87 87),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2661,(R Z6919 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z194,Z3771,Z194,Z194⟩,⟨(R u22 Z1108 22),Z4887,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5771,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2838 u87 87),(R Z7073 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z384,Z4044,Z384,Z384⟩,⟨Z1433,Z5027,Z1433,Z1433⟩,⟨(R u45 Z2301 45),(R Z6172 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2987 90),(R Z7321 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z589,Z4292,Z589,Z589⟩,⟨(R Z1756 u38 38),(R Z5177 u78 78),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2510 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3232 u64 64),(R Z7449 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3578,(R Z7776 u30 30),Z87⟩,⟨(R Z985 u87 87),Z4748,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2021,Z5410,Z2021,Z2021⟩,⟨Z2678,(R (R Z6945 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u22 Z255 22),Z3830,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1244,(R Z4914 u78 78),Z1244,Z1244⟩,⟨Z2205,Z5787,Z2205,Z2205⟩,⟨(R Z2865 u64 64),(R Z7173 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z401,Z4108,Z401,Z401⟩,⟨(R u93 Z1513 93),Z5053,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2323 109),(R Z6316 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3042 107),(R (R Z7343 u16 16) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4401 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1819 107),Z5202,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R Z6775 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,(R (R Z7511 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R (R Z7831 u64 64) u128 128),Z141⟩,⟨Z1003,Z4781,Z1003,Z1003⟩,⟨Z2058,(R (R Z5558 u23 23) u87 87),Z2058,Z2058⟩,⟨Z2731,(R (R Z6992 u30 30) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨(R u90 Z1341 90),Z4935,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2233 107),Z5854,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2891 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z474,(R Z4172 u78 78),Z474,Z474⟩,⟨(R u93 Z1602 93),(R Z5083 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6518,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3105,(R Z7370 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4419 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1859,Z5271,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3390,(R Z7593 u92 92),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,(R Z7657 u30 30),(R u65 Z26 65)⟩,⟨Z812,Z4620,Z812,Z812⟩,⟨(R u109 Z1930 109),Z5306,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2645,(R (R Z6880 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z181,Z3735,Z181,Z181⟩,⟨(R Z1040 u92 92),Z4859,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u102 Z2088 102),(R (R Z5585 u23 23) u87 87),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2810 u23 23),(R Z7053 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z365,(R (R Z3996 u23 23) u87 87),Z365,Z365⟩,⟨(R u27 Z1372 27),Z5014,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u107 Z2270 107),Z6002,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2970 u26 26),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4231,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1678,(R Z5158 u78 78),Z1678,Z1678⟩,⟨Z2483,Z6674,Z2483,Z2483⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7413 u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R (R Z7686 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4717,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1990 102),Z5373,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2665,(R (R Z6923 u16 16) u30 30),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,Z4897,Z1201,Z1201⟩,⟨Z2155,Z5775,Z2155,Z2155⟩,⟨Z2843,Z7112,Z2843,Z2843⟩⟩,⟨⟨Z388,Z4056,Z388,Z388⟩,⟨(R u93 Z1496 93),Z5041,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2309 45),(R Z6262 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2992 90),(R Z7326 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z596,(R (R Z4381 u23 23) u87 87),Z596,Z596⟩,⟨Z1771,(R Z5181 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z6745,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3237,(R Z7456 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R Z7782 u30 30),(R u1 Z92 1)⟩,⟨Z991,(R (R (R Z4754 u23 23) u78 78) u87 87),Z991,Z991⟩,⟨Z2035,(R (R Z5544 u23 23) u87 87),Z2035,Z2035⟩,⟨(R u49 Z2688 49),Z6960,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3843,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1248 u86 86) u87 87),(R Z4918 u78 78),(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨(R u43 Z2214 43),Z5804,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,(R Z7177 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z405,(R Z4124 u78 78),Z405,Z405⟩,⟨(R u93 Z1517 93),(R Z5063 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2327 109),(R (R Z6348 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3067,(R Z7348 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4405 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1837,Z5207,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6781,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3351,(R Z7532 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z159,Z3680,Z7837,Z159⟩,⟨Z1007,Z4789,Z1007,Z1007⟩,⟨Z2068,(R (R Z5569 u23 23) u87 87),Z2068,Z2068⟩,⟨(R u22 Z2749 22),(R Z7003 u30 30),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z335,Z3877,Z335,Z335⟩,⟨(R u90 Z1351 90),Z4943,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2238 107),Z5858,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2916,Z7275,Z2916,Z2916⟩⟩,⟨⟨(R Z484 u26 26),(R Z4182 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1625,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6554 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3117 45),(R Z7384 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z750,Z4562,Z750,Z750⟩,⟨Z1869,Z5276,Z1869,Z1869⟩,⟨(R u49 Z2588 49),Z6822,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3397,(R Z7601 u30 30),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,Z7667,(R u65 Z30 65)⟩,⟨Z822,Z4684,Z822,Z822⟩,⟨(R u102 Z1976 102),Z5310,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2649,(R Z6892 u30 30),Z2649,Z2649⟩⟩,⟨⟨Z186,Z3759,Z186,Z186⟩,⟨(R (R Z1091 u86 86) u87 87),Z4866,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2092,Z5756,Z2092,Z2092⟩,⟨Z2819,(R (R Z7058 u16 16) u92 92),Z2819,Z2819⟩⟩,⟨⟨(R Z374 u16 16),Z4012,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u27 Z1418 27),Z5018,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2274 107),(R (R Z6028 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2976 90),(R (R Z7310 u16 16) u92 92),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4240,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5162 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3202,(R Z7425 u30 30),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R (R Z7736 u30 30) u92 92),(R u65 Z64 65)⟩,⟨(R Z907 u26 26),(R Z4733 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u102 Z1994 102),Z5379,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2670,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z231 65),Z3811,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1215 22),Z4901,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2178,Z5779,Z2178,Z2178⟩,⟨Z2850,(R Z7140 u30 30),Z2850,Z2850⟩⟩,⟨⟨Z392,Z4082,Z392,Z392⟩,⟨(R u93 Z1501 93),Z5045,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2314 109),(R Z6284 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3005 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4385 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1781,(R Z5188 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R Z6765 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3261 u128 128),Z7480,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R Z7787 u30 30),(R u65 Z116 65)⟩,⟨Z995,(R Z4763 u78 78),Z995,Z995⟩,⟨Z2046,(R (R Z5548 u23 23) u87 87),Z2046,Z2046⟩,⟨(R u113 Z2712 113),(R Z6972 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z302,Z3858,Z302,Z302⟩,⟨(R Z1253 u86 86),(R (R Z4923 u23 23) u87 87),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u43 Z2224 43),Z5808,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R Z7183 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R Z5069 u78 78),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u45 Z2332 45),(R Z6416 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3077 u64 64),(R (R Z7357 u16 16) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4410 u23 23) u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1847,(R (R Z5229 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z6788,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3359,Z7558,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z163,Z3694,(R (R Z7845 u64 64) u128 128),Z163⟩,⟨Z1018,Z4796,Z1018,Z1018⟩,⟨(R u102 Z2076 102),(R (R Z5573 u23 23) u87 87),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u102 Z2763 102),(R Z7007 u30 30),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z348,Z3882,Z348,Z348⟩,⟨(R (R u90 Z1355 90) u92 92),Z4950,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨Z2242,Z5862,Z2242,Z2242⟩,⟨(R u113 Z2930 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u90 Z499 90),Z4190,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5110 u23 23) u78 78) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6578 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3139 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z755,Z4568,Z755,Z755⟩,⟨Z1882,Z5284,Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3413,(R (R Z7626 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R Z7647 u92 92),(R u65 Z19 65)⟩,⟨Z774,Z4582,Z774,Z774⟩,⟨Z1888,Z5299,Z1888,Z1888⟩,⟨(R u113 Z2616 113),(R Z6851 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z172,Z3713,Z172,Z172⟩,⟨Z1028,(R (R Z4819 u23 23) u87 87),Z1028,Z1028⟩,⟨Z2081,(R (R Z5578 u23 23) u87 87),Z2081,Z2081⟩,⟨(R u102 Z2777 102),(R (R Z7033 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z353,Z3934,Z353,Z353⟩,⟨(R u27 Z1361 27),(R (R Z4973 u23 23) u87 87),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2247 43),Z5867,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2949,(R Z7295 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z512,Z4213,Z512,Z512⟩,⟨Z1665,(R Z5148 u78 78),Z1665,Z1665⟩,⟨(R Z2457 u16 16),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7401 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,Z7675,(R u1 Z36 1)⟩,⟨(R Z827 u78 78),Z4705,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u102 Z1983 102),(R (R Z5333 u23 23) u87 87),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2654,(R (R Z6916 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨Z191,Z3764,Z191,Z191⟩,⟨(R u22 Z1102 22),Z4873,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5768,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2835 u87 87),(R Z7065 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z380,Z4036,Z380,Z380⟩,⟨(R u27 Z1423 27),Z5024,(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨Z2294,(R Z6134 u30 30),Z2294,Z2294⟩,⟨Z2984,(R Z7318 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4258 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1753 u38 38),(R Z5174 u78 78),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2506 113),Z6719,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,Z7440,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u65 Z69 65)⟩,⟨(R Z959 u23 23),Z4742,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2017,Z5405,Z2017,Z2017⟩,⟨Z2675,(R Z6937 u30 30),Z2675,Z2675⟩⟩,⟨⟨Z244,Z3826,Z244,Z244⟩,⟨Z1220,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1220,Z1220⟩,⟨Z2202,Z5784,Z2202,Z2202⟩,⟨(R Z2861 u64 64),Z7165,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z397,Z4104,Z397,Z397⟩,⟨(R u93 Z1507 93),Z5050,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2320 109),Z6306,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3031 107),(R Z7340 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4398 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1807,(R (R Z5194 u23 23) u87 87),Z1807,Z1807⟩,⟨(R u49 Z2524 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,(R Z7502 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1000,(R (R Z4770 u23 23) u87 87),Z1000,Z1000⟩,⟨Z2055,(R (R Z5555 u23 23) u87 87),Z2055,Z2055⟩,⟨(R u113 Z2720 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z315,Z3863,Z315,Z315⟩,⟨(R u90 Z1338 90),Z4932,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2229 107),Z5841,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2888 u128 128),(R Z7218 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z466,(R Z4166 u78 78),Z466,Z466⟩,⟨Z1582,(R Z5079 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2356 109),(R (R Z6490 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3102 u92 92),(R (R Z7366 u16 16) u30 30),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4416 u23 23) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1853,(R (R Z5234 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z6797 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3384,(R (R Z7577 u64 64) u128 128),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R Z7654 u30 30),(R u65 Z23 65)⟩,⟨Z809,Z4604,Z809,Z809⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5303,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2633,(R (R Z6873 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨Z178,Z3719,Z178,Z178⟩,⟨(R Z1037 u92 92),(R (R Z4823 u23 23) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2085,(R (R Z5582 u23 23) u87 87),Z2085,Z2085⟩,⟨Z2801,(R Z7044 u30 30),Z2801,Z2801⟩⟩,⟨⟨Z359,(R (R Z3993 u23 23) u87 87),Z359,Z359⟩,⟨(R u27 Z1366 27),(R (R Z4977 u23 23) u87 87),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2251 43),Z5871,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2960,(R Z7302 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4220,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1675 u128 128),(R Z5154 u78 78),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2476,(R (R Z6628 u64 64) u128 128),Z2476,Z2476⟩,⟨(R Z3179 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R (R Z7681 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4714,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1987 102),(R (R Z5337 u23 23) u87 87),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2662,(R Z6920 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1111 22),Z4894,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5772,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2839 u87 87),(R Z7086 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z385,Z4048,Z385,Z385⟩,⟨(R u93 Z1493 93),Z5028,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6218,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2988 90),(R (R Z7322 u16 16) u92 92),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z590 u16 16),Z4300,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u102 Z1768 102),(R Z5178 u78 78),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2511 113),(R Z6732 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z7777 u30 30),Z88⟩,⟨(R (R Z988 u87 87) u91 91),Z4749,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2022,Z5411,Z2022,Z2022⟩,⟨Z2679,(R Z6950 u30 30),Z2679,Z2679⟩⟩,⟨⟨Z258,Z3831,Z258,Z258⟩,⟨Z1245,(R Z4915 u78 78),Z1245,Z1245⟩,⟨Z2206,Z5788,Z2206,Z2206⟩,⟨(R Z2866 u64 64),(R Z7174 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z402,Z4116,Z402,Z402⟩,⟨(R u93 Z1514 93),Z5056,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2324 109),Z6330,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3047 u91 91),(R (R Z7344 u16 16) u30 30),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4402 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u107 Z1827 107),Z5203,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),(R Z6777 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,(R (R Z7522 u30 30) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z147,Z3654,Z7833,Z147⟩,⟨Z1004,Z4782,Z1004,Z1004⟩,⟨Z2059,(R (R Z5566 u23 23) u87 87),Z2059,Z2059⟩,⟨Z2734,(R Z6997 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z330,Z3873,Z330,Z330⟩,⟨(R u90 Z1342 90),Z4936,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2234 107),Z5855,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2892 u128 128),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z477,(R Z4174 u78 78),Z477,Z477⟩,⟨Z1608,(R Z5084 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2361 109),(R (R Z6533 u30 30) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3108 45),(R Z7374 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4420 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1861,Z5273,Z1861,Z1861⟩,⟨(R u49 Z2578 49),(R Z6809 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3392,(R Z7598 u30 30),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7658 u30 30),(R u65 Z27 65)⟩,⟨Z813,Z4674,Z813,Z813⟩,⟨(R u109 Z1931 109),Z5307,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2646,(R (R Z6883 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨Z182,Z3737,Z182,Z182⟩,⟨(R Z1041 u92 92),Z4861,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z2089 102),(R (R Z5586 u23 23) u87 87),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2815,(R Z7054 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z366,Z4009,Z366,Z366⟩,⟨(R u27 Z1383 27),Z5015,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2271 107),Z6010,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2972 u26 26),(R Z7307 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u107 Z542 107),Z4232,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2484 u128 128),(R (R Z6688 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7414 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,(R (R Z7687 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4719,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1991 102),Z5376,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2666,(R Z6924 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z225 65),Z3795,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1212 22),Z4898,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2175,Z5776,Z2175,Z2175⟩,⟨Z2844,(R (R Z7117 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z389,(R (R Z4066 u23 23) u87 87),Z389,Z389⟩,⟨(R u93 Z1497 93),Z5042,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2310 45),(R Z6269 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2993,(R Z7327 u16 16),Z2993,Z2993⟩⟩,⟨⟨Z602,(R (R Z4382 u23 23) u87 87),Z602,Z602⟩,⟨Z1772,(R Z5182 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z6748 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3252,(R Z7457 u30 30),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R Z7783 u30 30),(R u1 Z100 1)⟩,⟨Z992,(R Z4758 u78 78),Z992,Z992⟩,⟨Z2041,(R (R Z5545 u23 23) u87 87),Z2041,Z2041⟩,⟨(R u49 Z2693 49),(R Z6961 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3847,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z4919 u78 78),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u43 Z2221 43),Z5805,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2872,(R (R Z7178 u16 16) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z414 1),(R Z4126 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1518 93),(R Z5064 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2328 109),(R Z6366 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3073 u64 64),(R Z7350 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4406 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1838,(R (R Z5225 u23 23) u87 87),Z1838,Z1838⟩,⟨(R u49 Z2532 49),(R Z6783 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3352,(R Z7534 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z160,Z3683,(R (R Z7839 u64 64) u128 128),Z160⟩,⟨Z1008,Z4790,Z1008,Z1008⟩,⟨Z2069,(R (R Z5570 u23 23) u87 87),Z2069,Z2069⟩,⟨(R u22 Z2752 22),(R Z7004 u30 30),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z341,Z3878,Z341,Z341⟩,⟨(R u90 Z1352 90),Z4946,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2239 107),Z5859,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),Z7276,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4184 u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1630,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3119 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z751,Z4565,Z751,Z751⟩,⟨Z1875,Z5279,Z1875,Z1875⟩,⟨(R u49 Z2591 49),Z6823,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3399,(R Z7603 u30 30),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3463,Z7668,(R u65 Z31 65)⟩,⟨Z823,Z4688,Z823,Z823⟩,⟨(R u102 Z1979 102),Z5311,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2650,Z6895,Z2650,Z2650⟩⟩,⟨⟨Z187,Z3760,Z187,Z187⟩,⟨(R u22 Z1096 22),Z4867,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2093,Z5757,Z2093,Z2093⟩,⟨Z2821,(R (R Z7059 u16 16) u30 30),Z2821,Z2821⟩⟩,⟨⟨(R Z375 u16 16),Z4016,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1419 27),Z5019,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2275 107),(R Z6066 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2978,(R (R Z7311 u16 16) u30 30),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z556 107),Z4246,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5163 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z6705 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3205 u128 128),Z7429,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u65 Z65 65)⟩,⟨(R u90 Z923 90),Z4734,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u102 Z1995 102),Z5381,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2671,Z6933,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1216 22),Z4902,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2195,Z5780,Z2195,Z2195⟩,⟨Z2852,(R Z7141 u30 30),Z2852,Z2852⟩⟩,⟨⟨Z393,Z4083,Z393,Z393⟩,⟨(R u93 Z1503 93),Z5046,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2315 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3007 43),(R Z7332 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z613,(R (R Z4387 u23 23) u87 87),Z613,Z613⟩,⟨Z1784,(R Z5189 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2519 113),(R Z6766 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3262 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z7788 u30 30),(R u65 Z117 65)⟩,⟨Z996,(R Z4764 u78 78),Z996,Z996⟩,⟨Z2047,(R (R Z5549 u23 23) u87 87),Z2047,Z2047⟩,⟨(R u113 Z2713 113),(R Z6973 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z304,Z3859,Z304,Z304⟩,⟨Z1254,Z4927,Z1254,Z1254⟩,⟨(R u43 Z2225 43),Z5810,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2879,(R Z7185 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z440 65),(R Z4150 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1558 90),(R Z5071 u78 78),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2333 45),(R (R Z6446 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3078 u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z676,(R (R Z4412 u23 23) u87 87),Z676,Z676⟩,⟨Z1849,(R (R Z5230 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2552 113),Z6790,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3372,(R (R Z7565 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z164,Z3696,(R (R Z7847 u64 64) u128 128),Z164⟩,⟨Z1019,Z4797,Z1019,Z1019⟩,⟨(R u102 Z2077 102),(R (R Z5574 u23 23) u87 87),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u102 Z2768 102),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z349 u87 87),Z3883,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R u90 Z1356 90) u92 92),Z4951,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u43 Z2243 43),Z5863,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z500,(R (R Z4197 u23 23) u87 87),Z500,Z500⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6580 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z756,Z4572,Z756,Z756⟩,⟨Z1884,Z5292,Z1884,Z1884⟩,⟨(R u113 Z2605 113),(R Z6843 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,(R (R Z7631 u64 64) u128 128),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3436,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u65 Z20 65)⟩,⟨Z775,Z4584,Z775,Z775⟩,⟨Z1889,Z5300,Z1889,Z1889⟩,⟨(R u113 Z2617 113),(R Z6853 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z173,Z3715,Z173,Z173⟩,⟨Z1031,(R (R Z4820 u23 23) u87 87),Z1031,Z1031⟩,⟨Z2082,(R (R Z5579 u23 23) u87 87),Z2082,Z2082⟩,⟨(R Z2782 u86 86),(R (R Z7035 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z354,Z3970,Z354,Z354⟩,⟨(R u27 Z1362 27),(R (R Z4974 u23 23) u87 87),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2248 43),Z5868,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2952,(R (R Z7297 u16 16) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u43 Z516 43),Z4214,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1672 u92 92),(R Z5150 u78 78),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6599 u30 30) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7402 u30 30),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R (R Z7677 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R Z829 u78 78),Z4707,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u102 Z1984 102),(R (R Z5334 u23 23) u87 87),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2659,(R Z6917 u16 16),Z2659,Z2659⟩⟩,⟨⟨Z192,Z3765,Z192,Z192⟩,⟨(R u22 Z1105 22),Z4874,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5769,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2836 u87 87),(R Z7066 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z381,Z4040,Z381,Z381⟩,⟨Z1431,Z5025,Z1431,Z1431⟩,⟨(R u45 Z2299 45),Z6154,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2985 90),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4260 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1754 u38 38),(R Z5175 u78 78),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2507 113),(R Z6722 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3210 u128 128),(R (R Z7444 u30 30) u92 92),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z70 65)⟩,⟨(R (R Z983 u87 87) u91 91),Z4744,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z2018,Z5407,Z2018,Z2018⟩,⟨Z2676,Z6939,Z2676,Z2676⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨Z1221,(R Z4911 u78 78),Z1221,Z1221⟩,⟨Z2203,Z5785,Z2203,Z2203⟩,⟨(R Z2862 u64 64),(R (R Z7169 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z398,Z4105,Z398,Z398⟩,⟨(R u93 Z1509 93),Z5051,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2321 109),(R Z6310 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3033 107),(R Z7341 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z618,(R (R Z4399 u23 23) u87 87),Z618,Z618⟩,⟨(R u107 Z1815 107),Z5198,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R Z6773 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,(R Z7503 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1001,Z4774,Z1001,Z1001⟩,⟨Z2056,(R (R Z5556 u23 23) u87 87),Z2056,Z2056⟩,⟨(R u113 Z2725 113),(R Z6983 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3864,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1339 90),Z4933,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u107 Z2230 107),Z5842,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2889,(R (R Z7226 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z470,(R Z4167 u78 78),Z470,Z470⟩,⟨(R u27 Z1591 27),(R Z5081 u78 78),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6492 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7368 u16 16) u30 30),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4417 u23 23) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1856,Z5268,Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6801,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3385,(R Z7579 u30 30),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z7655 u30 30),(R u65 Z24 65)⟩,⟨Z810,Z4608,Z810,Z810⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5304,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2636,Z6875,Z2636,Z2636⟩⟩,⟨⟨Z179,Z3721,Z179,Z179⟩,⟨Z1038,(R (R Z4824 u23 23) u87 87),Z1038,Z1038⟩,⟨(R u102 Z2086 102),(R (R Z5583 u23 23) u87 87),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2804,Z7050,Z2804,Z2804⟩⟩,⟨⟨Z360,(R (R Z3994 u23 23) u87 87),Z360,Z360⟩,⟨(R u27 Z1367 27),(R (R Z4978 u23 23) u87 87),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u43 Z2252 43),(R Z5990 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2963,(R Z7303 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4229,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5155 u78 78),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2479,Z6638,Z2479,Z2479⟩,⟨(R (R Z3180 u30 30) u64 64),Z7411,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,Z7682,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4715,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1988 102),(R (R Z5338 u23 23) u87 87),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2663,(R Z6921 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1114 22),Z4895,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5773,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R Z7098 u30 30),Z2840,Z2840⟩⟩,⟨⟨Z386,(R Z4052 u78 78),Z386,Z386⟩,⟨(R u93 Z1494 93),Z5036,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2307 45),(R (R Z6253 u16 16) u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u90 Z2990 90),(R (R Z7323 u16 16) u30 30),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z591 u16 16),Z4302,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u102 Z1769 102),(R Z5179 u78 78),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2512 113),Z6736,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),(R Z7454 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R Z7778 u30 30),(R u1 Z89 1)⟩,⟨Z989,Z4750,Z989,Z989⟩,⟨Z2028,Z5412,Z2028,Z2028⟩,⟨Z2680,(R (R Z6958 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u22 Z261 22),Z3837,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1246,(R Z4916 u78 78),Z1246,Z1246⟩,⟨(R u43 Z2212 43),Z5796,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2867,(R Z7175 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z403,Z4120,Z403,Z403⟩,⟨(R u93 Z1515 93),(R Z5057 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2325 109),Z6334,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R Z7345 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4403 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1828 107),Z5205,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R Z7526 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z152,Z3656,Z7834,Z152⟩,⟨Z1005,Z4783,Z1005,Z1005⟩,⟨Z2066,(R (R Z5567 u23 23) u87 87),Z2066,Z2066⟩,⟨(R u22 Z2738 22),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,⟨(R u90 Z1343 90),(R (R Z4938 u23 23) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2236 107),Z5856,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2898 49),(R Z7261 u30 30),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4176 u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u93 Z1614 93),(R Z5085 u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6542 u92 92),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u45 Z3111 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4554,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1862,Z5274,Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R Z6819 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3393,(R Z7599 u30 30),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z820,Z4676,Z820,Z820⟩,⟨(R u102 Z1973 102),Z5308,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2647,(R Z6885 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z184,Z3756,Z184,Z184⟩,⟨Z1042,Z4864,Z1042,Z1042⟩,⟨(R u102 Z2090 102),Z5754,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2816,(R Z7055 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z369,Z4010,Z369,Z369⟩,⟨(R u27 Z1384 27),Z5016,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u107 Z2272 107),Z6014,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2973,(R Z7308 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u107 Z545 107),Z4234,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2485 u128 128),Z6690,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3189,Z7419,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4720,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1992 102),Z5377,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2667,(R Z6928 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1213 22),Z4899,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2176,Z5777,Z2176,Z2176⟩,⟨Z2846,(R Z7138 u30 30),Z2846,Z2846⟩⟩,⟨⟨Z390,(R (R Z4068 u23 23) u87 87),Z390,Z390⟩,⟨(R u93 Z1499 93),Z5043,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2311 45),(R Z6270 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,(R Z7328 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z604,(R (R Z4383 u23 23) u87 87),Z604,Z604⟩,⟨(R u102 Z1774 102),(R Z5183 u78 78),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2516 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3258 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,(R Z7784 u30 30),(R u1 Z104 1)⟩,⟨Z993,(R Z4759 u78 78),Z993,Z993⟩,⟨Z2043,(R (R Z5546 u23 23) u87 87),Z2043,Z2043⟩,⟨(R u49 Z2694 49),(R Z6962 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3849,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1250 u86 86) u87 87),(R Z4920 u78 78),(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨(R u43 Z2222 43),Z5806,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,(R (R Z7179 u16 16) u30 30),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z423 1),(R Z4128 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R Z5067 u78 78),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨Z2329,Z6386,Z2329,Z2329⟩,⟨(R Z3075 u64 64),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4407 u23 23) u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1840,(R (R Z5226 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u113 Z2549 113),(R Z6784 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3353,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z161,Z3684,(R (R Z7841 u64 64) u128 128),Z161⟩,⟨Z1009,Z4792,Z1009,Z1009⟩,⟨(R Z2071 u38 38),(R (R Z5571 u23 23) u87 87),(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨(R Z2755 u38 38),(R Z7005 u30 30),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,⟨(R u90 Z1353 90),Z4948,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2240 107),Z5860,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z489,(R Z4186 u78 78),Z489,Z489⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z5108 u23 23) u78 78) u87 87),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3134 109),(R Z7389 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z752,Z4566,Z752,Z752⟩,⟨Z1879,Z5280,Z1879,Z1879⟩,⟨(R u113 Z2602 113),Z6824,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3403,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3464,(R (R Z7672 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z824 u78 78),Z4692,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u102 Z1980 102),Z5312,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2651,(R (R Z6900 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z188,Z3761,Z188,Z188⟩,⟨(R u22 Z1098 22),Z4869,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2094,Z5758,Z2094,Z2094⟩,⟨Z2827,(R Z7062 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R Z377 u16 16),Z4032,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1420 27),Z5020,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2276 107),(R (R Z6098 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2979 90),(R Z7314 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z559 u91 91),Z4248,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1731,(R Z5164 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2496 49),(R (R Z6712 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3206 u128 128),Z7430,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u65 Z66 65)⟩,⟨(R u90 Z924 90),Z4735,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1996,Z5387,Z1996,Z1996⟩,⟨Z2672,Z6934,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z233 65),Z3821,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1217 22),Z4903,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2196,Z5781,Z2196,Z2196⟩,⟨Z2853,(R Z7143 u30 30),Z2853,Z2853⟩⟩,⟨⟨Z394,Z4084,Z394,Z394⟩,⟨(R u93 Z1504 93),Z5047,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7333 u16 16) u92 92),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4388 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u43 Z1789 43),(R Z5190 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),(R Z6767 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3263,(R (R Z7485 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z997,(R Z4765 u78 78),Z997,Z997⟩,⟨Z2048,(R (R Z5550 u23 23) u87 87),Z2048,Z2048⟩,⟨(R u113 Z2714 113),Z6976,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z305,Z3860,Z305,Z305⟩,⟨(R (R Z1279 u26 26) u29 29),Z4928,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2226 107),Z5813,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2882,(R Z7186 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z455,(R Z4152 u78 78),Z455,Z455⟩,⟨Z1572,(R Z5072 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2335 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3092,(R (R Z7363 u16 16) u30 30),Z3092,Z3092⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4413 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1850,(R (R Z5231 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3373,(R Z7568 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z165,Z3707,(R (R Z7848 u64 64) u128 128),Z165⟩,⟨Z1021,Z4798,Z1021,Z1021⟩,⟨(R u102 Z2078 102),(R (R Z5575 u23 23) u87 87),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2771,(R (R Z7021 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R Z350 u87 87),Z3884,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z4969 u23 23) u87 87),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2244 43),Z5864,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2942,(R (R Z7291 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4198 u23 23) u87 87),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z5112 u23 23) u78 78) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6586 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z758,Z4574,Z758,Z758⟩,⟨Z1885,Z5295,Z1885,Z1885⟩,⟨(R u113 Z2612 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3420,(R (R Z7632 u64 64) u128 128),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35976 ok35976)
