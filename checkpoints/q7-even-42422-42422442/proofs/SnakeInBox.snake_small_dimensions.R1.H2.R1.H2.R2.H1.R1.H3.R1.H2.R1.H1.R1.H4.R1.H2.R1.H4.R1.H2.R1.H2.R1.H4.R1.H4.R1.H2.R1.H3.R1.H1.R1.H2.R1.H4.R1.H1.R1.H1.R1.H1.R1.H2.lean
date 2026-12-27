import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s38826 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3293443) (lf 140748226936846) (lf 155659)) (node (lf 1053944578930204834) (lf 83565970964504) (lf 1153052360450097232) (lf 1053944578930204834)) (node (lf 8560262142083443753096) (lf 8265096208204882935862) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 140752454991910) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3506497) (lf 828759099197292592) (lf 2885787659)) (node (lf 12013838485) (lf 112160387203096) (lf 12013838485) (lf 12013838485)) (node (lf 5436448841) (lf 9298113881832055013440) (lf 5436448841) (lf 5436448841)) (node (lf 139104127639725) (lf 127558314950716) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108257235077) (lf 3342703) (lf 828753594928267302) (lf 117108257235077)) (node (lf 67624193466427) (lf 1117002666804314142) (lf 67624193466427) (lf 67624193466427)) (node (lf 1630359) (lf 9298276037806919712880) (lf 1630359) (lf 1630359)) (node (lf 141303419314353) (lf 828750301493657608) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10551960965571011592206) (lf 918834384642424867) (lf 8707718984583891894322) (lf 10551960965571011592206)) (node (lf 1153027619828400288) (lf 16644407416) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 2072797) (lf 950357387439915022) (lf 2072797) (lf 2072797)) (node (lf 141303956283625) (lf 8707800026287440527368) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 872488965) (lf 3522833) (lf 7231916388498450808846) (lf 872488965)) (node (lf 61026184060971) (lf 1008900884732313624) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 9298023806540972556346) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121098345) (lf 950357389721616432) (lf 8121098345) (lf 8121098345))) (node (node (lf 3154239495) (lf 3391821) (lf 140749837697080) (lf 3154239495)) (node (lf 34638307680295) (lf 131951596797976) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353741) (lf 9298113886230101524552) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 140751649882174) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 3473785) (lf 7010591503803715354666) (lf 12282159239)) (node (lf 1126004372998013082) (lf 14227767326) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711885013) (lf 950357387037261832) (lf 16711885013) (lf 16711885013)) (node (lf 9224480056519836713138) (lf 1153011673687425032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 1008913531800387648) (lf 8781532985775163473976) (lf 1400995)) (node (lf 112713432342661) (lf 1135009369000722478) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005191888) (lf 122606687879206) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 8255266875) (lf 91270202834956) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 1153025967741452302) (lf 1006706695)) (node (lf 61027123585039) (lf 7600878297068635340824) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062970472097464516) (lf 9298086856935755857978) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1117024664621449416) (lf 1071979318672736304) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5436219407) (lf 3424599) (lf 1071971071261786192) (lf 5436219407)) (node (lf 135802505322663) (lf 123151745138718) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 9298167931624653324364) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 140753059340392) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954912905) (lf 918841536568459288) (lf 8781478938181588418608) (lf 88520954912905)) (node (lf 34638576082975) (lf 1409070) (lf 34638576082975) (lf 34638576082975)) (node (lf 104576584825608356753915930) (lf 1062965519663857672) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443662549) (lf 7674638242969750470664) (lf 16443662549) (lf 16443662549))) (node (node (lf 3288653861) (lf 13423370312) (lf 1062957271447273532) (lf 3288653861)) (node (lf 13893165191) (lf 1117005965339246638) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 17181696160) (lf 1925351) (lf 1925351)) (node (lf 14020088509751603462204) (lf 140748897206284) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1677795333) (lf 3162419) (lf 1153022669609173012) (lf 1677795333)) (node (lf 1466419) (lf 7600923333064909127704) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 7527172407557188288576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250155) (lf 950367285863284792) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 3539297) (lf 1153018272636338212) (lf 1220629)) (node (lf 66524816023577) (lf 1008908577555300382) (lf 66524816023577) (lf 66524816023577)) (node (lf 974919) (lf 136353267253326) (lf 974919) (lf 974919)) (node (lf 141303419363565) (lf 936823494652559368) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080595979) (lf 286750) (lf 8560226095687728234544) (lf 2080595979)) (node (lf 1441187619047669808) (lf 954875282731991116) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810525) (lf 116011227922444) (lf 1810525) (lf 1810525)) (node (lf 16712130743) (lf 8781478916191355863048) (lf 16712130743) (lf 16712130743))) (node (node (lf 3825606665) (lf 1117015865977405536) (lf 8707800055974254477374) (lf 3825606665)) (node (lf 114912455614601) (lf 7527109351664846848054) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 1004396186532397094) (lf 7315693605) (lf 7315693605)) (node (lf 141303956250849) (lf 17180360716) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 738668408241160206) (lf 1204357)) (node (lf 97318390292645) (lf 900803493189894168) (lf 1153052362060709992) (lf 97318390292645)) (node (lf 13893214411) (lf 9150593966940080570422) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 950360687853895722) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403045515) (lf 3227973) (lf 1044931881311469616) (lf 10403045515)) (node (lf 16443187365) (lf 113259898847256) (lf 16443187365) (lf 16443187365)) (node (lf 62128917192777) (lf 123158187999296) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 17181696060) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1745045) (lf 3482023) (lf 1044926379994873894) (lf 1745045)) (node (lf 67624059232299) (lf 1080976068271767582) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288981) (lf 116010825539640) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464107210014896) (lf 936836692550746120) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 86441664369572064459407374) (lf 1135014320695902262) (lf 1153055656971763762) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 918834384642424878) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 950373880114577422) (lf 1843423) (lf 1843423)) (node (lf 141303956054201) (lf 8781695088973470040072) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 8781442890692871716878) (lf 4630618117)) (node (lf 34637904994319) (lf 837753097467314200) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 8855337977568157040698) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803303) (lf 116010288382000) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 25840603750407) (lf 3408207) (lf 134151156957244) (lf 25840603750407)) (node (lf 105015777091763) (lf 100067101294622) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670284) (lf 123158724870216) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13503521126143666995246) (lf 1004417079266902084) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759301641) (lf 3219847) (lf 7674701312056231444522) (lf 31337759301641)) (node (lf 1423205656265465914) (lf 15033171998) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101272217) (lf 828737104602660872) (lf 15101272217) (lf 15101272217)) (node (lf 68727329415253) (lf 7674593206973476683784) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11611185285) (lf 12885426211) (lf 8781587028970692018232) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 1008911876090232878) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397715736690848) (lf 116010826072120) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 16846315707) (lf 10737909772) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 8707800029585975410702) (lf 10134560903)) (node (lf 4362477615) (lf 9297978751853001097240) (lf 4362477615) (lf 4362477615)) (node (lf 100948774286038799349235726) (lf 9150539925943575281722) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742795) (lf 950360688390766642) (lf 7315742795) (lf 7315742795))) (node (node (lf 5436219401) (lf 3359067) (lf 140753058922600) (lf 5436219401)) (node (lf 9076626847213796245654) (lf 837769590141796382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974708232082422267924) (lf 131955086458956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913457) (lf 140753327775852) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307280490633) (lf 1135014318682636312) (lf 936845484885508144) (lf 119307280490633)) (node (lf 105565935583414) (lf 1008906383632629814) (lf 105565935583414) (lf 105565935583414)) (node (lf 2056413) (lf 140751649439752) (lf 2056413) (lf 2056413)) (node (lf 16712114405) (lf 1153018270757289992) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825606695) (lf 1135019269370642508) (lf 140751447654460) (lf 3825606695)) (node (lf 44535120437257) (lf 1080980466318344238) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 1004399484933111844) (lf 1925315) (lf 1925315)) (node (lf 141304224653533) (lf 936845484885409804) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 598025) (lf 3359031) (lf 747687708834709540) (lf 598025)) (node (lf 11289920815357025861650) (lf 105563317338136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523156041) (lf 9298059838636526469184) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930667) (lf 1062965522885083192) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182981044251920580612) (lf 3309923) (lf 1062939679261163556) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 12482723870) (lf 16711622839) (lf 16711622839)) (node (lf 1777875) (lf 9150666041026793046100) (lf 1777875) (lf 1777875)) (node (lf 132507192074449) (lf 6051171642093026263048) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269899) (lf 100067101401142) (lf 1153035865627951152) (lf 1269899)) (node (lf 141300197744825) (lf 13691617356) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241820749) (lf 127557509644300) (lf 6241820749) (lf 6241820749)) (node (lf 2039929) (lf 936823494652952584) (lf 2039929) (lf 2039929))) (node (node (lf 10920940896786848202760) (lf 15033172035) (lf 1153051259730493502) (lf 10920940896786848202760)) (node (lf 114912455598217) (lf 9297996782744185028662) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 950360687585460262) (lf 15906709733) (lf 15906709733)) (node (lf 1157563659344281824) (lf 1071971067906097164) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 6789149494732342476814) (lf 1335431)) (node (lf 96768634470564) (lf 1008889885857398808) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893197963) (lf 131953610063926) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 1004407181917274154) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3342663) (lf 140749300826160) (lf 13624500363)) (node (lf 134152768077988) (lf 9298113859841822457880) (lf 134152768077988) (lf 134152768077988)) (node (lf 114912858317001) (lf 8265060189303468556360) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127590573) (lf 1044951124778221630) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691192343) (lf 3228021) (lf 8560226090190170095654) (lf 3691192343)) (node (lf 105015911276715) (lf 1008919572671741982) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 122606285029384) (lf 6510288969) (lf 6510288969)) (node (lf 9445818463007429755056) (lf 6493992579054663139336) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 123708011454617) (lf 954870335869190202) (lf 1062950674377441336) (lf 123708011454617)) (node (lf 46734412161093) (lf 1135007169977434158) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 140751649488910) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445854497302812229816) (lf 1153055654153191432) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 7674674275065304383502) (lf 10000343173)) (node (lf 25841409253391) (lf 927825091356901400) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 7600977394952135344186) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 950367285326413872) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13825597578) (lf 3539279) (lf 1062953976402378814) (lf 13825597578)) (node (lf 101717107859607) (lf 131952938975262) (lf 101717107859607) (lf 101717107859607)) (node (lf 696403) (lf 9298276015816687157320) (lf 696403) (lf 696403)) (node (lf 132507192058063) (lf 1044957723055947856) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573028832560988180) (lf 3441021) (lf 7674647272159237783600) (lf 10330573028832560988180)) (node (lf 1564735) (lf 1135043453861691422) (lf 1564735) (lf 1564735)) (node (lf 9150593986187708924056) (lf 1004407179635572744) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13724936103172250681444) (lf 6494019600652427411464) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3691372583) (lf 918844288233209928) (lf 1153051259327840312) (lf 3691372583)) (node (lf 5302198343) (lf 1117002666804314158) (lf 5302198343) (lf 5302198343)) (node (lf 942187) (lf 116011228725310) (lf 942187) (lf 942187)) (node (lf 68727732084797) (lf 17181179916) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 11208351879) (lf 3424553) (lf 8707908115977032499214) (lf 11208351879)) (node (lf 7583834161) (lf 7600896311467144855576) (lf 7583834161) (lf 7583834161)) (node (lf 114912858267791) (lf 9150593969139103825978) (lf 114912858267791) (lf 114912858267791)) (node (lf 7181262891) (lf 950367285460631602) (lf 7181262891) (lf 7181262891))) (node (node (lf 1225023082331209736) (lf 3539291) (lf 6494001601647080685604) (lf 1225023082331209736)) (node (lf 4362543159) (lf 1008906378532012062) (lf 4362543159) (lf 4362543159)) (node (lf 8117540287063797563540) (lf 9298113889528636407886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722499121) (lf 140753864745076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6789122479188201341064) (lf 107214866432030) (lf 7674701315354766327856) (lf 6789122479188201341064)) (node (lf 12819316918) (lf 864793394579767354) (lf 12819316918) (lf 12819316918)) (node (lf 1826971) (lf 116009885581324) (lf 1826971) (lf 1826971)) (node (lf 16443547861) (lf 8560090965708674318344) (lf 16443547861) (lf 16443547861))) (node (node (lf 7046897703) (lf 1008922877850550356) (lf 1099008059235991612) (lf 7046897703)) (node (lf 99135164195684672269221896) (lf 1117015860944044078) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8929278100447367282850) (lf 1004407181514620964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548161054703836) (lf 140749299908620) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 83572078723204) (lf 3391803) (lf 140748495519780) (lf 83572078723204)) (node (lf 12550824083) (lf 9150485864056349065240) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412361) (lf 8265060184905422045248) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722662989) (lf 1098994319904112696) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10268876947) (lf 3195245) (lf 8781695104366632828964) (lf 10268876947)) (node (lf 12953526425) (lf 1008911876090232862) (lf 12953526425) (lf 12953526425)) (node (lf 1777815) (lf 136353669906516) (lf 1777815) (lf 1777815)) (node (lf 132507191877809) (lf 7010402333927667777544) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805797013) (lf 136350985551907) (lf 8781713125362212110384) (lf 10805797013)) (node (lf 106115288670369) (lf 1117009267364134996) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305037) (lf 17181597708) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164280) (lf 7231979435594699227144) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10994736881380318601250) (lf 16107044899) (lf 1153049061109858372) (lf 10994736881380318601250)) (node (lf 128107668971721) (lf 9150449851752004452406) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 1004407181648838694) (lf 16443613413) (lf 16443613413)) (node (lf 1157561459784024256) (lf 792721504877281294) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 1597579) (lf 3326221) (lf 8560036925811680657422) (lf 1597579)) (node (lf 129754184655012) (lf 10200793112) (lf 129754184655012) (lf 129754184655012)) (node (lf 42336231399437) (lf 7379562422871689527354) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 1044957720505810986) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1207006482449645572) (lf 3457353) (lf 855785095008075832) (lf 1207006482449645572)) (node (lf 1499191) (lf 9298167903037351002136) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 112163608428616) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368016167084) (lf 1071972722542493758) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893331) (lf 3375481) (lf 7674638261661448142890) (lf 10268893331)) (node (lf 138001260109995) (lf 1008922871206674462) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 950352988990685192) (lf 5973286937) (lf 5973286937)) (node (lf 16577896691) (lf 8560027915313891016712) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 13087752250) (lf 1153025970560024632) (lf 352291)) (node (lf 97926681115941660810297348) (lf 954865381221548078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345441489) (lf 1004399483859370004) (lf 141302345441489) (lf 141302345441489)) (node (lf 2056315) (lf 855761998686830604) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 1044913185855340558) (lf 13221666949)) (node (lf 61026049810447) (lf 1134990677302951960) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 9298077849736501100602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621465828) (lf 1044951123838697520) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3288457229) (lf 3473749) (lf 1044942876427747396) (lf 3288457229)) (node (lf 135802505322675) (lf 105557411610654) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728659) (lf 8265096220299510841420) (lf 1728659) (lf 1728659)) (node (lf 131957436268750) (lf 1062977069569114216) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 88520954929301) (lf 107212584501272) (lf 7231952435987167510576) (lf 88520954929301)) (node (lf 35738356211759) (lf 102266124582958) (lf 35738356211759) (lf 35738356211759)) (node (lf 679963) (lf 936823495659749384) (lf 679963) (lf 679963)) (node (lf 139104933028083) (lf 6789194527430081380360) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 126456052375714) (lf 1117002669690388552) (lf 1062953972912341052) (lf 126456052375714)) (node (lf 13893181639) (lf 1117004865827602478) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 130856850292846) (lf 1925349) (lf 1925349)) (node (lf 68726792364093) (lf 936838887815544844) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 1153055654555844622) (lf 7305658333200028598407)) (node (lf 12886352044) (lf 9297996766251510611992) (lf 12886352044) (lf 12886352044)) (node (lf 131405532717199) (lf 131953878499386) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726059) (lf 140752455090226) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422773267) (lf 3440993) (lf 1153012775078117412) (lf 3422773267)) (node (lf 8120639543) (lf 864793387331960862) (lf 8120639543) (lf 8120639543)) (node (lf 974937) (lf 123159127523406) (lf 974937) (lf 974937)) (node (lf 13577312605488510795824) (lf 792708304429219848) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7969822190145161576584) (lf 123156241842206) (lf 7674728336952530599984) (lf 7969822190145161576584)) (node (lf 35738356228145) (lf 918844286689706056) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056395) (lf 116010422517772) (lf 2056395) (lf 2056395)) (node (lf 8121147495) (lf 7231952413996934955016) (lf 8121147495) (lf 8121147495))) (node (node (lf 7046832165) (lf 1135023667417153620) (lf 7674728344649111994430) (lf 7046832165)) (node (lf 114912455614661) (lf 16107044910) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 1071979317867429924) (lf 7047258181) (lf 7047258181)) (node (lf 141304224751809) (lf 1044936275599491084) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 109961364447364) (lf 3350935) (lf 140748629737510) (lf 109961364447364)) (node (lf 8929061901273685835922) (lf 8265060162915189489688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223439) (lf 8265069192104676802624) (lf 6510223439) (lf 6510223439)) (node (lf 13429788191944845590604) (lf 122608297689148) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268876933) (lf 3342701) (lf 7010555472807673069606) (lf 10268876933)) (node (lf 1116998273120780440) (lf 918844280247222302) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827015) (lf 131956428636256) (lf 1827015) (lf 1827015)) (node (lf 141303419347153) (lf 6789068426640514777096) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14765260954) (lf 1597612) (lf 7010591508201761865778) (lf 14765260954)) (node (lf 869299194036617376) (lf 1117015864433901664) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16980353237) (lf 950352989393338382) (lf 16980353237) (lf 16980353237)) (node (lf 141303956300021) (lf 7674728314962298044424) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 102815948431499) (lf 16644595832) (lf 8781695128555888640080) (lf 102815948431499)) (node (lf 7969930299079227113608) (lf 8265060179407863906358) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 1062965521677123622) (lf 16443547813) (lf 16443547813)) (node (lf 3227907) (lf 1044923084010487822) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 6125057700878335901710) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 819738698689265688) (lf 1153055658985029712) (lf 1053936882281627786)) (node (lf 1663051) (lf 9150539923744552026166) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 950356289807319082) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033271307) (lf 3522881) (lf 96767761154096) (lf 5033271307)) (node (lf 16443138213) (lf 8855364980474223640600) (lf 16443138213) (lf 16443138213)) (node (lf 62128917192781) (lf 116561118134336) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 129756532932668) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295441557) (lf 3375473) (lf 7674674288259443916838) (lf 14295441557)) (node (lf 33539064487979) (lf 1135017065582231582) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 136355548954736) (lf 2023575) (lf 2023575)) (node (lf 132506789224625) (lf 87970057519112) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777399830) (lf 918834384642531382) (lf 1153025970157371442) (lf 10551960982613777399830)) (node (lf 565315) (lf 16912842876) (lf 565315) (lf 565315)) (node (lf 794719) (lf 1004403881503293454) (lf 794719) (lf 794719)) (node (lf 136905641238713) (lf 8781587002582412951560) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 7674638246268285353998) (lf 1409359877)) (node (lf 34637904994343) (lf 1116987275789402136) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132458639373) (lf 105565599039546) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584161865) (lf 1004400585250062384) (lf 7584161865) (lf 7584161865))) (node (node (lf 3154370575) (lf 3440973) (lf 104464342564924) (lf 3154370575)) (node (lf 93696104730989123407855638) (lf 9298275989428408090648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353737) (lf 116561655005256) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856929871) (lf 140750239817790) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 819738705199775878) (lf 3506553) (lf 1153022671085568042) (lf 819738705199775878)) (node (lf 1126002723126591642) (lf 1080987063388209182) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368537) (lf 1004400582565707784) (lf 14564368537) (lf 14564368537)) (node (lf 2007157) (lf 6494001586253917896712) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 1080971125838446656) (lf 1153029269094957112) (lf 1466531)) (node (lf 125908377247941) (lf 12482723886) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 116009886548010) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 16980599027) (lf 96767761055756) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617368583) (lf 3522847) (lf 7674728318260832927758) (lf 2617368583)) (node (lf 1450033) (lf 7822239225953552613400) (lf 1450033) (lf 1450033)) (node (lf 1062970472298815684) (lf 113262180548666) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1925227) (lf 1098994319367241776) (lf 1925227) (lf 1925227))) (node (node (lf 3288440841) (lf 3473751) (lf 1098992669026058320) (lf 3288440841)) (node (lf 7010591510958326464662) (lf 136347495284766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 123158993305676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 140753059438696) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715631349909) (lf 954852741401444376) (lf 9002839867066505691184) (lf 101715631349909)) (node (lf 34638307647519) (lf 837769597792239670) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827037) (lf 1062972116733624328) (lf 1827037) (lf 1827037)) (node (lf 139104933028069) (lf 8560081958509419560968) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3825524773) (lf 954875284275494988) (lf 140750642249788) (lf 3825524773)) (node (lf 8486430125394151096454) (lf 1135020364117164078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 1004393987374891044) (lf 1990887) (lf 1990887)) (node (lf 141304224768237) (lf 828759092217905164) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 40133852209157) (lf 3227955) (lf 1062930883168141332) (lf 40133852209157)) (node (lf 11289668611578869858322) (lf 7822284261949826400280) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8781650092566125265038) (lf 8265042170506912530496) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 1004417078461595704) (lf 15772246187) (lf 15772246187))) (node (node (lf 46730922074131) (lf 3162467) (lf 7674674287159932289060) (lf 46730922074131)) (node (lf 8120639513) (lf 1080966172666970142) (lf 8120639513) (lf 8120639513)) (node (lf 581655) (lf 138552290541646) (lf 581655) (lf 581655)) (node (lf 132507192107217) (lf 1044909887320064008) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959676955) (lf 548894) (lf 8707800048277673082928) (lf 3959676955)) (node (lf 1441187618913452080) (lf 1008918478260535372) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6510321749) (lf 122608297689100) (lf 6510321749) (lf 6510321749)) (node (lf 16577880247) (lf 9002839845076273135624) (lf 16577880247) (lf 16577880247))) (node (node (lf 7046897713) (lf 1135030264486920288) (lf 8781587032269226901566) (lf 7046897713)) (node (lf 128106595147913) (lf 7822257256844736544822) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 950356289538883622) (lf 7852564549) (lf 7852564549)) (node (lf 141303956250817) (lf 936853181466918924) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 7674584203072756809742) (lf 1335429)) (node (lf 130304007577771) (lf 918817891967811608) (lf 1153055660595642472) (lf 130304007577771)) (node (lf 15772262603) (lf 9298167919530025418806) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 1004403883382341674) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3260741) (lf 1062946279820984368) (lf 11476787339)) (node (lf 16443187349) (lf 8265096191712208519192) (lf 16443187349) (lf 16443187349)) (node (lf 6510223433) (lf 131954281152576) (lf 6510223433) (lf 6510223433)) (node (lf 139104396091597) (lf 1004410481794383934) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295408773) (lf 3506545) (lf 1062940778772791334) (lf 14295408773)) (node (lf 34638576115755) (lf 1117004865827602462) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 116007603634184) (lf 5973385289) (lf 5973385289)) (node (lf 8892402629997261095088) (lf 1044923083607834632) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12953329817) (lf 13087719478) (lf 855785088431390776) (lf 12953329817)) (node (lf 1630403) (lf 927841584031383598) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 1004417075643023374) (lf 1827023) (lf 1827023)) (node (lf 136904835801273) (lf 1153049057083326472) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2483200005) (lf 3326229) (lf 1153018271159943182) (lf 2483200005)) (node (lf 61027123601455) (lf 864774695634190360) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344237589254090412032012) (lf 9150485882748046737466) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404873) (lf 122607358148656) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43433863667727) (lf 3440975) (lf 17181179964) (lf 43433863667727)) (node (lf 101717107957927) (lf 109962706092062) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898670280) (lf 9150666034429723279432) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 110620845065368920025317422) (lf 1044951125180874820) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31337759285257) (lf 3375485) (lf 8707718980185845383210) (lf 31337759285257)) (node (lf 1423205656265465914) (lf 1117024657037197342) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711885001) (lf 1004403881100640264) (lf 16711885001) (lf 16711885001)) (node (lf 68727597867093) (lf 8560036922513145774088) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15369347237) (lf 12886237248) (lf 1153035866164822072) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 1080969471201902638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876645) (lf 122607895838776) (lf 876645) (lf 876645)) (node (lf 16846250171) (lf 104464342564876) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 8781587005880947834894) (lf 11208302727)) (node (lf 62126769446959) (lf 100065759117336) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465358) (lf 9298113878533520130106) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 1004403883919212594) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225023080049508360) (lf 3391835) (lf 140753327358060) (lf 1225023080049508360)) (node (lf 9076653869361651826838) (lf 864791188308672542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 9298276018015710412876) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856716849) (lf 140753327874156) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715631349897) (lf 10200834072) (lf 1044931877553012784) (lf 101715631349897)) (node (lf 105565935583414) (lf 1116992774689718326) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810587) (lf 140752454746120) (lf 1810587) (lf 1810587)) (node (lf 16712114389) (lf 6789203534629336137736) (lf 16712114389) (lf 16712114389))) (node (node (lf 3288653833) (lf 13691543628) (lf 1062977062656868412) (lf 3288653833)) (node (lf 57729259970569) (lf 1117009263874179118) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 1004400584444756004) (lf 1925283) (lf 1925283)) (node (lf 1153060609606975724) (lf 1044931877552914444) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4899151881) (lf 3424567) (lf 792723705108496420) (lf 4899151881)) (node (lf 12550856883) (lf 7822320290746845429784) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412365) (lf 109964048269376) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722712141) (lf 1062972119954849848) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10182981044251920580612) (lf 3342691) (lf 140748494700580) (lf 10182981044251920580612)) (node (lf 106115288719513) (lf 918839882200645662) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827033) (lf 9298239993616737894484) (lf 1827033) (lf 1827033)) (node (lf 132507192074417) (lf 6124958618387998687240) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1532059) (lf 107214867365946) (lf 8707908134668730171440) (lf 1532059)) (node (lf 106115691323553) (lf 1117005968829251662) (lf 106115691323553) (lf 106115691323553)) (node (lf 8389369941) (lf 127558314950668) (lf 8389369941) (lf 8389369941)) (node (lf 66528440295481) (lf 1044909887320457224) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10920940896786848186376) (lf 15033983072) (lf 1153052359242137662) (lf 10920940896786848186376)) (node (lf 128107668906181) (lf 102266795671606) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 1004403883113906214) (lf 16443580645) (lf 16443580645)) (node (lf 1157563659344281792) (lf 140751447654412) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 747675607495917582) (lf 1597575)) (node (lf 1062946280693907620) (lf 1080947480969068568) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 9298276005921082507318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 950367284923760682) (lf 16040911015) (lf 16040911015))) (node (node (lf 909820593553129611) (lf 3375433) (lf 936846589766008882) (lf 909820593553129611)) (node (lf 134152768077972) (lf 116558433779736) (lf 134152768077972) (lf 134152768077972)) (node (lf 123709085573325) (lf 8855355999663247949896) (lf 123709085573325) (lf 123709085573325)) (node (lf 130307497500845) (lf 1044957721847988286) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563219) (lf 3277173) (lf 8781695105466144456742) (lf 2080563219)) (node (lf 105015911211163) (lf 1117005965339246622) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 950349690455752712) (lf 8120967257) (lf 8120967257)) (node (lf 1990771) (lf 6789140484234552836104) (lf 1990771) (lf 1990771))) (node (node (lf 123158188531864) (lf 12482723875) (lf 140749836877880) (lf 123158188531864)) (node (lf 46734143692805) (lf 12214255662) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401457348696) (lf 140752454795278) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9187586568371679461560) (lf 87970459795468) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11074084997) (lf 3473689) (lf 8560117990604973473806) (lf 11074084997)) (node (lf 61026049810471) (lf 954846689523777560) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510062301381) (lf 8265060181606887161914) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835899593) (lf 936845485086998576) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13825597574) (lf 3375445) (lf 1071961175657136190) (lf 13825597574)) (node (lf 135802102669479) (lf 136350985551902) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745107) (lf 136352864600136) (lf 1745107) (lf 1745107)) (node (lf 1080995317913796814) (lf 1062965524495695952) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84628054252196339615170568) (lf 3506557) (lf 1153019372953288752) (lf 84628054252196339615170568)) (node (lf 35738356244535) (lf 16643981342) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 950367282642059272) (lf 761931) (lf 761931)) (node (lf 13724918087124272316500) (lf 6789167505832317108232) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88859811120685952352403462) (lf 954873085252239432) (lf 1153052358839484472) (lf 88859811120685952352403462)) (node (lf 6912811079) (lf 13422362670) (lf 6912811079) (lf 6912811079)) (node (lf 876579) (lf 122608298491966) (lf 876579) (lf 876579)) (node (lf 68727732019261) (lf 747687700647411724) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13355835527) (lf 3457321) (lf 1153049057485979662) (lf 13355835527)) (node (lf 925745) (lf 7822257240352062128152) (lf 925745) (lf 925745)) (node (lf 131405666967695) (lf 123157785346106) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 1044951123972915250) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3318163) (lf 7674593222366639472676) (lf 1204243)) (node (lf 35737953558553) (lf 1116992771199516702) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406036) (lf 116562057658446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 639585914816921608) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969714099905612644488) (lf 109964249595934) (lf 8707718983484380266544) (lf 7969714099905612644488)) (node (lf 1581121) (lf 1116994973712973882) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 122606955347980) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 1153019370268934152) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7046750217) (lf 1080980471888609364) (lf 140753326932028) (lf 7046750217)) (node (lf 99135754491495030974873608) (lf 1135030259721961518) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1876069) (lf 1044951123033391140) (lf 1876069) (lf 1876069)) (node (lf 1153060609204256988) (lf 101159096745996) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 900803497552822404) (lf 3178813) (lf 792724804620124198) (lf 900803497552822404)) (node (lf 16308986035) (lf 9298059816646293913624) (lf 16308986035) (lf 16308986035)) (node (lf 62127843434569) (lf 8855355995265201438784) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930637) (lf 140751649833016) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268876947) (lf 3244397) (lf 1153049058962374692) (lf 10268876947)) (node (lf 16711688377) (lf 1116998268757737502) (lf 16711688377) (lf 16711688377)) (node (lf 1728711) (lf 138552693194836) (lf 1728711) (lf 1728711)) (node (lf 141303419347177) (lf 7674485120582419595272) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14832378005) (lf 136350985551939) (lf 1153051258790969392) (lf 14832378005)) (node (lf 141300197695665) (lf 1135023665873649748) (lf 141300197695665) (lf 141300197695665)) (node (lf 16980386013) (lf 122606285078542) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466033208) (lf 7674701293364533772296) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10994736874783047434250) (lf 16107462768) (lf 1153051260133146692) (lf 10994736874783047434250)) (node (lf 119311039013001) (lf 9298023804341949300790) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676933) (lf 950367284655325222) (lf 15906676933) (lf 15906676933)) (node (lf 9482761497348356702400) (lf 855771899660582926) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1597587) (lf 3375377) (lf 6494019603950962294798) (lf 1597587)) (node (lf 26941189349415) (lf 94568200912920) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710733) (lf 7527136375461634375738) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 1062965521945559082) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3539273) (lf 1044936279357980728) (lf 1171471)) (node (lf 34638441930803) (lf 123155503644696) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353743) (lf 9298086864632337252424) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855504637150434525356) (lf 1071979319612260414) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893319) (lf 3408249) (lf 1153018273038991402) (lf 10268893319)) (node (lf 855786745484361882) (lf 1080980466318344222) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901657) (lf 1004396184519131144) (lf 8120901657) (lf 8120901657)) (node (lf 16443662515) (lf 8707601867903835865096) (lf 16443662515) (lf 16443662515))) (node (node (lf 417827) (lf 900827140743299136) (lf 7674728341350577111096) (lf 417827)) (node (lf 97926681115943859833552900) (lf 1008908577555300398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709622460577) (lf 1004407180440879124) (lf 123709622460577) (lf 123709622460577)) (node (lf 8389615731) (lf 936826793187459084) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13221798021) (lf 3408159) (lf 1062927584633257998) (lf 13221798021)) (node (lf 34637770711055) (lf 10200924184) (lf 34637770711055) (lf 34637770711055)) (node (lf 990906280989769924) (lf 112162668904506) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080992019110461640) (lf 1044957720908464176) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435940877) (lf 3490133) (lf 140750643003460) (lf 5435940877)) (node (lf 100617327796375) (lf 109955994992670) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 9298113888429124780108) (lf 1744981) (lf 1744981)) (node (lf 131957436235982) (lf 1062977070374420584) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 84122774184073) (lf 107213927677976) (lf 7674674293757002055728) (lf 84122774184073)) (node (lf 35738356211743) (lf 109962706092078) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 1004417075240370184) (lf 1007691) (lf 1007691)) (node (lf 136905641320661) (lf 792708305234821128) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 126455045701766) (lf 1117002671837872200) (lf 140750239547452) (lf 126455045701766)) (node (lf 15503794375) (lf 1135019264605519918) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 17181179987) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675347548) (lf 792724797103849484) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1122313) (lf 3260715) (lf 792721505279934484) (lf 1122313)) (node (lf 16107577516) (lf 102264782405656) (lf 16107577516) (lf 16107577516)) (node (lf 131405532684431) (lf 9298276008120105762874) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846282987) (lf 116010825252920) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 3473761) (lf 6789194542823244169252) (lf 12013707411)) (node (lf 66524279136281) (lf 918836583665713182) (lf 66524279136281) (lf 66524279136281)) (node (lf 729111) (lf 9150666037728258162766) (lf 729111) (lf 729111)) (node (lf 13577312605488242360368) (lf 828737101985054728) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7969822190145161560200) (lf 136352529055774) (lf 8560172052492199690288) (lf 7969822190145161560200)) (node (lf 35738222010417) (lf 954873083708735560) (lf 35738222010417) (lf 35738222010417)) (node (lf 1663131) (lf 116010825220108) (lf 1663131) (lf 1663131)) (node (lf 8121147447) (lf 7674674271766769500168) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825508361) (lf 14228414548) (lf 8560172060188781084734) (lf 3825508361)) (node (lf 128106595147973) (lf 16643981358) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 140751649669156) (lf 7047258149) (lf 7047258149)) (node (lf 141304224686305) (lf 140749836845068) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1138699) (lf 3375425) (lf 936842191719497770) (lf 1138699)) (node (lf 12416606373) (lf 8855355973274968883224) (lf 12416606373) (lf 12416606373)) (node (lf 7583965263) (lf 8855365002464456196160) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314358860) (lf 116011630624828) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1253525) (lf 3162479) (lf 7674638259462424887334) (lf 1253525)) (node (lf 1531963) (lf 954873077803057182) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 9298276029010826690656) (lf 2023647) (lf 2023647)) (node (lf 141303419347121) (lf 7674512142180183867400) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14765211796) (lf 102259078152238) (lf 1062947375842558002) (lf 14765211796)) (node (lf 1153027620231119024) (lf 1135030262943416416) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810645) (lf 1004396184921784334) (lf 1810645) (lf 1810645)) (node (lf 136905775554793) (lf 8560172030501967134728) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 129205167038635) (lf 16912449571) (lf 1153049061915164752) (lf 129205167038635)) (node (lf 8560226109437932765320) (lf 9298077847537477845046) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 1071979318001647654) (lf 15369543845) (lf 15369543845)) (node (lf 3252619) (lf 1062937482520002574) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1106053) (lf 3326211) (lf 6493992582353198022670) (lf 1106053)) (node (lf 8633913990596238000266) (lf 837753097467183128) (lf 8781713156148537688168) (lf 8633913990596238000266)) (node (lf 5302231115) (lf 9298113876334496874550) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 1004399485335765034) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3547567) (lf 855780696961564720) (lf 2885804043)) (node (lf 16443138197) (lf 9150512885654113337368) (lf 16443138197) (lf 16443138197)) (node (lf 6510223437) (lf 8855446067257749012544) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091621) (lf 129757338239036) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1220741) (lf 3441009) (lf 8560118003799113007142) (lf 1220741)) (node (lf 67624059232307) (lf 13422362654) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076798002143725928598) (lf 138554572243056) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419117745) (lf 855771899257929736) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10551960982613777399822) (lf 918841538581725238) (lf 1153049059901898802) (lf 10551960982613777399822)) (node (lf 581699) (lf 837769590141796398) (lf 581699) (lf 581699)) (node (lf 778319) (lf 116008006680590) (lf 778319) (lf 778319)) (node (lf 141303956185305) (lf 9002947931467330224136) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 8560081961807954444302) (lf 1409392645)) (node (lf 26941189316623) (lf 1135001674298916888) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 7527172404258653405242) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121032777) (lf 950360688256548912) (lf 8121032777) (lf 8121032777))) (node (node (lf 5301854223) (lf 3457357) (lf 114359947362364) (lf 5301854223)) (node (lf 93696104703966975552176150) (lf 136349643374616) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008921229322191048) (lf 8855446071655795523656) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856700463) (lf 140752455188542) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253401) (lf 3539321) (lf 1062942977796046890) (lf 1253401)) (node (lf 68723839311931) (lf 1117015860944044062) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272265) (lf 828737103797354504) (lf 15101272265) (lf 15101272265)) (node (lf 68727597867123) (lf 6789149491433807593480) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1351717) (lf 1116999922857476160) (lf 8560226100085774745656) (lf 1351717)) (node (lf 8412670172896167502018) (lf 927847081589604398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191840) (lf 122606956314666) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 16980599019) (lf 97867272699916) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 1153029266276384782) (lf 4764852231)) (node (lf 4362477615) (lf 8264961083723387158552) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 8265096210403906191418) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 140751649767472) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435924489) (lf 3490135) (lf 140751448309840) (lf 5435924489)) (node (lf 9076653869361651925158) (lf 138546786975774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 9150666036628746534988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 1071986468652433516) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119307817394325) (lf 954870333587488792) (lf 1153022671488221232) (lf 119307817394325)) (node (lf 106115691405495) (lf 918834391085056054) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810643) (lf 1071979315988381704) (lf 1810643) (lf 1810643)) (node (lf 139104933028053) (lf 8707655911099364409352) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2617548809) (lf 1008918479804039244) (lf 1044949469739221052) (lf 2617548809)) (node (lf 1646665) (lf 13825065006) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 950352990869733412) (lf 1892547) (lf 1892547)) (node (lf 139105067245805) (lf 96761050169356) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 204809) (lf 3277107) (lf 140747420958740) (lf 204809)) (node (lf 11289920815357227327522) (lf 8855301930079440338968) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092016033906830) (lf 8855337980866691924032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 1044951124375568440) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46730922074117) (lf 3195235) (lf 8560118002699601379364) (lf 46730922074117)) (node (lf 12953526455) (lf 1116994970222805022) (lf 12953526455) (lf 12953526455)) (node (lf 974871) (lf 9150593983432754987092) (lf 974871) (lf 974871)) (node (lf 132507192107185) (lf 140746615259144) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3959644171) (lf 1597470) (lf 8781587024572645507120) (lf 3959644171)) (node (lf 106115691389105) (lf 1117004869317623884) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321741) (lf 116011630624780) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 1153022668803866632) (lf 16577781943) (lf 16577781943))) (node (node (lf 7046832137) (lf 15033172003) (lf 1153035866567475262) (lf 7046832137)) (node (lf 119311039013061) (lf 8264979114614571089974) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564517) (lf 1004399485067329574) (lf 7852564517) (lf 7852564517)) (node (lf 141303956119745) (lf 140750239547404) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 8560027918612425900046) (lf 1597573)) (node (lf 130303739125925) (lf 927825091356770328) (lf 1153052362329145452) (lf 130303739125925)) (node (lf 13758980235) (lf 123157516910646) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 116009885728810) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3293509) (lf 1071953479075741744) (lf 13624270987)) (node (lf 16443023509) (lf 8855392002071987912728) (lf 16443023509) (lf 16443023509)) (node (lf 7583965257) (lf 136352327729216) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091565) (lf 950373883335802942) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1237015) (lf 3539313) (lf 140748628918310) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1135019264605519902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 122604673400840) (lf 8120901717) (lf 8120901717)) (node (lf 9445818464107209818288) (lf 140748226887688) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 15100813465) (lf 900827140340645946) (lf 936849882932019256) (lf 15100813465)) (node (lf 1663171) (lf 1008906378532012078) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 1044957718626762766) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812360920) (lf 1153051256106614792) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 828740400788733966) (lf 4630683653)) (node (lf 61026184060943) (lf 900803493190025240) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 9298059835337991585850) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 950363986791481392) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597698182) (lf 3457359) (lf 882809991307231294) (lf 9597698182)) (node (lf 105015777091751) (lf 113261241024542) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080987069898653896) (lf 9298239987019668127816) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13503516619794991923246) (lf 1062965523690389572) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10330428896601853558792) (lf 3391869) (lf 1153025969620500522) (lf 10330428896601853558792)) (node (lf 173731159187514) (lf 1135039055815114782) (lf 173731159187514) (lf 173731159187514)) (node (lf 14564270233) (lf 116007604027400) (lf 14564270233) (lf 14564270233)) (node (lf 66528306045013) (lf 8781397851398063046664) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1026915284114751620) (lf 12885450816) (lf 1153049060304551992) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 1116998268757737518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942181) (lf 14161281084) (lf 942181) (lf 942181)) (node (lf 1135045111048913082) (lf 114359947362316) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 9002947934765865107470) (lf 13355786375)) (node (lf 7583703087) (lf 7379535382582227583000) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929432590) (lf 116560715481146) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 950363986925699122) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023082331226124) (lf 3440987) (lf 1099009161700474990) (lf 1225023082331226124)) (node (lf 9076653868811560468630) (lf 900819985864507422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 136353133035596) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695761) (lf 140753462091886) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119307817394313) (lf 10201096216) (lf 1062946276330930224) (lf 119307817394313)) (node (lf 12886466746) (lf 1135007173199233078) (lf 12886466746) (lf 12886466746)) (node (lf 1827019) (lf 122605076070412) (lf 1827019) (lf 1827019)) (node (lf 16980549861) (lf 7231925392399170682888) (lf 16980549861) (lf 16980549861))) (node (node (lf 7046832167) (lf 13691805772) (lf 140753058463804) (lf 7046832167)) (node (lf 57729796874249) (lf 14227767342) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 1004403882979688484) (lf 1990851) (lf 1990851)) (node (lf 1153060609606975708) (lf 1062946276330831884) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 110511187370119) (lf 3506487) (lf 855774099891798052) (lf 110511187370119)) (node (lf 12282388627) (lf 8265042148516679974936) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434573) (lf 7600977398250670227520) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792478797) (lf 1071972722139840568) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1243039678052057092) (lf 3211625) (lf 1153025969217847332) (lf 1243039678052057092)) (node (lf 136902151184567) (lf 927847081589604382) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777863) (lf 131955623329876) (lf 1777863) (lf 1777863)) (node (lf 141303419363537) (lf 6493893499862860808200) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12550627475) (lf 112163273670732) (lf 8781695110963702595632) (lf 12550627475)) (node (lf 141300197744817) (lf 13825835086) (lf 141300197744817) (lf 141300197744817)) (node (lf 8389369933) (lf 129756532932620) (lf 8389369933) (lf 8389369933)) (node (lf 66528306077753) (lf 1062924286098374664) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1400875) (lf 1117024662070427760) (lf 1153055657777070142) (lf 1400875)) (node (lf 119310502109321) (lf 7527136373262611120182) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 116009617293350) (lf 15638241477) (lf 15638241477)) (node (lf 1157563659344150720) (lf 140753058463756) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1204363) (lf 3260685) (lf 7010510423617259749390) (lf 1204363)) (node (lf 129754184655018) (lf 1116976278524903448) (lf 129754184655018) (lf 129754184655018)) (node (lf 1679437) (lf 136351656640566) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 950373881993625642) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167489035) (lf 3408201) (lf 140749435043890) (lf 5167489035)) (node (lf 134152365310100) (lf 8855446045267516456984) (lf 134152365310100) (lf 134152365310100)) (node (lf 132505178595533) (lf 9150503904843137646664) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127393965) (lf 1062965523287736382) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080563207) (lf 3309941) (lf 1153049059096592422) (lf 2080563207)) (node (lf 138001528610987) (lf 1135020364117164062) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288921) (lf 1004392885984198664) (lf 6510288921) (lf 6510288921)) (node (lf 7852679219) (lf 738665109706276872) (lf 7852679219) (lf 7852679219))) (node (node (lf 303139) (lf 12483584058) (lf 7674701319752812838968) (lf 303139)) (node (lf 46734412128261) (lf 918836583665713198) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348688) (lf 1004393986301149204) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445854497302006923448) (lf 792711602964119564) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 1153022669206519822) (lf 13221568645)) (node (lf 34637770743823) (lf 1008889885857529880) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323589) (lf 8855355991966666555450) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803273) (lf 950373882396278832) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113259295359110) (lf 3391829) (lf 140750240350270) (lf 113259295359110)) (node (lf 105015642841255) (lf 1409054) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728707) (lf 138551887888456) (lf 1728707) (lf 1728707)) (node (lf 131957436268774) (lf 140751650029648) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10330573028832560988168) (lf 3539325) (lf 828759092486406192) (lf 10330573028832560988168)) (node (lf 35738356244527) (lf 16912449566) (lf 35738356244527) (lf 35738356244527)) (node (lf 761883) (lf 936823494854443016) (lf 761883) (lf 761883)) (node (lf 13724936101522781798484) (lf 7674611221371986198536) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 127005875298439) (lf 1008916280780783688) (lf 1153055657374416952) (lf 127005875298439)) (node (lf 6912860231) (lf 927853678659469358) (lf 6912860231) (lf 6912860231)) (node (lf 106994141370981130044981282) (lf 116012436684880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329366077) (lf 828752495148040204) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208417415) (lf 3522857) (lf 1153051256509267982) (lf 11208417415)) (node (lf 7583834161) (lf 8264979098121896673304) (lf 7583834161) (lf 7583834161)) (node (lf 131405532717255) (lf 9150666026733141884986) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846266603) (lf 1044957721042681906) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 3375457) (lf 8560036937906308562980) (lf 3422724115)) (node (lf 66524816023607) (lf 1135007169977434142) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 9150593980134220103758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992464) (lf 87970057125896) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7969822190145161576596) (lf 112163272884254) (lf 8781505959779352690736) (lf 7969822190145161576596)) (node (lf 35738356260921) (lf 12483657786) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056403) (lf 116010288283660) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 828737102253850632) (lf 2023543) (lf 2023543))) (node (node (lf 3825606693) (lf 1117009266760155220) (lf 140753461166140) (lf 3825606693)) (node (lf 99135754527527676485877768) (lf 15033172014) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 1044957720103157796) (lf 7315726437) (lf 7315726437)) (node (lf 141304224751857) (lf 855785088431357964) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 109960357789828) (lf 3244349) (lf 828753601639153702) (lf 109960357789828)) (node (lf 102816619585683) (lf 109961363914776) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465225) (lf 9298077853035035983936) (lf 5436465225) (lf 5436465225)) (node (lf 13429788193594314408036) (lf 140752455139384) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1220755) (lf 3260781) (lf 6789194543922755797030) (lf 1220755)) (node (lf 16711622809) (lf 1135012667535654942) (lf 16711622809) (lf 16711622809)) (node (lf 2023635) (lf 9150666047623862812768) (lf 2023635) (lf 2023635)) (node (lf 132507057856721) (lf 8559928836122088685576) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10738679956) (lf 1409059) (lf 1153052358302613552) (lf 10738679956)) (node (lf 141300197695649) (lf 14228488276) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843421) (lf 1004392886386851854) (lf 1843421) (lf 1843421)) (node (lf 13872496543862660726840) (lf 8560145008904202862600) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10994736881380117200906) (lf 16107724912) (lf 1153055658179723332) (lf 10994736881380117200906)) (node (lf 128107132035209) (lf 105565330604086) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676901) (lf 950373881725190182) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 882793497424855054) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 7158066364012550996100) (lf 3440913) (lf 6789194530728616263694) (lf 7158066364012550996100)) (node (lf 34637904994347) (lf 900814493675225112) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162629) (lf 7822284280641524072506) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161893) (lf 1071979318270083114) (lf 7584161893) (lf 7584161893))) (node (node (lf 2080497675) (lf 3293515) (lf 1062950677867495480) (lf 2080497675)) (node (lf 31339772796967) (lf 9150666008041444212760) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 113263120072776) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368015970476) (lf 1099000917376532542) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12282175639) (lf 3424633) (lf 8707664936990316838954) (lf 12282175639)) (node (lf 1126004372998078634) (lf 1117009263874179102) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272277) (lf 950356287525617672) (lf 15101272277) (lf 15101272277)) (node (lf 16577880243) (lf 8781388844198808289288) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 918841539252813888) (lf 8560172056890246201400) (lf 1351843)) (node (lf 117111747322053) (lf 1080966172666970158) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345441441) (lf 140752454844436) (lf 141302345441441) (lf 141302345441441)) (node (lf 8389615675) (lf 1071934784021839884) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 882795696851320965) (lf 3440927) (lf 140747018305550) (lf 882795696851320965)) (node (lf 61027123585063) (lf 6863008534118911098904) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062963875027697860) (lf 7822347331036307374138) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1117020816129425608) (lf 1062965522348212272) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288457225) (lf 3539285) (lf 1044949473497514064) (lf 3288457225)) (node (lf 135801968418983) (lf 112155286683678) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610133) (lf 116561923440716) (lf 64327403610133) (lf 64327403610133)) (node (lf 131407344877774) (lf 1071984269629177960) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 88520954929289) (lf 878307490654584856) (lf 8560118009296671146032) (lf 88520954929289)) (node (lf 35738356146207) (lf 112161729380398) (lf 35738356146207) (lf 35738356146207)) (node (lf 614427) (lf 1044951121154342920) (lf 614427) (lf 614427)) (node (lf 16712114419) (lf 7010555456314998652936) (lf 16712114419) (lf 16712114419))) (node (node (lf 1035927981061849222) (lf 1135017070347386952) (lf 936856480001851452) (lf 1035927981061849222)) (node (lf 13490512007) (lf 13690830894) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 17181597856) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675216444) (lf 828753594659684364) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1677795335) (lf 3309867) (lf 7674638249566820237332) (lf 1677795335)) (node (lf 131954281685164) (lf 7379562404179991855128) (lf 131954281685164) (lf 131954281685164)) (node (lf 8781650092566125297862) (lf 136351925076026) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 122607895019576) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3490145) (lf 7674638258362913259556) (lf 12013723795)) (node (lf 4362543129) (lf 927843783054671902) (lf 4362543129) (lf 4362543129)) (node (lf 680007) (lf 131955220676686) (lf 680007) (lf 680007)) (node (lf 13577312604388730732592) (lf 74770817318920) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269787) (lf 138549404860446) (lf 8707746005082144538672) (lf 1269787)) (node (lf 1441187619047702584) (lf 1135017068803883080) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056347) (lf 122607894986764) (lf 2056347) (lf 2056347)) (node (lf 16712130803) (lf 8560117987306438590472) (lf 16712130803) (lf 16712130803))) (node (node (lf 7046897701) (lf 14228676692) (lf 1153029269497610302) (lf 7046897701)) (node (lf 110514274869385) (lf 16912449582) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 140752454975524) (lf 7852630117) (lf 7852630117)) (node (lf 141304224686273) (lf 114354578489356) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1006739467) (lf 3408193) (lf 140748898172970) (lf 1006739467)) (node (lf 12416606357) (lf 9150503878454858579992) (lf 12416606357) (lf 12416606357)) (node (lf 53331750395977) (lf 113262583201856) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873101) (lf 116012436029500) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14295441557) (lf 3211631) (lf 8560081975002093977638) (lf 14295441557)) (node (lf 34638710399027) (lf 1008916274136809502) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826967) (lf 136354475212896) (lf 1826967) (lf 1826967)) (node (lf 132507057660081) (lf 747685508200841224) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14765260948) (lf 107215269134382) (lf 140749434224690) (lf 14765260948)) (node (lf 1153027620231119008) (lf 15033794656) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16980353229) (lf 950356287928270862) (lf 16980353229) (lf 16980353229)) (node (lf 141303956300009) (lf 1153029265873731592) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 129204227498123) (lf 16912449603) (lf 8781713142954398154832) (lf 129204227498123)) (node (lf 8560262138234951729288) (lf 112162400469046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9003074085041038983332) (lf 1098994318696153126) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260675) (lf 1071944681774759950) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 1138821) (lf 3350935) (lf 6789140487533087719438) (lf 1138821)) (node (lf 1053944578863022218) (lf 864774695634059288) (lf 1153051262549065832) (lf 1053944578863022218)) (node (lf 99740291179273090748661770) (lf 116560447045686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927463) (lf 950357389318963242) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 3178821) (lf 936845490254381104) (lf 5033287691)) (node (lf 12416491669) (lf 9298086838244058185752) (lf 12416491669) (lf 12416491669)) (node (lf 7583965261) (lf 9150593972437638709312) (lf 7583965261) (lf 7583965261)) (node (lf 132507057823949) (lf 17181597756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295408773) (lf 3457393) (lf 1153022670817132582) (lf 14295408773)) (node (lf 33539064422427) (lf 1008918473160097822) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 138555109113976) (lf 1777753) (lf 1777753)) (node (lf 9445818464107210014928) (lf 882793497022201864) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10551960982613777367054) (lf 954870335600754742) (lf 1153051258925187122) (lf 10551960982613777367054)) (node (lf 614467) (lf 864791188308672558) (lf 614467) (lf 614467)) (node (lf 778271) (lf 1004407180038225934) (lf 778271) (lf 778271)) (node (lf 141303956185273) (lf 1153035862943596552) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 8707655914397899292686) (lf 2483134469)) (node (lf 61026184060967) (lf 11543969816) (lf 61026184060967) (lf 61026184060967)) (node (lf 59929625468941) (lf 7600959380553625829434) (lf 59929625468941) (lf 59929625468941)) (node (lf 108807751488355205487820872) (lf 1004403883784994864) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5301985295) (lf 3359055) (lf 129753110380604) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 138548666662936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080978823360118984) (lf 9298167929425630068808) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13503521126143666995278) (lf 950373883738456132) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 31337759301653) (lf 3187075) (lf 140748897353770) (lf 31337759301653)) (node (lf 173727132655674) (lf 1135030259721961502) (lf 173727132655674) (lf 173727132655674)) (node (lf 16711950553) (lf 950360685572194312) (lf 16711950553) (lf 16711950553)) (node (lf 66528306159701) (lf 747672308961034248) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1315106069256880132) (lf 1135014321366990912) (lf 8707800052675719594040) (lf 1315106069256880132)) (node (lf 7822338331541218279556) (lf 954868679756480558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005126304) (lf 122607358967856) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 16980598971) (lf 101165807632396) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 8560226076996030562318) (lf 9597689991)) (node (lf 401455) (lf 9150404799263056248856) (lf 401455) (lf 401455)) (node (lf 61028331806735) (lf 8855392020763685584954) (lf 61028331806735) (lf 61028331806735)) (node (lf 8255283307) (lf 140752455073840) (lf 8255283307) (lf 8255283307))) (node (node (lf 5436219405) (lf 3539287) (lf 1062977066146562152) (lf 5436219405)) (node (lf 9076653869361651925142) (lf 376862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 9298239989218691383372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 1099008065611399276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094446217) (lf 1080971123154092056) (lf 855780690384879664) (lf 101715094446217)) (node (lf 105565935583414) (lf 927841590339813430) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810635) (lf 1098994316682887176) (lf 1810635) (lf 1810635)) (node (lf 16980582645) (lf 9002803816279254106120) (lf 16980582645) (lf 16980582645))) (node (node (lf 7046750245) (lf 1117004870861127756) (lf 1062963868517138492) (lf 7046750245)) (node (lf 57729796874309) (lf 1008922871206674478) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 950356289404665892) (lf 1990891) (lf 1990891)) (node (lf 141304224719085) (lf 855780690384781324) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4899151881) (lf 3309875) (lf 1153035863748902932) (lf 4899151881)) (node (lf 11289920813158002606098) (lf 9150449835259330035736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1712209) (lf 9150485886046581620800) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 1044957721445335096) (lf 1941613) (lf 1941613))) (node (node (lf 1243006692703223812) (lf 3228003) (lf 1153022670682914852) (lf 1243006692703223812)) (node (lf 12416639129) (lf 1135009369000722462) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038938879508502) (lf 123159530176596) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363561) (lf 720654014831771656) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269907) (lf 100067101294627) (lf 9002947953457562779696) (lf 1269907)) (node (lf 106115691389089) (lf 1135019267827138636) (lf 106115691389089) (lf 106115691389089)) (node (lf 8389402717) (lf 116012436029452) (lf 8389402717) (lf 8389402717)) (node (lf 1117028513516142774) (lf 882780298319200264) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 7046897673) (lf 15033720928) (lf 1153049060707205182) (lf 7046897673)) (node (lf 128107132035269) (lf 9150422830154240180278) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 950357389050527782) (lf 6778560549) (lf 6778560549)) (node (lf 141303419248833) (lf 140750642249740) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 6494001589552452780046) (lf 1138823)) (node (lf 130304007577765) (lf 954846689523646488) (lf 1153055660864077932) (lf 130304007577765)) (node (lf 15772278987) (lf 9298239977124063477814) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 950363986388828202) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476885643) (lf 3342661) (lf 1098975076840013872) (lf 11476885643)) (node (lf 101167016476820) (lf 9150539907251877609496) (lf 101167016476820) (lf 101167016476820)) (node (lf 7584096337) (lf 138551351017536) (lf 7584096337) (lf 7584096337)) (node (lf 132507057627309) (lf 1004417078864248894) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080579607) (lf 3178869) (lf 1153025969352065062) (lf 2080579607)) (node (lf 94905178124558541550600218) (lf 13690830878) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 1004380791356112904) (lf 5973385241) (lf 5973385241)) (node (lf 9445818464106941382832) (lf 6125057697579801018376) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 15101075617) (lf 918841538850160698) (lf 1044936275599523896) (lf 15101075617)) (node (lf 1613893) (lf 1116992771199516718) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1071979316391034894) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445854497302812360888) (lf 1153052355618258952) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 7010591488410552565774) (lf 4630814725)) (node (lf 34637770743847) (lf 918817891967942680) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082885) (lf 109963645616186) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803301) (lf 1004407182319927344) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113259295359110) (lf 3490127) (lf 1044939577892864062) (lf 113259295359110)) (node (lf 135802505339063) (lf 116559775957022) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 131954818023496) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 1098994320709419076) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10330573011789929414664) (lf 3416479) (lf 1153049059365027882) (lf 10330573011789929414664)) (node (lf 173731159212093) (lf 16107044894) (lf 173731159212093) (lf 173731159212093)) (node (lf 16711884953) (lf 122604673794056) (lf 16711884953) (lf 16711884953)) (node (lf 68727329300565) (lf 1153012773199069192) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1368103) (lf 13087801408) (lf 8781713129760258621496) (lf 1368103)) (node (lf 1630279) (lf 12885426222) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 14966587452) (lf 827427) (lf 827427)) (node (lf 2072701) (lf 134151156957196) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3227943) (lf 1153035863346249742) (lf 10134610055)) (node (lf 532529) (lf 7527109335172172431384) (lf 532529) (lf 532529)) (node (lf 114912858300559) (lf 8855446063959214129210) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255266859) (lf 1004407182454145074) (lf 8255266859) (lf 8255266859))) (node (node (lf 1225023082331226120) (lf 3473755) (lf 140753864228980) (lf 1225023082331226120)) (node (lf 1515577) (lf 954863182198259742) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 138552156323916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695729) (lf 140753864646772) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119309428072601) (lf 13087473688) (lf 140749300006960) (lf 119309428072601)) (node (lf 12886466742) (lf 12215222326) (lf 12886466742) (lf 12886466742)) (node (lf 2056415) (lf 116009617113100) (lf 2056415) (lf 2056415)) (node (lf 16980549845) (lf 7674647250169005228040) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825524745) (lf 13826023502) (lf 1071986461069115452) (lf 3825524745)) (node (lf 99135754527527676485877828) (lf 1080987063388209198) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990819) (lf 122606552842276) (lf 1990819) (lf 1990819)) (node (lf 1153060609606910172) (lf 1071953475719790604) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 110511187370117) (lf 3359035) (lf 936838893184614436) (lf 110511187370117)) (node (lf 16308953267) (lf 8855337958876459368472) (lf 16308953267) (lf 16308953267)) (node (lf 5436465229) (lf 7822338327135587500096) (lf 5436465229) (lf 5436465229)) (node (lf 68727060930661) (lf 1071979319209607224) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1243039678253408260) (lf 3178861) (lf 8560226089090658467876) (lf 1243039678253408260)) (node (lf 136901614297241) (lf 954868679756480542) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023641) (lf 9298276022413756923988) (lf 2023641) (lf 2023641)) (node (lf 141303419363505) (lf 6789041405042750504968) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12550627467) (lf 123158389948512) (lf 1153049059767681072) (lf 12550627467)) (node (lf 141300197744801) (lf 1008922876307046484) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305045) (lf 134154579509260) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466164312) (lf 140746615652360) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10994520702000933650442) (lf 1135039060579942512) (lf 1153035866970128452) (lf 10994520702000933650442)) (node (lf 128106595131529) (lf 7822284278442500816950) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 122606687060006) (lf 15638241445) (lf 15638241445)) (node (lf 1157563658807279808) (lf 140753326931980) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 7674593210272011567118) (lf 1335435)) (node (lf 129753983303844) (lf 1134990677302820888) (lf 129753983303844) (lf 129753983303844)) (node (lf 59928551710789) (lf 138550679928886) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 1044951123436044330) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167489029) (lf 3424585) (lf 101165807665208) (lf 5167489029)) (node (lf 134152767963284) (lf 9150593950447406153752) (lf 134152767963284) (lf 134152767963284)) (node (lf 123709085573321) (lf 9298077857433082495048) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368016167116) (lf 1062972120357503038) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3691241495) (lf 3252619) (lf 7010555475006696325162) (lf 3691241495)) (node (lf 102816351084699) (lf 13825064990) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901705) (lf 950350789967396872) (lf 8120901705) (lf 8120901705)) (node (lf 8255332403) (lf 7674584199774221926408) (lf 8255332403) (lf 8255332403))) (node (node (lf 319523) (lf 12482797626) (lf 8560145035292481929272) (lf 319523)) (node (lf 97926681079912863791333380) (lf 927843783054671918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 950352989795991572) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445854496202495295672) (lf 828740400519954444) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 11074183301) (lf 3522841) (lf 936826793187835918) (lf 11074183301)) (node (lf 61027123585067) (lf 1116976278525034520) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629957) (lf 9150503897146556252218) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063176) (lf 1004417077924724784) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1006739465) (lf 3424597) (lf 936856485370658884) (lf 1006739465)) (node (lf 105015642841239) (lf 102258474074142) (lf 105015642841239) (lf 105015642841239)) (node (lf 1990867) (lf 113263388508236) (lf 1990867) (lf 1990867)) (node (lf 1080995317913796814) (lf 140752455336016) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330573028832560971784) (lf 3383707) (lf 7010591507102250238000) (lf 10330573028832560971784)) (node (lf 35738356244511) (lf 100067101294638) (lf 35738356244511) (lf 35738356244511)) (node (lf 680011) (lf 950373879711924232) (lf 680011) (lf 680011)) (node (lf 13724936103172250566740) (lf 6567833598545164107784) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 100066766635142) (lf 1080973874818842696) (lf 936853181466918972) (lf 100066766635142)) (node (lf 98531217785703672605851654) (lf 1008918473160097838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 127558315409512) (lf 1892581) (lf 1892581)) (node (lf 68727329235005) (lf 90163980304396) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 1153052356020912142) (lf 13356032135)) (node (lf 132504104607917) (lf 9150422813661565763608) (lf 132504104607917) (lf 132504104607917)) (node (lf 113813078204559) (lf 9298239979323086733370) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726091) (lf 1062965522482430002) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422740499) (lf 3408225) (lf 8781397866791225835556) (lf 3422740499)) (node (lf 3825655833) (lf 12214255646) (lf 3825655833) (lf 3825655833)) (node (lf 729159) (lf 9298167932724164952142) (lf 729159) (lf 729159)) (node (lf 111225344864161882050265136) (lf 738665108095467528) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7969822186296669536392) (lf 116561319460894) (lf 1153025970023153712) (lf 7969822186296669536392)) (node (lf 35738356260913) (lf 12886310976) (lf 35738356260913) (lf 35738356260913)) (node (lf 1728667) (lf 122607358050316) (lf 1728667) (lf 1728667)) (node (lf 8121147507) (lf 7010591485112017682440) (lf 8121147507) (lf 8121147507))) (node (node (lf 3288637449) (lf 1135023665269669972) (lf 140753863868476) (lf 3288637449)) (node (lf 99135754527527676485861384) (lf 1135039055815114798) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852597349) (lf 1062972118612672548) (lf 7852597349) (lf 7852597349)) (node (lf 141304224751841) (lf 936849882931986444) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 109961364447366) (lf 3277117) (lf 936839992696242214) (lf 109961364447366)) (node (lf 133603213631667) (lf 7600977376260437671960) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192783) (lf 112163071557696) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148749317144652) (lf 116011227922492) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 14295408787) (lf 3309933) (lf 792724797909237798) (lf 14295408787)) (node (lf 136902151184537) (lf 12885426206) (lf 136902151184537) (lf 136902151184537)) (node (lf 1728663) (lf 9298240000213807661152) (lf 1728663) (lf 1728663)) (node (lf 132507057856689) (lf 1152999579059339272) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120957017735316) (lf 1409091) (lf 1153055656837546032) (lf 120957017735316)) (node (lf 141300197630113) (lf 1080987067414872160) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832804045) (lf 1004393985898496014) (lf 14832804045) (lf 14832804045)) (node (lf 13872496542763149099064) (lf 1153025967338799112) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 90068884532267569981440010) (lf 1135043458626453624) (lf 8707908152260916215888) (lf 90068884532267569981440010)) (node (lf 8560262142083443769540) (lf 109963377180726) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 1044957720237375526) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 936836692953399310) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1089541) (lf 3457297) (lf 7010555459613533536270) (lf 1089541)) (node (lf 26941189349391) (lf 954857689203769368) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 8265006138411358617658) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 1098994318964588586) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080497671) (lf 3342667) (lf 1098979474886524984) (lf 2080497671)) (node (lf 34638441930791) (lf 9298239960631389061144) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178579145) (lf 9150539933640156676168) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007367613317292) (lf 140750239719486) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282159251) (lf 3449251) (lf 1153019372550635562) (lf 12282159251)) (node (lf 1126004372998078618) (lf 1135023662652096542) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368585) (lf 1004399483054063624) (lf 14564368585) (lf 14564368585)) (node (lf 16846315699) (lf 9002749773083725561864) (lf 16846315699) (lf 16846315699))) (node (node (lf 1368227) (lf 954870336271843392) (lf 8707746009480191049784) (lf 1368227)) (node (lf 125907840344261) (lf 1116994970222805038) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345375905) (lf 122606553661476) (lf 141302345375905) (lf 141302345375905)) (node (lf 8255332411) (lf 140747017928716) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1105927) (lf 3473695) (lf 7674701296663068655630) (lf 1105927)) (node (lf 61026049777679) (lf 7084369463003828371480) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472298815690) (lf 8855364999165921312826) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1117024664621465800) (lf 1062972119417978928) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5435940873) (lf 3359063) (lf 1062963872007028816) (lf 5435940873)) (node (lf 105015642742935) (lf 116553870065694) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327672045637) (lf 8855446073854818779212) (lf 64327672045637) (lf 64327672045637)) (node (lf 1974385) (lf 1099005866588143720) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349911) (lf 900827138058944536) (lf 8707691961886615994416) (lf 101715631349911)) (node (lf 34638576148511) (lf 136350985551918) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007643) (lf 1044957718224109576) (lf 1007643) (lf 1007643)) (node (lf 16980549875) (lf 7231916385199915925512) (lf 16980549875) (lf 16980549875))) (node (node (lf 1035927981061849222) (lf 13423108168) (lf 1044942872669356092) (lf 1035927981061849222)) (node (lf 15503843527) (lf 1008919572671741998) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 17181179999) (lf 1876131) (lf 1876131)) (node (lf 14020088513050138345532) (lf 91263491948556) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 73735) (lf 3326251) (lf 1153018271562596372) (lf 73735)) (node (lf 16107700401) (lf 7527136356769936703512) (lf 16107700401) (lf 16107700401)) (node (lf 8191291231262545068174) (lf 138550948364346) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 1004407182856798264) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 8560081973902582349860) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 954865381221548062) (lf 8120705081) (lf 8120705081)) (node (lf 679959) (lf 9298276019115222040654) (lf 679959) (lf 679959)) (node (lf 132507192107241) (lf 855758700151930888) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080595987) (lf 138551552344094) (lf 1153029268558086192) (lf 2080595987)) (node (lf 1441187619047702576) (lf 13423181896) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9224371956932425629850) (lf 14160461836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130791) (lf 8707691939896383438856) (lf 16712130791) (lf 16712130791))) (node (node (lf 7046733833) (lf 1080987068958376032) (lf 8560226103384309628990) (lf 7046733833)) (node (lf 128107132035271) (lf 7084387493895012302902) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 950352991003951142) (lf 7315693637) (lf 7315693637)) (node (lf 141304224555201) (lf 129749620326412) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1812045835) (lf 3440961) (lf 801737501433020464) (lf 1812045835)) (node (lf 16443187379) (lf 9298077831044803428376) (lf 16443187379) (lf 16443187379)) (node (lf 62127843418185) (lf 9150539929242110165056) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 127557509644348) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268876933) (lf 3285391) (lf 1153018272770555942) (lf 10268876933)) (node (lf 34638710399019) (lf 1080973869248479262) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023623) (lf 138553498501216) (lf 2023623) (lf 2023623)) (node (lf 141303419314385) (lf 792721504474628104) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 34636696870935) (lf 1597486) (lf 7674701316454277955634) (lf 34636696870935)) (node (lf 1153027620231053472) (lf 16107536496) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1810637) (lf 1004399483456716814) (lf 1810637) (lf 1810637)) (node (lf 141303956299961) (lf 8560226073697495678984) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 837764100167843978) (lf 16913031292) (lf 1153051260938453072) (lf 837764100167843978)) (node (lf 8560262142083443769480) (lf 113261912113206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 1099000915765919782) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 1098966279539032078) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p38826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bec41488630ff621640fa431790064adc9568316807f110c77d85f91f0a49ec40192830bde0fec94692851eb63dfc3b685d30b6e4a3c79a92b71ef200b41c1819d037206ec01f80511de6021495892b31ee60ad47a780d50e2a000c399832b0fe94ac614c84431df617e47c2927b10064a0c2f783fb251a4a147ad8f7f0eda174c95b83171ee60ad4958528f833a4ad40d685b70b724a3a95bd27b033a06640cd8f351e9e4ad40d685b70b7206e41358200a56b001400381bb0b82080a956d27b033a0bec9598f35040207fc2dc92aca5670bfc7b44317a4f6200c0ce8317000e003c0d685b703754ac67a7871510521ccc430832b924e243a18bc4431df649ec40192831ef24ac47c284c1033a0c5c14c8b610bea06b400281b6862f110c77d927b10064a0c7bc92b11f0a13042f192851eb64acc7b4835516c217d418b832b10ea1fec48887370ed21db47bf860d0dee18e2959cefb1f0a13040168f4f01aa20a443087f7104603b2958c4431df649ec9428f5b05063d3c7b480d505fa0a6c1aa826310c24abe3fb92a990e60c9a929c6590405200e4018f68905303541314803a4f620a49548f3510063e14929927b10063e142fc819d255b001c0d648658ffe2192929c19d03fe494c14192ab82d60c7a954d27b250a3d6c4148f7306aa3ca40cb822f05fe3b84953c081064e07bc952c7c910e54a8e0ce81ac9053200c7c288290bf249ec0ce81ad1f0200ec7708f79087a10945b448299f0e49ec41452a185063d3a94fc7c9102120a61b68828a53b0e2401d85fb07514a3625d84c11ef22d9e1c4803b0bf60eaa414c6fb04b9200e794927b250a2d9c7bf81d11eb51a7e4018828862f110c77085f51ef2178c93d819d0f5e3e1c37d83170d3e3cd420a808125192d9e2218efb24f64a0c7bc84c10bc64a747a78723033a17bc0d680071dc22d9c7c38b61062e4a7c79a87af01021a7c20a928c96c33b847bc8d371f0210f42128b610af6135294fd27b25063de42218efb098217bc94e8f4f033a06b47708b671f0e001c2f18197062e3cd4040928d082a1a6c2e086430ca618e47c1876904661cdc0f9890f0f93249c42b43178cb21a6410287c9062e05ea5b3cf691dc23de439186f70e023e0421e87b5084a2d9c5b0857b0fa54a760cb84431df649ec9428f5b01aa1c5414e826710c21fdc443890f25063de41c185e3005a130439983990ed21db41e28f7f1f0e1c0431f4443a4f6067401b84431f0217d40d644439dc2110c79a803724f606740d6927b250a3d6c0ce85b70b7217bc7bf81d11e524a3e0dd800f0405110e040928f1ed110f6221854708794a5e924817aa4f749ec7bc85fb041e3e047b48ee104123cd40d480810c964a3c77d92911e9e0a0c7c285dd1f0a1ed477d80250102192c69b9297253719e494cc09911ee205e4698816a52f0e2420a83a9075a4a5628f92938af6134a948c025071202040cc830301aa07d442b87f71022208c04c80ed082a12ec1d6528f8c9606641438281051a3d6c7a78f85060617743da871503ea215c42c87f70ff621cc487886306521cc416a8264a4f73b841048f350102083c7c0864b03323da42ef842500524a347a7830303ea49ec42b528d80520e0c14082831df63e14260809907364a2e4099289922e222293dc7f724f54a160ce92831ef24a14003801f006e3bec13d82891e9e3e147b4819b01aa1c5426080ed10461fdc430826905f60c0c0ff8f34a50f020404c5285a5063de40ce81ad050e09ec14485b90ba617d477d8f4f1f0a3da47c080d50982066c38a87b50e6a243c3fb886104d20bec18182011e694a0e0ce803b0bf606b2940c8f324ff245c423527d8bc200ac0d3527b90220262473c7fb11ce16d293cc65f040549de33b927590ae249c47752738ade14742d1469d8d3a16e434f5271903602ce49b8838816302c400780b2947f0b641718a3ea4df48243b691b2a4db06a40828296a4d702442af52698e3617ac3a952679eca1db47c8526582d205ea931c08b0cb2081a57fc6130ca61af244cc3611017247448f887e8c831904580862115fd202649089231012202c44c883507aa138c09952619242497e4848898a4bb3ca47a0821b1e6919063118625165518fe32085b70c7d496e382825ea4b307340e08f18a4af1624249840908bd48ee2c5923a87d70fac1ed85049ac7197c35b4d619ac2358c2825255862209e42e38206a4a719841015251869e3742927c32308031eac3d485d087f7100427683faa4970e2426685f707591976051924a8cb7197432d855ea49b14b40ab524b9402029c506524982ce05a400e52478a5a0562922c8d7248724bc45a5241925e235a215c405085522be40588aea47f162c1dc84090922117a91ec589092e48ee1dc8462a473162424e85710b4148de3d387d0a46b102421c52339e463ce40e88f428d77197c10346b98d76170435c52318b0205f2917c5870a36043c1708187245b04d4915c839126e20b218ec2ef0a5e05620adc1ff040605ac33086630abd05460ad84f102a10c6e18e855d063548a63258674a44f180432686aaa44b1a0434885d0a447146c16d8772a4430cec90d521f8b0614242b18592a43b15942428594a437045c0c152199f063e043628f40a42f160c24785150b2d48562b28583090a484e28a858ea423066411b82ff03e1) (ReplayFast.packedGroup 6 0x176c0d347978072492a3c7c78f09de1e5a445c16f02da0072444c6070ca61b7c35a47f790ae1fdc439832e90c34abc42b48378b8e1ad23fac7f500051a662fa8698904b245c43a48158cc2157a0d6c911122e23ca077c3830bc613041cd403f886e10c42af401fa4ba3e1401f8f5b035a03bc01b8efb24ba3e1401d8f7909823da400f8007007e3d6c0d4827b1e9e066c06a80ed10461fdc430826906064a8479a480f9046203649388608fff04d41a4c80d106d03be7c3925d1f0a00fc7ad80ef035b1c540d640ef807e3d6c07781ad84f63d3a077cf6901de3bec01f8f5b033603540d687f710c209a413382fb05fa0a647b9836906911f2e2ac843e862f1cd4076869f122906b692e8f851ed206b47c087b50bba03bc77d88ef121e1cd425d84c11ef20e242fd83ad082a48620d6c0ef1df600fc7ad8f6924ba3e140ce85f5035a083413d8f3511f23d3c0cc83030e2a035413483170cf7218c48b88588b5f105440744bd8c8a180433a85b511de249c47140ef807e0a1c7ad40eb8f9615243e9403f9ed249747c2803f1e82067469b8d3b059e0d6c770867b0bea03ac2d585ad0b5e175c2f18f7f1ef200ec941820d1e6a23e404081f310ae21643fb87fb1022208c439886301de3bec1408f4f060609947c38299053a1bcc40a8f2881df3b8404085f51ed23e1401f8f4101c200949538293065e026417d82ff0f5e02e420a8f731f0e3c2477980ef0de61a5a075c67b007e3d047c381e31efe1bcc69b803f1e8249747c284bd006e3bec01d8f790982078c7bf8f690706007c0068f870cf617d41ad819d1a76072479488150c1a18ec31c83c50ed20e64444888b01d61fec3ff8f4f10ea244c15a83270e663dcc38982ff0ba2196479a44bd9ed249747c28f870cf617d401f8f41033a34dc69d92b7041a3cd447c8199097a0a047a7871506060c5c42c87fb10c6099414c829d1e52209495988158c1a06f431c805500ae1e143be8504897b3b8433d92b7041a3cd4040819911f217d47b4925d1f0a20547c387af007e3d041ad82cf1df60a4c01292a705f60bfc1838f73097a07cc42b87f71022208c04c841501723c2477980ef0d2e209637992b281df3b8477d8025033a34dc69d85c901de203e25d84c10f6f0eb47bc40ef8b92171c1b780ed01de034c092827903260adc15c85750b3a4a5c3d8c0530a0912f67708efb004a3da4040925d1f0a20547c387b70f621ebc33d85f50cce00fc7a0835b1a7234d42d886430c9a19447c185410dc2232434b880f082a2354481809910261fec4128911097a03bc1718732897b3e1c01f8f411a7212f4395858f254a078c36a52a5991633e43f28d02902b19ec2fa8ee1007e3d047b4835b24ba3e1495292bb256e08341408f3511f23bec0cc8081004a0cbc439887510ee1fdc3fd87ff10ae244440a81f3013216c420a8735097613047bc92bd87120eb295dc67b007e3d047b4835b24ba3e1400f803b006e3de477d838309820cbc43a87fb111224441cc8737078a1da43b68f7f1f0e1bcc31f52a5859e49747a792a5256e00dc14952a5833619ec01f8f411ed20d6c1068f3511f24a925b0c0570a0919ee95e803b071200fc7a08f6906b649747c28f810f6a2d840d585dd0cf610541d6929d0976147c96182811e9e1c5495d8734a58734dc949467b807e3d047b4835b24ba3e147c087b516c206ac2ee832f10ea21dc3fd87ff122223d433c867b0b624b0a962c8f50ffe21dc1975219a4ba3e147b48f810f6a177401f8f410cf219ec32186bf0d9e48647bf86070d694af601f8f411ed20d6c92e8f851f021ed45b081ab0bba3b847bc83830052109495e8efb05023d3c38a92c5072e0f1496387ff11ea19ec35f86cf24323dfc303863aa58f3de41c18ee100523e04212925d1f0a177401f8f411ed20d6c3da8b6103564af477d82811e9e1c549628397078a244c39887690eda3dfc31e860d03923ca2962d25d1f0a3da47c087b50bba00fc7a0888911161fec3ff88f3122619ec961c7310d7e1b3c90c87691efe4b063038638a57f23fc48952bd884a00a41c187b50bba1304197839b251221d25b0d25d1f0a4a0c95b8f79006e3bec2608b60a54b0c0c18b92a506514aee48887fb10ea0cba95bc03f1e8206740d685ef2567078c7bf40eb81aa1c540cd888711161fdc3ff8861104e244c133873305b603aa92ecf691dc24acc17d803f24ba3d040ce92b70116081c2e092b91e520a240e48f5aa57301440dd52b79dc200fc7a080b91de54ad60db81b9001e170410352b3807e3d04146828905063bec7ad8f4f004a0d6c0cd80d5064e21cc43a87f70ff62184412882905ae039a958c1b9255b18347bf52a1833a0bec0ff525d91f23cd40cc803f1e823da492e831710ae0a243fb8f5b10e60d6c193525d9e6a0c0c95048f99e6a00fc7a0925d043e23e40288ef291f33cd401f8f41033a497411081bb0c263e0a403c80711f149de040842524ee07d2946c7810c71213e3fd884e91d716d440388eaa50b1afc35a527b8d2e200e32a86570abd110e32986b48657174400e81b50ba200743b2812105950c5e770808103dd00fe93d819d10064a3c79a83171ee600fc0d68005036e0ad47a7832b06063da2195d27b10064a3c79a83171ee6067401f81ad000a06ec3098f830c9a06dc15a8f4f1dc2020414c92b70886)) (q (ReplayFast.packedGroup 6 0x3ec0aa533d8ec21e4299dc5710942168299cc4e3025d4cde033812ea66b14442458590a66715e426952fd90f6220449b88df1072237497e8182a6634b4408788e10306210e4428842a65f15743e6486b923e21aa996c13126572364994c91f10614c9e339920ea64b1d7c3ae85d0a64715d498b40f781ee0072990c581263d497692e8182a5c34b841ae531f8f4e1f3298ec87b110224dc46f883911ba060c29a85929223245c488531b82220cfc98d52eb8b06058c2c888d5126e043c1a092eaa5db4bb441c531b8a2a160c0b193030305210642092e106bd4c66259857709a54c5e25984d2899f0e742675315822e4b1a989c5670b0621ec46a892b06be165436887bea62322049508184a61f42641ad9084a61b0384098530b8966133a984c8df11b94c1e07e84d2a60b0ba43c85303a45604c203cc10f258d01de03b800500f14c062b987cca5ff0b4c1b045d38c0e17a42e952fd89b6164a97dc61b059e1e5297cc06707a14bde39e87490ba14bd61258360a5e709ac18d52f18f3a0c943de52ef84d60c7a976c93711a94bae41c8182a5d314bc95752e7831a15d40bb52b78a1e12c495b52e5a43e0d74971c8dd25c3237c440528d8b12063494652df8a5618d43ca47e58b12149c3f252dd8c6a1c4296dc57d0d161f3a96cc26b05d20b1a96bc0e102ed4b5607d8176a5a703f40bb47e5831e1f92968c5150b254b3e49b887b06b903c607c80f100394b362c4928ca5970ee41ff52c9925e24b2963c587066e058c0c147e58aea1f942d248b587ae225645a892f112922de48f88b6a58712c428484c72577491490f52b7898e4ace09892b1916a24bc417528d8a4e4a32920d24112594abe08e8154a55b09ac16352a7814a033a952c7390e861742950c8df10814a362b987d70b4949ce46e88df124549761ae9255907224dc43d4f858b1249ca7c1c51f0af613427c0c577073a134279ac2e10a3604d230ac6170c2a1412794c65f0d693c262e585c1009606ea77dc923106b237c41a4ee1901a2112489c5e90c710aae2f5863880130aac7ad801f1e2e00240ea8f40908f0144056408f811e157a004c00905563d6c00f8f170386077479489131efd2096412884696a314ac282400980120aac7ad81a3003e3c5c0e181dd25623ca2004c26b001107fe32c820080133dcc7b480091e120ddc7c3400985563d6c1aa800903462d4417f8f35003e3c5c0e182011e5217040ff4d378a06055a0ffc1ff001e06ea489c1a3056a18340dc48578ca6085a0d3c64d047202140f94009a5423ca40048051034d06f630692b8834f0aac7ad81a3003e3c5c0ee92ad037500269508f2900123cd477981bd046a08e40d38f72837b002479a80850379069e7c18613034d06f61558f5b003e3c5c7b492a11e52002479a819503ba3dfc30681a71ee60bfc0f78857124e06f47704877815a1ede02785048e6b23fc43b45af810a08c40f943ad8dde0db412f41a783460ad40dc40098556068c00f8f17032a082c7b48f811dc2178401381a7108e212448b88ff11e6209c92e92551df616bc1d68279002a002400d80d3052e081c35d80ed0b72190c7c184bb0e6a19e433b87af0d821d4c7c387811efd1cd620a84250f6d16be00f8f17032a178401381a7109223fc4898847122e204c0d185bb0b8e1734389871b040e3e14003807b0f6a1cd42d78098875b3b8400f8f17032a082c7c085e1004e0aac7ad81a7108e245c40981a31a6e001c00c807b03fa026414b8415084a3de42fb83ad0752174426583bb07fe18349524d379dc23da41558f5b003e3c5c1058f810346081c35d85b90b8217243218f831a6e1ed47c28f8703ba3dfc380928ca5430aac7ad801f03863c5a69bc01f1e2e06542f0802705563d6c7b481a7109223fc4898847122e21d44798d371a760cbc33c86750b5a0d547c38415084a1afc7bf8f731ef20adc15c83eb074a18dc25d87690f021cdc7c2525585563d6c00f8f1704163e047708f6924ba036c1428f8525423dcc92a92a583863ca292ac1a3056a09e492a85c3001e06fa950c7b5003e3c5c0ca85e1004e0aac7ad81a7108e245c43a8355065d497600f8f17032a178401382ab1eb6069c423891710ea0bec1888f7306aa0c9a925c08b04050e6e1c18425073548663e48844911b234c4465211832a069a69cc847122e21d41964d35838e3ca23fdc36504bd16b636085ac85570aac13e8efb1ed209fc7c2801f1e2e06542f2802b034e211c48b88f31f0e34d435f86ef0df61fea69ac2ab1f0e0dcc12f44bd8d8212f248ac3bd00391fee7c18f810f6a16b23c1c38309820e62155cf41003e3c5c0e08f290556068c0ec92b08ef7193490845ad8c8a19d22d5c6bf0d2d06f6040801f1e2e009c0ca8845037a07cc2d581a6837b211400f8f17004e3dcc0ca88590ff6218c0de8f29034e16b42f281c31f0a3d6c7b482ff04fe3d3c150826485371afc31c41bd908a007c78b80271ee624547bf829b037a3d3a2e9c6df0c7506f6306819f003e3c5c0ca8d371a76069c2e985e10bca179c7c08f851ef21c6c1c485d10cfe18e431d877b07d60aec02a81bc853724547bf860d033e211400f8f17004e065418581a70b5a174c2f085e50bce09941348f811f0a3de414c829b01aa06f47ad8efb000a1e0c925868f0c712456422801f1e2e243e01388f9832a) (q (ReplayFast.packedGroup 6 0x1342497c1211253013428249278ade168248fc11f003924762c293f0922f177c93b49098b064872480c583263923fe2c192fc90131464404415b8342056a47dc50b277123c628a92ea91d3158c96148e58b064cd2471c1a1256916b62ea85ac83ff06840ff45af832e16ba1cdc5df0735237e16f8a3e91a7072c92c4829833620a2442c19524f906162c381848b2f160c2cb42678336099a132c19b04c909a60cd826884c7066c13141b3832e06ca0f9c19903e507be0cc81ee83eb06640fa41f1833207c20fbc19903ed0e5e1c1839687330e0c1cc44c989621322224c5850891131e25884c6898712c426145958b0616520c4c587031106062c38180830f161c0c3444d8b0a1132225c5850895215644288549123237c44847f9922e1fe2464c9291191234649488f0914b2424452481f9212207a429c90910a5227648f889c90a3247c42848c3923e2472460c92f1181228649788a090f324dc461486f926e21ba402c87910090ede43c83b6919f21e4480488f90f2223a203c8d3080d209e47f88268b6b249c2da47f5924e1fd2466c92711f516d647185b4919723a42da48c991ca16d22a0c8d10a81231e4678540918b23342a048c391921502460c8cb0a81139e46184e6913f231c273489d9182139a448c8c509cd101e44e8406900b227c20343b791220eda001c80500051ff63fe80028ff31fe4001458f8b06163a9ffc1170307161c0c145918b061642267c51f0aee133a911c75b244548862c39220a78314bc9e05371831a4dc2974c2ef25d13e0e2598f82a69f16249a740ef805a03ba0d3c199034d492e0d0924aa573067c95c52638342498a35dc1a10d750e961c483a487570e241d54721896e1c8206fc4b901bd06fe0cf81be8b4f16242d345a58b1216922d1c5890b4516862c485a08377067c0dd41b9833e06e20dbc19f036d135625984d489a312cc2684413871a104a1d3c389074d0ea61c483a888bf162c22f45a98b1216a21e1c38b0785081e0d0820684030684100420583420812101c1a1040511862c5846088bb162c22e44638b16118a232c58b08c93c5e00f8f169e9f00247a74279834609e218ec11d06394f8e29293e2837b067c0de528f84124a3a91cc52524714ff600e80f10232054a9dcc48127714fee01a843aa7f3001c05744d38a4215ec259810909a54fde1dd8504a7eb0e441e853f3890619cc8ff53f1830214f422453ef880a10a2269c74b09a54fb608892138a2a160c09a932b24254fae28a87ff243d4e46204843e8fff1ffc47047d38faa16043a393910f9a1f4c9e653e98bd61d4c2e18638a6e715ec259810926e51f4e342874d0fa54f9e2c583b90a094f961f18504a7c716242b8849d0b454f8612986daa7bf22ec499533b8b124cea9eec5ef0c754b4608e815691bb06c488648318b064b4446e88d911be247c4918831276f146c171806b0c4a4eda2c9c5830b254f6e16c875b0ee54f6628d82e300d618949ebc1351df61dd29eac587021e060a9e9c7470f214f460709316a79f136c41c53cd8f4a1e8c2e853cb8a964f262ae87d0912f247c44b53c7a65604b29cec57327394ede9db8134a78b16242b987db0b49218e48b8862a78749cc3ba53058ec21d1c98253c18ec20bbc3ca53bf8e8e0bd43c753bd85b24eee3ad8774a7731894034839107ad4c1e29193069127229c44944c5896213129b7c58726dd20e62c3836110f621fc49b891f107224740c193b789ca1dd29dac6dd123a247c48253338a424cca9d9c83d276321ac15348018006234c40053318b0e4cc2983c74f260d49e60d09278a75f043c09853ad867a2d029d5c06502694ea60f38f20a74f12c407084c6a437161c1a1921aa74b497c41948bb91be22ea410c88510413cb6994881c9e3b3e2478e81c71e59229e49b88a6a7471e9c9d0c7470f994e7e30386b2a4a701940348a1c826f0684929412d826e136c096539d8fb64d6a9cdc86910f54e66994887ea66712cc999539789b6136415344cf8966133a7c0c4b31f014e564418362920f2424483539389e2140c3c853918ebe18a43c6538f8c421dd2999c74526654c1e2598579260d48ce87e81e724654e3612390f8a717220c1b0525d83620a9a91dc499247524b62c3925c858b0b144965389866e043c1ae9255258d4c462c3824901464c441af5387a59221f29bdc51b26f54e169b487728217038409740f7821603da9c1c50109fe0b1a9c0c4090abd4dfe3d392eea6bb12cc2bd935ca6fb02c46bf537b82623bec3b942c5925e246a161c2c30a060b129a0d3410edd4de607e811d0a4605529bbc5490a960c7a9bac4b10e56131a9b9c74f09a54dc6294933f823a0b9c99f536f83064db692a8360a6d709ac1738292a6d3490c48d529589664a52438c92f10e14d9e2588391098521a649b8868a6cb246c3b952d38af64b4a9b1c0fb262b05ac9aa48bf926e22fc27352cf86764b3c98a5361a5c60d82949c4b325254d7e259935d81fa148c269535b8b12128c29285a0a59f20e419292ce9107221444152d7905a4b5c09852e191ba0c94970535981f64d529abc24906c14d562c08176915b2424456535380ce04d29a8c74f0af21f329a7c7df0ae616929a6c5170c3e1dd29a5c34506f1163e28884890b1d4d2625b855ea68f183431d53458d7236e29a1c7a30f994d0627083d4a67f) (ReplayFast.packedGroup 6 0x2886391810f243e2364994848f02621f06070829304d62d4c4788b3e8d47043c90f88db120e238441088d72592490c45088d50166123c2b587c10986131c1c1802d01c625d429d8b690d4604ac12980cf0136029491f8b6c8f831d8439187932926094c03287b51e760fd48a443b596fa2ad490f88d72592490c45088d50166123c1da856b16ae287c51283c5021e1f0489c84c3098e0e0c01680e31442259c29d8b45168e0604337c53f02c619ba510c56b243e235c92184c701c6130c0168383021e236446192c911422354059848f078a4fc45105139891e1cac5a582d722b92dc633991f280c3123c90f88d50166229c5b8810f11ae490c2b591390c3601828aec56b11951f0690f88db120e123c3bc8b4f0ad6487c46b9243098e038c261802d07060f1446a80b3021e4b24450848f0f822abe04d80a512ea2db429d923f16d11de6391878f29261ed403291c907ea3dba1dacb7d16ae287c51283b5155e1de28a1c18116cb05740bd4b478136029491f8b46944325c429d8b6522ba1f0651081868a7719cc3e087bb0a7e14ec3ce8181085a0c9c03e809f28f52abe16b8b4e8ef31afc3bc87e894430cfc0c0853f0cdd232e0329213243a043c554477996ae0ddc351c56b091e094c0328e27227638948a18f3924260f843bc810d0a090ed690f88e110422364994848f16ae287c5128aaf14410186247921f11aa02cc4538b7111b6241c46b9243114215ac02d8061025613141c783f9076a2d943398b790db90ed64b98971078a1054248839716d62234052946f076a0604465853d0d46112a8aec09b014a48fc5b5513980b604aca4d4b71875e0ee4a378b6a96df02945b64b49814a0602557c72306ee1afc12982d700ca033c04d8aa9021e02940978b4701c2130491f82970d3a2d14941867322b9288690f88d92652123c1bb825300ca44ec79c812d07d2130489c466fa592490c2b584c3098e1ef43dd802d064e19cc337887525120e5a50fca21143e14545b74a218a1e14245104a25859e289450f8b6f242e23645579329021e4eaa512cb71059e0b94a4a8923144a4c24395921f16922884032944aa92b0b3c17286210eee4ef43958b4c96f3030c05e949508592dc616782f316f2288c5b88ab316f7043ca6e4a25969a28945bd811129bb01949f554db80ca4872a6cd211111e2132a6bd15f0982417aa6ac5f30751534e1e18504a9a30294a1c54cfa6d21dbaa66c79d10f122464488922a93b52740c054cb81660612a64c5f70749531e051902aa98b046c03a54c3823a0562a60c3b908b952fe2bb931909a21c8c1c793b8a97b230c44b93b8a8ff19cca3f8428a97724cc9848594a973101443c54b78eba1c82a5ac50302a952ce2ad843ea96317dc1d5490b8ac6142423e839112155086a1084c6a95f0eac2f9843ea9571604a5554ad80a206faa55d3c926a952a69248176a8db0ec4a365235892a48d29a0c0690c4a4d02a53c0030eb21d5c47554a5a5da1642a51c805000552863919320a86b225c4619434a93f17ec95e5077a17a41dc0e3906ea937526c262549d89c61122a4dc38f07f9526619f816327fd4ff608d93fca92f113422584e3292b14f40c054938c36094c36e544580ce5112a48c5590fa122d61c88569116a1312a47d385098d52369ef87baa917043c052812f29134ca4a26548789ca484aa42c57502f1510e24c9442a907128c2ba85250b4552061d880a5290251329f6d3ed098d520644b83d4a6730f5c1ea84c1267151fe29d87baa8fb0a2c0bb547b8e6a1ff2a3cc38f01c21342a24c5190e4613541c783d728920f42a3bc4e3026951d62ac8440a8d305ac3d39468a8e71d1c3c75471808e01caa37c10f28db029448e546b915a20faa34c7cf0f9a157c2f886570d354e9e39193a6a8cf186c1ea54658a3e04247c0546389ca1dcaa30c4ff0f29517e34587cb25b54ac6958812ca8bb102c2e8545b8ec609bc39054598a3a4dca273c4e724be0f52493c51d124d515e2e89455881e1abc22e5453a86e47baa28d43b1df64eeaa27c03100e5505e2e18752912b0f5c44a84c2823f047ca0b5279811649e2a26c83d11562472a25d43b1df6488aa24c4e30eda04d2a23c4e307a1511628a861f07ae0f5427184e1025e13043b753d18e464f4222cc65b08b2104a9ddc2db2775510e1dc845ea883147c9b9543f872250a2a1ec40d087550ee08882db026950e61d88448a86f00d41d354358e5650ce30f9340a863102c2af491f8242247aa17c5270fc21682a16c5270fae1682a15c0b311aa164aa14c5630e56509e90f9245a48a130aa12c8d5284702cc0c05421a486235c2c9490b898a490c46b8590915f22bc485541f82121d4aa0ec6730db1506e28a8596a833186c3c9541784da037aa0ac5f70751504e204845ca6cb143c395856b098e4adc92184e526c95046293940f8aea168aa06c4050891502e29e8448a813158c39594078b224914263540589aa4a7414b54038012007c14853eda56204ba9dcd3ed0edd4bf646192fd27720e3c39184d4a8031fd441153f18e56488a99ac13526524cd29f6c4e1079d4ee630f8776a66b23642cb531d816623542cb52fd912e230c30f83cf09c21dd2975c26b05854b0e01c83a8a56b17b41d2527d8ff2204a93bc7610f2549661dc83f6a43b0b5c9f64a3f8e461eea49bc031006a)))) (q (q (ReplayFast.packedGroup 6 0x545e3ad8c0caa2b146c46193290eea13940984203800e080aa89c10f15a5544624d85a6aa1f07ec2e8548f8a1a1cac2b5948eaa1b04449bd550b8942169aa84c8eb1099541e29285a4aa0b0f2c85d55039f263b9c0618ff0aa030ee424c83fea9ff123c2ca54fd8676045c480835ca9f713b42d0497592ea0fdaa7cc7c903e553de3459234a9eb0d141359376a9e70bb43b092dea9e34bb49d054ef85c6019409654ed8afa1a2c21c54eba652236490f54e98e561dcaa73c52b0c6a0fdaa72c00700e54cf6176933ca9c7022c00e54e1868a0deaa6fc5e901d5525612680cea88b16d444346998cb21a62030cb57031e01824b3d46b0899232e2a385a080c301845ab89671195494e3ee874706f65114075496792ce2df45138b75167e2ad42988b55143f058c9ea83411681259e50f8b7d144e2dd49298ab5292a487c08788d511b202cc994896729470b8c9d55495a92a2acc5548ab10fba487c99088d90e46230c91154958f4e16045bf87dd2642487c46a80b3292a0cc4087949b830e028c5a0549582d60c7c142817aa4a7494c5bf54458dee1e3a929c7d90e8e0bcc3c780eb0c6a1bd4345807724a6500c242848b16b14fc62c093a292eb00d495e48cb943e232c9f88a2716fa2ad45ba8b830ac612c40878583243e235446b924325922e043959429098e038407280e3292a0e0c0598975288a2d52a4acb5702d60d14172826b063e0a4c14787a90bf21d4a085c06502154fc65138b7d11962dd45c1921f11b22e0446193f1169d51160b1879d030221e43dd809d014a027c32484172945509e9f89273243d232e4658a2696e301a406748cb956a2dd45ab8061284e232c5b88b7ca2bb01dc1238f4896e3158c5bf8b710ac62d7c5aa848b22b92dc63f182ed068a0dec121806516be2d0424588e501462dae4708821019d232e55a8b7516fa2d5c2b18b7f16be1f8c245806711ca232c46a88e1016620840878b5729be2dac5b8837a96d7090c5b580cea84f2d5c0309445284d4b7e3f192dea88b1d84176944525be2dfaa22c7e316fd509e5ba8a1f16fa14ac0308b570ac62dfc3f18635288a119c17992df0f1e13fc39183f7071e509aa22c63516ae1f8c2b1852b11964e8496f878f11ae13fc391924309860e3c1fe805b243a2d3a9d0c5630b2125de276845c8a634bb490f406196ae063c5be8a2700c225dc5ba8b5700c214c450f921f11b24ca45af8067156a1f642c0810f255b04bc070817b0aba4e825b9c16b02f525de5ba921f11b22e044618897265225dc5af4b5d8b022d6e3ec93a28a6314c45be4b3b8e56512a59cc24d0a77028c0674531944e2d5c030853b0a622ce45ba82ed156a158c5a3949a96732dd455a94e1243d19bea4c8b388a7714ec51380610cde2dcc5ad8567106119be50f8061243e23644618897265225dc5ae8aab243e23644618897265225dc46b88d50e5602cc087866f0302028c59d4977891e5112334c0670c3e514229dc061143e289ca718b75156a2e0490f88d711b24ca424788972592228446a85630b062d5c1768761292a043c45380b309622d7c5c1897712ea2d54033946d02c61e7409792ad030221e43dd80e501c614ec04e809f0cd2528aa4ac76116ae0bb4a4a54e3956a485ca70c8d501662d3ca6fc10f24ca2d02a4ac563242e2364994889711ae4b2445088d50166123c0b5810f16be2e0c4bb897500ce04bc07080e501c64ab429d8b69292715fc0bd52ad8e46506499c526586862d36051818691970b3c4654b4ba43e1cbe19f83b782c6235405993fe80c32d5c03083b7143e2df45138b750a561cbc5a58ab483d30b8c310825300ca07a25a5d21f11ae490c2b18b4b0e46131c070949b0b0213ac274816b0f4e0d14190855f24ca198c1014b4b891e5252397c72f243d2896331809104050ede5be8a27143e01845ab8a250a560edc5ba8ab5091e158c5ab9493168f13c4277834525590ede5ba8b81156a485c46c88c3076e4fc45c14969868206124b3cab316962d4c0b1833f27a90ede087848f243e235c96488a111aa02cc2b183c5169a259c4b4872b28525024337802d01c6060429d8b47168901865be8061144e2d5c5ba83b70ac62cfc55a949b891e524aa4ad4952642524aa4ac36f2272524e5aa915d91e22d0289cc16b26fd2cfe0b5834526fd0ede59f8b7480070edc0014b3f891e2d3c2b18b3e8e5f2d3c3978b8096e30cc40c38b6b81462cda59fc2d711952abe13f831e9443194c2e8406180c22dd24b9c06505c6484a030c061170525c616182910ef34a3c18d472f91b2230c31093ba80c3289c0308b7c876b001c1da46a380ca1f041718923106a04d21dac57f252d01861da8b57143e01843518ab50ad6487c46b9243098e038c261802d07064b2445088d50166123c1e2810f0e5d1a8e50f8a250e461cac351933d15651a8e90f88db120e238441088d92652123c50f8a250ef21cac4b88973021e1c8c35f825300ca033c097809b013a029404f80e101ca038c26087f916d60a5c409923f25061a8c34e8b7080c3018455a47c185c618843bb46a384a6019406780d100fa0262030cb5706ee487c46b92c92486228446a80b3091e0ed42b58a1f144a0f1408786a300c2130c2638383005a038c397c66f155e0602030c10f243e2364994848f0ad61c8c39587290e5e288403087c1025d) (q (ReplayFast.packedGroup 6 0x3444b158db6ab5b3a041b695e89bd756b4b1a8deb1c4e070c0ed9642ac6b56b4b1f8dc89d033a04b1d9635048656b46f5963f9b9a07240f08dc32c5634526f5c1c103aa075c6f5962b1a5558d6b1d8e810f5e58d4b2096452c7e37241b58d9eac8b389c1b58daaac7f070c0ed964306d6368427d82b5051e0a442f88d11009600c40dd963f00e1590ead68de52c56347ab20ce751bba3b443d784fb0386076c70082b5051e352c0258031037601c42db963f8b861834ad781030ea558f602581baac6b58f41b58dab1b3e07740e181db2c6958f6ad68dc91c4e186c0e181db2c663792b1dce8106ca0b94b1cc3672c6f369c6cf81c103b2075cb1acda12c6706e40db860d009634fab18c04b036d3a062a8854f2bc63a04172827b06460d42b17c1c91bdd3a06740820f2c5b391c73a81e103c607246a58ec32c563802740d5e30aa2153c27d84fd1da20a0c1918351059239d47408e4706d63702af1c20d0412578c7008ed10512391c73a8e8183c2078c6a5804b037618347614d2f9c5639740f081e31a5e3a04b15c04b2c5318340dd4ed19da23a22af1ce891c8e072476882891ce937deaf182132ba2574c6fb55e38b16578c57f8df7ac5258ac6e181d91bed58ae0e681c11ba958a66e48e3b038e3792b13c54f0a865502113cdc3044e3762b12c237046a363ab11c36706d23702136c4fb09fa0b1c136826f065557ceaf98e2b06aa389ab10c311069956d6b10822d845a08acada422d845a38bab10cd8f1d3608a4720561fac3236cab0ed6192c1d586eafe8ac706762e4ab0cc5510a86584c0bd56178fda3772b0ac845101a0992b09c5892c2303ec0c9560f8a8615440bc560d850205eab05c1bb00261742b04c1b50591581e19f8c22ab6b090411e8d7f2b6a3792116c22d044e361cada8df0ac0b16e4103560386822bdab00c04b2bff184c0dd55fd867a0cd457455fb8a9e16242a187ef0fe21d1c3e855f9811602d2afbc2f100ed57d62c48db31a62397c0a58192abe70d5c1ac8e5cabe319340f955ef8b121fa417987eeabdb1ae43778ea4abc357841a755eb80960072af4c36f1b4d579e19f8ba2abcb095c3f455e38b161b7c35c55e1ab8a0d32aefc58b158e57760528bc4abb7064c6cf4b9786ee377255bc58b156e02945cb55d98d7e5682aebc6830ba1575634687f0aba7162cae0c65f2b8157462c5865f0c0e1af2ae7c2e50595573637686b8ab97022c35d55c9851a05eaae3c58b26f957162a8854f2b894e8628493a0ab8b09ac19155c388f2165aae0c6130d7956fe14182c6ab7b162c0584d539aa608246ab55bb8b1656e635f86b8ab6f184c95c55b58b16022c02880b4ab5b56b47338e2703b23732ad9c5290b4956c61a081632b4556be2978794ab5b56b471d81dd1b9156b60ea81e31ba956ae0ec81df1e7156a602b805108bd492e32c820b2495569e1f4929cab4b062c0ba55a3814a11e498e8184a89f0ec4238844888971a9423b844a832314a40c88154994f513c660848308fe329aad0c6530d2d513e2418489192d04ee024813b289d567e29085790e8a4c2aacec6b1077e11721d1c5770812125434383a30871566e1d786a108c956661f785ed006a0eaaacbc18d29055656288955aab2714442cb44bd8baa12f2ac8c4d709c616449768182a97b145c30f94bc84030864100558f806a17b41f783a8ab1b19642fa820d0d35562e12b86b4ab1303f42685587840e0842ac2c90711b543461e286369e4717cc2fb80ea9e1f3c8c0ec81cd03ca3c3a791d0d103be071c79150d1a1a23c4206dc29701b609e2ac1c6df122556064f0861f136955fe0a08070aafb0c0c89654078a12501aabdc82111c153c628494f0aaf3124c2d0557783224d3aabac30b20f955cea8d8774a1a3074c86855718a2618849e18592971f0d045c7556f8ade14742d2556d8c121d9aab5c485091e29eaab4c5330b21559e2b28590aacb15942418590aac7145424580670b2e4caca1d556191b24852aafc71108a61c22aaec8d5242d543601b803b09a10e162bd930a8083008c9ea81870a7205840af8041113a03b41c29400a7a3230c99493d09f03147c2678f810e460384a86419b832e066c152555b8ace164229bc83f115a20f42c38536a74b146c30f8067026a4e941eb4537814a0ec444e85370891556628d81308cd3146c334555782d605e29e8c51b24464f44098550d8eb65432aaad2250f9d554e2a4854b064155461b39090aa9f18540df554d882200720bec51f1f0105d60ba854b02f91ef63ce87bcaa9714542c953ffa2d2030c7f546038a624ffa001c603000555263ee92daa843158ca1055478d2a1f3aaa2c4530951550e202844aaa831a343e755138222544aa9fc50d0a2e29aa448c8910ee94e163959384aa1715c4a8544e78b0a0ec4273553d8ce61e743df553b8a4a128c2d45385a70a130aa9cd2a110d9259e4b38188aa6f05ac0bb548b8762522aa9ac75b291d54ce1089263043154c63468218aa57144ca955303821e4c0c9ea552f80724af2a45c067291554b608b8111142954ae286851b151554a62b484c687bf0fc41ef8504aa4f182c3048504aa4b2a3c28a8ce4a9bf17aca6f4825892210ea197c825065d4cb69969214aa4704440984ed19d961ed4768552187221312a8fc75b180d54763b9951ba4e61642a8cc75b1495) (ReplayFast.packedGroup 6 0x6e40dd804b1a3e0a7c05b8d52853f069c42d873506520bfc1818e2f056a388a136c1b31c4e56f46bf80430446162c35c95d30c2638140dc81bb2b8a012c68f81e71c7658d4b13837b056a388c1818c41174202ac57341b38086067cade82230b1615442a682570d720a7c0d985af1cde37640d4826d01263af40f38d45009606dc0dd80710b8a0074079811e84db18340dd8013001e00140dc858b0d72067c2a7854d0356083c31c866525ee582cae3826c8b5f56f40218223053e162c12b86b90cf235ec6a6864d1bc258942d746798446010c14f95df048208e4708836b1b4906ce111829f0b16095c35c8353034a06cc33c8b970fee07744278e188fef382c3fb81a6972f162c12b86b90cf218340dd804b172e076c4278e0a972f346c427c2392bbd19e633c8e6e853f162c12b86b90412082c14f8e6f1bb219e60ee81db1d7a58ac6a2429f853e2e5c6cf429f8b16162414f8e6b1aba19142f08027242221344038679082a10842548e62853f162c2c481dd03b60a7c02581bb0c1a35ac75d80270c8a1784908884d100e19e420a842109523ac214fc58b0b1234346a180270c8a1784908884d100e19e420a8421095234ea0d9cd831aea07740ed8d8d2c56343a021d5bd0b16010c12b86b9109e06cc10495df1b060a7c6bb41b38b16095c35c884f044606ccaef8d7b0c9a35346f0c353010207cc42d873506520bfc2d7cd7306d6361a0d9c3531b1e37ec70e81b3041e3b1432585af10b61cd41948db905fe0dac74d484f909e37846c78dfb046238726f0cde1047e08cc6bd4de19aee08e46f0484f841206cc4278d77048237c41b68e00909f08fc6c1829f838635d20d9cdfb1cde070c6ec4043ab7a35fc7138de503a238ec021823f04623904ae88e048087389c6f281d11c76088c2c585890086390435c96350dd2589c71b8bc308f22f4a021d5bd1afe37940218e271bd60d4c11185510a8618140d981a71c0a08340bd8de51c4e153c27d84fd0a860a041468e2305921f4414e8b908367216442d884f0e6a06cc1948299053e0bec1a88e2e9d4b193411994f89a5f36840e48daa956f13ec27e95ce90c338ac697962f1cb908a602881b68447218411485510a9e2adc752937d2b7a35dc0e481c11b0635d4172827b2bc6361c18f822315fd578e13d82e50aa2153c1b483512bc60c8aae3c54f09f6516c390827306a14df643082292b8d3a962c5937d2b7a3a946c6860d037206ec172804b1b0607846874ea583c607946c18d0f05ca58c2733ce672c2634fa747cd3103ca3a4a73cc35704462eba733c1e503c2399a6cece2f0aa2153c702832105fe35866118447abfa111a55bc2290b1602c455b4861845221842c580b104ae2adeb0c8d7290c308a412f858b016235cc1bb8d92845336741148861156e3a941bb8db2956f3a3c6ce88611cf208a42a8854f1ac20c842c58ab7064a2ae4adac0a517493a3e6ce88611cf208a42c595b51ac2384411c95ed1d35358627c84fb09fa13ac104820b1ba23a5c6b085e1004e3a9490895fb0e0a1bbc42686bf1d1e3a6c40384212b7f191433b55b58f5e162c2c482570d723a6c11f82391be23844947820b1ba23a5c3da8e9d1d4a0dcc3f48e5f0f0207747494861845236742c595df0482489c12b86b910c1489e9138af72bfa0ce47408ad6a44f162c19e80ab18f936de5638b9306762eba430cecd06ee36e2223cba3066e2b1a114cd9d0aa2153cada83210452111c7178e2b1c0a2bfc17f80851b6e07bcaf98860888f3674ada82290aa2153c19084fb09fa150c2238aff1b6e489c6f54db78f5e162417282e90fda36da57fcac72bce2e4a223cd9d0f5e39e42238df1039207040e68e5f1ba23a4c1448e9d0f6a3a9474b86f32bdd111e6ce95b51c2239e411485510f5e13ec27e854315fe3a6c0d3885910be218c46795bf1d3a1ed47528e97088e57bc6f592ef244f583416344478d7e1bcc37c8e931d1e111c91355bfab7e37ac6e8828b04fe07640eb8d9b1c9e58cc06a83030532098aadfc4fb09fa0a2414182c725dd2bfe73c858b09f613f46fb8aff0c263a5c0dc87b51d3a0a24adf4229ac7e08a410f8e10ac7f38bc11a8e04ab6b367404d95df2b6a574cb1f8df104523792b1fc23b044a38bab09c1e303ca34aa977ce2f1cbe07240f081e31da358cc6f84ecb8b12064a6dbc2e51d0236dc5d14e818aa2153c9774db7975e0c947444d9d8f5e1624740834f2bc236dc17482ad0fda578c6ce8e011c8e07046ee4e599b9e38ac0e08dee9b3b3a04af0834f1b6e1ebc2c482e90fda578c1a6826b05f60a641058ed11bba0a2c72c8ecb1b3a22147708828ab5b38046ee81c71d8536de74095e1069a0d3c13587af0b1256b4b0c9613051e0a4caf182090fda369c3c081e31b6d584e1a7834d04d613f427d82c92bc206840fd87af0a9a13e42c4854309d6584c6f58291041658fcafd87ed0e0a1c043a5873d0e9210fca97960b07ee06d4b209643ac86079c0ed8dd4ac8734fc0ee8d14ac8300c403a563f869e0d34135961909fa13ec1648ddd03ba076caf4561383421ebc2a784fb0b1213ac0d595e3051a1fb4a2d963b0f2556b6740834f069a09acaf08dab2c260a3c1048d5d0172389a740ce8106d256b41b78daaab5b56b40f181e103923a041b795e91b4158ee306960aac6b162c37386b8abd3))) (q (ReplayFast.packedGroup 6 0x2efa697c3411569348e140831e9a3f029c58a4d1b8346068419145ad8cca174218bc715062d13e62d684f89a2b19340f84d118c1a06e2687c71504d134361a7831e972f183415681b88b5f16bcb074aff82c64f5255bc5ef10c300cc95147f784d60d3a2d7c3532c3116b62d68d3f03ae37522d6c1d90b5913f643a886304c913e66e48d1f03be38ea275c7cd2baa1f42194c0a51ae508b6b0d822d2c0e2bda116d61b17e9089e90c9210844719ec13341b58c1a012c0df40d38c9607ca021c44715ee0d04611402b8086091c0698329069e088c021802b045a089c0da43298446010c01580d3045a090c2a8854f0a864bbc57f8bdd063e0c84141820d0fa108b611385510a9e150c275827b05120a1c98b822d063e2bfc6f88e9d1b36393c0e581cd0e2a03546988e932b323a2c01684c10bc60c5a113c1b9036e18340258e6704f6089c116d623069d089e2a8854f063e2bfc74740d38056010c12185510a86034c116817b05ca13ec27e822684db012c038422d8086034c172822d1b56078c0f095e8845b010c06982e5156e06d669782430369089e14082c7036b0dbcb1640d38086090c06981b505ce21841ad8d0e836b010c06982430b1208b4430835b032636aa069c0d305ce08b2069c227053200ac0d581a9033a010c121822310c209b41a695e12c420bec0fc81fb065221d443180d3036a582cae3873f191d034e0dd85c50c1a007406982631c96078c72a426d89f613f474082c704da09bc72f81e303c23a4c6988f092c7508b6113802b0aa2153c13d82ad063e3b2c3fb4227845a0ba41738226845b13ec27e82cb05925884af042278056153c27d858909fa150c13d8289059a3b2caf0820d0fa21fb46e0402b8086090c2c48deb00560b9417382270382576a115c10f27ad089e02182431bd600ac17382e5045a16240c98da08057010c121822d1cb237dc6f58223044e07046fd822b069e37c41ab802a8457010c11682270382090c6fb8dfb1cb237ac111835309f200ae2a8854f1be208ac57f82fb063e0ca413f827d10ea37fc6ca927f0bca00ac9084227808608b41218e591bee37ac11185510a9e150c1138dc30b5e13e46e88aff17ba0c7c13f87cd06ea58da2d7ce7924a113e612196391bd508b611681b9036e183402584f91baa16b60f28d1489f307640eb9632845b090c6f582e5055a3a041368dd103b2075c5cb4043844613ec27e8043045a13e42d795e12c420b24ae985ad1c4e39bc104820b1b9a39ac6ae85e10c8a009c908884d100e19d473a86bf2bf516b602185af2bc213e427e84fb045a588416495d303420d340fd81f905f6088c2a885431a1a06a40d58209041a388c7208e3f0b5a582cae495c68b5b0a642e2860d036a007471d80d30b5a098c43188f29a1b343402185af2bc213e427e84fb045a588416495d303420d340fd81f905f60a641118deb051e0a446e58dd90416375c6888d1b0b8a18340da96431baa00c42d6801d11de034c40682629a3706ecb05804b0bd6590a688c5890e7e1cf4b0b4d0d89f213f427d822d008616bcaf09621059206841a681fb03f20bec14c81a503ba076c6f5828f0522082c68896431a86348c686860d0bd61784013960b24221c4cb0a4d11809600c40dd85c50c1a007475d8d6b1caa034c2f0802704c63b8490845af89f208b402184fb09fa3a042d782cb04da397c6e881dd03b62e5e749962b1a6113e61168043044615442a7834f09f216bc5cb826d05f60c841058d1b1a222ebc194922710ea49fc69d8dcd1cd635742f08027242134ee69d95bd1ae934ee0e181dd03b658ccade8d769a3739746e781c303ba076cb198dee9a230d54687d6191b552e5e72f8dd1038607740ed8ed08b5f13e402185510a9e0824190826d2c3d13e611680430aa2153c2a18deb1c5e09b4b06831e845b010c2a8854f09f238ac2d7834f1c5e3674136831f04f637dc720822d1b6d16be02184f90446153c2c4854305d216bc3f887ed0d7e1a343e88e3f05120a2c6fb8dc91b3239042f088850c8a213e42688070ce916be0218e4709f3088c2c5854f0a8613e435c86e50dd61bbc3e785af069e578415682092b5916be2c485af05ce3a040c987f784da36ca2d7c58b01620b3c2a8854f053e1fdc13685af063e36346bb827b038e35d23fbce931be2074cafa45afa44e2f7227cc58b016213e46c785af1d36489caef45af89f2097c2d787011d7a0d3caf082ad041237ec0e38dd88b5f3b3427cc4f92c32370227cc58b04be02c435f82230a9e13e427d85890a861bec38085af03420824b0c87f7069e0d3417482ad05ce07ec3f686190fa21d3439f85d1002600340388da11b3e071468847f78a861544b0c858b0162153c6d9826d063e09fc3e88bdd048235ca2d7c5510a9e5784190826d1d2e38447498d870baa48a493a81a684db111c6b081b3ac062eba021c58b008609b40d9825706e24d120d9c26d008606cc111858b0aa2153c72086b91bee09ec7118e4706d21f74717831f05fa317a14fc613037109b6021826d1b4e0dd4723426d8b160d941b880b11ae6577c1208db2836738ac1b98e888087010c7158e8906ee36ba021d5bd06a6088c02181b31afe37ac713826d1c8216bc71d81e71a3e012c0db829f1c0a083471f8679a58a16b22d7c1b304da39046f595bd1afe010c1a982230c1a) (q (ReplayFast.packedGroup 6 0x366c3919244ab7b56f4afd8165196956f674595bd185d160e1728582abc7032c2c1cbf71496059603395e2800757bc00181748257144c2b2859111aa02cc095816302ca0cc49ea958282cb0df43ee85130aca164446c93292bda57ea095c8d9265257b452d4003800612140658b210aca049e5498c4d11e22f32001c4850005032e1a295f2800757f40308a190aca144c2c988d92652230cb06834506de2ba45638003166a160434687cf014315740bd400392c2258c25885650a26164c470882111b24ca446b92c9078a160c3958d3b1cb21e743dd80e501c6105c21281652c16230c28985830ee61dbc09581270196227405080a70005583612b82e506f61f7459a872b2c07580cb05c4e51d25580e1718772abfb1594289859311aa02ccabf80612bfa0cc41a2958394b6560c51d55fd84ae0b94af9837b0fba57ee52d95bd154d57d657f95f4aaff043cabf55f5830e028c5d155f382d609ac9bb817aabdf12142b28a4b15ae144c2c888d9265257b60878e92abd31f7499055e7821e2d32af1c5130aca11f42c888d92652225c922839126720f443b684e3242557860c99314ab03560464555df8a5a4cfaaedc5f32a5d57560258074882f4b24921856d0a1a1cac261841721f9491623e8391248a1642ae9c46108ca0ee425655d180ce5122ae7c38f09a9571e070810926ea33b2adec56d0a26164c2588e590e56571a98bd5bd262d1de6172834504d60dec1618779051d571e46b92c911aa161c2b681630f3a21e420bc4170f75571616d93aeab7b147ca0255b3a53a1352ac0d5892b0156b62429566ab570674147558981f65692ac1c1632a9956065978aa1021e33e4abfd2152af32364abbd3291d25450e08780e1228555360518184aa7f1604084874f280954f64788bd8aa4b4ebca7cd32b2a9553c633387230fa152a68c094a8a9db46041d354e786760cdc5f554cd82c60c9473a54cb864a4e22a5ac50d2a5235ac459853f2995528e125833d283a0d8426d84e510fe230c9c7548d8eda0d82a28c6a5289622bc36c544f890e1a94a2588af1ab9512e3529542a87f15b41928df1287b4e1c1af543b800a001c056542d8a4a125c9655429a146167c8db541d81460cf49b68186a81342642cf9194a79f058c19b93cf27ad501e20280a5030251ac22453b5a76a1dd2985c51b26224c2c36e820f120a230ca8a877701c21c8c14b508ba11645ca988d31121014b169629096a7fb0cec08782e11d1e488c48c89250166220c0c380bd06c14f7e8bb908f0b3e459a9ebc163066e4dba845d08b0b3e458a985d30b21394eee338866b11914df68419345a29e167c8a45311a276167c8a2530f866e043c57f922b1e694c2e8d8859f234d37ee2ba851d1bf54bbe28d82e10ee94b5621291588457146c11552c5a31a167c8c942c5858a1eea93ac75b17e946060828174a25705a40bc511da23a44ac8c083032371447693a912505fa447293ac30b05fe45ea932c38b096a14128d1cd9d0a46505478e4fdb89e24ff2138d1a3236210947ed40df84e2046406f525989de52d2929c11b00b149460b484110125489e0d1819f059148662c091f98aba05e2830d1b520c213048d151f787fe0fe4889c5ed257943f6258856911811dc63b884d90eed43c623f861f1169435e0b194cc9ad714346b5495f852e0a3c38d827892bb25744af801ca1ab046c03681529f1305ac96a4f1d81fa4a4a787cd3b1e1303840ba4ee18af605ac768c10902ed3b3629284970b453b2e2b6839127093b163918eb18aea3ac275ec56d0e560e4497893df09853ac628e8109262d3a762b495209d37067cb1d4e978ada54f2749c51b29453a3e28d944a9d171444a1f47c18a361f0273cc51b28a111662a38458916b142c45a4e75867a4c42737c0312afd39ae0ee95aa9ccf158ca034e63aa56549272fc2f324a5397608b92649cb31424a144e558a364eea727c51b2875101e1c38406900b0e1c4024d458bee3512725c6072b0539062b895789c7f1604aab4e3b8a3654fa5a3c2e5168d38ae2bf943c873700a41cd4d4d8a3a353269fc18d1a7d389e29495769c4715cca16419185d604740c84e1d9082061270cc46308c20f04aa64e118b1e122446d89070db9382e05985870f3a4b1c0b184df10f1116604684589c0b0a5c147871b0ea5380603394949bff0e242bd8dfb821213426fbc405289d37c6192953c9bdf4c3c1aa8357210137ae3ef956e9bcb1f646f0c74701d537663f183809baf13bc1644dd58b0205e26e8c0fb25d1373e96487ba9b3b15ec6ce456f8a3a15bc9854dab9b563c740e981df21ad37361c48d9c9ad71cac6b54dcb8b16369a6e4c0fb02e9370e8fb91610d8a47e26dbc6b508c936be4fa86a512fd36ae7c49113038a43c26ccd58113bd234e7878d9911a643540eb8f2a8627019490942138626157a100c2010425369e2c0838d096a36960b587a70abd368624a8d9f87120e34a764d9d8a4656226cdc68d01d536667878f4321be071487e4d9587120e2ca734d8f8a5e4c126c6c5210af613426c3c52f096a0e2c3b0811d0a09360ea7881829af7083c0754d77939a27041c889dc9aeb0b84aac4d7388020c7a6b5c56b291a131a6aec4872839354e24c92589a9b15bc2684d45899a0eaa6a1c745264134fe2ba95b29a77144ca044d3198e212046314bbf814a) (ReplayFast.packedGroup 6 0xb8c52d51af85c62a4a863c18f00061afc3d784150ed2461c9f486730c42431a622c50d26e924c693780cb000619cc070856d235e05c449887990f3a31148da836704fa0c7a8dac56d01c219cc498879d188a1e640b886bf0f5e10549b487690fd22a6c17191b4a6d31afc3b49187050a0c7c1b7836b068a593a622d52b188a29549ba93690f8124c66b587bb151624c446187c0a35f46bc06580030d7e1ebc3b487e9219d46be93780cb000619cc35f87af082a1da48c393e90d7e1ebc3b487e92c89469e35f87e8a27f44fc8d786cb234d57f6051824d0199547e2f986570d2d49be08480ca9d1f196434b4b6f8b821a5a001cb6f0212000c16780e105ca3a3a8d8c659040d000e1a98003031e1f9ca41810916de591c86782e50e562a4ca8f810f2bf92dbe08483530006063c5b7964d23620d4c001818f16de5934b23926f2c9559363f3903584ae0e025b7cb6f16fd25c61a2934b04d625c25b7d64706a6000c2ba818f0fce54442d383810dfa1c0c81a8b6f0eda47343da920696df02c45b79058ac970d4c001818f213d591e3b487af02120a342e38353000615d40c784152c8e461c5bf912b2aae592a747ce8f291e33b2b25c207042d592627784f1058d591e1458353000615d40c787e72a22169c1c082570dfa591a81ac0b116de40d2b23c0b1082a1e5c5b790551f3e1094822537b821e4deab1fc0a5089158e60238070ac172a4c1c88a74a4df0b8c55051b18e5633b22e3c5b90b8e1d4a747c75b1821032eaf480ca97cb0b8c85040cb97ca0d4c0b281752c7e032c1ba83712c72094c8bb40cbac7e0d4c0b2867317ca582c2b687af082a3a3c0658297236246ce107869c81970dec14b80cb2363483c8d8872b05c62a2a065c7af0ed21a7410685f50d2e56842e089132366591c06596490e561db49378bc722de0884897563f82ea0d4c0b2867317ca582c3d784150ed2461cb1f837527d259163109206ac7f1da45f287af082a582c8c3835302ca19cc74791b12c7e032cb23563f8ed210543d791870e465932b1cc72b15160b9431080651cf230028c3d63f2c712f96af48be48573043c5a442b785720adc2824be58af6582c1a9841502ca19cc747964b2c8a2f94a9b837104a645ca5f2c35302ca19cc74784152c16592cb2291d30ed2432c1b391e905ca2f9494a86210c7e481a5f2c72304fe2f948c356458f5e15ecb2286970cb21a74ad9817506e20842ad9c57b051256cab25ce8f06a60594339857b2c1615b420a93170e461d44b2591b12c9a1de4b23564fa36245ccb2782db049a2e32b27c24d14695936339856d2c924f648f45649866259240b18c52ac9715ec25987af0d3a1a5c01586570caa157c0ae816b27b25926b24892b0f761e74629564981664f5454d51b3a28a46cc36491ac9d1f582c3d787690fd12f9617e8a5517ca0194747564785c60b6452256458be217cc26a563f8b76171c34b5633849a4202b16c72b1525582e1a986bf000657a60c78174aaff2dbc80050d78b0e435a001d58100060594594957f01c204245908b350fba121473387231b362ad2abfc0e1021258fc590416580060384ac081652afe58b4b19960b02122a9c54984852bd2590e3918e66ac17000c0b2957f01c258b4b05564188d6559ab19c0e12c5a58cab1fc4851a7558b608b921505b64cacaac557f9536560400181652afe045c3ad80e105b658fcb168cfeac7f059400180e105b6045c629949924565562abfca9b022e1d6c07082db291e0424aac8b4d905a02cc72e8bc682cb2d34abf8a4b00062d34abf81652c7e2cfc55342c5858a1dcab1fc0e12c67121469d81091525586645b88c4ac2b07e41904b4d95365604001961902d6043c28d80e102125854b198c0b180257a43d385690e460a14263831f11662e3419880b3169958ce59f8cfeac2b000c08480e105c65852b16d37b0e4657a2b0bc10f2c5a2bfab0ad36519cd4f66b0b8c528007000c594961500065604b198a9b27b233fcaf487232c7d587e2bd95b3a52a56ca9ecc1170a361d6c03293d91d1e2cec65487232c3d58fe9118bd5123258ee0598e5cac7317c43a9563786862f52130c2db0eb6230c435922305461c8c1308292ac6758cc54d563587821192b19cc53022e58bea4c962daaee20f2b13c367215558560019615165158962bd855eac2b000cb0a8a9aac4712041d89406ac43028c5ea561580065852b0fd29519cd5856b0a9619821e314c749882d01662bfcb0bc34117a958560658c0cac1f15ec26a55fda7b2328a001c0032c1e57f450c561381421f32b07d5fd0a2658362b284850b2223540599602ac17144c2b2859311aa02cc72e94991451580e72e8a3aabfb4854afdc8d926520194727540586822bfa650c0671941049e12b837a8007049c50c9581024e57f4001857b082a2b5c17295fb280957f600192952bf71c8c289921511b2230c9949602824f049cac055ef8b22578e46a80b3025556f633f85d08b07028c5c941278b06049aac1c1e7019d160e06581658a2615942c988d5016655fc095ca5b2b060d0451d411f82ce047a093c0030af62dcc2b28a4b17d612144788b928007049c5908003024e2c140b28a18824f000c0958565180e032c651847d024d04ae00185830006578cade8485025556f6af185130aca164c46c93292b7a1f74af6806114ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4be2aa1c10928dd49ae0b585750b1249ac3fb546f8aea05ea454c3b128dd1cb639688a905c2508a454c72d05c2043c9eb8255021e1cb417088a92a864e74b11d41d17b1550e39682e1021e4c3ca0e93a580ce2eca4bac497077214944ba942c8e5b1cb461149ad8be617a41fb49a98a36230c9948775026a186c02d942c9193121c9d2472d85c6058c454810f0a3615d4a2c96231906121c2b4872d080a0294a03818109c220ec41e883f1142230c99488ad0eea1dccaac954309821b04214472d990626b44d48621090e043c28d8e930d46094c03290c7105a20cc3968727045619ac05989070eb2232457f86db11fa0d0435653a587224e92b11d6232ceb4e74645562382c6043c20a8c8b0fb63c8c6418c6b2c460e4424090bb0b3647bab11d39d0fb631ac2d09623093631f2454d67511525a1e1709685821e50745ee5675acea22a2863ce930c42431ab41c87f06c15a0603380a50762522479a47778eee3bec79a567f867a2e8a162c673058959d617094cb2847043ca0e8ba289bb161c20280a508de501c0c084dd1b9f230441d48a99846043c0b18e93105a02cc9ea8341175d0b162b6810f0a36029445484e1058a1dcc29f9423123122a605284050ada501c224853f1b9e22a2b39c79d184549ae935815a808b01140af81610ffb1ff441380e6abc31d6c16a8772a5af291416a92cf14a924b608b892c815302a454d486b85c2230c994886b1caa3cd40e982a681534b5c05487af2cee0b8408780032cea59cc17d95e101c255644169329069202cc434887f124a4f541ae815f065a21d4431967f0eb60a8c6879222acff50745c652d781521604b3b82e1021e146c001967f02d644e4198819325ae02ccb108186acff59dc0019672848b09141288bceace7307c170810f069a19b49eb82432ce62f523a8c1090ea102862a480a0a7fb1cac9fe567d85c2529e087941c9c0b0a5c2f88e04815359dc0018193294e3b8405454a7acee0b84087967d0cdb50745cd40a999fe15b4b3882e1021e146c5ea89e913ca33fc67382450e564d9407180e526de0d8429f816110f621f443f80b324864b24461818709861eec3b987710152176433694a6acfb043ca6593d7048a2f4a3fbc3230fee0c82b3dc55b02f559e60c98ee08ea31d44949567780063222112c33b105a4ca4059886910fe061c153822506c159d619e833b17195076124941cace7064c1249084ace30cf45ea566f88da02aca25566daa2a20f2b35c46d01560624a35944aacd31aecb27966782d2157ab32c7232529598e45688b8983f307c19e83371735307e60f83411751597617094ca96df16dc5b756478b7a171431b492f82d2155c08e922724ca24bc0784db78b8a0e2c2e4838d1b6d22d603484810c4a22d2b1bc4650dda117a986d6371819000eac48002a35f047416544178b0e058c3ce8416a137082c34e40cb808e02b2001c003235e032c9869647000646bc065909b154d595e0348f7aa1374c3484d96478d7e063c9a785250fbe591a84dd30d0aea063c84d95070d7e591e3b490b98c7e1884864509bac8e4c342ba818f06e642e429285a30c420b8c032909b07ea3c02b23d30d0aea063c85c85250b46094c31080652cae422285cc6bf082a1da431f94ed19e642e465a549f8076527a85cc61f072242e2986c18f261a591c9a787df0a4a105479180772c1629d40348f7cac8f15d40c78a9f15221f9ca4195110b4e29cc5438467080a02941d88449115658ce44b88faa61b063c986934f0fbe1494985541580ca3c3298fc0671e194c360c78d050fce520c985c065226f01dc7864f239e460e92557c18f0fbe0e02065c0cb153524c60b585810f4e38fc1ba8367155e4c7a065c0cb06a6059431082cf00ca0b94a8b822a81972a6c171810f282a46bca9580cb17aa2cfc6069647068620f4994930d04c1032e89b80cb06ee0dac98540cba26e032c498513795360b8cb2e963306a60594606966117aa0d0c8a2836f226d5976a0a8b3f05c60d4c0b2965d228a59861268bd4acbb58cc1a9816506de5972b2fc065045559769ec8bd5049a44dab19c35302ca0b8cb198bd4a82b000c67f40db81b60a428d7d1af0e463ac4a0a45bb8b7216ec3d65415800659548d787230af650541ba8cff0f9a1574b2dc1092cb315ec0bd565787ea3bfaa0ac415235e1c8c98bc57b02124c5a8d7d651235d06e60db81b900aa1852991c1090a3a4c8ca0a8d4cacab04240ba565387d224dc1d45651821257a28d7c109235d46a636291a8ac9f0244103564b833a0684108564797aa39746064275834609d4195536998a60cfc60651af800646bc1a981650d7e1da467f874f2882188431f920b06ea05d28d7c57b000610548d78cfea6174f648cc526f8c3e47ea8d7c74f262d24c69ec909881970db48504003819624c4937800326d142760328f0a8007000c98596470ce61cac8d7818f21394c2e001930b2c8f0b943958a930e56301cb22c0650c4239e2985c0030d7e10543d7869d0e5659141218a93235e19cc24386212615591639591af04a6121c988536992621cac9378ce6a36b547c2f9855f0f561a5a863c6dd120e20ca6b5c0b9030124c6065926f1ad624c284fc575211f063caab4d6b9ad6431c0c78003219e0dcc129908e9ad7000c8638575031e0384aab818f0ce6427c8d78d6b0f3a) (ReplayFast.packedGroup 6 0x503465b569789e6157a448c5170c3e0ec42588890ad2b18843128c92a7130b849c452cf85aa4b3ab49c255014a387229dc2490a755a4624985a2ad1f14a42d1568d8916564ab40cbbb2cef05acb36c57f02f15886347843eaa3b159c2c954b58ace528e289951c915f0cf419d8b90889b1b6c457844ca8c7029428b875b0676045c29b8186a81b043cb405395a72a249245ec88311794eee26d94628cf719ec0f9538b8b1a000a9c3c33d26ad2a0e23f8a82a3430b541708a48a33f0b7c8cec24f06c1466e235940ca0c3144c16a94fc815303f40c68174800702a40018f1d831a372275ec6dd1042243260fc3910e4d2a0e2b483910c3e2a0a4d6c405135927a62ba818d1f1127969c588bc8d5b19ac9dd88fd0d591c9e2868569098512f625e84db27ad12f619b9690800759dca5a8c530006303416a938680073c740548415023a000c17394a280073c746548517090252d46298003183e59dc054841519ce15a41c88ebd2c421c8c39380fb05ce0a5c94e82df13ca27a4b369061233633e437f86f90dda46748cf84bd234158860b18517098622cc05996210309528e07e94a2a96b59dcb47967701525a3416f8f1d195205acb3b80a9296a58b467354b58a2e15a41c884c32486246c3b984e5296958b62bd80fd02f553467e88f49016e40aa78ed6772c5a3c7416f8c53181a4e1e08b824f27ad3c76054852d270e1c8c78e811d13d6279c673872b19fe03ec1738581249a01bc0369296a70f58b4b3b94d118a633fc2b682df270d5346001962d183e59dc0548c5329a2143412782df2d234f5c2728898ac5b59dcb16968f981a0b5408b94b4ad1b1c8c9b5c0fb26d558b6054811d02d627ac4f380fb01be0b9c135924d16fa01bc036801d03f20c8c2a4817aa7ef1d949fb54d1a60e339aa5ad41d17a93b3e3f98ecea94715ec29191a3126f24dc0ab53cf84a2188416f93cea73b17cc1d2536d8b022dca541c517150549ae9249358946315b49784a1d81fa1cb608e82e702ad02a6001872d015121f60518a308e5b1cb411594a30aea08ac43e872d24d64db49ce8a4d0f4e2de450e536da96a0b7c550825526da028c51d54b5a73a29d2935c72d045649aca51c2df294549aeb1684810a2e52d443e822b0fb649ac24d8a5b26421c8ca68526b8fb615d475a926b2d1953461e28a930ad25342b46c3c5082a294c1c88f2323dd58b6396822b2c5a0b7c550966d84aa187c9e7562d8e5a0cdc17d83c5296a21f411584150fb63c8cb16834d23b958b61e2960a946302945185623880a02944d654a39542528c51d54b5a8b221f2935c7a716f249aa9b6c163066e4db40c25275a4ea0612a1fca49022e507451c53b98a4a125c2d05275814628e243ec87d04562a9a541c4c31172490c92f891b277121f611592752c5a49d4396822b0aea21f4a1f8a82a8df18843b84a839506296c5498a89154205ac052867328a24acca5a543f90fa51bc29285750ed2125c3f585a0913322643b9487d8e5a51bc11584a310fa0b7cb368a5b15120294237816b016215d48269031051605ea43ed46f24ea1cb4115945105be15b42928a930a1a50fc1b0887d10fe490c46184c32c461dc2a1fc24914752a0e19b84dd15060954a1f5387864a0cdc978938706b95a2619084138cc6104a215c46f085559d612480ccacdb137454456638802157ab11c38f0c36354aa37c22b24ea51bc53a5543813e1fd2a68ca931512582c4649663098551beb16856d1c762a4cb0584c31172137e92f88fa89bb0294202856d0b0e058c19b879d030a137441d84df118149d6396822b24ea4be452d5451867a28ea93ad4cd1475431e1c78dfa935b11bc22448c989021014a68472d94d208ae115872d021e15d44d687a71192121c12a968d0e461f4433390c6919323244d6939d04560b8482bc10f2c4526b611582e1021e1cb4a0e92f920ae26b45ee50578e5a08ac97c82e1021e507428d905701c235d441792432a522f3282bc72d1ffb05aca374ecb982e1cac6034915871624524d4c16b256d232611582e10e5a05ac08789a9283a550c5d988c9179926a611582e1021e507439689a90f4e15d476582e11e6b043ca0e8b409d972f645bcc7db2a8126a611582e10e5a05ac087941d2a862f74170810f283a26a44d6c72b179926a62b6851b135220bc9218bb326ce2f324d4d3a51e6908ae171822a858b415c825859f1ff908aeb4496751d961cb42ba8c83058a5a3439192370cce08ac63e80a5175e228e243824d28a108ae2ba8c83058a5a3439192370cce121c2b48525021e146c20a83b9092e26b44ba861b2cda49d44d4822b276a20f44518b78acdb05ac087913906622ebc0bd80a301c259b40c3568d821e1a8e28d86a2858b121c35f85250ed21fac64785a10e560b12b44d6750d7e3b2c29285750ed2510475887eb0e46168423382c5892e323c1628c7caceb0b8c765872d2d1259d4641816b0aea323cb45d2b326c95a2697c872caa432fd4a50ce5d175d4be60b59542a56f04240bd50f183f20852765c72d02d6550c2ba8ecb16e603846418c6b00ce43c2765c2e30e5a05ac2ba8ecb256703840bd4ecb9d961cb40b59543021e320c2b492b318ca4be495b52b38ad2043c28d92b32a414be63ed94a09d971cb40b59543191e320c635872b0ada146c1c88ecb0986138445c925f0902)) (q (ReplayFast.packedGroup 6 0x5abe2048495087d55a641f80b3115a2354ab48448ac77162cace9348abdf2ef4ac5d63b11a925ce2c087a70f9e1a3496d8b688d0b5adc3d2855912e6119c242848b196e27344e58c992b3a53049e68b690d0a537cac5871092e757bc0518973147557be0b185132d5e2a042b295eead5f144c08796af03015ade2c092db0f9e1a34b5b848516d15adeb5b80a32d7204ac96d8973821e2ef42b28972ad734b6c28980b311aa16442b28bbcad6f058cb5b8181021e04aab5bd2db0a265abe05988d50b224e842b296aead6b156421f849f2d6715742ac94af02f55ac628981632d5a029423c8a81021e060405988d527425abe9a88cbcad5b11e42b2859111aa02cc453949cacc70e8cb3156ab892a1024ace858b077251549a48687073e48d29a4c5d108024d22b54c5350b21527620280a529395a962bf96a4ad4f15fc23384790916338c65a84092d4b0e7421d4969814625a2b51c57f0986131c1c780e12d4359ec21d535182124d442ae96589977165c2418a7f1976158caa54c0f8c42303a888cf7f21de071488856878c3e3842a67d4cf098d5a161df8504ad03549c31c560785ce03ec0a855938c361b52aacc621277954962f992bcaa2b05ac68d54ebac0e2fd2a74c05b07a94ff619d93fca95f11046a2c0391a8951fe44093092b2523fe47f835ea8fb12242cb5463a6064ebc29a94f891eb0cb439a88f4a87f0cdcb3f5415a5da2bfa06fc0f301bd4ff619e8b92a7f7561436d53db866e30ba9d9c0e126054e2e0d4821086b30d541ac9082a70b37bc851536f8346068418d52f5867a4bd2930c3cf24c24d32998c3b108d20f4292ec1170686497290dc1170686486c0d893b2889b1a94226530b82fa0a2c26752d7867e3102967c57f0ab64fec92452759c5600728d0c55b02f13e26087922d03011ede02987b69da3174465cc74128b531062b39330985b159ca924bc78a1a53a25e1c72b15051a7e2b6947e854f143439593da82db043c08b8a4881bf05b406f404180821a7c0b182a7182e0b54435c24f10511ddea57843a854f0a9c02093712d0e2a9a34fc2a700821a7c16a886b23421ddc5f4486b8d3e0b84153804126e22a9a414c33b022e4dba34fc2a710521a7c3bb85290b1a01045f485750006168c61c8467093a124c616946318811a7e34f858d0082000ca1f8041021e5074b40469f80822fa452c85750d3e20f4910886782ba05e2414c2a700824dc4b428aa6854f010467f804106a61da415387ed182e0cec1a790b4854f0d4c3b482a705ce1fb416f90a0901f0d3485a4725a4e2033a336c0a517850a9e02082a7154e0b840878ee129ba33ca153c0412caa05d433680e10a2601043928163066e4c0c153472594b2312ca7593ae8cdb0b8452c8a9102c60cdc90f88d5016649d2153ca9104cf158c47f919c80833724020419b8a265474470888311b2230c46a88690eb60b540cd42258afe3e220cdc33b022e0a9c3ba81cd06c1021e9678266808b092406740418336021c3368041044a29140228ee11515089608782e11dc2000c392875b101e03849b29559044a2f1a407c0031dc254dc2bf93fd19711c967708c0117f24d942bf938a808319b40cd80411496011439240418a26547446c932911aa21a4059866d0336021c1a9876905c24ebc07080410fda428477095371d96433c13f834f26ed0106289810f26520b8409a93af0b0e1d6c19d9427008119b60cd8087101e19b496b480f901e20a41338a3c9053144ca8e88d501660114910947d02ba15ec768480f8a26043ca8e88d905c2532ca0e8b850d3f043c3ad833b10d5066e04383530ed2203c170810f0a36066ca8e88d9265204d402d87ed2829066e0cd866d85c2532c08780870cd9066e17094cb0a36043c14c826b2616547446c88c326524ebc09a80230336428484a80d51052219c34f80ed0e56433c3b8828903be41c2985c2e1010e3b840b5800319ce330c9b28c4581c2524a407c80f0532021c62285132a3a2384441826714524abe19e824905be0d82133c5132a3a238444188d72592235443780b30ace058c19b832504cd311652a94cd1469203e14c808705f609ac0cd90951536144c2b3951d11ae490c3928e59188a00b4407419b810e0d4c3b487ec8083066c0204919aaf2547245fc0e12a291c967708a928cf7040c0ba40879b92021a133c79d25e2382c963830f030a0d7c18687bf0e4a19240898085043e19ec13348bb91060d7a420c5710942168a022c72b0ad6143425885870eb60b5419d81172bc24e14a478919070600b40598869117e48840c3819b0089203e06a8263101e039a3fec2e7255d1dde2ba8f88872707e4191408790824f8c98584a11f0a38ecb50808705c2043ca658c4d185e1cac3bb40879c7625344a58a9314ea296c2b5872b02c60cdc978892b126602cc70588bb258e06140438c450986044c08a83930ff95a8642085712aad1dde170806b0c4a1dda985c8410ae24f8c1a987690fd6169c249930b151202940589000a8fb290c9678a52a81b179c908538b81c254da70ec0a504aa058c19b83251c3921061a9876927162a0417094cb187621043f5940d197a4d9407085752a6d50367c284670936128ca064841aade428465e872b219e15d40b5947c830721040c1569f8a265472b4ec56b18895a6e1ce8d9cad33485c682540d9932) (q (ReplayFast.packedGroup 6 0x52fe2bf8c4d02c60cdcad196af19a551f607d936c932b1354a508779132a144c93a88d9118623540598cbb297e5b54a3e966385be51baad8d21f0b2e123c675499589aa52843bc8b4b132a1c8c9b5851324ea2354059947d2da926564ca84d50a2649d446c88971186122c9a049958a2613543bc94a124ea2654289927511c2220c65d82df28fa317c127833706c151f6043872b189949d6a8e921f19e526565a5877929421354470888311ae490c8cf82e701f6047c08e8513066e32ec6268999185e26549ba849f249a0e3c036806f24e926a607d8b7289ab52843bc84d5260e144c4d495b12a3a51f468255b1a6ba1c8c6ce838f11b256c468280872d8e3162ad8c489297952fe62c80871a0926a6b4d857f196a021c4d48c2e89ab52849838513297e547426a54bf8ef2528407e969b26ba36741c48b4b2b6217dc2bf96c7297e598c20484952b3a10fc33e82e70e8256ac2e854bf91b203f428984710c4a52fab31cc43010e338aad8ccb5010e399c6174c658916123c63246d58c3e1b52abcd6d302f51de628995790ef20594b3195b0a97f225c4618523297d598e46a80b32b8f25a45d755b1a94203ec2bf816516e6308aad5c1a32b5555e65a594a105ce047407d811f0afe05940bd81692af231ac037924cab1b01b4926557998d626ac4d7924d00da007299ac40908c12fce34a87d096972d2c08b851317e64cd2a9ec25106c154a62478596a9430594a48c58d03254e0621e843f099a52423a7c74f279135d60878d74a6eb158c26152db897212dc13c4b4b969605942c6819325b64c1c6038beb243e235405996daa66b4cd45a581650b1a064c9838c83243e235405994a0a66b05945fa4b4b8b1a05940c980fb0a264cd496d8b4b182e045c5f9c2d5067624048ce4b4b97e630845a5949902fa02cc63488d50ef14cd60b292db266a066c0438beaa66b144ca8e88d501664cd4a4c8c22a66b144ca8e88d501662f7c4b48b86a5b705942c69235832632ee0b580fb29252d2e5f98c81169630823bcc48b0b2d1a1624f870a885b1d3c07541658b1a062c1a9842d0d7e059428986850ef21f7454092db2d6e1e9c5448a5b2b6228ea3bcc6850b1a062c1a9842d0d7e05943bc8a80923312cc2c58409092a5674b3147798a261a140c58aa72a3a235c921856712321de24b9c58b270124660c58cbb1ccd1de628995e32a391a162c6818b06a610b435f81650ef21f7448c89730fba30ecb58868492331de42c0842d0fba1a2c07596b525b51a1e2c58409092a567491a86870cfa4d223bcc10f0b1a062c1a9842d0d7e059428987791232333a3bcc10f0a262464289957909ab487c2cb96a719e510b60c5842d154216340c58353085a059426a8cc91822558c16d8caf1f0233b490f88d5016639745ec44d5885a1354289951d11ae490c46a80b30ed216343d787e90ace2f644b48c592b8e1de226ac42d09aa3412765c40909225a9245fc48b00ce4cd226ac58d03160d4c21681651992043c59f8c5902c65ae466e84d519da158c90f88d50166060404d923f195e122ca9e47c18a26187ca3e848911b222fc97e442d8316144c3b4858d2d9a10b43e087af0ace54743f488d511ae02cc9218ca10ef232ee070810926ea2a4a3e0c7692d9a062c21687c10a26123c2cb88d501663286b018a4a8f8316341a28b3f04d60b943f4831b05861de41bd848f251e038408482912c862a42216d6cd194210b4b6485132a3a23644618ecb0f8110b621681092d9a05acb2c442d99763284b668513085a485c46b88d92486230c9118c1717fa301ca9480e126d910b665d8ca1021e5b340b585130e46123c90b88d511ae236446d80b311424ca44838ca70b021e9c4989321246e0dbc33383212b1a0a5c07093af025e0b6c3b686dd049a02f406181810a6a14f42168b8899773284b66857f197626a4289951d11b2230c0b58ecb24465b2c6034ecb8a2654743d7872b11aa02cc7658e5d179932eeb6696c71975399e0b594929977123c65096cd0a26165c46c88c31976488c0b58c07188a399a65dc5130b2e3284b668ca70f4e5b3a653c8d50166305c72e8bdc99435b340b5818b0a261da42c68345167e53d41358b4705ca1fa418f831b05864e0c3bc837b0f3215643d4928f01c2042414887230ea617c42fb85eb088232842b3951d11ae490c96493750f7619cc65e4ca1821e163465d88d9265204bc02d83fd194e399c650469f871e1a7ab6ecbbd12d230eab6ad6d518bd5b6e4b48b92adb325a45d956cdad9a123c0c585132bc6165aafac10f2be95b5ea4996d38afe5b4a9e4c57f0d2a4f24a4956d592d22f7226ac74f09a95b4e2ad8440ad9f1c8c2bf818b06a65b3a26ac57f0212135417282970afe5b4c2ae9492ada71f4434a9282ada32f344b48c4c80b313fc02c56cf8fa21a5403056cd821e55e490b56cb8a26547446b92430ace31149ba5497814a525ab64c57b13515b1e2bf89a8aae30b8cab8411f81ea047a98bc2e5262d50ce0339432ad8b028c3529496a287450c09756c381463802b60c57f0d2608642fd8440aba30424ae852cfa59e05eab5fc72b0edd25a60b18968ad7b102424894c0ad77061c0518b84ad6710242c086950f9e03ac21f84912d655ae60528479021e144cb568181199202ccab488d507624e846578ced0e9e133ab5bc5810d16) (ReplayFast.packedGroup 6 0x32ac90b8a70874716340c983a30d161f7421643a384ce0e8c95b8cef1da22354aa58c44a56f099c31783a328da33847658ed111aa3114b46921719553b46133862f1da10e8e3178267074633bc76888d5243e552c5474ed18166317433ec96917b50e8e133862f29423b2cb1f858d03260e8c2bf855d256d0e8e1d184b308121254ace857f12e605c421d843f071219f417295ab1da158fe62e963f01662354b468cb2ac7f526460a54a18c5e099c670946d88f2528446a80b318ba02940b18181021e2a925e0c0a501462f02a35c695087d1a1e20487a71a361a2c24a946d0d0e1f442fb963a8a67029423c96cd0b2e14d429984d7030a51acb1f56d98116211a668c0fd2665326e64d969b19a122ee45d88e0adab1a3c22056d191aa02ccb67cb4f1cba2d0264dd68d19355b3623c859528162352317ccbb0c5d5b2e347849f087d55a690f88d508f2502a48ec479014a144447283b111aa55a4453891cad8f239423c8c9cad8b188c70856b984ce2a92b59c0690c463e2ab58ce5d25da16526a1c7d91a855aae995812e8897229c05980ab030214f42255697871a0e24220427584ee09d27cdcf9b0186408aaa4c7a72a9156c616883608c5f56c43175635a6125472a7ec51505a653f2ad8c58d06a6064a5adc82d265202cc46c8b5aab170efc22f555dab164e82950c38f26e94876204963499df159c2b18cee93af01944eb5143891e536a740d30925422d6eaa5853527a918be31787a70afe099c2c68193167e55245ad8c15154a340cb4b955c9943148498c49d58c6a0fea4dcc515185918be3178ca10b1a064c1a2816b04d60c7c2aa82e527060b0c7408b4704ce26e446a88e10166229c41089d5154a1d84282812114762a84051848f049a5b1406781bb151201a430996bd14e9275646c9329021e14544ea4cdf80d64872031c06301ca04ba650c62f04ce26e446a80b31942145408782670c5e26e446c932913ab01944ea4a4197b2397460849b9a43e290462284d31372123c5464c45a942123c54e4a418a2a485ca8e95b109a634024ebc2d7026927560b58c45025d246608788d92652235405991428c5f246431749438a2a043c46c932911aa02cc0329142923316340c98345168e0b9413582c302d60c7c3d587a913aa099c4a1891893ab0b943f18761267a1e543a48e9a9287099c7338aa501c22364994810f0a2a0194097462f84ce16340c9816b0afe290490f89190fc60bcc26989b908ce11e4669840928da2e2c31789d729d2250a4dcd21f0b2e165428a85671521246690f816b0afe528423384790916337c2048b8b12322754a3289b892335aac48c8c9e948316340c9816b0afe099c46a96b10fc60bcc2698a41081212545c5946d0c5e004400b800b015a510c3bb546d8f561abca464b8b802600641c580ad08bd18beace963b25ee18bc3c74a418b1a064c0588a4108f22ffc0598e5d178929063f188a70166290408b8e5d178a0294a36904f093e2eca520ca410662524412b8060948302cca058b8b2bce2902a05c8a7016602940c3818509c6502ab58d69718295a9e0878186ad2f02cca78ce5d17b5337e66f8a8529d31454a8e54a18b2e165428a8567154552463f182f306f552362c58409092a5a5ca09543f891e4b8c2cb4631a83a2ef226ac50105950f3e30f94e884cf5a9c31880870b0213542899491294203ec983811d05ce56ac1e7924d00da01bc13385650b262384441919f066e266494b4267a9ce30ec65e816304cd0f3e9838513291a15942c988d511c202cc44194f1287e5ac40b192c7030a138cb6c8391079d5ac628985650b26236444b88fb185d53c628985650b26235405996d0a91b32f490f88d501665b721e7d21f11b2225c46b92430916144c9ba83d1079e02f4a4647278e4e53c421454e7866e30eaa48d6a70c62021c26a816529ce5242ac1c60f0ecd539ea738513260e560cb585675814659d2b58ccbd243e2ff447088830676467aa5fc4c122b118c6b53816509aa31dc2b285130b2652fc46a462b8c6218aab53c08728fa5282ae3c0b71eed021e0b280870b1a58424f8c4f10599021e26a81650b1a064c4f880872b8e2f72b09c5650b262354059896918bd571e19e8513199e560e2b2942b8b264f5e4708883233d4abe2b2942b12d1021e4f893d70a2654744708883255e021c5d153d793e24f5c289951d11c2220caf98331233d4f5e4f885132a3a2384441819b255e2e4a4f8c51313e2238441088d911864f5c46a5521848e033a9ebc0b327ae52fe05995c718454f5ea90851326d657cc391833118ee2ebc24280a3030e13949dd876f048e560a133c2df04cd18ae31585d08d3f1c8c34f4b4b85aa0cec1b049f1aa3a164c2b28c74932b046c0ab47c185c21f02415c40d0125208e34a82168ef3043c17093d689ab265426a94a10ef205943b4858d28fa2d2c3f880fb0afe105428994bf287e208c3919612880f101c42e81f29047487c46c88c311ae490c46a80b30ac6049428984c726ea0e0c01696a702c64b1c0c284e5022a044c04e876f01ce1764411882b0fea223c4f8861f072d5a9e90f88d91186598c62c54bf989a058c19b95a319a65acc5ba4b4b932a1a2c5a594a105ce03eca5f872327920a5c94196d6a97f144c3bc8995294203eca3e84d50d1652fc90f88d724864dd4b52c38f2dad)))) (q (q (ReplayFast.packedGroup 6 0x4f32923c11b00da491a098c11105b604c29c2c49f1a89382e3a485e90f1d37be23595671c1623521acd3851bde0d6484b45ad896a12dc2a985550b5929ae032806914d536ce2f683aa8b5314a42d443df8e060f7c31f4db19b6636c42825573823a14b49fb55438c9607d2940d281242152e61f794b8aa4702ec7d1551fa122400405c8fb0aa23003c0038070a9a71b14adf51eb8d8656fa1f8c78b07e218fa859d1e32166167c8f554c585a6548aa5cc5ed0c79529629285a0a6a714649a9513780ce44daa50c7e72a213c1e20a84bb072253b478354978fb65442a36c10502f54ac69588c4482a30554a628150a8d342d4aba9094a8cf07140eb90fea8c30eec1fe545f8a56149c256440f881e11925d5c24f04a62eaa906c6c90d9e4832489cb6f1225512e2899572a4a706e492940cdaaf60332a1ad43522de1b1c8b454358d961b248fd54018afe102424a9620a7db052c03853d18116081a9d5c4db09c60f529d2c0690902007a094c51909c604a41ea53758a26165a3b9c51b05c21dca9a0c18b05d64de299cc527263b15d42d052fd8cb2195419052e988ba11841e080aca5bf1854a6952758b023b463d387ce81d350040744e0b8b0a1594a5c4e01ac162a02669c48d1c01334624294a51cb9326e2ba818f0b49319615681b698c700842ea842507960e5a621cc6518c6123464242f785ee14bc08e831d25d21d849e0933d050a58ac1644bf3ac7a0562093c7dd024d19260b183370309018e324806303165a3490f8c6b2d36320a299c11d0ec214ca324c8d5016619244b4806303162eba324c62f00c6062c61144078afe2fca04ec09d243e3b44031840708f2192464d8cd119a5192690f84790ace5b1cb4d8cd2813b101c768806308f21924621833711aa235c964809c988718bc2038479188519260c58c7c8a670bbc913442d866e4352203c0631da214cc20393a119a63344b4d8ce3085a3272203c62f00c6062c29992751da2235446b92c925be31f404ec0b302c6061404e8969082a2db42038ce301f61d1c9e4440782c621bc2b3879d064a382c3df830f0c92101a96fc62f0a66310a95bc52f0fa549d6621833718f914ce031818b1da249d49d092b70a660cdc2698c82a56f49d49d08ed10c5e134c62652ad830e061426d96a8a4eb018c0c588d50166502c93a8969066e2eba93ac62f00c6062c46a927528154a8645380b3292d49d6b3f8c229f03093c5b84f478ace1652768c0630c5e099c62e8f4708f23b427a3c26719c13b46133818b1da23d1c7c050d788f24356a058f8191aa14ca7a3d40b1da30cdc6464ecb824a018a74ec011002e02b26f8d31d15fd3376236944a88b3156c22c4cdb8a124dd2655c4312a3d31162858e9c984f14b486a4b3b8cc6593a526c2db27a127f628c933893f7145c97e49438a2e4d0248cc50b2869245e2c09468912b1604a2f480585b63e0229bc4750a6d1d162868b3a8ccb142c44a45b38a1e4fb2267c199122d112e2b68df0885b159c47243a381462e7a1c3c62d0f19018e31783a300c6134c54995e3243d0396205866480c70e8c216844b00c6058c08784d301ca485c46a80b30302029404d923f12d22f12072cced243e235405981810136029491f8cdc81c71d1426740638c5e018c53a95e32d19018e216858d03260e8c22589430afe043c28a859711aa2364059932912d2018c3ec93a52559018e1d1842d0896250c2698a4d02c6043c28a859711aa02cc0c0809f013a238441088d92652105448c812f01ca32d44fe89fb19e6018c0718cda81cb0e8c216844b1286134c52685150b2e159c08788d9265204bc0b188d50166060404e80a512d223844108415179a12c407290d7070e3b2c2d98805103232aa528c7b51e8d293628a89430b2e2354059896917b1250e247848b195d24664b493a48feb1484613444b885a18bc2bf87f514b6316490b844b188648fc04d894288972354087844b17451fd6216862f0afe294452688d911c24ca44108c4514b6265c4c98c4d18b230bc087851500ce018c09780e31232027404f87f5102210546554ecb8a2a043c470882111b24ca42bf8415025e246407180e5013a027c66dc7f5102232ae129809901a130a604e9542984f1f643a2933c94a3123c2458c28885b0e8c21688d5243e29446138cab0a2a2a4a655d21f0b2e11e493a96b719a5294621688d52d1a487c1d184d3194510b61d1858d032618bc0598c45085a25a4a4c8a5129e62e4a528ca51243e5a346514a51a93225a40b187e311b2225c095810f0a2a29440c08409092a026c22f8bb3172613b427f83af0916019c17694670f2929464b48163021e57740c0442d988a0e8c317842d0c6a14ac528923f1aa654041d0963894a3294490f8a53187a1454ae14a51893e16340c987e31956294405284790162413a655c0b3021e32ac72e8ba29957145446c932911ae490c65582cf275532ae29586350fc64b7c3c784ff0ec21c8c1fb92a117c510b63178a5b0c5e16340c983a3085a12543f18c2f0916019c03b8f86915313b4a30442d885a22a2622c4d30745309e290849f0c6a0e740be83fb07ee01347374a4dad1a165c28a8a4c9153229c0598a5b185e22a4621442d88f2122c61343a384ce0e8c76888d5243e33c21d1c26707463b4446a968d085a3b2c5528515242e165c23c8cda885b) (q (ReplayFast.packedGroup 6 0x2572399c1e1039e43fa2d7c1ad0fca26ba0d6c5af035a5a0c4a7928d13fd16be0d689652d06273c2d7832502c60cdc26e89412e665a4c4a345af835a25944e78d3f1c3a1f844fa41ad93d625944e79737035a058c19b858d071227fcacf85af2d7d06b63b48965035a045c2d7898a835b159c192879d066e058c963883b016621c496488d526260c3418787bf25e2487c2ca87150c9617742358733035a19dab9bd683129d5cd692f9330ae63128c6ca5683ae625a0ab99c5270fc24ceab98c96529970b74a65570b84aa27d2a82d50521915a0e4b2807901662354269968313d6487c4ee56bf93d62774301898aad070cdc4e7835305f60064009852713fe1f5c0579305014a0d2c820443987120e342bf84389b3f12846cf45af8b5e361aae6c5891b4d56f62899420aaff15542a78504a92f31f43528baea9130cdc62c53c58ae21682558c10f15614e6634495bc9dab15cc2d04e798ec21fc26dfc20910c12d2e05c903c955b1f645564ab38a16187cb5f489381723b52224c3b1072210149988893089128b60328069145923ae0cb860511d52ab617983809557443414f91d4913f044444f4a1b8eb62e021a4c349031e2ad41a49489031a286a44ac7db0942225250dcb5714362d3a554c36127324d4a50dca1b05a63cd250dc2d1022e507450d489f80ce1464169880bad0604d21a4cb8329120d245a78ab50a524f147138b57259a25c45c08b7f0eb60b5412a934d10162d2a1a4cb832912289c4b883c5259a15cc28c80672afe2acc55481111c9e39e43ad834915561f6ca4b8dbf1b76227c556557fae1657342b99497016255faae6c971259a5732b85d2cd12e21f6cae6cb81169e289c3348b7ea9132e0ca44858d168257345ab8e27031e289c55a8971167e000c5aa8b6902c60d04a85818916fd5736a4494c3956a14e65a085392cfa289a29cc58d00062da41a98b41281e063469f84a10926092429c8b6ca91355ec5c0548387fe0fec1d089148e7f1cfcb8553378b3e4542175c2eb29852fce29487e719350b1e13592eb058e1d945f9508d820632824b8cb5f266e14944b885752a0e3b342d18b6d16ae095435f85399682573412e853921194cdea418b7e92e32d7c55a93e316d216343f280031701227617289708a731a945bf45378a6e227429c8b48a5bf146499b4cd3814a11d41d8810f29124d4a0c4c10f0146334c0c44ab18a32019ca404aab95622acc30f8aaa96c32d8496f572f87ea12b2a7bc57d29ed131e2b584c68c531d7c3148794ae5b5cb489d91030382438ab96d72d21ba0724869572d8386075487d572b9e723c940e08f1299a749c46695729868a0df2668c56519a14996009801b02464992263c50b098d5c9e0b19302ae4b00e41d355398a2a275e08889d6a4bb4974a9c8e5cae474c541a85721893253022f5c5eb0ea6170c31e4f7b87223deab8fc48529b519962b486649f1301940b18f88ae3b4caca62489f8762227ab8cc6530dca1a6a044c0892e2f4ba4058571588be1af23c1c8cd0d5500b601687829a1f035468755b1806a5352935c4ff0f19433e8678c27a1921db485049cb878a01ca18bc0d5062d20e612795b0897b2da416f971918765c545878779150203ecb8e89cd2302272cb8b8ccf24d6309c64c93590aba595465e850d02c60cdc2c084bd10721c8c30f87d10d1a3322b8cd71d161e5c5c66793632e315c76587971904ce063466152f58d1a3b4292ad54d24aa4bd2a14d42923754eae9d59352810f1ebc04357178f5e5c5c6618087161d5c5eb8b8a810f5e0634b8e571785c25c5c587571d80822c3ab8dc58102f55c6654082e12e2f043c3184a4d82222932b8ac24917795c4e8d183a6a81f0634a0757118a4a125c46594c0a0d741cc83581c51dfd55063ee9540ae1f03f42918156a8ff51fc1b04de39c4a388414e8de2ae1b38a43da8e42ae171e8ca2d54218e565082650c74b19415c263ef85a6a893093c0674129a8920384096812f0eda04a26f0d2251bc15c1e29782f502ad5276237949cae0b549c31d40cd819a1652b81d54d24e259d20aac10d27760b3c0aa570187224cc2aa6c33d2a995bfe0c69358a52704249495683a6525a0ab21c4672c855bf60b18c40adf7517c22f53e78a564f9ab7cc4530d715bde2bf91a108815bd62f79680ade7554caab56f18346067c16156efadde434c0e99110addf06940ef9110addb099c00156eb8bd21a5ab74c577073a10e2b73d1d5224e08cc88653c7a78e164ab72d28f06f14f8631093e0adc7026494f81f2adc3490cb4e444d814e1132b6fc24d15713e8e7d180b71dfd4a2e9458098adb7046c4944b858e562b7a150c30b045e0a845c256cd823a0d1ab2fc62105c6597a1f5c6092a4e0fac1d585210c7d2d4631d86390ec22d42b63d19321d6070c886522d80ca143c9168afead6f53641cb5615803a222cb0a466589020e443324967876211d40528966ad5315f434a9236829f053c09f8504ad23051c0189638acff15c4b48533d83f200726b9c34505e64bac3b0826b168e4cf43ca874902d618346b9564f89061652b1ad635126554ee3f3953aaa171f9ca85563f8d1a1f546f0560b831a01029d1c7d70ae64e8a96cc76125b1578e02b81ba844b18bc112540f8a52503a043c0870081570e3ea93a2aaf7149c3eb9304aaeb1f343c787910c12) (ReplayFast.packedGroup 6 0x10e4770894488735a7c46c93290afe0594a9b80e10a2650843b485cd0b7a507c6168131059e261c9a5834506fa10e43f444718a261da44a480a508f225447fb9001137a127c3f4417f92762594055876702ca3b8405a85cd01561da42de875312ca1d9c0b289cf0032004c057896712ca56240098019015e02d42e680ab0ed216f43a9876702ca144c49d89cf071222740bf964111b24ca423889d91292262405295c509823fd2238c0ab2b1202d423b89650ece24ec2e687690b7a1d4c0b2889d08e2273a3b3c47712ca24fc0554477927627a44b280ab0b1a000c4b280ab0ed224ec2e685c5016a16f49788753031e15d444e87670b12499429285072a6e03844e78477128226c44a8c475291511de0c79676865302d44b280ab0ed2273c2e680190b7a004c1948477134e26849788753133e1cac00180af133a029482c87eb0942503c826895708ea266a23bc329016a24ec4b280ab08ee01040019235138924764d4819288ef02d44b280ab2c16259405582df129e043ca0e897e865302ac3b480b50b1a25944e780190026099c05780a50fda400205ac93b12ca02ac4e78019002602d423b891d12a226846d38267015e0ca24a8c7dd2a9225444b696ed1b82369a4a8c7dd0d1a49d2359c5730f4e2de223bc35308ee24ea05ac5c90b8a1acc05a893b139e369c6d78db8923b573449d40b5923a1ebc49d89eb0b1202d248ec96504ce02aa438c525193506b67fc89b282ff27244c28941284e270a055c965015626bc4fc87e502fd02ae0d6899913f205fc2c480ab1b0e273c2e480190b7a004c43886bf015e5734052847b13fe24744e686970ce6412482a859f1ff524764a7800d002615c448e849d138201cc0338ee70b3e3bda48ec389071a10ea438c5891b0e253c4fa973113820b7466940ab8156262a05acda713fd02ae4bf89cf01560cec1a980130b8a06fc00c80b5069e06c480a417f82fe27aa3ccc1e303ba3c420bfc95d13f2273c97f879913fe25942b38479139a25fc43890d50686262ca7989c10a2224740bf96ac90e311e44d7833d21a91e6697f8013003202bc2c681ad139e0e241c58871094a14ac31a83fd00b65a4c3cc895512a11e663ea83892b3e1e644aac7d51b26369a3ccc47913224e8446a88e12542208435080cf04861e644b548718712567c23c8d9510e202948218d8b1b4e263c4c88391131921c63d7838912aa2544438895307223aa46d352ff8b1a12a40098019015e273c2e485c50d665a4c23c8daf2095491629583fca45b019cb8050cd84920ce497f4df784ae52424fbd2ed1e8d257649d895d0c5e25924aed677127706b44cc4477ac3a369a102c065289106b60d6820513f110b639589d0840b10b40d689cf12ca257423b82050fce063c2de92f112ae38ec2e2801312760e040ba82870c7a0b940df89f6927715d43f3818f0b4e119c12b817501c225c4a45893a9bdf043c91649f7801a004c03988d28f331a34384420593d611dc4b2842d139e27dc3ee858104ce144c0b18dbb040a550494687991bde2732102d0ab02c60bec2e48019040a41f417f95a293ef25944ae89cf13fe5a7c46a8df7129d11de4fa89cf13ee25944ae894f08ee4dd446a8df781660ae24fbc9eb035a4bc42e685bd1bee1d4c4fb8fff93ba1cac4ff49d393a61cac4f74ff98e5626f26fbc42d0fbe10b40c781ad0aea541cb2390c91b3f27d430f89c093ef10b40c789cf0b9217143598daf2199259e0528ffe92bb56242164471931627ac4a789cd13ba1d6c16d846b0e5652d2216c42d12ce257423889af12ca27ac4fb818d13ea09543bc894e93ef4f8c4e3c003097925be16a8360885b26bc4e78479085a25924b3c95d135e273c4b3851308f2165c4708883233e0cdc4b2496792ce11c44ab89ea92cf11c4acb89ea92af0e24006838b002614942519520927f000c4e244719382255c49f895d035a273c4b384712c8e12ac3f8926f13e9259e4ab89ea92bb06b44fc4957927e27d40d689f912ca26bc49f81ad2c8e273c4e0851712ae273c00c8013015e253c30f818d014a3fe24adc2550ef1255e03c883f103e043c0b1833708ea019c0528967261e520406786c913d924fe4d7896f127e273c1d881ad001a006c00c801312ae1f6c6fb895b2712491419289c91b3e25724adc9c713ee13744ad538992ca16340018041031a25026fbc57507120e346fb5245a71225924abc575071200341c680131a7e01cc4ab8df7894210ea4abc9571a7e253a4abc1ad139e37dc170924508d2255a922ccd312a9255e1d8838900ce49147be83911bf6255a6fbc3b1138e256c6cfc469248924fe4b789af035a26ec2c68953000626c46cf84a1137a503cb2e893e92df27044b796831bee273a4c3c3892c1e261a6fbc5112c8223544538df72d27029c4bf5683935e06b44bc84bd138d25e6946897888731c1437d8438ac1f0424b07496fad062714946896e9b9b15dc6e65683835a273c20a8469094a278400685c50b7a004c31e80750c4a01a47bf552180e20fe27c4c51b05c63e22a03c51f1bfd4c4e395899ea5e314746ff528d8afe0e241c696d4a48b058c08794069c3b029ca9049478d2a37922d7c509248906b64e785af035a253c4f5847909a627749d088d50166259415cc163057106b6ac481ad135d21c61c4800d0036006400989572b3e))) (q (ReplayFast.packedGroup 6 0x288252fca5f03b6346252fc1c31bbe58f430681dd1c2d28967378da293cb06f405b8d789133380c26fcd51018634621d6c6eb04bd09762ab85452565053e0d58290828b31bc63b40898162053c044943b06d605140c9963928590516058814f028a02241b5925b0a5a0eb46c9418d884a3a9a0a7c14f028a02c41b5818d04ba0d343f887ed02d61a1a12ec0b10812369c0a2836b0926097437d843e84bb0974a3587ea831b0dac0c6973304bd06361b5834d06d6064c2978c2d028a022464f82ef0f2606343d387ef0df625aa0c6c145075a0dac0b580b10812369c0a2948d04ba1fbc34a94af1ccd053e1b5834f028a36841b580b11b5e31a42cf859d031a372c97c8d8b0df61bbc3ed84df0ab20c54ace92e9002e10040a78b5729862e0226fc14502d6362c377826b1b4e3684a1d80b10b160dac12183310136361c68d87f708ba022c51282090aa6247c5b9850501c21d5415782910e46137c6468aa511325a9c5808b0b163a0b744f24899816621ec16e836089bf38ec26f82df1131137e52f8dd715de137c5754dd785c64dea52fca072dda297a6e5c14506d61f8412f4db98b6e16e435a4c69828a0dac0c98db90fda14bc17780fb023a369c6344db99b5e4db41b596109b6f10847564da7828a0dac2ba85810fde0dac2a585490a8e051405887050dde4ba40458da6993f0dac1a74c93a4e22ce245ac48b091e324a0a2c36b028a0d3a0a7c1ab042d05160a280b106d6053c24d825e8b6712ccb12414f916a0dac0c98145016211442c582af0286053c2a285b2916b0dac0a28db7032604741a6816b0162113c2c588b50abe13a464f4db7816205141b5854904be126c0c980fb0b6536be1b5834c9b43004c00c80ac997714246684c678a164d9a53ed3611e8d22d613588b48b670dac53e414586d60cc404d81451976064c2ba93390b4214942d98af314ce319c0878187107a4ca496f80e114fb2dcc1a645b386d605141a6834f14fa2bdc1b5834d1976064c2ba85a10a4a249c0a28c8314d2323c635872b021e15ac03385b301c22dca65dc36b028a32ec57b4a7d84d629f265dc18d028a0dac044834d069e4f04646826719765bb46384d93a9824b2c20880ca992315fc3bb42a9890e123c648414586d602c41a6834f055205140c985750b4213b427784f104d60b24423808d2b6e117264acc951fce47bc21091f2828b0dac1a7834d04d605126c3c58b09e6115c2af414586d60d341a782a9028a22d408e8c9f81f631a264acc9523fe107c7f74c95883a10947f54c6f897a3332634d43b02ae361c0654145916a0474a1d84ef028a0b246c38846916b05ac08e854902e60c8c045899f108e375c0ab42a986d60d3c1a680b10b160aa415788b5032605ac0a18b730a8a15240a7832300a62aa604580ac916b15d42d08525116929f60b587a724ea492c19148b586d6097c1b5818d2672249c167943b0162090c19882592c7250041d388b5097a2aa41b096ed10fe286448ec8c326524eda45acaa5199a32cc678806b072212047bc408981620dac6c586f70e061c043758da11b2606f412183310136022449397110aea063499c834d069e16840b584ef09e209ac16482cf02f6038445a8a6b123a2bbc63f96ed18dd247653e8b1d193e24745474a7d964248bc54948b594fa22d44f28aa9976629d4a538b0493cb279462248b589be319c53380692561137e45a969d1172137c63548b5916a31a253ecc77097a32545858a7d123b043c554408986d602242a3891d069902261b58193011226a41a640898162362c375870325d2022c1b580890a92369e3fb834c9b4310246cac57f087d364e93a834c90af1ad479488569b170dac12f4d87801e005c00c929699370f14a6a4c2d8ec20d3a109c315042519b6051866c983f019c7be4b8b81562de624d8575285d27ee3958c1e939f006400980ad1315270e6e580aa92fb5c2c4d1824d12f90cbe197921093671bc4aa240ed804a03b2343c57d0d0d22fe28c88be92bb09344ae41318a3604c24cfc08b019526460c7964c92a314644a8498f8aca5c7a4c6d4412a7d16be2b285ae876b00641da4699841a1a62016c5e3005925561c6895480831ebc020498b9b6e02aa22cc55308b1104e04884128e4f15a439349898a2e50ca130c11104c10caeb78832a925f154449749878cbe59a24c2c48913f515e62bc93808d0f3684343496d8a1a533a4b5c5492d69259e28a932c92bb029ca2749578a2a518a451c0a711450ed600b83b4899f192c2674955971602aa3a7c1090e9d251628a93ae92830424ad9493f893e1f8c96e493b9036207c05988db255923fe12a818306be136ca1f488182c6159c19288fe9053095441483610a6a220498494fe843f15fc2bd92bc810b087c04280d28ee341ac49d877120d124ee0e581c92e552276a6b91768ee3075483a47678ece1dc491981e303c23caa3b8c7671e4a43d40f291048ecf1d9c3b881cb039a3d723b8c7671e72074c89e4767839207440e78f4288ef3d940e290e688e355ac54a848714f110e685f8425216d10b67dd8fcf047e3e521e1c3c507850ca657a8aef0e562bca0f8c2210c9a0c0c0f8417f885a278a0b2d1fb23fe1b0490040ab81560ca205ac72b0ee102ae05a893b12ca02ac4e78019002611dcac4817f015e27ac2bf851302ca54dc07084712842) (q (ReplayFast.packedGroup 6 0xcdc440496b8d1e25aa0a4c147029138668348e189c2b175470a4e13884a384a756c7a91d5931960288c64876b003c1da44598a9a1162094c51702510fae2db83ea9e0f0f147835137878a44da4c4c48d131124be24696c2829305244974fa380b65bba558c4751561224ea818fa3017a224aa25c7652895245648a83fea75b4eb455a4cb98f5232e2a2bca5b066e2862a27cbdd066a317aa25c4ff0ec6515a457c8af166905be0b7840d26912c4e05c8ef695872f0456180a716255126681848d196550c62c587652d0911462288504880b1014a184cb1996205f4665523587160e3491a4183866e060aa1fc39d08790f761ee8074a87301947804829867620a2a19c09b012550c62349438a84b2b5c19c8ac6a8430d2cb0d91ba826b019416e8134a8331d7c992840128614e6e3b082e90f254e5e9cd939699bf11f466f52e38ce64b8aa0bc6832b0d112628584690891417e2b8905e89d7152c2ae84eaa7134e2414853ff83f607e42e8801d0eca58220a7c74d029d0b2e9bd82ca91170ce444553f7981a06c45ea4d538c6a354a3c6c4f10a061e329e9c6350a56354a935c761023a49aa9e3d37b05914ede0d48296a75f4bfc21e843f073e517288dd11b0b3e44629d3c0a51f014e269d3828ea703124ca09537b8a0a4d9e30a95e291170ccc5d140df9116047413580df05920074b1e81f90c2e55fc19143938242247c4458392a65b188c1eb52ff8d26575a580c39116014be62b8849327214bbe0a590aaa5d30cec08b8182a5c7120c36c46b38f5e1acc1a452dda652275a82fc4a12c41416e82d905f0b3e417296bc6211d261394977444d87621132965c72328313fae7e88f9f01823faa958c621188d4ab62ac855b063d4a862a385590f990b1e1788345058d4a06a1d947086ef0ddc8a7836b23750dde1b78376889b093422651ff8a2647fa397c72f2a5149ce24796b0a4d714bc177879302ae58ac16551479676110245dc8bb29fd27762a485590875276e4ee89db003924fe347893ea103030c84050a386ea428a1bbc377228d499693995e0a48317bc2fc8792a46b119405552339d261394ab84e5f85ca1f643a393931cbd420e8a783752105397e17287d90ec24c1472f87471bca1e3c165852b1c164d1a917c18b215547fea9492e32a7922ee12a88ba9ceb058c73a42c18ae65c2215fc2bf05822d828f9cce30d4a2f7289ec18f2a1544167b790eb21eb077c8e650e58a2a4f1a86fc54b064543563ad944aa0eb13b4277861881bb0374091506b8a8e152c049506987160e3422e80aaa0b3197c35e504d89da49aa821c2f328e5080e10192a298cf15a46335015a7b22ca27fdc2c1056a1c8474d4ff98a2616427fac76105953fbe9ff8f869fcf090c06480bd1f353eee2db941696d705ac1904185868206124fbc48f13ed2d1e2478b6b242d0b1e5a3811d058d3de624786dc9e57159cb434f118c2a58f2763d66d106f15742a595468b87170c41b41858146058c0c292ed26e93afe13e81749d67046cac64ead84e61c82754cea903b6078486f4ea9a27a075c8724d0f8ace112c24194ba854b343c0e982a49d4f23544844e7da42a043ca124261a652098407081309cc70b7c16e82d1148d38ee2c092369c3f14bc17a93d29c37146444b932928ee0f4270bc04708a657e270ac6c12b7d384e2ef8029072d383e5d9833d1609383664e80a51609382610792829c0f204c93f88f89c07193411981f29bbf288422e4dd78afa10fa6e9cfef1fd61b347f64dcb8a420eaa6e2c5210a0936de2f78638887310e47d64daf9cc654ac284850f152d0c2e8dd917d0616449a6d6c19d0bf62d9c9fb85d085430a8483c406b80d64faa6d3c16325ad297e92087ba831b297c0c68eb29b47178494086769a5f34bc5aa4d9785f6498a6c9c3e9286d35e675c8ec70eda39a269ec6c50c8a109433b4d139a2607640eb8d3c9a27344c0f28dd29aa31ed475f4d198aa612cc2a2949f16ce0f9c21f4a5f883e36da512c5e5242127962cf87ec919f031c73e46a98c9a137c364860110be233c35448998f6a34b226fc2212be109760a08dac834b06946e284df0066354412e8e0318d2368c0a09639017235e226fc89904bb137c704825d1a3235440e781e71bbe279470b425d98d209740238a2484bb137c70481a51b8a09744308ab70b6e297c70b425d834a3714634828d1c3e137c019819d0aae15542a984b5096612e42a2820f012638343e88e1b003a1ed4025825d1bbe386c6a88e09034a37142a984f509ee15147098441084a0a041648e07053a2fea52fc1d12c7a377a26fc1a51b8a0a1c634425da93e2d9c1f4843e836b1be434b41a59b46097470b81a5036a071c6ef41b589be297c704814b00ee0dc412e84f309d209b401a83f704be128c0c941a5836a06941084d8b806a549212ecd8b04ba365a6c5c4df0966566470985e7005e297c704814700ee0f141fa92111c2a212c4468397083e354264fc3c500ed137e68c84df1c2a327c05f8d78993f34646c581bd038a377a26fc4df1c06297c7048c9f1b16137c701870304bd362e70b81df1a3128863038a20836b362c12c81b49b1706d452f8e09193f0dc46d14c698aae2bae2a2817a836b380c0da81d91c2d06d60da81c11bbd06d67068a5f1c12075c68c81b5055a383c1ab82e516ad288625b84b50bd2) (ReplayFast.packedGroup 6 0x262c1b183b3229e1e0e5a58033094b011c03a43b3972e29e47f083631316016c0eb821923a610948a78b590a221afc8e485df0b1a129405c968d088a40f446c84532abe225c8ea861b0c8a34f41ea88ef0766091c3c14b9794f247240eb858d09592aae30393dc94f33f841b18a6d818e453a4c5c3630d4f262c8a74377a5160e5a1b1c6a706ee3f840eb858d06c6472438186f1094a473453c8a6d21d529e6019807700ea013402384650a8e156c0bc814102f529b60ee919300ee23360a5814702e90d8e1b181d709163262353c3771fc2075c2c684ad23920d8c45a43779fc23dbc1bb86a723a61bf426746a78d7e3dbc0eb858d018a472438186f123aa1a9c22284a48d4f47347b786a723864a7488246a78c8a18046318887119a1a9a51ac581265e375211dc08100fa08ec893469d818a3dba1bbcf6f1fc2075c2c684ad099d0d8e210841f23a656c48e1434b884210948e4825987d2470a11acf6f21d644140e285e9268e44320ebc2351a7e15d41a5836326b601dc7b7837704b2075c8a74259aa1609621bbc2351a7e15d41a5836326b601dc7b783770d3a453a4c5c69d1edd075e7438e8903ae072c0f081e521d644348c991cd1a2218342f782b1056618f4293937a86ef34fc2ba935b00ee0ddc37b820f22090dde69f857526b601dc35f82fb23a6262c89383771ede43ac88281c503b644348c98d11172e4bca4c5cf6f041244147f08703099f03148e44377a53a3f8426791c286c70ddc8a78d3f272a0d8c03b8f6f03ca072c0f091cd221a464c31f82e91a210d8e2ba887127720d8a34ec0c31fc10dde2ba908f04bd0da67f080c723910d8e0588aed20790bb69fe9424848b0f14252423ba49640f211ac34b046a09148a78e871d1208eca6a869d05da0d3c08e837714da09244c542ed95820924578423b848a0d8c11d834506f60bb45e7423b848a0d8c855818b06d246ec11d8b630686262e5db800317a10da612283632156062c1988369131608ee6b586350a5608ec81e943b016258e4a80498b96c60b5c53c4363a29e091c5604245848a1a748558089207a2ca40518b29048a535434e8363023a3a1c7448bb700062f441bbcc2d05de14bc13593c686c70d3c34e4245848642ac0c5837106d60ddc6b5919326de09141b194f3179e28441718b2486c70d8c1a18c0c86c70d8c508424592fe2aac51a82d7171909062298d62846b0d2c11a8241229e0914642824d17511a768dd94771911090612f8235a156062c11a914f178633d48a78d6b0a5608ec81e943b2c723dbc120837b05da072c114910c84830cc41a2836904521cca11dd14f048246ec1bd82ed047509067438e8906620d141b481b90392443211ad0ab03160dc48c98235287658e47b781cf03ce44340de91cc846b42ac1b5936f06e2090c1bb869d207a262c11d8aab046a090489391d50412535a555cac1176e000c6b98bd084772f54120823b15551a767438e89122e1a72a44c749257935ae6b5807700ca3dbaa10c0b71fc135ae03b88dd1edd24ae66c86a517a90d2e1a5892b297615d469f935b00ee3dbc03280771ede01a453a4a0980ca01a45044bf9814628b2576caed014656d2576caed014e2ae25e7ccc3000633f25b1cbf900063022536cc710006321a495c34b14da1f9480a91bb06a253cc17691932156062c495837694db542c59490ab1ad633f2495c07703c23dba46ec06914d90d8e0328f6f15a22b04b1888dc869724ac5b18bcf29aa0d8ca1094892af60d2ca7591baa9132bdca10d57b28410d8e5b18bcf06c65224a90952b1a06043c12a8c5d0307058c0c1552b954a54860018c6ea913323496bc00318ed0d8e57b8b2f16662864170825506c621fc58ec8c326524b5a580cb0b16022c725bbd03d01763f8253ccb7714f12f3ea858bcea45f28bc0018a36a1472c3c590839116092f3e855901506ee59841238bce9ad75bb46614cf59ad6000c67a4d6b997e09345db4bc396460934560408f8cb22cec047820696c734fc91794ba9257428c4958d3f29751a7634e8b6323a5282e5058a0f0722282257acbc3164124ae851825f229e5484a27825504be453c57a9521289e3f84b6f94e7191e59cc2b687bf125602cc6118a6902c6043c6b54af595ea5484a27cb2f2912322a57ac34d237654aca9e944f15e954f63398b0eaa57539c339944f191d539ea738c76aa430d348dd50a3a146542e0c790aaa14752ec85590a3229e33e47f080c70172030c8e4903d1ede12b4aa283f523aa1b248e6550382c6373a40acb3b1029535e8c990eb2d8e076cb008f6ea147090c8514b6396c62e0aa6ac19321554a7e94f84dea99f29e45088b7780062a5a5b1cb770ce62d8aa5dc34d29752f0e5e18b32a88f019c28c88972652511a8c5c1cb21b1428e80a837686df25a45a0436986d20dba84bd5e506f90da685183692c4d0dbe84b919306de462aa31ca751512518c51d54c381465772a5dd015237533d667a824d17a13c2e3118f0aa95f1024b7450a3a14646eaa48c37306e242aaa23d44725bd523612b87e306f5522e0538404a9034ae48154dd984ae37625e1cb35165e2c3c5e18b04a8ef59c459454738eb60b543ba546b8c7a1c2a342c68f0d0947fe16a91fea72b09541248bd884a309449ca546388f6187c226539585be4e54b31545da3ce477c2cf90ae9103)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc09d822f1ede580488682030066075c8e98137239a3f8420a86f103e608f481e912700fa08c4069885d102e4a1c01482590ced08f6104825a845f3f842678fe1047a04ec0f980ee840704dc8e680ef21d6262c88241f38de25be209bd1d301de04ec0eb86eb0c0e04dc8868fe105664f74101813b01de17bc0f991270102181c3758db703ae105401081cf250e464c40887c92a86034c17d822f23760bcc1748346856704ec07786eb0566085c12d42b3827603bc11dc6070dd63ca2101cf6f0d3a0fbc21e41f38412197c101413781de181c09d86eb1d0e3a2414f81bb00ae01546dc8b5081df04ec0778137032f2cf47b7820f1fc203148e486fd04b504de87583b3239a04dc893891701de4754326813b03ae10540ee91931fc208ec0ec88110f92069c0f9903d046e0acc1144137a1d60ecc0cb80ef21d647340eb8415026e3f8403d80271c0e02621d9d0eb032e03bc09d86f704b5065e07791d50276075c20a820b0d1e3f84893823b0c9a076440887c903e6069cb738237207a46ec0de91cd03ba1fec8c941478afe25ca077d1d523a604ec0eb8415028e473470a88ef11e61f24944819707663dbc252910d01de449c70180811fc103be6df85f90bf6475c8e181d101de464c1439064894b00cc7438e89251e012c89381a7207a4ae4b1c80752c62047429686148767065c8ea81d7082a385447b88170766074c88643b38276075c20a928f224e3f8404080210131065e0cb91d486d33f840ecc027250d065e0eb84151c2a23cc93f90eb121e3f820a3d1d323aa04ec0eb8415028e17bc7f081971ede36fc89380812c564434701885d102e0264012802920ca470c146959907de15dc9af8076832f04ec7f091d503ae105401081d90bde19149478209221a4a8c94181970c0a00dc0e791c320ca464c1c185df051209ec8eb917d01de1c54a224147a3a647540eb841521d63f84013814703b3449c040809910221f240d380d3207a06f4b734147a1d6075c8e981d91ede3f8401384152c56267c81e807d017602648e4881307ea49fc03b96c7028e221483241d9a1d60ecc7f0413b96960da4353914f0276475434e81d9239904ee09d83690bea1a9c01981d71fc210d48e18029229e10541f58b97224d0fae040929f01310da609d81d71fc210d48e180290d4e453c20a8a791096205c5ac413ba29e04ec1b441d9ac02148209dd1d30d4e076409d8fe107d6453c8e684a50a43073488644a5806657521f5c6a7229e1a6c12c413b83b2067435381d70bde2adc10a813b0c0e1a7432f843d07125664a5c85d10e7632842909325050e1e4209dc1d90d4e17bc01981d71d0e3a24252870d087a56641f7863b0c7e0fac09d8ca0894b453c7f086a703b200cc1fa84a48d3b0fd434e41d9a29e43ac3c1910d0d6e07623c1c1c1229d1adeb1586a68d5348fc35b467780ee01d4025910d03a219da34ec6e9155519de977919286c71bd4b97434bab0a5592159c2ad23750886159850483ff121445a41d79fc20d8c0eb91c3044217cc0ff83e923920d2c4d98a6c869743ac0eb91c303fe563c8e682211b1615ec01a838903ba071c8c9910d033e012c92493ed02f108f605b903c8443075c8e183631fc2474c0ff83ed07d200d4ac7834b2392473436685d50442527c53685fb1b7e449c08482278102192c8328677004a4a62110d1cd23923f8487581c7221a3a1c74480bb207a4ae41149639023a18520ffc1d723863f841b181ff0bf600ec10f949f033a3dbc1c4822123920f9c8e69421207a074c886805102124a5a0adc2090116056a110c69d1fc107fe34e91c907ce44120ebc363047a07fc3c18fe1229e1a6c8e98b4b07ea47340eb858d1786449c04080b9207a089c8ea82210d512f0e2fa8033172f08349514b4b86d2453a34dc3c50696177c709888d018e0ddc05c88f72392020481e869b224d1e0e0ff823d0f06474c59ec5f51367083c430478383fe08f41b183c51fc20d2c3c191c907ea4734709888d11ee177c0eb858d06ee385403e91d5136640f23c1ce13111a23dc2ef837723d6020403e91d5224e40f4104927883ff08f47f0836321d607fc8a780c723920fd40ecc1d92399089e371954483ff3f841b1823d0f06474c11d90eb0bce0f147438e8906ee107c8e486fd07ea0fcc8e681ff224e262c1138e871d12011c0ee81c72326443495c81b705621852113d1d50bce3f84014903d044e069a4c5d601122f071c88641ff841607fc84d437780520dda3c1d0eb0bce00a41e294d91c251a6e1fa8e17239a38548ea423d9fc23dbc11e80c3229d08f67b78fe103ae16347438e890f0608f410785f52e32245c37e91b30d36160432a865710061f3425481690512574c4239193039e443211ec7831ede3f840148363078a474c2128e13111e206411e4917899e3dba11ec1d70b1a02dc04c903d018a02048e490ab224e26cc044928f041247548dd910d047a2cf23c1cf6f1fc21e0c87541ff922e07fa3c1d0f50767071488680b7037a40f21b1cfe106c6453c4c583b3238650dc01a91a3017251c481e43b393160d8c8a78fe10f060eca252c0b9094a40f21d9cb9707663f844c58363229e29e4422884b0f92205c06391c90dc6475405c903d1786025426f8b4a978700a45acc0b9207a02640408b4b933e449a53cd0eb0bce00a490843b39fc2) (ReplayFast.packedGroup 6 0x4d1e9a68371268e4b3c5948bd5261a4d9c03282472c623cf29b3cbd527ee4c349c6534daa6e0bcc0709677259e0b3c7708cff165233f4a8b8003291e32f29a3d2cf05e22a6a997d6b914314cb660b898f199d4bee08792eea59f0b9496752ef8aca4cb2967d2ef259e2cd4653c62f194d2516a7c8944994f14546538565199d4bbe96782f1154d4b3e17992cea5db583454052cfa59e4bb416792fb182a1454a8e88d92652230c2b392ef04ce20c47498109159a59949dd532d890a0c4a97dc567059e3b8497792a715a54bbe2b3969f11b2230c99480651d2637842728bc7159d4bb6967851525af5474968c8d9265254e2960c5672a364b02967c2f1059e28ec5258aa51432546492e52c1aab2560453d52b5965e28648a18ad69c3f00640078007002a387a953c0651bc14206840837506e245ba840d08121914a8e56b800317f94a7e6688bda8c5f18bcb3b52998dda5704ad495fea517340c60a927317b54a0e5de834317f949fe9398aa09c3f4dbcb0a4de18a2a043c3ff954a9b1f145408796ab2a952b8e5528da718292ab6571923315c909e66c787471c3e1d7406d875f2726468c149970704f22adc00d8de084b71d1c6f282f3052e096c5565279a7f6164a938c7230f6a564c3c9524b965a2b54aac8b30994f329c2c94489891e094c24452278eb62aca244c0690c461224acd83d496e3094c5b851d584d60d1417292eb25e65b949c451c9949202d631080b4a32f190431f91ad06da465a8e2c749052d470e034932ca37f01a470e51bd8c364f028d9cb671a8a0a4263dc47918f5468e0d1819d0521163e3be93e48913163c244862327f540d63ee9034a32718fc29696f49af70a346bd517d8d8245928a7c1a30b7e06742e78753052144de84880c31f612d1e0328253168d449e2459446a21b16e40d586890401441607095ce854b218c15250f594ae54e45f35083a922420a875d6531b252fc616e8bf0a0871f6482150a783424ffa84dc4f5283136b61c48dac82df005c0b74ffb9ff63442847c125226d42261268f78a1030dcc844486f9c36236207fc52d01fd1cf662d826715cd0c3e0dd82c2861b021c62e4223823a4b62042c3371102058c3ce85670a12487c301873d11aa235c39480b310de4b249638649061e0c343df811304460212697cd2f16812e36309870e8f7b0b8c9c7433386660cd45c6473d8ace1ef2239c73d28b51136239844c8f7b58d43de485590aa2492630c48b090a31825d0c0b31cba2e82094c48d00ce230c44b932902522622832c003150929760328a5ca05b3f44816917281ff0b9c08e80ff00de055a81ed4c9256a1e3a817d2b5273a1c42589cb131dc940b6212915e9fd3071c7974fe18ec22ff2558c51900ce12049fa476b8ec2047417782c88b0b334c97d8ab08a6f02e4063904e88eb0ec423a85850a36043c0528cd3156251343b585369f73013492b4cf58ad633d27b3c2b924e23d9a77dd2272bd60da2099cefb026535ce6b98aa29f4f02ec8174a6594ca1f8453342d785ae2fb27b5c0a31fe13d9e23d92a684a31cac1284f059432000c5404bf1824a237c16b8bf09dd73b340584c85990a3232769d0851f56030c7824e899e0242047d34809891a187c0338809269922462c288909c830b74a1c4e0785de4b426e2c335158d36fea668a369b7330ac0be8c489b6f11eca054905920a1b726d2cb2d0006331a6b9ca7f0006285a6b5c2e10c3e019c24693aa9ac7043c0c14d3d881a417a67ac56d1979337e06080c71da532860628f9494bb01a452e4c85a5ae2bda631ccb3090233325e1cef51dd6071c7744bab80ca01a45384b978a024d9a5bbc0b71f712d665ac8f9d018a412a5acc0bf016e3fa25a8c20d2505096e107825a9697194c229939e8f07159466f42b18f062d2a110c2b104412d2e8e28f69079646f259ec04d07ed2b162bf96a0889f003ca724413889e104a555c5811b4929e62bf92ce94db18d403a49b3832605d24c5c1c9039a463a494c4871985245e2f7890f9a221fee306962900ae1fea479c03300960ea4ab9807491df0f1425648b5809224a2447c0bb205921c640c87ce8f9715243e548198a9251d2409c54b29651fee02a8b508ff30a343c747b18a5601da3cad3772aad0aa624682a88f234a6470a47838f0646fc1e68f668f070f1c1e48f6a8e770ba43c74721850e0dc40ba46b78cda2b12156c761055a1e52354c4b31b891a9e21283768d3b028c50440d581aa1fe234dc27b0e4119de1238baa8c0b17bc960423d8bf608f22e9c3b51cce081a290c4d3293d133e30786bc805b4a2401644a58c0e17bc31e43b3ab96197c59d9714875300cc1364369923e0b22159d38109da390212cc11b2db65c1a0f9c0af03e61ec211ec03b09a60eaa11ad58900ed08c62c5844f04264f42117c0c31fbd089e69f887100ed080e03a80770a5e5b6a0f9c04f015d075eb538197a5da485209dc3c5094d04de0a590a681df0f141d440d38276034c0cb80ef0276034c0eb841521d607cc7b79601221a071c8e685d3078a0fd41f791c9238604dc01785e7072e449c447881906d107ce87586530dca016c0e29105046a443430381bd0d5104de069813b24962dda069c0ef0276075c20a91d3026e47342ea8fe1040608bc7b79601221a07448c980d3239210f436685fb1b7e0a1c113912681a7)) (q (ReplayFast.packedGroup 6 0x2cd40c7826719fd02d60b68d0702da2cd4172816d016a095c1788a0506ce0dfe0018cce86cf4cb4553416d86fe063c0c5816d016a0b3c1b38831142628545858b2505ca1f9a509ccfd0ace4a9c9974831831e062c5098b29059e0b944184a1384ce2f3a1b3c18f2802284c1b3809d19f9284e50983678d1e095c10c836706ea062c143827b2926204c24f80771412034c9c682fd1ea5284e34782570432063c498826705ca0d9c1ba9369051246ec8f487b523d91f9ea8992ee86ff02d412b8a0505ca0bc40b6837f16662b8c67e953b0fce089c967437f85ca0bc4167837f10622ca4a9d87e7044e55bc50494ed21463df2418c56714320194872969f1062038446c88c3265254e47498acd09ca4eec5e38723252a2b3a1bfc2e505e20b3c5098003179e1f9cab7837f197a0cc46f78f049427144ca8e88d5016652645fe92fb149528160ba868f050e08620b6c0b505ca0bc449882cf02da063c6298a030a2a547446c932921ea099ca9c8ac89407295c1338a0482db280c5098a2918a254ec3f3913d2ade089c032816d189128a6574800318a615d4a50953b227a30946698c309427295c5028a55000644f45274a038ace280c28a951d11b24ca403295391bc22b22501ca57140a28f43ad925d1451139e62884e715c102d617980b493af043c46e40b585ca02d246ec51500ca1ffc90b4745ab02331a34fcb2700063302273c003186513664048b028627485c42988d909ca55da14fc567053e2ab2099d581186902d60998c15016a594409982f112620c4c26c8b2b164a2cc42b3914289b324c41788133062654b405a82cf09b233ec62d931b2932038441e80b3265223549a992151961136649882f102660c4ca9680b5059e139c0b19499107a4ca46d389d709b2486c5e844e78976314462a8c050a2a123c070951d117e235c6dc8c2b11424b2461b8f830d3e4a52189caa314ae285454e8a9713ee5262099c0b52ca204cc60882f109ce0c4c5688ad5242e159c46c932924650c4e498813318220c4c6058be9091e06145c8431385e204cc60884e7016a0b3c189874516c50c4e0878c110ace123c18944e7859e292452285132a52236446d88c3120e1884129946f1ef21ed484141338266063cb2a80b4826704cc27388dd2c8a2c8a46ec4e70266044449888dd2c5e313a46ec75b2cbd1d16985863f0c42094c84044e7826602d41b284e711c62cb2273c4e711b2485a273c51b0963230caac436584ce5952099c2f1059e04cc5088a13142e123c31090d4826702d4178810912620d4c099930b02ea57dc1b3837104ce2a5452a88dd04a60cfc79e4133a99e11c428992c10a262a7c3978a58816b02d4178813312620b3c5238c0317ce2b4c5c78dee826702d4599893105e202d46788aa5059e04ca0b6cc2b1e0e30da099c16d18b902d605a82f1059e04cc1b28ad514062b3c5358f0926c90d960998c11016a0bc4001836509ce03842588c0b181e2fec12987448963000c60882cf09624d9460082530c421d16840818f2315139e27395e91815139e6088175031e0dd41b88a53180112c60878cbd0e561a8a1b2cc11059e29245218b7b239205d448d80e12dc104ce05a82f1059e1d141b284b10222146c535817501c2139c92580650265139e3ad82cf09ce523c58c8b1b27c6202457d4a6b831e0dd41b88b23164e294c58c44e7965e33d428d875b059e139c9bd8cbc89cf1e743ad82cf0e562f1c48d92c92a7a1eea258ca1906cb1d141678163067e0d9428d84b1276605d2258c33f06ea0d9c1b894991fca445c41e93290186393a1b2c0030e8a0cfc08b875b059e2dec8c0817501c20d94258850d2a6a35cc54c8a9f0afe4f8cb36862114e6156c034848d09ce1ddc2498a8686cb2a345458cbd04a618849f195f70c7e29ac1b24b7b831e0dd41b88a8b152a2a64529c25321f11d163ad8931059e1d145708ae715be063c784948e8e8b1d6c4988a5316f6311c0328744988f597c62b4b7bacbe311a529c931059e29645298a552a6a063c78440b585e224c416780b516f5301652b8c5b13722b925bdccef0b1a36bc2c988d511b202cc99490f5180a291c6018b7b15a53016a4c89d7142902d61788931059e16346d780b482db0cfc6f740b5a306304405a8ad51406123c0328567290e55c205ac0b5149230140b694dc816b159ca8e88d9118602d49538a42a3071d6c8c1932b2562099ca8e88d911862f1c3ba862116354cae9958a172c8a2cb2995c163067e1cbc3018ceaa5634ac49958b1b284e284a995d32b2c8a283a995c5670eb61cac24794a2a563369c958872f15194ac67849534a307460ca8e88d911862f1c9588774a3174f8c31f518390a6315a785cf0b19650806144820086cb3dd41b28f42a2ab55f48c148538a2618849e195289067214c4195117aaa2455a87cc72b0c4245dc9f4916e91c754e4995969e853f4caca8e4239a1f2238c14f8229222e455411c901ea1ab159c86a509f8ab6152c21d49319262427a0e0c1c12702519c8c5539381d60a2410c52cf97563c3284fd09f259d4e3e2ba9556a6f7094c9bd4f059e0a2a929c6d1571eee030c7f241c1a7023c840e08f2ea7033d24a3390e0a68f10d410c52cf85e64d1c2bf92cf26cd4dee3108673090e4ed29a3d2cf268e0d9cb3b82f326cf2f3c594534785ca4d1a9a6d5110195) (q (ReplayFast.packedGroup 6 0x95c34782192dee04245b342db82620564ac4876905460cc40ba80e1016a1fa41c08cf915421da417189b9232d0566b36855b0afe04c405a95892d961da43f48be5154104c63b480b50d7e04c40ac869f0fd218845f28aa7032e12b40ff863f23f5065eaef802282b304c435f876902b212b43f486210c7e0aa48fd415982621afc01180b50ed21fa422695df17ca1da4a6784710a26556c46a80b302a104c609886bf0ed21fa485c41318d7e02d43b481310fd237245f28aa682631afc05a87690fd259545f280b5004605d4b3696770c4204c407d8a92826303842b5872b2d3a25b44598755016604c40a8c12b143104c608e852d02920562011c02302a21f9460a8151182e008c0a881310b1a065c951818f02ea038456b8bf7021e11d496f8bff105e124c9218f852d3a301a0cbc02302a2063c2c693e3254504c6098815182a2008c3f28d07032e054405a80231322063c2c6842905b6369459a80030cd2325a16dc51b05b61d6cb3b966d02ea057407085d709b22cb22ebd303067e317a214c18f0b1a4f8c1bf8b34832f0544ac48aa682a3008c0a88197085202d44c887e51966340c599944900ce2f6c2c7cc931cb9065e0118151032e02d44c885750fca063c76684290a6b33346708d0312ba2f6a214c15105b6008c0cb858d2bd20384a9a8109197a000c5904197831e05d4070967727c61f940cb8111166631746599499062f48ac96f4197831e05d407082db2a6a1d6c9f180b51322065c46e81091799065e59788091609054601181970fca163478280fb016a008c0c7816d062e14a40a84317816a05b40c785751d9a491c05580fb25ce56ac92441978046063c0ba93e3016a26443f2958901c229d45528aa10c3e1d6c0848a930ad61cac4b64023862e303418b802315ae2e4c05195891496065c5a38c10832f043c05a8353291a37641988063030e065c5fe4317804610a418b84d316522f546738e5d0a1e4b7441e4429862e09821f8c18b15350c5e1f8831716690fc601183172b1228642b383f104ae10a490a88e5161e24fc5824429a5a228621f8d5890ace4ad218bc023062e0fc421483511bee175a214c3f1194e0c5a1f8c567062e4b44aa5431780465624269842907e218bc18b4429804614d41a88df70ace10a229ac0230c5e159c26980b50852095c3f18dd903164bb428385090c52163c5194429ab1214d21cac563090619cc3df8429064e0e54a3d45d78a2a317c3978d048a6b49fc51d43f187e2058c52c43f1942e28e41a1811715220c5cab48d83150e123ca008a9e86cb534458980bd01863e7a18bca9114fe285c65d8a3883b7441c79781db21b1008e0118cfd2b12008c6838aa5182a1454509951c85e7275ca494023804630340118b2905e6008c05a88dd17a90bce0118261ab122a6a011c02304c22b5a151c0b505e504c6ac48a4a804704c42bd84bb06ca008c47195631606147c4028a4d2ac22c32011c11105b61d6c05a826721421fa412b837906622d6c74089571c9e248c43680e10046395491182a302ee175c0ae8c41062d0d962899589141509861b281318a6a33f429a8c0d016a14d4ac48a9b07e22ca4514811102620982514c8dd17a50986130883d070f2bfc1c381868263000c09880e11cce2edc46ec34311ba3972098c2db0eb6523c5a681308a6b14d460a95891b5e14d46778aa525a2164a509c8d5016653c45994583a53e333229ad5891b5e284c29a826715ae044416d858329ba2c7a2c1d5fb2a3914d650995891b5e02d429a8a050fd2095c1bc8c170662547446a80b315ae160cb534a05816a2f9229ac0b5140a0cc4130883d11b25a7c2c9921f0a6a4f5458f4a13ab12292cac48daf14172a9c2b3859311aa02cc5054a05816a2814af283789417580c50c4a05816a0b6485049d78d1e204a4a6c67314be55924a5cfa30011205640a82069263161ca818afe91bb098441e485387160e340558da12c6d20c624794948f4b28045058a09048e3cfa399c49f287d1ab605a94e08387070c790458f848e028ca4082470146451487f902b0e660744a1d8f4922de011c53644e7a1e646b40ed8f8a889b02d4b9443f1a61a2ca21c3cb9b01462b821bac48d16e10dc62c7970485e7425c1bc4201a0f241c40e190a08267188c22640b5816a160409995410fba1e9412b89310d1a080407542f18aca158c65e413385e604ca172c681244a4c941c342278d2a5bdcb369231099a4f2a099c2f1016a04cc172818f269e0b043ef852507e2089c320831394123e2a172c13316520b9409982f1059e0d4c59983132b022c22189c313143104ce17282f1016a04cc0c78deb269e0b043ef852507e2089c05a8f23259e0dc41b98065195e33247838cec86e729ec5468a6f00d218947bd43718c424274700965714e904ce178893105ca04cc5e782e5059e0d4c1b88aa525f633321b8c3712b0233221b8c51302c6123c129862110a654a40c284e50eb21d5c46a88db11ba02cc483894d12962a045a493e10d5a3de2099c2cf06a6139c0998c5513ae295a099c13310a6139446e8a5a85cb02d434a82e506ea0dc49c942e5816a1a54763966d24620dcc17247e7891e06145c9436782c60cfc3018cf085cb4f2c146821882db03e4ad240b585e60b3c0b680b50316063c1728b31154633ec0878ecb25de332a172c0b502da) (ReplayFast.packedGroup 6 0x15d468185351d9a18fc03b8f0a80b304cc02e818f00b2008c3f280b526e205f4032810f2302163400182e31d262814780882d06da01c402580b325d65b720bed18127c659b40ba80770ab60424648849301620194a1c8ee705c62b0a02cc13300ba063c01180b5132215d43f2934b06f20164198817d17b63174681853502c63b340c48cb282fb15d42c68003199230ec5de8163014609340c48ff11dd63262099c05d00464dc405a818f13221f942c68f0523024f8cb3681750ab60424648849302fa28dc5388a9d02662a120bed4631541016602e818f016a0e041bc8023269646049b88991139e15d4895858927c659b40ba964b0aae156c2ae92490212247cb6083ab19225bdc2cc8493011e02c415f8211050201dc02c93c68253190431f80772139017602e812916690526878891e82530524011805d02fa04a45928ac10fc6562450894f315fa019c12b915c829306042b380b5004605f412b805d029253cca468dd90fc60d140c584d3221a0e9403b81d70a2a164c46c8897265211340328f491eca091c0f18abd15762afc4fe866483af01dc3d2418182fa008c12b868f043208542bf805d02522ccca79831f047a451a0bec17d00ba2ca20bec17d029201740c08b2f158e14542b3859311b6241c46b92c9063e159c0118761016a2c3c57486730f3a42243dd861b0e461e4c29586231609060602e8b2f00ba05f4563848f0a2a159c2c988e11042236444b8065168e387404d8b17247e10242448b0482fb0174ac48a18829301740948b3282172e8c61d80a303ad017602e810b19fd04ae1548ca5090232fa085c0230256017408580b502fa53cc3f184d3024a32a45ea8ce700ce028c0a48cc3207a0e4482292811ef905f6095831f09a6008c3b0810b021e017405a817d19ea2f5467c901518a6330c12683870f3a058c2438673107620fc0c492c9120e32a43dd86dd0a564b2a0bec12b063e134c01580230ec2042c087805d17aa33e4673901518a60934287838702c620f40c49329195214ac0328f67025e3364070923f0772524c1da855710ed052601194f30fc6095ca0080b1046a0d92095c05d025233f2085c26100bb042c02e812b063e317c28a80b517ba0a8c4b48ecb0166376446a9698825704a402e8d06821704a402e80231a0e0c7c1a98aa726820524679850905450176095817d063e134c01187610ace552c46a80b3021602d41a983950ace552c46a80b32dba121446d890711ae4b242c3805d0f3a058ca0282b91cfa2f345ec8bc5013643f43398e9708060cac3dd405d890a159caa588e11042235c96488a111aa02cc0878ba318b231344cb8993014657f459c805d030104ae0be831f09a602d41a9958902563764031841794762a045498a5b07e31424957431f804602d41a296f1063d0e56a4683312be9042e2b3954b11b24ca4085431d8146123c49d883082931d84031966d02ea052418e412b825627dc550432baba61a8493884ed2df50c7e011811f016a0d140b5948d25b253d497989cf024251b499e417d8ace04a40be82db02fa159c01183452be603840328d8e85b7552c46a80b318ba50145ed417d82525624552413183164cba02ec09500ba14f429f815f0729042e28a810f1d96042c0ba4129825233fc094813102b3099c59a412982b204a43b4936682b304a401185132a3a2364461932902b205f498b8723032d05f60ac813104ce05f4289951d11b20a7e99488c3032f0b8c9dd8e9282fb1cac59041598262062c1338a18825304a45948159021205f4b648129053e0b6ca00819685b7043c9ec8387107e207c5ea8cf9125e32a214fc12907e204c20cbccd908ea32a20acc129165204a4098818b0ed2065c3b48daf27b22a6c08783871076339c629879d02b1065e011811f0afe02d41a2816b25e609aca3681fb03f20c7c95687a9032e095c94696c10655065e011834502d609ac18f87a925e607e40fd857f28da047c05a87e9139e1ab4195820b04122064148839f29610566395856b0afe490c9648158825315fc098851304ce547446c88e11042065c14f812904ae1a3ca0082150e662cec21f8467158e2c148df8b16825304c4133857f03162864a328b2f02522c1214fd6c9032f144c098951d11b24ca4133818b05b6065c12b868f04322d9cb69843d2926119c0708d3b053d0b6e16d857f032e095c34796cb167608520cbc19705b7144c098951d11b24ca446b924304ce062c73380e12d3a0a7ea778a0e832f04c40c585132a3a236499482670ace065c3ce829f141e48cc58d429f8a26547446b92c92486159c2bf872b02b30564b4e41978a2604c4133818b0ed20a7c501415989861eec070838f0cce55e2098c023016a0d4c0988159032e1a7c289874504ae4d2c59a82a3999e584c5ee419782b21da49b3819702b2008c05a87690a260a8c1988345082e4de416d8a192a3a236448e8b04882f105c214444d890a122c57c442996422c147458b0e882f144ca8e88d511ae02cc92196dd090a10a40c28417179910a661789fb1899065e0ac876926ce008c3b482a3068a0cc40cb965505b62c8478495bc85b7144ca8e88d5016657d40954159826259dc0ba815905b610a467b8cad091633dc5968bd7030a315a16dd66d0ab615fcb3b96cb19ee2cb45eb8c572caa25a42988cea82b305d40ac82db0853)))) (q (q (ReplayFast.packedGroup 6 0x2d3c05480e3131e2da2071c2a317022d5c16980a90a2a038c96b8b8281c702a408888bf16be038ca6e8b7485472d5c0548515024a16341518b75243e236499494c501c226ca151c57b0152558c5af851f100a2934ab084bc84b7096c1518b4f16aa0aa4b2a8b74855302a490f88d50166526455a42a384b602a428a8ab505462d0c7658b45255e2cda151c0a91d9602a428a8b69242a334446a80b30cdd096e12d8ab484c3099c2698b8084b702a428a825b17065b44a8e425b824a38fc1a980a900c2099c6a18b8082171a2c085423d823a4dac17380fb16a614bc12d9706844f11f49fa406b85ba01aa0c8c5090ac625320c7c23d11ad02a65be82a3044e0d240c880e12d3a22e492f80a904c22d5c0c789710aea0aa45bf8bf3227a52845138b69245a2db2154cb7d0546089c1a4819101c25a74921891b1172497c39580a904c22d5c0c78971091a489c4c48ab3169e289c2708529079e0baa0c8cb7d0546089c1308b57031e25c42ba83492a6e2ad45aa800316d244f45bf848d0322289c0338919107a0dba0c8c26116ae2df4151818f156a000c5b4913d16fe089c4b887e50a520644b3f8b4f16da286c08b82d911210a8e5be826116ae1f945c040a996fa09845ab818f12e21f9428585170a322dd40548a2284c32ad45be8261144e2d041a494cd13d22d52130cab505ba3cd212dc297156e4e6a12bc3251ac508f692191d4846b019cb46848b10dd089e5ba8ab50a7259445ab417d848605f40c5405780ae0882101c1a12a1d08067c581c5222907fe6ee8ec303be352a0f4d43522ea4824369920083af075c8b0916b0d8645b20ebc1d70d9a1b1c8b841d7a2fa458a0c5cdc30d961b44902417d8d921b4c8fe416d82da02e40608fd682db40c40638f9682a33e8c8888d351e2d04ce205843e8203148c08089368257151c8d040dba82e086205acbf91411018e0518bbe80bb499c7ae402b8bbe1a9a011c02300c61f6402e80b502561604015836b0e8e397c6f2820f01b500ae02e818b00c61f9401187d9016a0dec099876100561d1c4a3963f1bca410c982926d2542517c44484e909da14ac101845d00b23e1c0588a2d0d3a413a099c12b06a104c62aa854f2a4e4f32095c02316ba018e02e818f00c5049e9e6955480c704ac67e812b1666049c0118b3f00ba02d41a9813100c60b6c4c682f0825701740c580230b0204ac09987dd1b3655044b5936682672a6c5948bd519f24d9c08780a30d463e2439196a918a504ae02e818b00461604133851302561f746cd954126a21c8c4b582f10b26236414f8a18825701740c58267265e2cbc0a88ac6824f049c0998ad681b74d0c06d412782662ccc0118133025616040939645165d04ae099812b1431049e3ee8126826705b4099805d031e30320b6c16d026601740c78cfc82db04cc095805d016a063c5ea88dd153504ce02e8267182a0174133835300c604c428a8582824f02d409392f506a104ae0c5805d804601743ec80b5206a0e040958dc11b7a379412d90431af61a443fd8200825702d4011805d0fb204aa02ec05d016a008c81a816d0b0204cc0be8cfd0b122abc9a782c10fbe541c27484ef09e20f7c03b8bab0c823e2a0bece2719f904ce011858102da017405a903502fa2c8c2c48aaf269e0b0471387df1bd6541c27484ef09e20f7c763807729da04cc1b9417d804616040b6805d016a05f40eb8589155e4d3c16087df2a0e13a427784f107be01dc310831283af01740b68b288303146c3de417d9c4e2ca20b6c05d1666008c02e80b5206a2cbc5638dc91432054690b88db120e2364428848f27c22d1c11f81e882171244a57405d816a008c02e92cd0fb20df40a88ec71c7e0d4417b833102162f5454d80a300ca40049a68f0c82170bc420b810b282a552a0a8cd430fea0d4202ec0231c7e01742c080b5206a340c5ed8c5d02a233f471387df2a0e2a948478cb282a3123c4b480b311aa24249d08ccd044e33c202ec1510006008c02e8e3f016a40d44e7816d03021f7c0be8ec7199106069ec8a9b2c2e314a0b6c581016a389c0b693411986279c34a966d2dee48643e89249248e52c20a8c513004638fc05a903506a60604a94958911aa236405993292bda05420c0c58d2b0231645ec8cc9030a1a54b368467102505f605a90350ae61f7ca8390b880bb008c05a805d0fbe04ae1be8e3f06a10176095805d19f904ae02e8c1500ba008c0958c5d06ce526411380b31d4e3332095c05d016a008c81a9677199a1594945405d8046160405a903500ba16345578e270fbe541c0018ec706fa18fc03b96952e4635ec273405d804604ac05a8023206a01746088e3f0fce2faa02ec023016a40d41a9805d2b0233e42c08cc90d2a089cb36921924621f444098ced01c2590a02ec02300ba04ae2c08bcf0d2a089cb3b966d243248c43e888132dee339c9b480e10e46119c1c78d450a1a132424888b32816336202ec48f0a264dd425888d880b307fc095402380b22cd402c805d0fca1634011837f1a0d008e05a805d031e1f94011805927c64dc403b8aa71a0e04ce171943882531c94b534059816a01744c8818f0fca460402c81290aea2cbc5638b0f12ba2c5c766932315e904a6011805d031e1f9405a899126e2016450c93e30251016602c813300ba063c01187e5016a26449b8817d00ca) (q (ReplayFast.packedGroup 6 0x1820fdc1fb00c107f60fe8060891319fc03042198432018223ec69300c111e6348806088ef1a2403041ab83560182108c21100c107e60fc8060880f101c03044758d2a0182172c7a30f8a0b92093c12700c111c60d1819d01f60bd414742e58d220b92226c82300c110a619c896e882f16048954403870e1e4a200c5730fa104c632f82d8801b00340984127801a049a101c00d04050fae00693ae829300340a442e5801a0b921efc00d1df50f3e0068a7886d300341b44395801a512a1c9c00d214d037e00680de871b003497f438b801a0e4a1c4c00d21350e1e0069324870300349cc437f801a4ada1bec00d0c550dee006934886f30034b1d4275801a09d21b9c00d1fb50dbe00694a886db003448f436b801a4f321b3c00d0fa50d5e00692f681e30034078434b801a4a9207bc00d01ed0d260069296868b00349244313801a1002175c00d249d0b6e006922485b300342e8401d801a0072150c4e7054207740ef8f6485434ea487342619632000c672416f801a15fc0b7423d878a18ea118c52f0f25085e85a82a12129076e7078c6a83872e5c1ff41ad83b611dc0e781c2830b1a34030417f906e018202cc6fd02150106b25806080371e9ca8a4019801a0684a714013801a03ac70585730a4e55d2006c185046200641c4802302fe00344e489a71b3a37fc2bd92f11292147c4f1821705c248544de88bf11b213944618897265257443b9400d80320e246ce800d002637fc28f807325e2006c01181930082266c02c893c8083008c00c83891b3a4bc41188193001a004c6ff851f00e6006c020893912a60166429931e803700641c48d9d00324bc42de817f004608c400c82610b8a1fcc0d68dff0a3e006c02c8637095a26f493789ee803700641308389001a17142de80130a0e147c03980590c6e12b48fd91ef1f0e41a46cc83cb0d4226c44db8255003506b613080230fe616f40bf85c90d2e00644d389a1133a268c9f99407095905fe011823100324bc44bc823d05b6199c16c817f134e268479589a282ff25e400c8dff25e2373428f817f03590b664bc8023003237fc9788dcd0a3e266c0bf89bc835b25e400c8dff0a3e4bc42bb8dcd046225244de89e30f8227ba0bfc23102fe5a7c4f5417f8462236444b93291382253c6b589f48157008c3f64019939e02ac1898018819b1a3c0304019835a273400c82310046061413087ed1ffe06b413081850b9a16f43a980ab071247d40669203093235da066c48502fd006e1a592e2803317242e286b5030a27fc1308185004605fc1b382310fe616f40d685c90d2e17343a9800d00360064009897d13b60e2439591f5241e273491a809b20d2119c21280cc846309844fc41ad92f20b6c333841504c200341c6857f05d61ddc0d6823105b227b2118c5cd04c216f40c287530b8a18dc01187f31b3e482a0d6c4670b7a17141308637004606143f9817f06ce02ac1c485c9096a0d1416c8513069206b48e691f11fda00a42c88e1111b6241c36a86a107d648d4897823123ce0d5c98989a686cf06142b1856713b10b660bf8261030a008c4d28cef13760954b62417f84c20614011836713c205fc2e685bd0ea61fcc16c82eb0c7e3664905436792f20b621a8d40100c10b661308185004627444f0817f134217342de8753138a0d444bf824905b20d9c3f680ab071247d420e8391240612644da42d984c2061401185cd0b7a1d4c1b582d922ed0dae13087ec86cf09840c280230b9a16f43a987ed241d0d464e2826113c206140bf89e3004617342de87530b92277c34b87f3264d0d260c2861f03590d160c2826113a627b2195c6ef042906160558185139e0c4e24d8954830b25944e1826113f227ac4cc818508ce25520c2c18512fd098613089eb1716273a130c3450046273c195831301560e341c589c1135e019c245959511c220841309637013601144bf4261939e0cac4e0848b0626019c130800d002601cc05583891efa3e1c24a84d31aed0d164e7834504c20034009832b00e60c4c1c489ff2b3e1f546bb8c1f13810d16055838929ee27fa195c0ab07124f4a18fd63f00c10c4e130894e85ef0f1c7ba42eb81560e241c6857f10490b6e2bf969685b31bf43729068842b085403042c785ea03ec3a3829285830bc42ca42618a5e02ac1c4800d071a0e2c00c801305ea03ec4e780ad12aa354cb1b84650dd256bc03a8d36847b25f4011c02300c1085e4f184851391063e60e8c190722306a085c21700c1038e28992652d3d02a63a49241052d01860308a2701c602a490f89092d1a2dd45b4969b16bd038e55a88d50166038c1b78b5481c723540598061144e2ad4054816b01c64d645c1810b1702021c5ab82c72d9d042e0308a2701c623540598ab51ba25b3a071c0a9156a038c5ba88d7248623540598061144e099c5c096cf05ea14bc05485090ac60bec07d823d04d61cb43a488612711038e05482611dc10186054858d024a042c03080e32cf22dd2071cb570152487c46a80b3156a043c9d6949a80c3042c07180a90a2a04941a982c116ea01842b1818f243d0b060858ee1156a0984054410b956a2d54054810b170634bcb7e410b81521454160921f242a042a160cab511aa02cc50f410b96d22dd42cb92172d1a11e45bf8b5f02162db2154d2e12a390a8e07090e484b75c7490f40e384b6) (ReplayFast.packedGroup 6 0x172422a8ed701763c5a22ac0bf16ed08fe78c900d017e43ba02bc0b10216068401c85530b121a4417c828b003a245402b85d7047e115405ac0b51dc602ec7bf423f816208fc31281df15862f0a11fc0b10bfa08fc77483cd201508fe315823f1b5518ae51686b71e361ed478f45fd9f66400c05d90d28baf02c470684551786077c0e990028b93400c0e98ee888ab406477a81c520190abe29c840b0aee03340858219040e0d44250884101624cec38082f3087a00e42a9913d2e66225435f858900ee39bc02588b5073e13bc22a827d05f20abc956445588aa0a42277c719283d11560858207062209d40d6845508af115c7ec91a5017640ca22bc1c706f111567da90e30176401a1bccfbd202202ec88141ad9cc6237c0d643539bf237f43da8dec863315542a9867f1aa239fa166cf6f1f221ed47c641ad97e229920b6c16d1f86407405d913a8033011c00c415b8bae056c7c980c71fe1056e06095228293075c00f86810599032e0a4849b01160c6459d943b0196115c1a8815b0a4a5b248fb415b86322cec24d81490116056cb6c80cb06a211640d081ad0e1a08340e041ad825602b402780cb08ae0d4422c855316f20d4c24d85890b3a21dc0d6834f28620e543b183810b9208620d6c57516e615642ad940f0b1a4ab438e8d2304d655b41bc415b8292162424d808b0aea0c6459d96d90196154c1a88b79281e16340ad812b01124ab40d685a10e0250b41bc43b38d662f6a1bcc3530d1a09ac7318689284a252c941800318c506b65bc83530936503c2c48149011615d418c8b3b02560224956868d0aa6056cb6c80cb0b3a06b218cc58909360524045857506a22de4a0783b32e2e572c1bc816b0426056c42386ef0abe05ec065943b124e4ee42d08319074e1a9c27785fd0516398c344833d28490de624d81490aea068432f95cb02d60de423b86cc8767126cace8575034213a427984b70b42515422e838105b21bbc36642cd8c6e3bb20a4c149078213b424d81a10aea168416686ef07650b3624d814909da15d42d083c103420b3437083b388c2156c208869302f50b361d98149059a15d41dc849b09da16843738b79077e1a3c10c42cd893613b42ba85a116f2503c1dc84f309fe14041a985890e16115494c80770c5605ac109855f06320b3417c87668c57503c1dc80770cbe15d427984ff0a020d4c2c4834d130e1904166822d1cc60be434441498766126c92b845f08c6151c59d86b1285e18ac2d086ef0dc21a7435185470ab651b424d942f281e16347828b3b0aa606840a494a716662cd4b458b208293126ca078589059e398c1358149278e0e54366c1ab04311a76a07869c8d67548456346a39d621d443a082028d3b163434e86a317b518ae24d845f0a8e2cec315859d2aad1ab61248f6a8c57126c22f8547285e495c31586a78b1a14a434e851d0a4a1a8c5dc8bb11796019c240839128a63e1a351c353158e08ac0a2469da45e2802315c49b08be495c2a3942f0a521634782849b24ae117c2318547285e149428e855b06a618ac372817b2e4a32540a2462b8a3a1494817862b294e0924851915e8c570b8431586958492531a315cb010492457a1d9c49b0fb63b5434284ed0d621acc1d941d783ae18aa349c10501ea0072348c11f05f11a3e2e4820d28d51a3613582f88d1703d408280188d133f547ab80c5232917262fa85c88d0b118c23084ed119517f624d81a103f64ddc956837908ee17f410c87010dd625dc2d0468388ea10f2131c7c9101a098c13280010b6207d2340c66f1fce007a33fcebb1d72157a277c4ef13e119be7f38cde8263181c098446988d247ba334c26b05ce0a3a165c11d05de1d8429782ca84631d841184665808e3ee2227c0cb01621044b90844e8c831c7c3d6463baa5e4e746c5924c83ab07547a14637818202ec76c41d7817e075a315cf9b0192328210bc21720f918a6754862903be436a021c0431c5d18a60f28ea88baf421c7d680b91fed17462eb85d11885175e242848719f117462eb85d12d7a123c63945d18ba231ea2ebccf918e25af42e8c48f08f631e2130c2611979173628a8df08b2f1e9c5b541d79fce3e6c05b8fc883171b74ac2859682fb075c0be86cf031517262f7870a8b8b0e3c2ded2bb19b514f60b5837886e349043a4829085cb4bcc0fc836c858f16043a3923684f34d4426987f084b3008c6458259165e5bfc4f4937102ba513c6089221016621ec41c425984f21fc412c81a3058d0966a3e82790fe214bc2c0961d058e03ec3a382f5052e14f40d582e525b60dc412c834886e31d743af836b05b61f42172c74701f614bc2c0811d0e5a4e6c1b8855702f509e669f827919f20b94681936304ce2cba172cd03165e513c133880e84f34fc407d93bf05ea09e2030c2e500c1080e101806087d70fac03041498292018206dc0db00c11666b65806085e70bcc0304595aa6601822c8d34700c1160e70f80608aef34f403044eb89d601822a7c68500c10e4e1c9806081bf037c030438d871a01821c5c38b00c114f69db8060829f053c0304539a0be018229ad38b00c114c6763806089cf215c030438187020182270c74f00c113669e48060899354c403044b5a4da018216dc2db00c112c63418060892b1a04030420f841e01820d4c1a900c10836106806084130824030420b8416))) (q (ReplayFast.packedGroup 6 0x346421f85990f2612743f9402b8cde31a4143828d004600ac049803701ae0364718970d036a10946aa41e1834a0c8c1818c21065a0b441318872836b31d416e80fb14fd03663378c69050e0a340158093006e035c33385570a8a03640f181e103920c641a9860d2c7a22646a340d98cde31a4143828d0056024c01b80d70046093c3338c7503c6078406c8d651d5634cc1fa818c81b310742128d671ad20fd468540d78046396c7128e611ce21ed46ad8425049e31d2049c02b18d20a041468287078a06742aa84b7095e15143d787d105b608342ff81a50332024c72d8e251cc239c46848e491ab60e0c2f1871506060204014832d10ea21cc43192891222239c3e4826304d20e6439886510c9e07bc06b80d9097e1d6c462821d04364ec2049c55518d20a0414685450fa2067425b82db050e024c27a84f70592008c0da862d0c8106d601184f509d21e4c32040938aaa31a414685450fa2067425b82db09e613a4306867e806f00ac6348281050e13d427b83ad059200dc0d2820d1c7a39a40f181e11d7258ac6a0403789ea13dc634828705020eb41648299005606ac146866f078a067404980371cb639c47348e490e2a0c0c346826514422194736885b03e1024e7218e311c52388471e87150bc60c0c13182651aaa221c432808100520e5c42d841f03ea391471a8643036900de634828109ea13dc14383ad059200dc27984e90d12024c1fe825d0751024e0f684f509ee0b242ab85530972183495c809307be1a02344c299006e1a3c34481e31ca51a260f684f509ee0b242ab85530972183495c809307be1a22347c35b0606098c95443ad8d1e0eb40d2468f805631a4143820d1c7a39a434781c91bf11a3e27984e91a2258c41fe468d89e613a41fe804b1cde36a21d6c19d0cde31a4143828d050200ac1d684f309d2344433f46899a4202f46c046819a5a02f46c2467f87fa03ec1d443ad804613d427483ad0f26137c320c0fb047d137e7128e65039a37a21d6c1ed042a008c51085ad07ea0eb46ad8e251cc239c47248de91cda02041c185e30e2a1934475885f09bd0eb632083ad039219fc6a743ad8aaa155c0f683231c42378c18183ac8cff15542ab81ed06460d6c0e48de71be637d4181841f1835190671488cf1abd16b632085ad1c5237b40e58d2c8c8338946f481cb1a4d16b601186410b5a3562320c5550aae07b419183030c820d6c6f183ac8c832f7c6f1829d03c2345a2d6ce21018634821d6cbdf05ba03ec51e402b8356008c6348281051a0a1c33783c5033a155c2aa84f509ee1514104820f034a0c8c3e88641075a0b240158e831cd2395c6b68df906060a745f0818d039e0fd46a043ad8c1a0eb42d6402b8cfe39ec0158d5e8cff13d427b82c90cfe1a043da868d005635643448d4e8d1b39446f9868986060a745f446819d5e00ac6b7467f9ab600ac730464198d20a342aa8545041e1f442ab828104120c8c0d28287078a1a0433f86408d0313cc27483f707fa31a4011804b1cde496c6de467f89ea13a43c986810d1200ac6b78d591ab635a433f83030eda316a344c4f509ee0b2427487931d5e39847288df31d561ed414e876d18251a0672d8e7f03a237b2320cc69050e190475c467f9abe1ed46b7402b810200aa337c66d093a127c0ce85570aa612dc27984f509ee15142748023088211d41c6949301f60a1c14682810cfe0ff43c983a90cdd19fe27a84f70c1a18b4337c2c90fe608fc739466d8aa6151421d44d58eca135430c41e783ce1e62053c45f08c20efc37786b480c7018c56080a71621197e07d8e048cbb22d403846419cd207446fc4637a3220744885462b806e05d22fed1cb1eda079c8c845d782ea59b401883448aef15fc2bb45c9a9862c5c0538ac68aef0d140bc405980b2084215fc067057d15a638186f5043111ae23593ee8a9f077c6ed453985a64d82285c5652c9d09e6a2c82788807468c20140138fae004a27dc48d238513ae233866e899f02fc31b44a1805e5032098c1a1026111a60d1871b05b1115e1a2855e81bf0b9c06f442b804613aa1c4c4fb071110161c8850b13f622e4b9a88b9114a22cc45383910ad210ac05b840488ab0e44234437d82d61fda1bcc2dd23390afe24081288387070c10842bd8a92437a157c74105b108fe46f8e6317e2299a0e1c6fb021506be0d786b680af1284a078056835f19b468f40b58cba21f4500405780ae149428e84a1016a16741a88539019a0bcc205843d007236cc1d587070b6e1af20d6c60d171902d6095853880af44f4b9984a10d7e162499d83510a7203342bb82f30aa615642ad840b087a015c0ce8281051a0a1c08480f50d262d9c0e181af016202d4a4188b5099e153c1048323069a0b0c0d6822d1faa3e9ca0441c38942033421e805705e604245b3819d0aee1a4c07a8287051a14e4205855b0ab2154c1a8933b227a5ccc35f8589016202d4a41804b00920de40d6945b1b5902d60ce870106fa0854a2d8207069e348a02bc4a105e6033421e80390a72102c2bb8351267644f4b9988950d7e086408587010dde06840588207055e070c11f869100ae245415e80b51f7e3c9c05b9012857b3edc78a80b7201102d60e380b5207108fe08581a1047e115c01c81ad021203d413589152365070e2a985890372070c15f836d255a0af45b0423f847e) (q (ReplayFast.packedGroup 6 0x2eca285c48f0d0e12b45fb8b05067647fc65984d3194655745d944ad80461a1c3488cb50c5e326434e8ca9160a142c46d8907010e32cc24186730d7e1fbc2568255218a3de48de81928c5f1a74654868f185e18bc582469d9e3a29d4582810f0d0e2ecc16e941c8d231a3c61786910ca3008c344957b0ca11a46582868f185e1a1c6598bb32cfa51f453a468f960a1a1c34e8ca90d2232d40b1848f0d1e29d49838ca3243e2354059954d17651a763438255160a3c7453a8691196a1a1c3bc957b19651a4658281630d0e0cdc192825511fe095c2538ca8805b19cc016468f866e1732346c0c31fb90c56172826b05d20c54239838b07250b9617292d880271d1c8d18012845313cc2a98db51d1a08a471a4687804631aa112c4751bad076e3438ca909a608943448cb51946076c53a468981f6024a0edc2dd0046159c284859311c2220c0ed9357176508962698ca9044a29d46518bf705a604441a993ea844b134c5828ca317ee08942848c9919a22eca343c67f0b02570c659467f8ed2008c6598ca9160a05ac1338087196a4c54070867f18de1a1c64e81db21ad19fe0438cb504ce242446c93291aea4d6453a466f8ab20c5a328c1931c7d18de01181091365129e78e8a7480c315cc2938e230e8e0c7c03084a68bfb294479d42f980460be22e2c16b05d514c659d821489fb1c8c2e24085864a0212221c2dd27d5107e0118c8e837b06f4221933481e704640798156868f008cb36853108ea05d4b7b842b10264e143f84327867a2f5419b833d174605ac19e833b06622f6c5c9808726fe2f7206ccf1d01b229fa13dcbd31e3a28e212fc19d0342113211bc36b0f9908be01183468453022422f41f78a9247e20f2c08b2e2d074e5f382671591072e2069666837b1024ac5413783460a5206ac331063608b203ac23f1ec9017e27e8326805b03548a6802d00be40ea016c13701aa453401691cf037a385c03a41bd81aa085209bc22901ab008c01691cf04be1bbc8e94075845e3db2016c02d207601d47ef80bb0cde471a03ac02d2076453402fc0b91fbd00b60168f6d00be072c8a6405f8ca200b47b6805f037a442c0e791910e42079202fc02d1eda19447ef8021239617f40e9910b251e319413d9125237245ec18d911d033219340408287046e07dc4bd906300be035442c402d8ca23a0c742867f1fbe194401682290412449404091c7006658e402380752216380c42e8817026e18dc8e583ef238200a420f80988453471c7ef80c7229900b67ef8651006658e402380750a5a3a0c74283f507c2472c016914d03c607348c8910b044208a2016c6511d063a141049125010200b433fd2b911e608a2016c65104124494023803300ea0fa48e083f523960f1488586371c060a24b48885923a200b483141e583ca097a328c10b0cfe3db44cf86508cff43a433f81df239519fe32890e9037a071488546518cfe1942340c02304bd19fe10c866f8046496c8e94655878a3512328d03b1fbe02ec8e341e58e02474a0e5c1cb03ca442c0de91ca8c53046c45a815689eb18a427a464f9ebe3d642128eda8c83587ca4f45df878a4b0a2e8c5ad2412481c362916e8b5b48348b986c10d9e45d22ccd2750416165a299cead05b10bde17b85331ee5155617b801f0a6747641e591de85ef0bdc7b883cd23b50bde1e482f688a3162c22844f7804e1e4227acf5d1cd63c4a118c2ef046113a628984df822e0cec4808838897f187c28b9260859339e416444b98052177c212929a80c303ac03087cc896f20cc0f544af8caa1eb2047c211011e08621d9cd6103660cd41d9441d9d223a643608e9487bf03ecad543adad12157a083c10702e90ea62bb80f902e90b6e39f82da872f064c786435380d2019453a431985d23fd218bc5810fa1099680080bb1f61098e019807700e2128c2928b3c84bb463410ec88f1fa505660ac8d0684371c0c382878e83e3318469841e1a1e643640e98f20836b043c18b96a6831b0424a4940d980ae2a8206bc557116a0d12049c52f0ec20474b83853304d619a43b580330096037a01bc18d1aca35b420e8d66805700dc06c802a806f00dc3d7802b007612cca4f819d096e13d427b84e90046024c06b843516a203341c681e107de06d414682810f2607c426f82c90c8107c62ab84b90096184c00e882b2c7215140a0968f0fe63a1c75a8e451ce60d6c2e841e18056035c5a881a50966527c0ce84b7071a10d4049855709e613a41ff860d292613d427b8281059216b206bc02b004600dc3d784b3293e17ec2a984f50a8a13a468c843f0b3212740da828d0f261fcc0f080d701a506d60da802a812700ac01184b3293e154c2a2809283c312dc25987531d9d035e3da8ec8806f00dc01584b3051a035a0dac4b301ad00de015803701b312cca4f8557050e524a01bc02b006e12cc14080d7a93e155ca494037896600aca4f80d7019a008c33b803681af12cc015949f0aaa101c01180370aa613d42a284e91a3210fc2cc879307d212743f98d49018635c201bc02b006e12cca4f85570aaa008c20380d71c4a38a47108e3d041a078206bc4b3293e1554203855709ea13a470482091d06395c68c81a506461e4c6bc830318b500de01185450cce00ac259949f0aa600dc049c59904bd00de01185550a8a1f44259802b293e154c27a84e91c8a) (ReplayFast.packedGroup 6 0x15d40398075014e3c740f880f7285a011c2278aa9065507c678e80a700ea126ca17807300ae163449385a727721c44a4f943b0112076ca38820908223ff4140831a8047008c0f840d580460352164c02305910e5e01183968767008c1d9423f804608fa3b9c02314b909e601182788087008c02141b3804606ca3b6c0231ac11dae01189b2831f008c0c742d780460b5a3b3c023292d1d8e0118c848e9f008ca27474980462bb233bc0230ced1d1601194e68653008c194422d804608b2399c02313c9051601181448e4b008c616472180465b32115c02304551c6e011961c8327008c0c9471980462fd2386c02318d91c1e0118bec8dcb008c63846e1804631f236ac02317491b4e0118a608d9b008c64146bd8046298a35bc02317dd1ad60118c7e8d67008c3f946b180463202357c02318e91ab60118a668d47008c534468580461faa331c0230fdd18f601187f08bdf008c4d5434d80460d322f5c023174d16a60118ba88ab3008c5c34555804628aa2a5c02315e514a60118af0894b008c565439580462bba1bec02315b10d4e0118ab8869f008c57b43218046281a158c023069d0abe0118c8c84ef008c643427380462eba131c023191507960118c8881b3008c61140a7804601d4039849b014e1c2c35886af01b2067402b80f707721494a2183f7293e17ec16c8cb904e60d3c95640f78046076c24d942f00ae03dc9d2814481ef3c7403b40a781b2126c053820900460df2053c5590f56117c05394fa81b3015c06c81e5253a01d424d81e503b650bc07b41e5a6b61bbc91e40d980ea01cc24d870b0d621abca17805701b24a740ed849b01ef015c2c68f1d00ee104206cc19d077214941fb949f0bf60abc9494075893650bc03a80d90bde18f4252860b08c5036606c849b285e01d425240d9893603642d184ed0256117206cc02301b2022c2f7819d00e6126c2c480ad2e2e08241e0804f0aa615642ad866316761c342ce85052a4e0e5416c871d1a19036604d80750bde126ca178073042a1c042d385a10c7a0224294959d00ee15642ad8321093650bc493807500e617bc31e959d0c5e17ac2d0852903b6015c35f8353003e0b342408b0d01b230e47c48cca80eb4d6c373849b07721174231855b26b61b9c29280571e3a05ec227943b051a3ac48fb4073830a008c07b8075093601cc37986df0d0a0d3c1a69711124e17a437b826b03ca515422e85590ab60c8c4cf820d0bd63fec0e041e5893601cc37984ed263903de011807509360d34a1785470a92152c68d87f700e61b7c24d845d09fe567437986850bd219641ab80f680eb15d403a40f78cb24f44756820280eb126c03986f30dbe5c442d0852900ee008c03986df09361bcc2d084ed08ba156c2ac94550a5250bcb88868501ee4f440bd92ab04d609f41a9807481ef008c03986df09361bcc2d084ed08ba15645b58529285e5c440ed80f700ce0794a2b8a6883cb126c03986f30dbe5c440ed8057124e4e740d6d1dd0792479207bc02300ae16341d98f7680e707942ad8559093603dc99c805700e650b4493939d03b616342088d1b035a2dac956820b0e1e1ac41398380835b008c2c68057093601cca1681db01ee249c9ce933908220bec0f2855b0ab23c74158834f053206b4389826304ee032c02f8a5d1e9a3d441e38f4e835b07942ac855b0b1a015c24d8073285a076c07b8927273a4ce42088d1b0aea168429e838104161ac40d690748a7b008c3fb441180460d341d982f684c7008c191832104ee0d3a0f2c49b01ee15d42d084ed28aa4ce402b8073285a249c9ce81db0b1a117422f86e51d3a079410885f50a7a008c1a683b30aa90796ae584770a7903de039849b0df61b84131821101ee079423040f78aea010424d855b082205eca3680f501ee234a131c0730fc2008c02b942d1e3a076c24d8353003e12040a240f7803a014470c40738936015c244847700e6249c4ba80f700ee126c29485a90b42052c0a08547052e0a3cace846881ef015c24d8073124e362c78e826280e711dc24d80570df61b8402086a300663c742ba8073247625d4b908047082203dc1a4407380e651c41e084628d471bec10886e109121a8c00380311ffa081a353c02318ed1a8e4cf849b2476118c1e08f1d00e51a7606680570afe0bcc21f812b0d2f008cb084691a05602ec8b4468f8a56372a343c4b300562d9a2a1c0230a86064c0bc467f86ae4e6a2e7c3fb03b504de23885bf033a173c3a981368c5f151c2ac87ce86970d2c3e644e18b3e1ab226ed3e303b512b699b9084894f1024214d4c103b50dfe124842886cf008c5d643478bea1a5a0edc023095a32bc1a38ca91e3a015c53a8c99160a076c1158cb283b72c142568caf068e32a402b8c9903b630bc4df86870a4e2de41b38c9d09ba32d21a3c1db185e1a1c5d9837f064a0d1c65a437f960a1a1c0ed8c2f1cea2eca1a3cb050b1a076c61784a714ea12b465789bf06fe32cc2898267255e0d1c64c44a783b630bc58281630d0e4f6c6208079196a02cc46a921f242a328c2708c9883b71a1c0ed84ad195e129c2ba862f196650bc5bc84671766383458281250d0e0cf41248353025118be02b858d160a000c64c44a7894e1a1c0edc4ad195e19fc0ed8cb28a7314e4a0d450b867a579a256c6870a1632a478e8a75160a12b45fb82d3294e))))) (q (q (q (ReplayFast.packedGroup 6 0x1de3a78b2f04b22a840878cf90a2a128a030c2170b021f340508217095a33e459780eb08ea03844e3827900c20b3c0098d0280c32cbc10b80eb08ea160412c8aa1095a271c67c93210e9e13bcabd8061045e4ee40ed807700ce3dda277cc5519d2143cb93406193e60182256c21704b216340c98a34842f085c2c6825903262a8428a8b2f021e38fc3a784a396b604d210bcb2f19f2085c3a38d02842f16043b48003028a48e423a817f10e2085ca3694b088af05041a4420188ae3e1a0f0c1e10402077c7f44327864e509224ec4a303b50fc624e81da81ff03ec297872d00b6047c08e84d308e233e433b84ad03b603fc75980d7003a0ed427784f519d6315c1f88cc689eb33e419e90d7299a30fc57593e689df2f5c4408b9c895b19dc245968d11c2208406780a317ae2f240428b9c893f3f94ae390408187030c76f80bb1de1030e05f80c51f3102f681f8fe3016e3dca011c023093e02f40618f98893f3b7c05c8ef0824304841a4449b8da21b0c8a043fb87f603ec1fd88cd07f600d4b89806d0b0256ac1a443fb80ee160401a81b707f6510495e874d246e16e4a88849a87f7362ca2095b0879b05b43b2823e87930a041ad42bd87f6076c1e483cd057a3d021e6c3c7079a3cfa1e4c3fb03b645847a183c922b5125e62c8d03165e4c3c1314457a3f60f2c8f74447892e076a221c4ad22ad07360e687990f36452a203cef70b3e3bca1fed3291c3651e40964205826a3cb410243f38a5a076a1cbc54b11e21ab21abc357070e14ca0d6c1ad1eed079ea828f0c83ab13d40f38ea903aa3c621b1c60b0c0e118a1adc16b06450bde17b85ce86870c4c29e4315888e06cc3b6430f868609ca111c7470f1901ae22382e90662134c3b0826b04464bcc96c92eb25564e0cb249477021a19843d483711d364e6c391830f00b60c545908a190b7a01ac1c78359a48a076a18ac06528a10c3e187833d28a2110c5e6430f9642110c50c42c98d260d2215ed1590796458214ec57b102615e40bd4217a8b20424983876a83930ff40ed41c18b02115a0dbd29d2882527a07ac49f03b503569dc81da805700ac06a9149018a3f1206ac0c90d1900ae79d8f69018e3b72011cf3d1f8e02dc80f4019843217c425a400f82ea008c01880fb2c720354292951f02b604140ba812b0a4a035400780fb004601dca8f815b07e6006401880710096010410c8215050200ac0d581b701ea0e1c05540f583f61d2200cd4430cc5003e0118175006203d4143821100320704007804d0092086432c827d0e36233406a8525040e555c3ca854503920be439285050f12547a0e4c175006203d4143821100320ba4055951e8383008c0ba8031119a01c20dbc65d0aa2150a011c0231d1206dc06a852502ea03ec15882e9015644dc1cb41b7912605d4143827d043208443ca9262820b1be43314023838206dc0ba82cf0046224c17d821706221a2c028810504320a340e480c31f523e947d08faf06b60a7438a805e8393072477e4105841a04120dbceff059e008c44981c1036e073c839421782ea0844140818e836f05d402881b70d160ad40c741c1859e0d34011418f857a555a082c175020a03ec07a802311260354020821101161a2c028926306220a442f8818f09de0da411f8e88831f0844449926306220a442f88041062a0ac2011c62b042a08440ba8105004601040c781c10aed063e01180d50d3205d41408795031e14944498b6f295a198c10b418f82ea0414011889301aa01040e0868b0aee08541088b6f05020c3a011ce8906b20354292804102ea042407d862b042a0844b7980cd051a0a04a4f802305920b0cb2483630d2644ac2a4945b070202ac3069461217651a40c7402384220a3420389d500461dcca01462b82ea224c345805106c60a043b84407842a084437c86f50ff107061b185251126014406a81750502198c0e04363912601443ca87a28593372411f40d58a4a01040ba8e3f1baa16042ae87910c560a3414083450f9a0c5c1068185050e0d8c4498051009e0b2411780d51da50d8e0ba87910c5637542ae828d062e0a1c0c2820d080e16043e68041068a38fc14085250096011c02482c902b608bc06a8363213242140f190ae8f2337542ae85510aae160471f808e8a4b52142ab816b0aea16242ae808f290a05ac0ba8281050e14943c888932db20d343d1ced3058608b2292cf1d0f46149403b47a38aea168ca4280410c560d14023804b02ea0a1c0b582811e3a01dc24b8749869a0d641618749045a3fca3c8c1750c565214020834502d6224c028834d0f223b4a302c6e70c091e6e4c591088f33078c0e890f6839b463c89a81cd22011e461408287058603520bbc5490aba05da3bcc71b0abd1dde35f86808e5334e425045c5a882076a262c475043112d610c8e8f04210fae07d8e6729260ed44af8557035218a400e436da85a076a149c11f04d60c542e2426f85d2468c25a939b06da0e3c6d984c50c5a03841f5826f05250db64ee843d1c5610ec239838d06da154ca934711841e10f22d3c79b0e52064224dc2070215113e33180d287730ee40ed44118a4a076a195d4a503b509d60fd81f904e907c62ee87b511ea19d207bc3510161032e97c80b080eb033423a868480e701d4039810b019603dc5bc82ae81ef015c2c687690ec5029e3b4814480eb) (q (ReplayFast.packedGroup 6 0x1bc1dc83e3042e0d141a4801d0cfe151c0cd8add135a07f4a1940ff81c6134c2c6890911b2225c242805b01b203fc0cd8ade81b7036407180db0b1a066c56d436f8a8a31a40a0817881b71d8408e84710a5e016c2bf83a9028205ec1a48c69076a0f3c2a8806f006600d423385050a225a34b6b83af11b2225c1ea861b27821be434080da8463115c1d440ff8a2216bc1c8872307ae186c11840e381c603fc6e4410d916a0f7428240ff8e7a03fc57440e3821a11cc2c080e30856036407d82e7260e0e8c3fe836f24b20fcc02591af0916093c16f833128fd11ce9838c48821b016c06c921f11c220840868ae51b9213a4242853b173d0436071810d08570b9c1ef410d8b0203ec0ba84e9021a074e036806f0691043690f963311b1038e2c680d901c6074c6e4409d8b1a296c06c80e3021a02745f3842b17d2021c564442b8b1a0364071809d17ce4c1c5f1921f11c2220c116919e813b03ec2398723013a16342c0842b02f511ce04e84ab2c0e13a490f88e11106047406c85af07e6055c1678ae904ce11ca274c0fb09d211d426c84fd2dad13a661b826715b5137e433954c895712acb0344d58d02003a255c09d260e0e8a239d387173d0f463828680874731241338ade813b036404e8339189631240438ade813b0e8c07d921f11b2225c46188d501660364396960707e61cf404e806104aa0f4461b8ae529260574aa68b9e87a3158c04396871cb22b6c33396a4813b1cf4245809d0e56250a04ecc3715ca0d4404e43a381f6487c470882101b21214396960707e61cf47458ae507463e02086ca5b07a2163408680d887a314bc2c6825b01f61cb21e1d49f238a4af21bec06107da13ba137c26f0e465a8a19cc52314390a962978e0685330334030425b86fa038c564419b821a096c6e4410d98a6066c07d852f01c61cb4b838be1021a242446a80b3045a5aea12dc0e3027a2fac12d8c5303360bd426980fb0e3611c42978761023e02a40508c6908e61414314829900de085c1a4801d05b207f4058906a85331d84297850518a65a341e188d72a4e184430b924304621354391833121ae30c46338c3c84b703ec0718c6917d614bc3b0805b18a6066c269871b0a0a0ebc1dc85112d1a122c46c88e1112e20841e8853b17320e445ca419b81f611c429783eb292605d4050811d0ec21cb42398557013a035ca188035071a5b5a071c0e318a60a6412d84d30336096c62982a5063e01841688828854b314c12d84d31896487c5d088d484b7096c62982a50a464dcc62d84e915cd0a9612d80fb18a60a9419d83390b0212ac6248b650c0512ae2748c5286730a9462984e918b50a96629829903372b7c90f88e111060a92071c7af04b6314c14c80fb0672524c0ae83eb0336148c98c85250e460b3c43580e28337314c255833b0336180c62444ab8f5e2b945c280e287d703eca4981670afe1c6c26984710a5e0bd41f5895f0a061d743af81a903565c1c1c683492dae0eac036433998a60ce42558c3703362b6a255c33918a6134c65e8adb0a12137a19ccc53121223844418299054b08b441c425b94b6096c629806500f1096e62f8c5304b612ac52d425b86720cb443a8a5b063e314c16981110a2a22fc2e28c4d243e4fac12d88d511b2317443488c30eb60a9212dc50904b50ce657483390a3e314ca7e906114ad0ce628f83390af6314c9ae80fd0e464c1c29582cf02f60574071833b1259038e57280e315cd14ae19c851f0a4b314c1ef935d0e4603f4291857b053205ec0ae816712be54341a4811b2e1e01b4288968d11aa236405988c324425784572451f89a60ce61688c4d18a64b9419c8ba289eb21fc99492b30259125e16e8339219a06c49cb849689df0fbc1dc83f6897b0c5c3e681850c7912b610b83f688c70ee423144ab80c2123c12a888b0a71128e09a84998772076a24bc2d302220194127880a8923076c88983f8854b51cc15295e086230ee422f4275862209d206bc55101ad0b969b782e488d717cc31d429d88ea0a72187c33b061d072e2bf81ca82ff1594235414f82fe053a1e2c3c509550e961e283a487570f141d543a7878a0e9a1ffc3c50c7d076e1ff81da87ef0fdc0ed43f987f2076a1fac49103b50fbe24c81da87cf0f9c0ed43e987d2076a1cec39d03b50e861d081da87c30f840ed43db87b6076a1ecc3d903b50fb631a81da873f0e7c0ed43e58c5a076a1f1c3e303b50ef631981da87770fbc0ed439387ea076a186c3e503b509e61f681da80db01b40ed406f80de076a131c51f03b509661de81da842f0eec0ed41358a56076a07fc30d01b101e6a74851502220b4c3ff4061965e098c07f8f1d15420184287810f026a20b4059850b17b101861318b2f19da03fc78e8aa10b1a018410b84d31d621a143918c5900f220ec96482592472076c033849684b3271c6628a311a01085e07f816b09a616346818003031a12f207fc263042e03fc5978cf9010e340a10bc0611a0903fe59784d319da33e490f88d50166290413182170e9e0ba43b082630e360184331834d216a03fc0c9421799f2487c46c93290a121a24550810f0269053e2c0847510e248e4a498d4501d501861318b2f04b22a840308c1105a6415a030c06104b22a845978bd9294e0b843288d0280ef1cfc135814f0725018612c8aa100c201dc3eb8065092d) (ReplayFast.packedGroup 6 0x212c40b8845101a00a479980f704123c4c76d80270342114c6958d27056a17dc26686550f2e0a1420a8f4b013201ec000807d1dde0e6c17d81fb04d21c4c3a98203026a0e1c1f284ad0f6e0fd4057439b80523ccc07b8edb04123c4c01381d91096205c15a8797082a026403e8eef00f6114c266884d100e06fc2638f5e856b03840ec884d100e212c446881710921cd4422880d00523ccc07b82091e263b6c01381bf1ebe114c3918f551a4a34a47ac864f1c260e6c04c84bb00f60004041807f00fa3bbc1428f4b056a0bec263d5cb040e3d842e38e151eca1e047ae42b584d20cb438b87b92c32131a0ecc0291e6603dc1048f131db6009c0df8f5f0bc24842014c1bf03da00a408541c38f0249a2014c1bf03863d6432780288387070c0df8f5f1eaa3b6c2fc864b00761e5c77c92910c51070e141841500523d6401d81bf1ebe3d5476d85f90c9614ca014c1bf1ebe3d5476d808100524a1c40887c905061744aa141bf81ee090437d8f64834f3d547898edb010207b4422884b0f92205c0ec84151eca070c5b795a11ec2069c3bd8e031eae3c9402882b5037d114e30187af01ee3d547af8453041217e476d8f330102192c25c8f5900760a0c299c28d1e964a4477c448195560272229cf5f088b3d9478980f71db6009c12086bf0e0a1bbc7ad8f61084219146d142418d0203de79c80f704823d842228f5b08a63d7c362857900c1114e79c80f7088a3d6c37a8676888b111479c40f79e7203dc2de4445818e3b6a1e3cf5b1eba3d641e385ce81ef3d7479c861701ee1844030820d0d923ccc7b08f651db63a2424080b90102167c7ac8eef0bb2114c29984a9082a0dda07bc6171eba165479c824f1ebe1b3c0308f551eca1bb47b080f701ea19e43008f5f0baa1b3c7aa87af0f6a3d8c22287690c4e23b4468860b29a518a61418f4a8c170a340d4874b0786193a222c0ab1ec903de7af8f390d9e01847b286ed1ec21914300824f048e175431280f7048a111435588fd06ce3d7c46894d30a42193a07bc0611e7203dc3058eda8b2b16547b2461784323ce412980610c231be47b2423b847609022e8c3031e9516562cf8f0084833ce476d85d11ebe085412085951eb5090630386e90482182e05c8eee8ba3182c2e88eee8c173ce405c8eda8c071f1c7b245d18dbe2d2c79c85bd9db6031c7ad45958da201843738f648af31bfc7b24577893a01820d3ceef1e66069c7b04563813a0c2e239830a8aa300c403841f983f20272239c55108e5155e08483aa8aa744c417e915087db0fb41f784a2840308042e745518aa645520d1c1a303424dbc04e830b0aa2154e17f82fd223d15460d181a126de02748aa830a8a97466417f91228a8f3f440628f488a8b104428e83aa893744fc24d91a92275150e82590470d82412229dc3f30a460eaa29cc0f50d0114ce3768453078910b6037842c8a03140409e81da865715cc3ed832a8a5b4e8c04e452b9a360d5a275c41107721242267c07300c111ee03881da885b01b400e427b8b46056c24684108127024c04e40c184aa093436a40bb88ce0184246847b04f6030405d84cf0d861b1c21686811f9910b623186811f9635546ab85e9121e10b45e244cf817603043408fce84f709ec7ce80c70d0240a213dc0610d961b0c363827b20aa414406d902684f7018436386cb091a133c13d84870d0240946be8d7f0bd2243c8078f950776408401484eb200a083480d864d010208ccb7144eb8bce5ada267c4670d02075a13dc27b0d02133a13dc4eb0d023bb2061cb5900ce030c1928a870d4a09ea061c6d30d4a155205ec0c30179149618a834d093d12b610b81da84031234100448b85f61652240c6e30bea10d40db95a088731744384806084cb120424586e4847b181c11e425b82b63ec40ba8265018a3c3401880471b9201c20add0c502b6421c256868082b712b412d84392822056c331443984b612b4342815b887241bc0ad90b70bce00bc85287af065d096e256939482b710e40ad825b0422036c862425b8872056c08585f304b65954a97817484b710e40ad810b217a12b40308623089a10dc12d86632189147e12c88b503b512b60ad84390386431221cc15b214a05d414084ad031f063c04e415b82b6082c007415b82b610e4277c777043110e6104800e82b713bc0ad820909de056c10590c5217e01847d6906f004e429437790c10c8a13f48618da3082a10e43cb817489fb17843da884f144913be03084ef210e082486287010116211c83b44ef8486003a274c5750822168a1adc35b06060272256d07b0606424a255c8b5139507c6181864b03e105f60be870b00c111ce18d809c86970dac1a5447187da0182137c3e5095903662bf84d30e3609ba04ec0d9013a0b74a118ae888af115c3d88e4088af1c6c16e81250ec20ba47208da9116a460403843e3993e0ee4b1c807108be154c45a43dd8a8e59ea1eac0cd0f950cae24e832a875f0fdc1fd81da87530fc419543a384c64a4a12dc41107e2168a0fec255163a1884482419b88120c4207fc035074d027652d809d1e3a314a071c05700c1036e3808680813b163452d80d9013a038c06d819b04b5036e52d809d01c61d8429780db0e3603ec63488b481b7296c04e80fb0b1a036c48488d5114e038c3b0811d08e214bc06c8c690e36047c28283af01fe))) (q (ReplayFast.packedGroup 6 0x67410f80e48053067403683452c59009600e8521003a527c2fd803b01de098c0db821f004a00a4ad38447093a00ac34285a48057167c34080b106c900a6012801d293e17ec01d80ef04c62504084821f036e1a1c0ce80730052076c12c834880531684949874105061c6c0ce826d00e258e445a8685005601fc10496c9069a0c54161823f0052097203fc07f0e1500aeac1802b0586035e0b5834c80ff06741e6838080e700942fd803b043e0074a4f80ef04c616844a08109036e1a1c1dd83db00fe036c039407f8de6244a039c5a10c0a1c6c0ce807f0a0a048411f849b00e6018203fc71b0a065bd4039c073037d00a601491208057196c30782d8804b007431b949e803b00ec2fd80d70a8a007414380f70756009414485710752015c26c8684804b035c2b885fb0076151400e80f707560ea41f882870e361a1c0ce877f0f0e147c1a4401d81ae073400e83f108ea15c411288132b9219ba00ec19d007601fc00e80d7039a0e7434385fb0a8a0094351857107520fc402b806104a60194342802b10261f2c21f949308160a3414083870f2652dc1f282d8805717ec01d80d70a8a15c400e807f013a1c6c343819d041a083c258838701da3cc40a4802b06061edc79b8281069103b601d868700e2012408640d980ca094c17186210a36036427280ec81b3019412982e30c4212dc74940258ae20ea41f8805701b22a9c38d819d00ca0b7401280712c7222d40b6820f087e102c05740d9813a0c9402b806104aa0fc40ec81eb14322a4c2b5818302c64ba419b84db14960d7c45e80d883d70c9403081eb04a236fc50a41eb941e4f3c54741d980ca0b7496280252c7208720e6c0d700ae17ec01d83ab039a134c1ff41cd81ae007464f818d039a01a402b806104a63d0a0e6c0570c4601820c6c0570d01035e00e80d7041e1dac2fd803b043e063440981a7832605e20c6c5fb007604241d5853881af00740c9800e803b00ec0ce857f003a035c03680e681db07ac42a877481cf03ec1a440d79e3a007402d857f0bf600ec29d807f033a0e3c1d5810301ee58b41a480d700961d5408183b526be0a0c391908d260e027407380ed0c36188c03080cd05e606340e682090e0a0d34185418d9b920a0c983818d042a1aec3998438831b0824382834d08e503b607680610d660ffc12991cd230a45bc1818209225d03b606682f32d5e119c07680f387a6135c1eb40ed9136225c41088d92d1a09dc66a93a71649039e28b86250ede248492f84fb07ae018423382f2803b03b400e857f0bf600ec29d807f0e361a1c0ce80fb0e5a0d241f5811b04b2464c0ed83f50162039a076c57f0bf600ec0ce80ec803b15fc2fd803b033a0074076c3ab020603960768348803b03cc066807f01ea007437781a6803b03d40c680f3007603342bf85fb0a7607641048701087e0394206801c83b303d40c680cd0afe01fc409871b0d0e14c42af418d807603342fd855d031a0eac07a87ca834f0854ae5814881e703342bf807f2d5e070a00ec19d03b612b427f825905b200740d380f2838702c429241a785121a6a03fc07f007617ec10f89a882fb1234311916080ff069c0be807f0e3600ec2fd8687043e05ac0a3855f085e06fe0588148834f01fc10481a18792399a0bec07f193e0fa40be820f0412204c19182811ccd05f664f83e9007601c4023819b0d0e1c6c13c83bb0a3e068403f871b0d0e05ac01f86b902f90686066870b0c1e416410a415d8d660ffc86440f785120a1c98c40ed807617ec29d811b26be040c144815681cf00ec2fd86870a76494a057c3870d0901fe07383d501ce17ec0ce831300fe085c3d3855d0a921c6c01d8687015e137420883a90d0a0e241f2851f0a0a140423d40af8a9202ba073c07f0a920fc4057d5571352064a040c68106c901fe2ae803b0bf606341d5405d8bfa3d12014c1ed0636027418182ff22f1009607b8681000303dc0148edb041e3d7c1048f330c9600047b18f550f6a020425c8f590bba1afc0f892291e9623dc14088171df2009404c84150c8100a600080f71e26090414880291e6611147af818508ee1bdc76d8f5d004e069c47c402984821afc7aa80011ec63c4c2f280f704163d7c76d87b5004e13f490885b10c8a21247b092bf0dd61bbc02e8730800306fc7af845301ee3b6c057800108423d6c014807f02ba05ec2ba8f650e0a198a014c1bf1ebe00a479980f71db6000407382091e26076442688070bc2191c3bb867480ff00a479980f7037e3d7c76d800101ce08247898f55004e178419784270836090c6928d290a8221e444188d506c202bc0148f3301ee114c0df8f5f1db60004073817504123c4c7aa80270bc20cbc2108f5b00fe0cd47b289090b3e2f4a000c07f05f600a479980f704123c4c0578ef903b22134403884b102e21244138edb004e06fc7af84530132000403e80ed1dde12ecae58f611c2a0a3c7b281c31eb901fe0148f3301ee08247898f5503b2212c40b88490e6a3b6c01381bf1ebe0cb4073809900fa01fa073cf6501ee10843398f5b01071c14030407f9eaa06fc7af81d910921cd40148f3301ee082478980af1df20cb43dc87b3109a201c4258817104e3b6c01385e10e46090c6928d2901320004041807f01da039c46288c70a1e22dc40f80cf0986119c8f5838f078e08ec7b040af83b2) (q (ReplayFast.packedGroup 6 0x87e9b5809c843b1afc655421585f62cea109c09d0d7e46d2103c6bf230d080e71f809c83ff554c04e41fba62a02720f8d139013907b6a17806083d71afc79441e9862602720f0c2eb0139077e3d4809c83b31e9c04e41d58fc201820d2c7db00c105ae3818060829b1c0403041378df2018207cc6f700c103d637a806081e305ac04e40eb84d60272073c6bf0d09035e35f863c81830bec11740579cee06941818e4c8023004405788b480a301441f88f1d193e015a05cc24d04aa03042aa895106a5020602393f91395015e02884930162014405c8057010102e6028859f00a2015c26a405180b2014405c96f7041e003a05cc0b90325014602880b9032615fc02c96f72aae44ac8d840518422014429c40b980b2367406b825f0171035e06b8051019a016407c803d835200f206bc051019a0fcc02c80f501ae096408d81c900b21c6c07d97072dae31a423e968081af15fc07340cd8afe2334036806f07be08c2028c0cd00a2135205cc0fb026d0146066857f00b20f14204844108ea014405c809b020a199c030846701ae186c1298ebd06e9035eb59806080a302e42bf8059019a0f14204844108ea01446ce84b108fa05040a5813d029a011c09b8c6908a20d241c380330cbd02e62bf8059019a0f14204844108ea041402880610172068c06b8141076a399c8d88051019a01841e2857f00b210242208475020a02e40d180d70282399c04e8c69029a162c18580eb243a22d4307871d071903ae05c857f00b203341e28409088211d4082805100c2068c06b814106921a0429a40d78afe0164204844106ca083c105925101d6035c078803d0691035e444921c817315fc02889a90699014664f805080f735c46c880b91c8901460c981d500f603340ea857f0326555cb36912b00b20f142048441001e083c18a80ad00a2035a0eac57f00b203341e28409088211d408240eb8c4603aa066c059019a5b5c07d8059019a064cb7b41cba2be3d241e5916e824309d41b440d781ae04820e2d2f3013906fe066807e83770074388419f88220fe20b7c78b0f0e4f1203ac78700e901fe03f843c81971a3c065414f870e182431c40dd826a09ba065c6b304b5030e01c855680170164005809b266a1722005c06101ba123478e858d00b20074065800b02de249c159814f075602c401a8039206e3bcc7fe80c2801700440cf8017001602b44e5900b202e071477940cb8be617b4065854282df018406e848d0b120164099805303aa16748c0854480a715fc99a9413081213cc02983bf015a0b640458169039605bc38f81bf013a0c540dd41338afe12c409941d58162016403080dd091a40dc78e858d003a075401a80391de6174c7fe844d0187030c04e41d58162018424690371b123c742c4858d07560a7405784ab1de6030c0e6d6c90139037678e858900c215fc02c801d0742104426e83a9073e129c05880bb0d02084402084c50432075c32c80af01ba408c82584070d920eec82340dd80b202c40e181d701ba19747a040dd849a030412a80dc838738d46c480b91acd06fe1bd834c837745fc8db8303225103ce2468375103a01a4311889701e506e60c9815a834f198c999863c831b05040ad403b8e1e00ea0c1c8af083d05b618d856282433ddc88781c521d901ce2f9807281bb02941a9405580aa0aec06e402d864a00b2086c6bf0cc5041eb3686972925040e17d834c81db03f4aed40b78ca6103a03dcfb11e1a02dc800405980b20f9c1f4801d020e01641f383d907d20c3400e8103003a016418683e907b20f9c076801d00b20fa41f384f903aa0f64186806104a6043403d40ed81da1c140ea84f900f6344c086ce391b8e077c68e410791a60f440f041038d021c14076c2a103fe01ec760854f1a9101ee11081b880e712cca978c6880b3040c039807b01da15ec02c801d04322dcc2f985de81db00741d284770431016603d80730206007410c80590be6122437c80ef006a4f441b2407b80e6040c37e870500f6036c2bd81070bee132c07790eb000a001c07640db803a036c085410780f6040c07286fd00e600749ae810b020e03bc01c876a820f15ec2dc8207032644aa03dc1030e0a1c0c03980e5003a01ec0b580f78af658b40d3407b874e0e946c980050b6e06ec0f040738206039400e8435086610bc2c885690de21c1408380d702f205ec0448073003a042c20a80f701d607fc109881500f601a47728f211f1a13dc7c74107803a0d4408381790d2e05ea083c16b03860c5464f88cd233243b40ee91e68207039400e88ef0d02164207bcd711a9202dc6c840e58aea03942f9843501de0e940028007006a00e40838b730b3e03b2075cfed20a602dc7c540e58aea039432a8b7301ca19540ba859f0aea05ec0b480a118d200740858589130e0c541a682070b8203ac002803501db02b429240eb8bee119c1d580ef00ae01843a590d123d242cc360945c81cb0074758810b0aea039489595572302081c2dc83aa81cb0074758810b0b12167c07580e5069a036c18a80570926032c03086b901da0eac01a849e81db16e42f685bb040e10740e540e59d6201fc2ba816b28da06341d340db874e0e94003960480ff007410c40738282327a01dc1e900c100ae4ca8348804b0fbc030401d804a0074a4f85fb007603bc014801d293e009408185fb0076) (ReplayFast.packedGroup 6 0x15d402881ed166601d4237808116421cac03f408180ea11bc762807f8aea01440f68b33099e2b1c2e48045053e207203ec57500a207b459982e100ea11bc0ad806700fa06942ce8b35080a2c841fe88ab00fd01f600589271f0e2c8407f845480eb133c58b857500a207b42678ce1001601d4267858d000601f43864075801615d402881ed1e3a133c2c68a0d20ca29da028cf1d099e01445448051099e2c5c03a810f0aee146423384cf2986081203ed67d17690146005807d161e01f478e8a190aee01442bb806700fa133c2e4844916410146084805080ff522c563407d8aee0ec403a8467014a01f4b1188b110423e0203ec00b028a002c03a85771e3a07542938a8119a616141698fe080eb002c35384cf0dc215dc03a88c929160d4a03ac5771e3a22c4421807d0d460ae403a407d9156225c2bb83b11e3a0c8428c806715624cc4863839480eb2544070831e80af002c08e83b90b1611c400b84a30ec20bbc93b80350d525222029c1032081014628e857501ca1342020c00b193500fe2948015801600543724017826a0df200ac00304ed00461338bda8017030c02880150016123405c400b80a2094c3bb8fc9002e408c0ad807d03ae3d0400a801122c2105401f861d019a0ddc0c9800b22b1005e3bb805104a6005471b807f096211f40208053016100560718015021a005a01fc01100a205f200bc051002e1ddc1299168802f123400b801500a202ea00bc017007e015c77280c70eee151a02bc03f00a2004400b820100ae034c06480c5017e096c2a38dd31f3e082c21b80891f823f9417f822e80af014400880570b9e00e400a95b900a200442e7839f01c60ee40ed83f30326032a02bc48d007f014400b87771fdd005e07c8015ab7215c4028840925f210ec23e801d00ea00d42a285a3002a00fc2458089002d00fe0288571081210ec01a866503363c744e5401780a215c4204843b00ea00d497c847d0a8a168c332801527da365c2d080ad076a05a4258847d2b76004407182b301ce0c541918403007e0a1402b40158ae20144204843b25f211f403a80350a8a168c2d08665003a12c4071808108b63c7407880ad002a005c0fc80af0422090407380892afe0b94091408180a206f203ac57100a20204204843b003a01d424680110c260542040d2f909624a1203ac01100a2104424c40118186041c14c857f0022014403a808102de0e241d44081802201d43bb8011010202741dd88cd193d02760288fef02620372040c0510afe004421d8ac50256050c0c94061820650a2008c0110eee0182008c0610022027409980510afe168427683a9091a4ce478e807f0bd20e2c303941301023fba099c09d00220184028804101ba04c47f780470bae0f3c0a0819282630954126848f0b5103760289169091a151c05dc0cd0326096a04ec01100a23fac34880510a6d004606e85e90afe0184071805102660104057809d0422007484f8e2b0cda277421d8ac52cda25cc2a680bb002207cc0a4409d81ba15fc0308051013a10ec0988889001504c603080f981c6043204ec215013902ee2ce8785234d004607180110d25018604e80bb00c10376028807e8177014407c80bb021608546ca409d813a030e028835e817701440dd406180a2018204ec09d0c0e01440999284813b027424680510173129c05880ba813b1ddc08380c3013a15fc11780f10bd201440208211017227740ef81e9007204c41f2800b01ee0eaa05cc1070186027407880510afe08bc020814f0386051c0eb80e1096217a40d0843106ae096406e80b9193e3d020d0c0f10afe1de20a7c57f00a202c420489731b0e377a061c051041a00744ee81a0813b1ddc028857f013a10ec2a6866d020e17a4175972c813b15fc11781070bd2038c061839d229e1ddc10881f9007212c42f480e300a2094c14d8389029e44ec306839d013a197c11f410780a21ddc03f40e388ea014440981bf01c6041a0dfc05108ea15f49c88683037e56e400541bf8afa014423a843f0cde1d1c06b862e824310441fb40118d7e004204ec121013901860df806081971afc065423d8d7e08f20a7c6bf029d002e35f800a834f1afc0d340db85f6036a057c6bf015d06860d0809c82bb1afc0ae4001800201821d6c6bf11dd04ee35f813a874314ac04e439b87da01821c6c6bf09510d0e1a1809c81771afc05d407780ee02721c5c6bf21a10e2635f83fe86570cac030435786ae0272149c2930139006635f801887030bec8d8437b8d7e12d21bad38f01390da635f844e86bf1a7403043518d120272172c2e501390d1e35f8346837b1afc0de434d8b32027218ac2fb06290cbe17d83b2811f0bec047432d875a0272191c2fb095d086e10d8060863f3ff404e431b8cd20272189c7950139010e17d8042861b132403042c7858e0272185c597013906160c280608037006c04e423985f608e2181c6bf23250bce2c1809c85d71afc48742d98d7e245a161c2fb0e89037e06f809c85770e2c04e42b5aaae0272155c6bf05550ace35f85c2845b0bec11642a19c76027214ec6bf09cd0a4617d95ca851f1afc93d428785f6257a13cc6bf2dd509d617d872084d73b4404e4269863e018212fd2fd0139097635f891284b326a404e4251a6de0272120c53d013908eeb1b806084631afc5b7422f96e60272112d36d0139)))) (q (q (ReplayFast.packedGroup 6 0x2600f802500ae002400b80010a2a01f42c988d9009a0b3c14b80e100d50136005801700ce014400082650099007e005802500ae002400b806700a20004132807d003a583c00f804da42608d4088805d0e0d007e00580170a2a0004012807d0b26236402b8009003a583c026805104ca019c00f9329112e235c9218125059e08fc16b821b0f06002c000801705ae019c02882650d6e0e4463389fd03c63cfa035c00b002e019c99485150002449c097812d02220b5c02ec3910d6d013603c8056801301ac02b804d002e019c03c800900e2020c02c81370b5e583c02e4079802e049464f407180e20026005801700ae019c028800104ca009403e80092806007c14a82cf054501c6005806b004a015c026801700ce014400082650a2a01f42c988d92652225c0418059026e583c02e839113fa3cfc0f1823480bb009400086b10bd6091c02e406b8016009402b804d002e019c028800104ca049464f8f8700b23df41c8960f00d61ac407a82cc80d7005c0338125193e3e2c000960f0e76189435a4057802e1454000802500fa164c46c93291186107c1d186cd00ae1c6403582af0e56065a035c13508e24e6a02bc00b0002005c4c786a6809b002c00086a6804b005c026802900ca0092026c1090099009602680e1004a015a026c18527965c6a014c001015d00961348001002e0b8c1574001802e049402881930002160415a802502ea00042c0818505164f2c0bc402582ea009400081851baa4f2c146830d029a040c18a909920da07748574025800216040c281f70f9d00060008051002e049431b40018016009400b851505e2164c46a80b3000200a42858bdc8053000459a40258052000601280008093064c8484025802e0144032849700f22f52000c00b19ea009400b805100d60b74032800118123784569400180d6005c03282dd024a0144024800103263c0c75f832505620c4a024c017024a014464f8135009201c40c991808093005c16e812500a20124026819305da0ac485a8db10efe4262035c02500a201ac67e8017024a01440c982e9002e049422b406b802e0144a7488e11106020403583788103005ca7488d5016600945ed850b166501d6199835c804b020400b802500ca01d2012c00b01c2005c170851b024a01440c9869f05e243942c9894500ce235458688a7090a259c0ad84e3004a2c540d7919a80eb005c17080e100e9020600b812500a21daa03ac00b0ed2005c028805726ca098202bc00b002e0bc487240338b0251b200bc05100ea005c59480bf0066015c1a8808100a2303405c8bd480af020402b8051299a2f5205fc00b00a24d9a05cc11705a2507202bc051165100d605683108067002c028802904d24d9a014c05119fd005e03a80290102014401980570f5e005c0558085017e00d405c40bf810e305205cc0f101f60204215821f063603ac2fc801d049e36747dd81e1041a082481640858016051200bc00b00ea015c01980290102134c00b8cbd010a0d445fe401780ea02040148057002e00d61278880802f0204019802906a20bb486b8bff00160d4417a84d301f602e41cd8017006a0f0a05cc90911c220842428b9301463e0202bc0330052020407d80b9017e09a4269805706a2305a02bc2691212236444b88d5114e02cc242856502c60cdc963949d2b22305c6718cf309b60a9402b805b044d02fe00580810172242446c88c311aa02cc242802901f6014405f81850b02031413381fb295605dc9aa815b258e192439187cf0ab6055404d84ed07e608ec12240c592122354059867d018703ec11240bf82b2372205dc00b177502e6005814504d2333a019c08100520cec019890911c2220c41c4033801600cc26981448067002c65e95ef243d00a60058b0f0052242456b88e1110600cc41c8080806700a41768080805300a429780fb023a0a94049810306321c6c6348f108053002c07d80b9006636742bd85230ea202ec08e82e7067204040778029062a0c6a05dc08100a20c9a019c0b90662020402880bb006607c4193403381720cc405d82511666002c289808105e2164c46c8897118603ec59a8b0f1642121447d872b054e0b7c1f994b515ae1cb43aa831b006601b406f40bb8102371405ccb330a26020405c80bb05be0aa205dcb3301764c1c0ac867a8177002c28980bf010102e60058b330a26020405c80bb017f0bc4a1540bb81e24b4c983815881732ccc04093d72d3d02d60058bbc815f01440f2408180a202040f2409d801611ac06d408184e60d3c04080a5013a2422040c34f0102029448488d5016625a41a882ae814b002c353408180161a9c139800b069e099c289808105e2164c46a80b312d20294366821f0e4616bc053c3f3267d0296005834f0a2602041788593013b23540598e5d0e310206133867a80af14bc012805680fb002c2b385650d5d01d63518051153601d4242807e80eb01440c9807d1476092403a909080fb01440c9824300fe12140ad807d004a020c0b58059193e079a03fc00b150101f60288193016202d47f88083200101d60ad8083001d01460058f1d0aea01440f6858d1e0a01fc03e858d00ea000c2ba805103da2f6c16e94a680ff15d402881ed0b1a01d403e8003055d01f6005857500a207b40a24075801615d402881ed00ea029c5854075869e019403e832b166a) (q (ReplayFast.packedGroup 6 0x235c96488d5016615b40888075182a142caa68aa50a7e28fc10f40758ada089a02fc087007f037c02f8513007e04441a9824f0286062a02fcbdb007f2ccc08880df0ada3fe446d89070172017a016c56d02221ebc0168075017e00fc13480df1ff2236c483805f828601f201fc269005a1ebc03a82cf166602fc19e814a805b1ebc055802d007e073400c82cf055e1b342b680df1ff2236446182a70e5634ec5e391d701c21d6c02f81752312099c07584a4805b1ebc00c856d005a05cc01f80df02fa053435a935d072d05363d7802d02e605f401f8019029a144c957839482fb00fc3ce817d0e5606420bec4bb0f3a1ebc13b81910a124abc19441738f5e00b400c817302fa1cac1b3417d8f5e006401683670bd605362b682cf252615ec084826301c600fc7fc814d11b105ce3ce856d02221eec49993090b52037cad693a11ff2141c94986b4805b0b3c0164159817209ca03ac2cf02b200b6192802d02de082449a888300ea020c17481e7239a050c67e415997aa020c2b68111059e093c0a888e111b6220c483836102fa094c19886a104860bb414d80270389052e06f8a7c827700e41664133870a15bc16c8262825705c40b9820082430ee42238120812352fc82e408b8be20684259820080f7111c21440198512090c00c404d85b2013201dc5f1021900c624a85810695009e105820d21c2186c01d8e451c8e009c003808b012240aca8f836500f6119427684ff07720b6478e84aa804f082c10690e10c3600ec018812b048e0f7481583650282064c64f80268063082c10690e10062082c1c08e451c8e12040eb96d92c7a0d9203dc13b05ae009e10580270063071c87f40278b36162404d8059041a082c00f861b00f60d947e883e1004e00c400c81dd228a052c02582212a9e088c17c4031a2be176c9ef8a25109622341cc889d028200c41364131888e0aaa004c009077a0f9411b41078be606ec0ac842882031d1c82640498822111c02440bb84864512054c2431e81013616b805907720d62024c3b9058100a61dc82d6801b00a400682d103f6015a014c0ff00ae3c74042807f001a0cec12782d3113e0d84026887b1c4609342238106801b00a4006807f1e3a03fa006c131005201fc024930701f2142408e842b049e007c042852f0ec20bbc07d8747273602a400680ba819308ec02b40bb8b0216343e683170102199c29792770c36062a024c02902660324024808480bb058c19b81f280933c74080811d003e134c07d828f2e0e0174470805b1042078c05d40298052021411e82db024a093c041824300910b6e16c8131026a0ba43a391a324ee0f941de836b05b60c5a11ec085026255ec026400189de00020d3c23d000103ce079800082cb069c000407382ca0002005c00b00e500b6016800081db002c07640d981b200020aec15d000107f60fe800081df002c07742d980160eb4000413b8002002c09d42d78002002c1c6427b84f60002166c00b074d0b0e00583a48583002c1d742b9801612420dbc00b036d0ace00583fa8557002c27542a98016444a00cc00100160062153c5a700010a8e000800b06f50a7e1b48000853b00040058346853716b40004299897e000214bc00b065d0a56005832c8317062c000419183220002147c00b058106060c08000851b0c7400042798b1e0002134c00b26cd0996181800084c313ec000425d80163c1212ad2790001094e7bc800084a34224000424d9b6e0002125c767000109260058762848f002c209424585b20002121c777000108fe49580008477002c1614235a4aa0002118c72f0001089e9398000843b22ec000421ba3e6000210ac2ab0001084e15980008413343c0004207853a0002100c00100160a3a0fdc829000107ce47f800083db002caed41eb8016527a0c4c189000107a600582790001079e000800b04b9078e59c800083c3556400041df801654920ebc001001608c20eaca830001070e4518000837f59ac00041bdacde00020ddc21d0001069600582130001068600582070001066e4ae8000832f33740004185a76a00020becd5d000105be225800082d752f400041598002002caec4155801654ba0a8d4ff0001053e0058458829b2614000414983d600020a3c00b0f2d0516adc800082871884000413784a60002099c00b17f504c60058bfc825f002c4c1412780162602091c6710001045e3358000822319cc000410d801616ac0004107801632da080c00b198103fe0058cc281f3002c65e40f580162c2a073c00b160d0396236800081c711fc00040df8906000206ec4870001036e247800081af1b5c00040d38db20002066c48d0001032e30f80008193002c53f40c78d4a0002062c6db000102fe12580008173093400040af81ce0002041c10d0001020606b800080fb1b74000407980162e22038c00b145d01ae0058bb680bb002c586405780162c3a014c00b00520512028c00b157901360058cce8053002c6678125003e056c7118192804b256c000401f8002002c24789290002002c24386a70002002c78e848715022c3c08782dd0c61005e94280008013537c39c83e5024d00060288017024a18dc00086cd002e00a40048723024a01440c98f0911d10026028800900020792004c0250002005c03e805700ce00242bd801f21ca441411a401f8012007c1678109052d) (ReplayFast.packedGroup 6 0x1042e2810680330034005824f01ba090c8114017801600343d78111005a162400b80bf048603742ba804d01e2006402c91631c6a069200cc00d00160134078802d0aea005c06e8243017e162408887af00a2458c71a9159100607a401d856f00e604841c88b2101460cf400c804a80e70034005824300a2005c05f80dd016217248114051801a005c0cd805101622c5c0058243002e00b4270869480a30034005804d01e200b42ba8f1d01ba090c00b80bf0b1204443d7844700e6167c8458e45100607a464f81ca80973c746fd8a92802f003406e800b001a00b40888017049e090c8454027803a000200bc7af03ae005c121800b005a01cc127857500a217a42f985f50b7e4d1419280f128da01fc42287c9010a345403a80270b3e458486e82bd009607e4164404b8096071c87d4027804e45ba042c02d22ea167c8b2407f805a01fc2cf91590942437203fd15f0942438203ad11b005901ce0168575009a0ad2028c04d0f5e043407881d70b9619641a1404d801a002c127832502de0c54a1e402d805a1ebc14f403f9582031c588402d8f5e020c006800b064a00b4078804d05ea0144006800b02221ebc15882ed23d2097c01f40518016013412783250f5e0142026c00d00160c94078824f005a04440c9825b219605e46de90911b8200a416c820b03fe04d40c782b70561005e32980168017090c0054015801a03740dc400b8016040c00a40439212003200ac00d002a01cc026807503ca037c00582730172010c0d9834f1c5a173416586a280eb55ec00a4073801a002c0398f1d04e61a8c0d9834f0172043c0b181bf0dc2037402f844722a101ce09b8073001a044420f4073801a079406f807322ae4544082915280e70c540054061810645a2026c04d00160304005813704e606cc11c404d84e606c438c4019857e0032005c00d0016079478e86a3002a149c2ba85ef09a603c4a3680dd069e0c7c07080190ec20ba417280eb04e60cc41b880b9014606d40aa829302520f9410b80748033002c0f2831f01c20d3c2ba80f128da0054269800d0e32037478e86a304e60c3c05182791cba06d402d883f026222b40de86e08017003403986670b1a037c00a804d00c2002c6c686cd2742238446d8821120e01fc04280870032186c0ac807c8033020c00a81350032016c1f082d7016e026c0ac80ce810f00342c68083002a037c2b2803b03d21e3c17a82e90d46536c38c4085809a089203fc00b002a018409a807301e209bc03f81d908f212541d0407f801a163406f804d002a002c6c686cd00c201cc041906723de1304901803b0ca6195c90084290495002e0068061009a01cc333858d01be03c41c7805900161b349d0822511ae041c450817f0dc1002e02c85f3001600542bd933302ca3adc1004061801a013406f858d01e201fc02c965900c101fe006858d009a037c00a8d8d0d9a08941c8808305b247ba026c0f100e6199c0708273001a163448488db120e238441088d724860d3c06f80150386078c12886e100b6186c02680f7094631143664073801a01fc039841f04e6044405c824322e501fe2c68073010501e600692d522c501ce1638015801a09242c6802d083e0abc124834f04ce00541014021801a1634010401584921634040800d055e092406f85132ace235c1a782670aca00540b185870d4617340ad90ab1b760c0402c88c1217610647d84015801a0abc1a78f1d00e600542898231255e156400682af069e5bb4053407380e6003415780cb069e3c74b76815c80e700341a78f1d002a0abcb76867b0d9a242c03980e102ed01ce006858103aa1c8c25e402985b200a2038c00d067e0edc484406b88f21d0c18b40658c320ab41584061803a0b0c09d85b70bda17cc2fb80a102160c5c0a4808300e501760ed8059039100660e4904d003222a202bc00d0a1e03741718143030204dc03281851236248449188a12486207c41a80d1025a106c21280e101421c9a010c0e305b2056a006c0a5001a008402b405181f61c6c08e8093043e0c6c121801d035639146ce875304ca068410984388043018407d80510042024c042402180d6017400f8127025e008403c405d80ba03fa035c05d01fe159c11380b480c3018402e8192804302947a388e11042235405980a3067a0a34aa69675030e00840b0815f0132045493e405d80ae021426980f9014a007c02e850f021e02d4051820480bb3c7403f4051803e022c030819300ba02941928f1d01ce159c10e833500a10176052832500e23c7402e94cd00d501c60528087299a01c2043d4cb0149018603080a50f5e093c04182432121018603080a506ea0c94b2a80f90aea021c3d7824f04f6095c23380f505c21cac9628019215101860528375064a504423380c900c1022e05280c9064a0182043cdc900fd01d602d835880bf058c1a08188807f382c086402d8f5e00b402f803f0156093c05d403f80ea00fc67e407585be017e0f2803f80be082402f803f00ea242446a80b312d20d9a03ac05f0f3a00fc06f802d0f5e02ac2b681111ff2235c96487bb2dda04443d790cb03ce309a02fc03f005a1ebc055805f00ea04443d780f12dda021c6e090a104b6432c02c814b029a15ec0458132829b0b8c35e414ba5a606840f390ce810f037c7874075855e017e03a805f17b501d602f803f1212))) (q (ReplayFast.packedGroup 6 0x4212004c009002a0094018801700e22e4c001801701f600443a3810324d5004600b804311aa02cc03d802107e6004499f402185b20084000807d178100c651d802580060054004804311aa02cc2c0802503260242012c00300862354059858112d2096200ac009004a0052016c23f028a040c00f82d723c500965ea80170006040c0b18269010e012c07d874724d6303200bc0c30005005654d800980063c742b9858d00f20054208800f0162051443e825d0fae005c00d81d904d60024035849502024104018838700c9005e001858d1e3a0054007825d0fae21f4058807900a500560018f1d002a388c02c80032b3e28ec54980a300d203ca00ac58d1e3a0972007c4470001000e00a8003019a003c16c80010162005c041904e801f000c066802d00ce00940f1800e804b206c059808b001d000e012801f000602140a280b1002e0b12016cf1d005900d6184830710f2128448188451d4a034a012c243004900be8588fab00de42b2012c003004a04dc16b8060804b036c01a802e80170094005409189be002a047c1fd001502361bf800a8117142c005400d84e2003201bc0370019005e00b81ae81130bb40054087846a002a042c017043501fe224800c80fb5bb4006407b8c92002a03cd451001501de115800c80eb06fc0064073832e0032037c425001901b604a800c80d30e44006405d88320032028c4230019013e2b2800c809b0d54005404b85a2002a024c2e10015011e169800a808b0cdc00540418246003201dc117001900d6072800c805f005c66b402d802e2a9a013c335001500761b0800a80330b540054015802e2f72007c0171669001600691e91fca10948ee4003800a000422383b90106000c0eb82430016093c8b7909103260fcc02e88cd2c7a45140e890fe800700340058001088e020c02c824f00050016000844701060014121800e800b002c0008393049e00141218f48800b003400b800b0002111c0c98005077a0f94233839307ce186c127858b04860d948168e450cce04ac03e82a5121a52b40c1888321fe073c1b040058016003400083e7049e079c001c24320590006000803b002a15d400283dd02f60c440b480ad007600141ee83110002005403d8c6908220ee42c58003009e0db40cf9527003a081a002c03b0002005420883b9005e00140168003802e001400080150aea00ec06a84e908220ee4001858b008e0f8c013801905822cd200cc03b06221df400c80ae805f00ec000801508220ee4017855107f100be0178001002a00ec0249459006900b608482b88003003401d83b901ba0fcc00083f9031a003400580170b16000c01d83b907e600041fc83f700de01b446683df068a0dbc30d8d9d1e3a037412783dd014205ec21481c10ac21a845938b1f0a120952000c02d03d600ec1f983b9006a0b040838000806b00ec2f682a902aa001400383dd006900b601d857b01fa00741ee80a1045e10a41888291005a042a01dc045008200ec2c580fb014231a42c0822f0486023a022c00b007603ec1ee80410b02093c0ce81b7035606a41a483c108ba117c12181a7008e0af2020c03b0006003400b8f1d01ba2c9c2b2815111b2010458f935d1b3a134c391838f02d62cc2020c00d002e3c74593856502a2236444b85110722098201dc00b001a03741278c9f00d202a2019c11f01e20764075824100660aec03b402f802e000c59a401986c6392c10a866e800700640018243005d00e600691d923c210947f1402f8016003406e824f003a01e47e4401980160034001801901ba056c1278587041e083400e91491c6645647e491190706025404b84230832066401c905d01420f740178041066e058c184803b118224c404d809f10760c449638391022603a2020c00d002e00748ac81ef05062164b7691671222178c04887368077002c2c381630c920c246e74039801a002c12780dd0006083c71a85f502b6162c095803903b20cdc08191508073083c1068281005f002c00680dd049e44648a4835b2261000e121800d000603740ad82190016003406e824f1c6a162c2f982a3005e05c4b2d81ec805f1604050808f0449000e005800d01ba093c121915900020844005800d002e037412790dd22921ca4005800d002e093c06e8fc90832108c32c90dd005e06542f383831c6645242c38163091612848118845109230a495f8113258e20ec05988c111aa0c143cf87a102a244c42da80030bfe1cc48b385f108d1009e2318461193e05041ee4019801a002c06e824f0b160cf41148027003200e401d8243001a002c00b80dd049e45248ac872921b900ee121800d001603741278fc9001a002c06e824f22b20e0c01c80a3067a025404b8079041a44640cc803b107e55340c3815f022a200442e81f50c86193414e9165029e120201dc00d001603741278079041a44648ac8425103e241c022805b057a186c12280d7046643ea01cc00b001a028c19e80dd02b6093c0b189692e0620fc40f8907008a016c01c82bd0916456403c861b048a083421280d721f608cc88c4039801a002c06e824f01120bdc8ec861b084a01f200cc0a30031009e05180190016003412780dd067a08a40ad858b007615242ae8027014217cc100803901da03bc3e180d5032500ee013802d8b1600ec01680ac8077001c0b4808d0b66077a016c00503be) (q (ReplayFast.packedGroup 5 0x21ec4538009162e2b1c2e480728013000c00b8011000e0014296807701e2000419881370012007443d84f50166019cb53800f1781002616782b10006006c0194005820600060088137003e0034011800126fa008402682fd262209f489985530b3e41fa000c01100121c6c0018023001a04dc00f80010346002ca1491e5216a3a7c7508ea300b2166c8ee80051fca01bc028805d08f2082c107806d02da44b48768035050a443c98080550c2a0daa005c315004500060008003000e00443eb8023002a002c00c401580060044003801f0cce1f5c0478b328003000c00880070002167c02c87d7004600340fb802f0802011459980490516009a000c0030046000400a82b3062a02c405e40158022000c00a801f00461f5c14b803880470044001871b002e00340ec80f105e60c2c0118203069a082c2cf82a10002051c01b82948047000c01081f101110036008831f0022003409b801f04864df482d8021008a0bf40119169226601646a68b2104fe2272011c0110006005c0038045003e1f5c599896312c25164590808f01b2015c01d8041110a1d643ab9508801b004409b801f004a008c98892c5004e46ac2a5805904160032013c011003e0c54a044025863e0042011c0070026012400c4021802204dc00f844280330c545ed8b33000e0044087816300be01d40078ce08027000c0098010802f00442b98002802b1634008c009032600441018002802300240c9813702060c540084009824a001e00380091431001e0048003000e3c749838b1900460004588801500b60084031807e802b000c00f80071e3a4c1c58c801715a2008c0008b110032256407d8015082e054c8c083728033001c78e852f07e62c9403483b100321d6c14c401580063c7400380230002005c5688959260e2c6407d8137003e0054b838b250a1a07840a18921120e00fc0624015800603ec2c0813f0232005411740239e3a001c4ac80fb00b20b640108025023600f4011402580063c7401482d907e6016401081c90c36001c00b8ad1260e2c6407d9707164a14349de8925110602345604023800603ec2c083488043000c78e800712b203ec2c081d2802f000c78e800712b203ec2c0801705b20fcc0e9872c802f000c0618f1d000e2b0401380010059005614381a90055001e00b80fb00063c7400a83df009e05444708821026e036c2c0800700b6033c0bd816902ce10b416c80010b91001e78e8dc9002a001cb8781570a5e0fcc04e831502060b6404081ac802b013c0a888e1110604dc167801d05ce08b2003c0030b0213c408e811b027e04f409c8275045a0f7c0158007015a090c01140118486) (ReplayFast.packedGroup 1 0x6001c002801b001200041678049008e004c0198ad28003005c0088007026e00140008331003a03c427a8067001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38826 : (runProg 6 (evenMask 217) (s38826,get4 s38826 0) p38826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6627 := (m.poolC false [30, 63] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h63 h64 h70 h78 h79 h84 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38826 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3325,(R (R Z7067 u16 16) u64 64),(R u1 Z12 1)⟩,⟨(R Z1090 u87 87),(R (R Z4923 u79 79) u87 87),(R Z7841 u64 64),(R Z1090 u87 87)⟩,⟨Z1889,Z5693,Z1889,Z1889⟩,⟨(R u49 Z2576 49),(R Z6400 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3618,(R Z7333 u16 16),(R u1 Z200 1)⟩,⟨(R u90 Z1341 90),(R (R Z5035 u63 63) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2062 8),Z5777,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2769,(R Z6584 u94 94),Z2769,Z2769⟩⟩,⟨⟨Z500,Z3825,(R Z7522 u94 94),Z500⟩,⟨Z1470,(R Z5282 u79 79),Z1470,Z1470⟩,⟨(R u107 Z2239 107),Z5869,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2884,(R Z6769 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R Z746 u16 16),Z4481,Z7708,(R Z746 u16 16)⟩,⟨(R Z1677 u94 94),(R (R (R Z5507 u22 22) u63 63) u127 127),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6126,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3089,Z6870,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,Z7111,(R u1 Z36 1)⟩,⟨Z1152,(R Z4961 u22 22),Z1152,Z1152⟩,⟨Z1959,Z5715,Z1959,Z1959⟩,⟨(R u20 Z2646 20),Z6450,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨(R u8 Z306 8),Z3672,(R (R Z7361 u16 16) u64 64),(R u8 Z306 8)⟩,⟨Z1371,(R (R Z5053 u63 63) u127 127),Z1371,Z1371⟩,⟨Z2089,Z5805,Z2089,Z2089⟩,⟨Z2787,(R Z6626 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z558 107),Z3862,Z7589,(R u107 Z558 107)⟩,⟨(R Z1516 u94 94),(R (R (R Z5302 u63 63) u79 79) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2271 107),Z5986,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2942,(R Z6792 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4572,Z7751,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R Z5540 u87 87),Z1770,Z1770⟩,⟨Z2482,(R Z6240 u16 16),Z2482,Z2482⟩,⟨(R u45 Z3125 45),(R (R Z6918 u16 16) u70 70),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R Z7151 u64 64),(R u1 Z89 1)⟩,⟨Z1168,Z4995,Z1168,Z1168⟩,⟨(R Z1994 u70 70),Z5736,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2680 u84 84),Z6484,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u8 Z363 8),Z3719,(R Z7385 u16 16),(R u8 Z363 8)⟩,⟨Z1404,(R (R Z5230 u79 79) u87 87),Z1404,Z1404⟩,⟨Z2175,Z5830,Z2175,Z2175⟩,⟨Z2841,(R Z6686 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z602,Z4092,Z7649,Z602⟩,⟨Z1586,(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),Z1586,Z1586⟩,⟨(R u45 Z2312 45),Z6014,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2982 90),Z6823,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4620 u63 63) u127 127),(R Z7778 u94 94),(R u20 Z990 20)⟩,⟨(R u107 Z1828 107),(R Z5569 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3184 u64 64),(R (R Z6970 u64 64) u70 70),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3553,(R Z7256 u64 64),(R u8 Z152 8)⟩,⟨Z1254,Z5014,Z1254,Z1254⟩,⟨Z2046,Z5753,Z2046,Z2046⟩,⟨(R u113 Z2725 113),Z6542,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z459,Z3764,(R Z7433 u64 64),Z459⟩,⟨Z1432,(R Z5263 u79 79),Z1432,Z1432⟩,⟨(R u43 Z2222 43),(R (R Z5851 u63 63) u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2868,(R Z6725 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4249 u63 63) u79 79) u127 127),Z7673,(R u45 Z633 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5482 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2329,(R Z6070 u70 70),Z2329,Z2329⟩,⟨(R u107 Z3035 107),Z6845,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u20 Z1006 20),Z4700,Z7804,(R u20 Z1006 20)⟩,⟨Z1870,Z5655,Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z6352,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3307,(R (R (R Z7008 u64 64) u70 70) u94 94),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R Z7073 u94 94),(R u65 Z21 65)⟩,⟨Z1122,(R Z4928 u79 79),(R Z7847 u64 64),Z1122⟩,⟨(R u109 Z1918 109),Z5699,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),Z6410,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3635,(R Z7338 u16 16),(R u65 Z231 65)⟩,⟨(R u90 Z1348 90),(R (R Z5041 u63 63) u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2066,(R (R Z5782 u63 63) u127 127),Z2066,Z2066⟩,⟨Z2773,(R (R Z6600 u64 64) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3830,(R Z7534 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1475,(R Z5288 u79 79),Z1475,Z1475⟩,⟨(R u43 Z2243 43),Z5915,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2888,(R Z6773 u16 16),Z2888,Z2888⟩⟩,⟨⟨Z750,Z4508,(R Z7732 u64 64),Z750⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5524 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6146,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3097,Z6875,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,Z7115,(R u1 Z42 1)⟩,⟨Z1156,(R Z4968 u87 87),Z1156,Z1156⟩,⟨Z1964,Z5721,Z1964,Z1964⟩,⟨Z2659,(R Z6458 u94 94),Z2659,Z2659⟩⟩,⟨⟨Z317,Z3682,(R (R Z7368 u16 16) u94 94),Z317⟩,⟨Z1387,(R (R Z5210 u22 22) u79 79),Z1387,Z1387⟩,⟨(R Z2099 u72 72),(R (R Z5810 u63 63) u127 127),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2809 u63 63),Z6632,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z573,Z3868,Z7606,Z573⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R (R Z5306 u63 63) u79 79) u127 127),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2275 107),Z5991,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2952,Z6800,Z2952,Z2952⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4585 u63 63) u127 127),Z7756,(R u90 Z926 90)⟩,⟨Z1780,(R Z5546 u87 87),Z1780,Z1780⟩,⟨Z2486,(R Z6254 u16 16),Z2486,Z2486⟩,⟨(R u109 Z3150 109),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,Z7159,(R u65 Z116 65)⟩,⟨(R u8 Z1209 8),Z5000,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2018,Z5740,Z2018,Z2018⟩,⟨(R u49 Z2687 49),Z6494,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3733,(R (R Z7391 u16 16) u64 64),(R u8 Z372 8)⟩,⟨Z1410,(R Z5247 u79 79),Z1410,Z1410⟩,⟨Z2179,(R (R Z5834 u63 63) u127 127),Z2179,Z2179⟩,⟨Z2847,(R Z6698 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z606,Z4116,(R Z7654 u94 94),Z606⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5449 u22 22),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2316 109),(R Z6026 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2987 90),(R Z6828 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u20 Z994 20),Z4644,(R (R Z7786 u64 64) u94 94),(R u20 Z994 20)⟩,⟨Z1850,(R Z5573 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2516 113),Z6304,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3198,(R Z6976 u70 70),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3572,(R Z7293 u16 16),(R u20 (R u8 Z160 8) 20)⟩,⟨(R Z1279 u26 26),(R (R Z5020 u63 63) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2050,Z5759,Z2050,Z2050⟩,⟨Z2736,Z6554,Z2736,Z2736⟩⟩,⟨⟨(R Z481 u14 14),Z3773,(R Z7457 u94 94),(R Z481 u14 14)⟩,⟨(R u90 Z1443 90),(R (R (R Z5267 u63 63) u79 79) u127 127),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2226 107),Z5857,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2872,Z6733,Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4323 u22 22),(R Z7677 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1658,(R (R (R Z5487 u22 22) u63 63) u127 127),Z1658,Z1658⟩,⟨(R u45 Z2334 45),(R Z6082 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3052,(R Z6850 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u20 Z1014 20),(R (R Z4707 u63 63) u127 127),(R Z7814 u64 64),(R u20 Z1014 20)⟩,⟨Z1876,Z5661,Z1876,Z1876⟩,⟨(R u113 Z2549 113),Z6362,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3311 u127 127),(R Z7024 u70 70),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,Z7085,(R u65 Z26 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4932 u79 79),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u109 Z1931 109),(R (R Z5704 u63 63) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z6420,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R (R Z7342 u16 16) u64 64),(R u65 Z239 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5045,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2076,Z5791,Z2076,Z2076⟩,⟨Z2778,Z6610,Z2778,Z2778⟩⟩,⟨⟨(R u43 Z522 43),Z3845,Z7552,(R u43 Z522 43)⟩,⟨Z1503,(R Z5293 u79 79),Z1503,Z1503⟩,⟨(R u43 Z2247 43),(R Z5968 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2892,Z6781,Z2892,Z2892⟩⟩,⟨⟨Z822,Z4532,(R Z7737 u94 94),Z822⟩,⟨Z1742,(R Z5530 u87 87),Z1742,Z1742⟩,⟨(R Z2457 u16 16),(R Z6166 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3101,(R Z6883 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,Z7131,(R u65 Z63 65)⟩,⟨Z1160,(R Z4972 u87 87),Z1160,Z1160⟩,⟨Z1975,Z5725,Z1975,Z1975⟩,⟨Z2666,Z6466,Z2666,Z2666⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3688,(R Z7373 u16 16),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1394,(R (R Z5218 u22 22) u79 79),Z1394,Z1394⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5814,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2819,Z6656,Z2819,Z2819⟩⟩,⟨⟨(R Z588 u16 16),Z3876,Z7637,(R Z588 u16 16)⟩,⟨Z1572,(R Z5310 u79 79),Z1572,Z1572⟩,⟨Z2294,Z6000,Z2294,Z2294⟩,⟨(R Z2968 u26 26),Z6806,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u20 Z941 20),Z4592,(R Z7765 u64 64),(R u20 Z941 20)⟩,⟨(R u43 Z1789 43),(R Z5556 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2499 49),(R Z6262 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3165,(R (R (R Z6931 u16 16) u64 64) u70 70),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3510,Z7163,(R u65 Z126 65)⟩,⟨(R u20 Z1219 20),Z5005,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2029,Z5744,Z2029,Z2029⟩,⟨(R u49 Z2700 49),Z6506,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3741,Z7399,(R (R u8 Z379 8) u16 16)⟩,⟨(R u20 Z1418 20),(R Z5253 u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2203,Z5841,Z2203,Z2203⟩,⟨Z2856,(R Z6712 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z612,(R Z4212 u79 79),Z7661,Z612⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z5454 u22 22),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2321 109),(R Z6050 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u90 Z2992 90),Z6834,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u20 Z998 20),Z4676,(R Z7792 u94 94),(R u20 Z998 20)⟩,⟨Z1859,(R Z5578 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2521 113),Z6320,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3209 u94 94),(R (R Z6981 u64 64) u70 70),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3591,(R (R Z7306 u16 16) u64 64),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1286 90),Z5026,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2054,Z5763,Z2054,Z2054⟩,⟨Z2746,Z6562,Z2746,Z2746⟩⟩,⟨⟨(R u78 Z486 78),Z3811,Z7480,(R u78 Z486 78)⟩,⟨(R u90 Z1451 90),(R Z5272 u79 79),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2230 107),(R (R Z5861 u63 63) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2876,Z6740,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z698 78),(R Z4357 u22 22),Z7682,(R u78 Z698 78)⟩,⟨Z1668,(R Z5496 u22 22),Z1668,Z1668⟩,⟨(R u109 Z2357 109),(R (R Z6098 u64 64) u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3074 u64 64),Z6856,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z1064 u22 22),(R (R Z4717 u63 63) u127 127),(R Z7826 u64 64),(R Z1064 u22 22)⟩,⟨Z1880,Z5669,Z1880,Z1880⟩,⟨(R u113 Z2553 113),Z6372,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3315 u127 127),(R Z7056 u16 16),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3380,Z7090,(R u65 Z30 65)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R (R Z4936 u63 63) u79 79) u127 127),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1950,Z5708,Z1950,Z1950⟩,⟨Z2626,Z6432,Z2626,Z2626⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3656,(R Z7354 u16 16),(R (R Z272 u14 14) u22 22)⟩,⟨Z1360,Z5049,Z1360,Z1360⟩,⟨Z2081,(R (R Z5795 u63 63) u127 127),Z2081,Z2081⟩,⟨Z2782,Z6618,Z2782,Z2782⟩⟩,⟨⟨(R u107 Z542 107),Z3858,Z7572,(R u107 Z542 107)⟩,⟨Z1510,(R Z5298 u79 79),Z1510,Z1510⟩,⟨(R u43 Z2251 43),Z5978,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2921 113),Z6788,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4552 u63 63) u127 127),(R Z7747 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R Z5536 u87 87),Z1755,Z1755⟩,⟨Z2478,Z6188,Z2478,Z2478⟩,⟨Z3105,(R Z6893 u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,(R Z7140 u94 94),(R u65 Z70 65)⟩,⟨Z1164,(R Z4977 u87 87),Z1164,Z1164⟩,⟨Z1990,Z5730,Z1990,Z1990⟩,⟨(R Z2676 u84 84),Z6474,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u8 Z356 8),Z3712,(R Z7378 u16 16),(R u8 Z356 8)⟩,⟨Z1399,(R (R Z5225 u79 79) u87 87),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5823,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2837 u87 87) u127 127),Z6674,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z592,(R Z4056 u79 79),Z7645,Z592⟩,⟨Z1577,(R (R Z5420 u22 22) u87 87),Z1577,Z1577⟩,⟨(R u45 Z2308 45),Z6007,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2973,Z6819,Z2973,Z2973⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4610,(R Z7772 u94 94),(R (R Z984 u84 84) u87 87)⟩,⟨(R u107 Z1815 107),(R Z5563 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),(R Z6284 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3178,(R Z6940 u70 70),Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z139,Z3521,(R Z7172 u64 64),Z139⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),Z5010,(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2038,(R (R Z5749 u63 63) u127 127),Z2038,Z2038⟩,⟨(R u113 Z2714 113),(R Z6532 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3760,(R Z7410 u64 64),(R u1 Z423 1)⟩,⟨(R u20 Z1422 20),(R Z5258 u79 79),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u43 Z2213 43),(R (R Z5846 u63 63) u127 127),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2864 u64 64),(R Z6719 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z616,(R Z4234 u79 79),Z7667,Z616⟩,⟨Z1630,(R Z5473 u22 22),Z1630,Z1630⟩,⟨(R u109 Z2325 109),(R Z6058 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3007 43),Z6841,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u20 Z1002 20),Z4688,Z7797,(R u20 Z1002 20)⟩,⟨Z1864,(R (R (R Z5583 u63 63) u87 87) u127 127),Z1864,Z1864⟩,⟨(R u49 Z2525 49),Z6340,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3303,(R Z6996 u70 70),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3613,(R (R Z7319 u16 16) u64 64),(R (R Z193 u72 72) u84 84)⟩,⟨Z1306,Z5031,Z1306,Z1306⟩,⟨(R u8 Z2058 8),Z5769,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2759 u22 22),(R Z6572 u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u78 Z496 78),Z3817,Z7504,(R u78 Z496 78)⟩,⟨(R Z1464 u84 84),(R Z5277 u79 79),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2235 107),(R (R Z5865 u63 63) u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2880,Z6754,Z2880,Z2880⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R (R Z4368 u22 22) u63 63) u127 127),Z7689,(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨(R Z1672 u94 94),(R Z5500 u22 22),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 Z2361 109),Z6118,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3079,Z6863,Z3079,Z3079⟩⟩,⟨⟨Z1076,(R (R Z4728 u63 63) u127 127),Z7834,Z1076⟩,⟨Z1885,Z5682,Z1885,Z1885⟩,⟨(R u113 Z2557 113),Z6386,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3321,(R Z7063 u16 16),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3326,Z7068,(R u1 Z18 1)⟩,⟨(R Z1091 u87 87),(R Z4925 u79 79),(R Z7842 u64 64),(R Z1091 u87 87)⟩,⟨Z1890,Z5695,Z1890,Z1890⟩,⟨(R u49 Z2578 49),Z6402,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3619,(R (R Z7334 u16 16) u94 94),(R u1 Z201 1)⟩,⟨(R u90 Z1342 90),Z5038,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2063,(R (R Z5778 u63 63) u127 127),Z2063,Z2063⟩,⟨Z2770,(R Z6586 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u90 Z501 90),Z3826,Z7525,(R u90 Z501 90)⟩,⟨Z1471,(R Z5283 u79 79),Z1471,Z1471⟩,⟨(R u107 Z2240 107),(R (R Z5870 u63 63) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2885,(R (R Z6770 u16 16) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R Z747 u16 16),Z4483,(R Z7711 u64 64),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5508 u22 22) u63 63) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6132,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3093,Z6871,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,Z7112,(R u1 Z37 1)⟩,⟨Z1153,(R Z4963 u22 22),Z1153,Z1153⟩,⟨Z1961,(R (R Z5716 u63 63) u127 127),Z1961,Z1961⟩,⟨(R u20 Z2647 20),Z6452,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u8 Z308 8),Z3674,(R (R Z7362 u16 16) u94 94),(R u8 Z308 8)⟩,⟨Z1383,Z5054,Z1383,Z1383⟩,⟨Z2092,(R (R Z5806 u63 63) u127 127),Z2092,Z2092⟩,⟨Z2790,(R Z6627 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R Z559 u79 79),Z3863,(R Z7596 u64 64),(R Z559 u79 79)⟩,⟨(R Z1517 u94 94),(R Z5303 u79 79),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2272 107),Z5988,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2946,Z6794,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4576,(R Z7753 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1774,Z1774⟩,⟨Z2483,(R Z6242 u16 16),Z2483,Z2483⟩,⟨(R u109 Z3137 109),(R (R Z6920 u16 16) u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3467,Z7152,(R u1 Z100 1)⟩,⟨Z1201,Z4996,Z1201,Z1201⟩,⟨(R Z1995 u70 70),(R (R Z5737 u63 63) u127 127),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2681,Z6486,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z365 8),Z3721,(R Z7386 u16 16),(R u8 Z365 8)⟩,⟨Z1407,(R (R Z5232 u79 79) u87 87),Z1407,Z1407⟩,⟨Z2176,(R (R Z5831 u63 63) u127 127),Z2176,Z2176⟩,⟨Z2843,(R Z6688 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z603,Z4098,Z7650,Z603⟩,⟨Z1589,(R Z5443 u22 22),Z1589,Z1589⟩,⟨(R u109 Z2313 109),Z6016,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2983,Z6824,Z2983,Z2983⟩⟩,⟨⟨(R u20 Z991 20),Z4628,(R (R Z7781 u64 64) u94 94),(R u20 Z991 20)⟩,⟨Z1833,(R Z5570 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2512 113),Z6296,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3186,(R Z6972 u70 70),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z156,Z3557,(R Z7261 u94 94),Z156⟩,⟨(R Z1275 u26 26),Z5015,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2047,Z5756,Z2047,Z2047⟩,⟨(R u113 Z2726 113),Z6548,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z463,Z3765,Z7447,Z463⟩,⟨(R u20 Z1433 20),(R Z5264 u79 79),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u43 Z2223 43),(R (R Z5852 u63 63) u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2869,(R Z6726 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4251 u63 63) u79 79) u127 127),Z7674,(R u45 Z634 45)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5483 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),(R Z6072 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3041 107),Z6846,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u20 Z1007 20),Z4704,Z7805,(R u20 Z1007 20)⟩,⟨Z1873,Z5657,Z1873,Z1873⟩,⟨(R u49 Z2530 49),Z6354,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3308,(R Z7010 u70 70),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,Z7076,(R u65 Z22 65)⟩,⟨Z1125,(R Z4929 u79 79),(R Z7848 u64 64),Z1125⟩,⟨(R u109 Z1924 109),Z5700,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z6412,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R Z7339 u16 16),(R u65 Z232 65)⟩,⟨(R u90 Z1349 90),Z5042,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u8 Z2067 8),(R (R Z5785 u63 63) u127 127),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2774,Z6604,Z2774,Z2774⟩⟩,⟨⟨(R u90 Z505 90),Z3831,(R Z7535 u94 94),(R u90 Z505 90)⟩,⟨Z1477,(R Z5289 u79 79),Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R Z5954 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2889,(R Z6774 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4512 u63 63) u127 127),(R Z7733 u94 94),(R u78 Z815 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5525 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6148,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3098,(R Z6877 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,(R Z7117 u64 64),(R u1 Z43 1)⟩,⟨Z1157,(R Z4969 u87 87),Z1157,Z1157⟩,⟨Z1965,Z5722,Z1965,Z1965⟩,⟨Z2660,(R Z6460 u94 94),Z2660,Z2660⟩⟩,⟨⟨Z320,Z3683,(R (R (R Z7369 u16 16) u64 64) u94 94),Z320⟩,⟨Z1388,(R (R Z5213 u22 22) u79 79),Z1388,Z1388⟩,⟨(R Z2100 u72 72),Z5811,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2810,Z6634,Z2810,Z2810⟩⟩,⟨⟨Z579,Z3873,Z7608,Z579⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5307 u79 79),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2276 107),Z5992,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2958,Z6801,Z2958,Z2958⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4586 u63 63) u127 127),(R Z7758 u64 64),(R u90 Z927 90)⟩,⟨Z1781,(R Z5547 u87 87),Z1781,Z1781⟩,⟨(R u49 Z2491 49),(R Z6256 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3151 109),(R (R Z6924 u16 16) u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z7160,(R u65 Z117 65)⟩,⟨Z1210,(R (R Z5001 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2020,Z5741,Z2020,Z2020⟩,⟨(R u49 Z2688 49),Z6496,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3735,(R (R Z7394 u16 16) u64 64),(R (R u8 Z375 8) u16 16)⟩,⟨Z1411,(R Z5248 u79 79),Z1411,Z1411⟩,⟨Z2195,Z5835,Z2195,Z2195⟩,⟨Z2850,(R Z6700 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z608,(R (R Z4117 u63 63) u127 127),(R Z7655 u94 94),Z608⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z5451 u22 22),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u109 Z2317 109),(R Z6028 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2988 90),Z6829,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4646 u63 63) u127 127),(R Z7787 u94 94),(R u20 Z995 20)⟩,⟨Z1853,(R Z5574 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2517 113),Z6308,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3206 u94 94),(R Z6977 u70 70),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3575,(R Z7295 u16 16),(R u20 Z161 20)⟩,⟨(R u90 Z1281 90),Z5023,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2051,(R (R Z5760 u63 63) u127 127),Z2051,Z2051⟩,⟨Z2737,Z6556,Z2737,Z2737⟩⟩,⟨⟨(R Z483 u26 26),Z3774,(R (R Z7460 u64 64) u94 94),(R Z483 u26 26)⟩,⟨Z1445,(R Z5269 u79 79),Z1445,Z1445⟩,⟨(R u107 Z2227 107),Z5858,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2873,Z6734,Z2873,Z2873⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4328 u22 22),Z7678,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1659,(R Z5491 u22 22),Z1659,Z1659⟩,⟨(R u45 Z2335 45),(R Z6084 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3061,(R Z6851 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u20 Z1015 20),(R (R Z4708 u63 63) u127 127),(R Z7816 u64 64),(R u20 Z1015 20)⟩,⟨Z1877,(R (R Z5662 u63 63) u127 127),Z1877,Z1877⟩,⟨(R u113 Z2550 113),Z6364,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3312 u127 127),(R (R Z7026 u64 64) u70 70),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R Z7086 u94 94),(R u65 Z27 65)⟩,⟨(R Z1143 u94 94),(R Z4933 u79 79),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1939,Z5705,Z1939,Z1939⟩,⟨(R u113 Z2614 113),Z6422,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3652,(R Z7347 u16 16),(R Z244 u70 70)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5046 u63 63) u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2077,Z5792,Z2077,Z2077⟩,⟨Z2779,Z6612,Z2779,Z2779⟩⟩,⟨⟨(R u43 Z525 43),Z3847,Z7558,(R u43 Z525 43)⟩,⟨Z1506,(R Z5295 u79 79),Z1506,Z1506⟩,⟨(R u43 Z2248 43),Z5970,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2893,Z6783,Z2893,Z2893⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R (R Z4549 u63 63) u127 127),(R (R Z7740 u64 64) u94 94),(R (R Z828 u72 72) u79 79)⟩,⟨Z1746,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1746,Z1746⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6168 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3102,(R (R Z6885 u16 16) u70 70),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3436,Z7132,(R u65 Z64 65)⟩,⟨Z1161,(R Z4973 u87 87),Z1161,Z1161⟩,⟨Z1980,Z5727,Z1980,Z1980⟩,⟨Z2668,Z6469,Z2668,Z2668⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3707,(R Z7374 u16 16),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1395,(R (R Z5219 u22 22) u79 79),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5815 u63 63) u127 127),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2834 u127 127),Z6658,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z589,Z3878,(R Z7642 u64 64),Z589⟩,⟨Z1573,(R (R (R Z5311 u63 63) u79 79) u127 127),Z1573,Z1573⟩,⟨(R u45 Z2299 45),Z6002,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2970 u26 26),Z6808,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z962,Z4600,(R Z7767 u64 64),Z962⟩,⟨(R u43 Z1792 43),(R (R (R Z5558 u63 63) u87 87) u127 127),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2501 49),(R Z6264 u16 16),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3167,(R Z6932 u70 70),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,(R Z7166 u64 64),(R u65 Z127 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5006,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2032,(R (R Z5746 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u113 Z2708 113),Z6514,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z3756,Z7405,Z406⟩,⟨Z1419,(R Z5255 u79 79),Z1419,Z1419⟩,⟨Z2204,(R (R Z5842 u63 63) u127 127),Z2204,Z2204⟩,⟨Z2859,(R Z6713 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z613,(R Z4220 u79 79),Z7663,Z613⟩,⟨Z1625,(R Z5461 u22 22),Z1625,Z1625⟩,⟨(R u109 Z2322 109),(R Z6052 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,(R Z6838 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u20 Z999 20),Z4680,(R (R Z7793 u64 64) u94 94),(R u20 Z999 20)⟩,⟨Z1860,(R Z5579 u87 87),Z1860,Z1860⟩,⟨Z2522,Z6330,Z2522,Z2522⟩,⟨(R Z3210 u94 94),(R (R Z6992 u70 70) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3598,(R Z7308 u16 16),(R Z189 u72 72)⟩,⟨(R u90 Z1287 90),Z5027,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2055,Z5764,Z2055,Z2055⟩,⟨Z2748,(R Z6566 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u90 Z488 90),Z3813,(R Z7482 u64 64),(R u90 Z488 90)⟩,⟨(R u90 Z1452 90),(R Z5274 u79 79),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2232 107),(R (R Z5862 u63 63) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2877,Z6742,Z2877,Z2877⟩⟩,⟨⟨(R u78 Z710 78),(R Z4359 u22 22),(R Z7684 u64 64),(R u78 Z710 78)⟩,⟨Z1669,(R Z5497 u22 22),Z1669,Z1669⟩,⟨(R u109 Z2358 109),(R Z6108 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3075 u64 64),Z6857,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z1065 u22 22),(R (R Z4718 u63 63) u127 127),(R Z7829 u64 64),(R Z1065 u22 22)⟩,⟨Z1881,Z5670,Z1881,Z1881⟩,⟨(R u113 Z2554 113),Z6374,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3316,(R Z7060 u16 16),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3392,Z7095,(R u65 Z32 65)⟩,⟨Z1149,(R (R Z4952 u22 22) u87 87),Z1149,Z1149⟩,⟨Z1953,Z5709,Z1953,Z1953⟩,⟨Z2628,Z6434,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3660,(R Z7357 u16 16),Z300⟩,⟨Z1361,(R (R Z5050 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2083,Z5800,Z2083,Z2083⟩,⟨Z2783,Z6620,Z2783,Z2783⟩⟩,⟨⟨(R u107 Z547 107),Z3859,(R Z7577 u64 64),(R u107 Z547 107)⟩,⟨(R Z1513 u94 94),(R Z5299 u79 79),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2252 43),Z5980,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2928 113),Z6789,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4556,Z7748,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R Z5537 u87 87),Z1756,Z1756⟩,⟨Z2479,Z6204,Z2479,Z2479⟩,⟨(R u45 Z3111 45),(R Z6895 u70 70),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3462,(R Z7141 u94 94),(R u65 Z71 65)⟩,⟨Z1165,(R (R (R Z4978 u63 63) u87 87) u127 127),Z1165,Z1165⟩,⟨(R Z1991 u70 70),(R (R Z5731 u63 63) u127 127),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2677 u84 84),Z6476,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z357 8),Z3713,(R (R Z7382 u16 16) u64 64),(R u8 Z357 8)⟩,⟨Z1400,(R (R Z5226 u79 79) u87 87),Z1400,Z1400⟩,⟨Z2155,Z5826,Z2155,Z2155⟩,⟨(R (R Z2838 u87 87) u127 127),Z6676,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z593,(R Z4064 u22 22),Z7646,Z593⟩,⟨Z1578,(R (R Z5422 u22 22) u87 87),Z1578,Z1578⟩,⟨(R u45 Z2309 45),Z6008,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2975,(R Z6820 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4612,(R (R Z7775 u64 64) u94 94),(R (R Z985 u84 84) u87 87)⟩,⟨(R u107 Z1818 107),(R Z5564 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R (R Z6289 u16 16) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3179 u64 64),(R Z6947 u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3522,(R Z7176 u16 16),Z141⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R Z5011 u63 63) u127 127),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2041,Z5750,Z2041,Z2041⟩,⟨(R u113 Z2718 113),(R Z6534 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,Z7424,(R u65 Z440 65)⟩,⟨Z1423,(R Z5260 u79 79),Z1423,Z1423⟩,⟨(R u43 Z2214 43),Z5847,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2865 u64 64),(R Z6721 u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z617,(R Z4244 u79 79),Z7668,Z617⟩,⟨Z1636,(R Z5475 u22 22),Z1636,Z1636⟩,⟨(R u109 Z2326 109),(R Z6062 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3009 43),Z6842,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4690 u63 63) u127 127),Z7798,(R u20 Z1003 20)⟩,⟨Z1866,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1866,Z1866⟩,⟨(R u49 Z2526 49),(R Z6346 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3304,(R (R Z7000 u64 64) u70 70),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z194,Z3614,(R Z7326 u16 16),Z194⟩,⟨(R u90 Z1335 90),Z5032,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2059 8),Z5770,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2760 u22 22),(R Z6574 u94 94),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3818,Z7506,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1466,(R Z5279 u79 79),Z1466,Z1466⟩,⟨(R u107 Z2236 107),Z5866,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2881,Z6758,Z2881,Z2881⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4379 u87 87),(R Z7701 u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R Z1673 u94 94),(R Z5501 u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6120,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3080,Z6864,Z3080,Z3080⟩⟩,⟨⟨Z1077,(R (R Z4729 u63 63) u127 127),(R Z7836 u64 64),Z1077⟩,⟨Z1886,Z5685,Z1886,Z1886⟩,⟨(R u113 Z2558 113),Z6392,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3322,(R Z7064 u16 16),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3327,Z7070,(R u65 Z19 65)⟩,⟨Z1093,(R Z4926 u79 79),Z7843,Z1093⟩,⟨(R u45 Z1892 45),Z5696,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),Z6404,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,(R Z7335 u16 16),(R u1 Z206 1)⟩,⟨(R u90 Z1343 90),Z5039,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2064 8),Z5779,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2771,(R Z6588 u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3828,Z7526,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1473,(R (R (R Z5284 u63 63) u79 79) u127 127),Z1473,Z1473⟩,⟨(R u107 Z2241 107),(R (R Z5871 u63 63) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2886,(R Z6771 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R Z748 u16 16),Z4484,(R Z7726 u64 64),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5521 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6134 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3095,Z6872,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,Z7113,(R u1 Z40 1)⟩,⟨Z1154,(R Z4964 u22 22),Z1154,Z1154⟩,⟨Z1962,Z5717,Z1962,Z1962⟩,⟨(R u20 Z2648 20),Z6454,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u8 Z309 8),Z3675,(R (R Z7364 u16 16) u94 94),(R u8 Z309 8)⟩,⟨Z1384,(R (R Z5055 u63 63) u127 127),Z1384,Z1384⟩,⟨(R Z2097 u72 72),Z5807,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2797,(R Z6628 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z565,Z3864,(R Z7601 u94 94),Z565⟩,⟨Z1523,(R Z5304 u79 79),Z1523,Z1523⟩,⟨(R u107 Z2273 107),Z5989,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2947,Z6796,Z2947,Z2947⟩⟩,⟨⟨Z883,Z4580,Z7754,Z883⟩,⟨Z1778,(R Z5544 u87 87),Z1778,Z1778⟩,⟨Z2484,(R Z6244 u16 16),Z2484,Z2484⟩,⟨(R u109 Z3139 109),(R (R Z6921 u16 16) u70 70),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,(R Z7157 u64 64),(R u1 Z101 1)⟩,⟨(R u20 Z1206 20),Z4997,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1996,Z5738,Z1996,Z1996⟩,⟨(R u49 Z2682 49),(R Z6490 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3722,(R (R Z7387 u16 16) u64 64),(R u8 Z366 8)⟩,⟨Z1408,(R (R Z5233 u79 79) u87 87),Z1408,Z1408⟩,⟨Z2177,Z5832,Z2177,Z2177⟩,⟨Z2844,Z6692,Z2844,Z2844⟩⟩,⟨⟨Z604,Z4100,(R Z7651 u64 64),Z604⟩,⟨Z1599,(R Z5446 u22 22),Z1599,Z1599⟩,⟨(R u109 Z2314 109),Z6020,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2984,Z6825,Z2984,Z2984⟩⟩,⟨⟨(R u20 Z992 20),Z4632,(R Z7782 u94 94),(R u20 Z992 20)⟩,⟨Z1837,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2513 113),Z6298,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3189,(R (R Z6973 u70 70) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3559,(R (R Z7264 u64 64) u94 94),(R u20 (R u8 Z158 8) 20)⟩,⟨(R Z1276 u26 26),Z5017,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2048,Z5757,Z2048,Z2048⟩,⟨Z2731,Z6550,Z2731,Z2731⟩⟩,⟨⟨Z474,Z3767,Z7448,Z474⟩,⟨(R u90 Z1440 90),(R Z5265 u79 79),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2224 43),Z5854,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2870,(R (R Z6730 u64 64) u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u45 Z638 45),(R (R (R Z4252 u63 63) u79 79) u127 127),Z7675,(R u45 Z638 45)⟩,⟨Z1656,(R Z5485 u22 22),Z1656,Z1656⟩,⟨(R u45 Z2331 45),(R Z6074 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3045 107),(R Z6847 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u20 Z1008 20),(R (R Z4705 u63 63) u127 127),(R Z7807 u64 64),(R u20 Z1008 20)⟩,⟨Z1874,Z5658,Z1874,Z1874⟩,⟨(R u49 Z2531 49),Z6356,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3309,(R (R Z7015 u64 64) u70 70),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,Z7077,(R u65 Z23 65)⟩,⟨Z1128,(R Z4930 u79 79),(R Z7850 u64 64),Z1128⟩,⟨(R u109 Z1925 109),(R (R Z5701 u63 63) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R Z6414 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,(R Z7340 u16 16),(R u65 Z233 65)⟩,⟨(R u90 Z1353 90),Z5043,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u8 Z2068 8),(R (R Z5787 u63 63) u127 127),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2775,Z6606,Z2775,Z2775⟩⟩,⟨⟨Z512,Z3832,(R (R Z7538 u64 64) u94 94),Z512⟩,⟨Z1489,(R Z5290 u79 79),Z1489,Z1489⟩,⟨(R u43 Z2245 43),(R Z5956 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2890,(R (R Z6778 u16 16) u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z816 78),Z4520,(R Z7735 u94 94),(R u78 Z816 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5527 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z6152,Z2435,Z2435⟩,⟨Z3099,(R Z6880 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R Z7128 u94 94),(R u1 Z44 1)⟩,⟨Z1158,(R Z4970 u87 87),Z1158,Z1158⟩,⟨Z1967,Z5723,Z1967,Z1967⟩,⟨Z2662,Z6462,Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3684,(R Z7370 u16 16),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1391,(R (R Z5215 u22 22) u79 79),Z1391,Z1391⟩,⟨(R Z2101 u72 72),Z5812,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2813 u63 63),Z6638,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R Z586 u16 16),Z3874,(R Z7611 u64 64),(R Z586 u16 16)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5308 u79 79),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2277 107),(R Z5994 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2960,Z6803,Z2960,Z2960⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4587 u63 63) u127 127),(R Z7762 u64 64),(R Z932 u84 84)⟩,⟨Z1782,(R Z5548 u87 87),Z1782,Z1782⟩,⟨(R u49 Z2492 49),(R (R Z6258 u16 16) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3153 u127 127),(R (R Z6926 u16 16) u70 70),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,Z7161,(R u65 Z118 65)⟩,⟨(R u8 Z1211 8),Z5003,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2021,(R (R Z5742 u63 63) u127 127),Z2021,Z2021⟩,⟨(R u49 Z2694 49),Z6502,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3737,(R Z7395 u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1412,(R Z5249 u79 79),Z1412,Z1412⟩,⟨Z2201,(R (R Z5836 u63 63) u127 127),Z2201,Z2201⟩,⟨Z2852,(R Z6708 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z609,(R (R Z4119 u63 63) u127 127),(R Z7656 u94 94),Z609⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z5452 u22 22),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2319 109),(R Z6032 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2990 90),Z6832,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4648 u63 63) u127 127),(R (R Z7790 u64 64) u94 94),(R u20 Z996 20)⟩,⟨Z1856,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1856,Z1856⟩,⟨(R u113 Z2518 113),Z6312,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u94 94),(R Z6978 u70 70),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨Z176,Z3578,(R Z7299 u16 16),Z176⟩,⟨(R u90 Z1283 90),Z5024,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2052,Z5761,Z2052,Z2052⟩,⟨Z2742,Z6558,Z2742,Z2742⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3794,(R Z7467 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1446,(R Z5270 u79 79),Z1446,Z1446⟩,⟨(R u107 Z2228 107),(R (R Z5859 u63 63) u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2874,Z6736,Z2874,Z2874⟩⟩,⟨⟨(R u109 Z663 109),(R Z4340 u22 22),Z7679,(R u109 Z663 109)⟩,⟨Z1660,(R (R (R Z5493 u22 22) u63 63) u127 127),Z1660,Z1660⟩,⟨(R u45 Z2337 45),(R Z6086 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3067,(R Z6852 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z1042,Z4712,(R Z7817 u64 64),Z1042⟩,⟨Z1878,Z5664,Z1878,Z1878⟩,⟨(R u113 Z2551 113),(R Z6366 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3313 u127 127),(R (R Z7030 u64 64) u70 70),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3376,Z7087,(R u65 Z28 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4934 u79 79),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1943,(R (R Z5706 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6426,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3653,(R (R Z7352 u16 16) u64 64),(R u8 Z251 8)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5047,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2078,Z5793,Z2078,Z2078⟩,⟨Z2780,Z6614,Z2780,Z2780⟩⟩,⟨⟨(R u43 Z530 43),Z3848,(R Z7560 u64 64),(R u43 Z530 43)⟩,⟨Z1507,(R Z5296 u79 79),Z1507,Z1507⟩,⟨(R u43 Z2249 43),Z5972,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u49 Z2902 49),(R Z6784 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4550 u63 63) u127 127),Z7742,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,(R Z5534 u87 87),Z1749,Z1749⟩,⟨(R (R Z2459 u16 16) u64 64),Z6180,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3103,(R Z6889 u70 70),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R Z7136 u64 64),(R u65 Z65 65)⟩,⟨Z1162,(R Z4974 u87 87),Z1162,Z1162⟩,⟨Z1981,Z5728,Z1981,Z1981⟩,⟨Z2671,Z6470,Z2671,Z2671⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3708,(R (R Z7376 u16 16) u64 64),(R (R Z352 u79 79) u87 87)⟩,⟨Z1397,(R (R (R (R Z5221 u22 22) u63 63) u79 79) u127 127),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5816 u63 63) u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6670 u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),Z3879,(R Z7643 u94 94),(R Z590 u16 16)⟩,⟨Z1574,(R (R (R Z5312 u63 63) u79 79) u127 127),Z1574,Z1574⟩,⟨(R u45 Z2301 45),Z6005,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2971 u26 26),Z6812,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z982,Z4604,(R Z7768 u64 64),Z982⟩,⟨(R u43 Z1801 43),(R Z5559 u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2505 49),(R Z6270 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3176,(R Z6936 u70 70),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3515,(R Z7169 u64 64),(R u65 Z128 65)⟩,⟨(R u8 Z1221 8),Z5007,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2034,Z5747,Z2034,Z2034⟩,⟨(R u113 Z2712 113),Z6516,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3758,Z7406,(R u1 Z414 1)⟩,⟨Z1420,(R Z5256 u79 79),Z1420,Z1420⟩,⟨Z2206,Z5844,Z2206,Z2206⟩,⟨(R Z2861 u64 64),(R (R Z6715 u16 16) u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z614,(R Z4224 u79 79),Z7664,Z614⟩,⟨Z1626,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1626,Z1626⟩,⟨(R u109 Z2323 109),(R Z6054 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z6839 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u20 Z1000 20),Z4682,(R (R Z7795 u64 64) u94 94),(R u20 Z1000 20)⟩,⟨Z1862,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1862,Z1862⟩,⟨(R u49 Z2523 49),Z6332,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3301,(R Z6993 u70 70),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3601,(R Z7310 u16 16),(R (R Z190 u72 72) u84 84)⟩,⟨Z1292,(R (R Z5028 u63 63) u127 127),Z1292,Z1292⟩,⟨(R u8 Z2056 8),Z5766,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2756 u22 22),(R Z6568 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3814,Z7502,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1455 90),(R Z5275 u79 79),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2233 107),Z5863,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2878,Z6743,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R (R Z4365 u22 22) u63 63) u127 127),(R Z7686 u64 64),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1670,(R (R (R Z5498 u22 22) u63 63) u127 127),Z1670,Z1670⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6112,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3077 u64 64),Z6858,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z1067 u22 22),(R (R Z4720 u63 63) u127 127),(R Z7832 u64 64),(R Z1067 u22 22)⟩,⟨Z1882,(R (R Z5671 u63 63) u127 127),Z1882,Z1882⟩,⟨(R u113 Z2555 113),Z6378,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3317,(R Z7061 u16 16),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3394,Z7108,(R u65 Z34 65)⟩,⟨Z1150,(R Z4957 u22 22),Z1150,Z1150⟩,⟨Z1955,Z5711,Z1955,Z1955⟩,⟨(R u20 Z2641 20),Z6440,(R u20 Z2641 20),(R u20 Z2641 20)⟩⟩,⟨⟨(R u8 Z302 8),Z3668,(R Z7358 u16 16),(R u8 Z302 8)⟩,⟨Z1362,Z5051,Z1362,Z1362⟩,⟨Z2086,(R (R Z5801 u63 63) u127 127),Z2086,Z2086⟩,⟨Z2784,Z6624,Z2784,Z2784⟩⟩,⟨⟨(R u107 Z548 107),Z3860,Z7584,(R u107 Z548 107)⟩,⟨(R Z1514 u94 94),(R Z5300 u79 79),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2269 107),Z5982,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2934 113),Z6790,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4560,Z7749,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,(R Z5538 u87 87),Z1768,Z1768⟩,⟨Z2480,(R Z6232 u64 64),Z2480,Z2480⟩,⟨(R u45 Z3115 45),(R Z6898 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3463,(R (R Z7144 u64 64) u94 94),(R Z87 u70 70)⟩,⟨Z1166,Z4991,Z1166,Z1166⟩,⟨(R Z1992 u70 70),Z5732,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2678 u84 84),Z6478,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u8 Z359 8),Z3715,(R Z7383 u16 16),(R u8 Z359 8)⟩,⟨Z1401,(R (R Z5227 u79 79) u87 87),Z1401,Z1401⟩,⟨Z2171,(R (R Z5827 u63 63) u127 127),Z2171,Z2171⟩,⟨(R (R Z2839 u87 87) u127 127),Z6680,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z596,Z4084,Z7647,Z596⟩,⟨Z1580,(R (R Z5423 u22 22) u87 87),Z1580,Z1580⟩,⟨(R u45 Z2310 45),Z6010,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2976 90),Z6821,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z986 u84 84),Z4616,(R Z7776 u94 94),(R Z986 u84 84)⟩,⟨(R u107 Z1819 107),(R (R (R Z5565 u63 63) u87 87) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),(R (R Z6290 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3181 u64 64),(R Z6949 u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3524,Z7232,(R u8 Z146 8)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5012,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2043,(R (R Z5751 u63 63) u127 127),Z2043,Z2043⟩,⟨(R u113 Z2719 113),(R Z6536 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3762,Z7428,(R u65 Z446 65)⟩,⟨(R u20 Z1430 20),(R Z5261 u79 79),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u43 Z2216 43),(R (R Z5849 u63 63) u127 127),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2866 u64 64),(R (R Z6722 u70 70) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z618,(R Z4246 u79 79),Z7669,Z618⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5479 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2327 109),(R Z6064 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3028 107),Z6843,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4692 u63 63) u127 127),(R Z7802 u64 64),(R u20 Z1004 20)⟩,⟨Z1867,(R (R (R Z5586 u63 63) u87 87) u127 127),Z1867,Z1867⟩,⟨(R u49 Z2527 49),(R Z6348 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3305,(R (R Z7003 u70 70) u94 94),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3615,(R (R Z7331 u16 16) u64 64),(R u1 Z195 1)⟩,⟨(R u90 Z1336 90),Z5033,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2060,(R (R Z5773 u63 63) u127 127),Z2060,Z2060⟩,⟨Z2763,(R Z6578 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z498 78),Z3820,Z7507,(R u78 Z498 78)⟩,⟨Z1467,(R Z5280 u79 79),Z1467,Z1467⟩,⟨(R u107 Z2237 107),(R (R Z5867 u63 63) u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2882,(R Z6765 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R Z4384 u87 87),(R (R Z7704 u64 64) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R Z1674 u94 94),(R (R (R Z5502 u22 22) u63 63) u127 127),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u109 Z2363 109),Z6122,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3083,(R Z6868 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z1078,(R (R Z4731 u63 63) u127 127),Z7837,Z1078⟩,⟨Z1887,(R (R Z5686 u63 63) u127 127),Z1887,Z1887⟩,⟨Z2574,Z6394,Z2574,Z2574⟩,⟨Z3323,(R Z7065 u16 16),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3328,Z7072,(R u65 Z20 65)⟩,⟨(R Z1094 u87 87),(R Z4927 u79 79),(R Z7845 u64 64),(R Z1094 u87 87)⟩,⟨Z1913,(R (R Z5697 u63 63) u127 127),Z1913,Z1913⟩,⟨(R u113 Z2602 113),Z6406,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3632,(R Z7337 u16 16),(R u1 Z207 1)⟩,⟨(R u90 Z1347 90),Z5040,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u8 Z2065 8),Z5780,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2772,(R (R Z6598 u64 64) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z503 78),Z3829,(R Z7530 u64 64),(R u78 Z503 78)⟩,⟨Z1474,(R Z5287 u79 79),Z1474,Z1474⟩,⟨Z2242,(R (R Z5872 u63 63) u127 127),Z2242,Z2242⟩,⟨Z2887,(R Z6772 u16 16),Z2887,Z2887⟩⟩,⟨⟨(R Z749 u16 16),Z4492,(R Z7729 u64 64),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5522 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6140,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3096,(R Z6873 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z7114,(R u1 Z41 1)⟩,⟨Z1155,(R (R (R Z4965 u22 22) u63 63) u127 127),Z1155,Z1155⟩,⟨Z1963,Z5718,Z1963,Z1963⟩,⟨Z2649,Z6456,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z310 8),Z3680,(R (R Z7366 u16 16) u94 94),(R u8 Z310 8)⟩,⟨Z1385,(R (R Z5056 u63 63) u127 127),Z1385,Z1385⟩,⟨(R Z2098 u72 72),Z5809,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2808 u63 63),Z6630,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z568,Z3866,(R (R Z7604 u64 64) u94 94),Z568⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5305 u79 79),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2274 107),Z5990,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2949,(R Z6797 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4584,Z7755,(R (R Z908 u22 22) u26 26)⟩,⟨Z1779,(R Z5545 u87 87),Z1779,Z1779⟩,⟨Z2485,(R Z6248 u16 16),Z2485,Z2485⟩,⟨(R u109 Z3141 109),(R (R Z6922 u16 16) u70 70),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,Z7158,(R u65 Z115 65)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z4999,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z2006,Z5739,Z2006,Z2006⟩,⟨(R u49 Z2686 49),(R Z6492 u64 64),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3724,(R Z7388 u16 16),(R u8 Z369 8)⟩,⟨Z1409,(R (R (R (R Z5234 u63 63) u79 79) u87 87) u127 127),Z1409,Z1409⟩,⟨Z2178,Z5833,Z2178,Z2178⟩,⟨Z2846,Z6694,Z2846,Z2846⟩⟩,⟨⟨Z605,Z4108,(R Z7652 u94 94),Z605⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z5447 u22 22),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2315 109),Z6022,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2985 90),Z6827,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u20 Z993 20),Z4640,(R Z7783 u94 94),(R u20 Z993 20)⟩,⟨Z1849,(R Z5572 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2515 113),Z6302,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3195,(R Z6974 u70 70),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3560,(R Z7282 u64 64),(R u8 Z159 8)⟩,⟨(R Z1278 u26 26),Z5018,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2049,Z5758,Z2049,Z2049⟩,⟨Z2734,Z6552,Z2734,Z2734⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3769,(R Z7452 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),(R Z5266 u79 79),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2225 43),(R (R Z5856 u63 63) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2871,(R Z6732 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4321 u22 22),Z7676,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1657,(R Z5486 u22 22),Z1657,Z1657⟩,⟨(R u45 Z2332 45),(R Z6078 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3047 u127 127),(R Z6849 u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u20 Z1009 20),(R (R Z4706 u63 63) u127 127),(R Z7811 u64 64),(R u20 Z1009 20)⟩,⟨Z1875,Z5660,Z1875,Z1875⟩,⟨(R u49 Z2532 49),Z6358,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3310,(R (R Z7021 u64 64) u70 70),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3341,Z7083,(R u65 Z24 65)⟩,⟨Z1134,(R Z4931 u79 79),(R Z7851 u64 64),Z1134⟩,⟨(R u109 Z1930 109),Z5703,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),Z6418,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3641,(R Z7341 u16 16),(R u65 Z237 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5044,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u8 Z2069 8),(R (R Z5788 u63 63) u127 127),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2776,Z6608,Z2776,Z2776⟩⟩,⟨⟨(R u43 Z519 43),Z3842,(R Z7545 u64 64),(R u43 Z519 43)⟩,⟨Z1490,(R (R (R Z5291 u63 63) u79 79) u127 127),Z1490,Z1490⟩,⟨(R u43 Z2246 43),Z5960,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2891,Z6779,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z819 78),Z4524,(R Z7736 u94 94),(R u78 Z819 78)⟩,⟨Z1731,(R Z5529 u87 87),Z1731,Z1731⟩,⟨(R Z2456 u64 64),Z6160,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3100,(R Z6882 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,Z7129,(R u1 Z45 1)⟩,⟨Z1159,(R Z4971 u87 87),Z1159,Z1159⟩,⟨Z1970,(R (R Z5724 u63 63) u127 127),Z1970,Z1970⟩,⟨Z2665,Z6464,Z2665,Z2665⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3686,(R Z7372 u16 16),(R (R Z348 u72 72) u79 79)⟩,⟨Z1393,(R (R Z5216 u22 22) u79 79),Z1393,Z1393⟩,⟨Z2102,(R (R Z5813 u63 63) u127 127),Z2102,Z2102⟩,⟨Z2816,Z6646,Z2816,Z2816⟩⟩,⟨⟨(R Z587 u16 16),Z3875,(R Z7626 u64 64),(R Z587 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z5309 u63 63) u79 79) u127 127),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2278 107),(R Z5996 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2963,(R Z6805 u64 64),Z2963,Z2963⟩⟩,⟨⟨Z936,(R (R Z4588 u63 63) u127 127),Z7763,Z936⟩,⟨Z1784,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1784,Z1784⟩,⟨(R u49 Z2494 49),(R (R Z6260 u16 16) u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3158,(R (R Z6930 u16 16) u70 70),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,(R Z7162 u64 64),(R u65 Z125 65)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5004,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z2026,Z5743,Z2026,Z2026⟩,⟨(R u49 Z2699 49),Z6504,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3738,(R (R Z7397 u16 16) u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨Z1413,(R Z5252 u79 79),Z1413,Z1413⟩,⟨Z2202,(R (R Z5837 u63 63) u127 127),Z2202,Z2202⟩,⟨Z2853,(R Z6710 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z610,(R (R Z4120 u63 63) u127 127),(R (R Z7659 u64 64) u94 94),Z610⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z5453 u22 22) u63 63) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2320 109),(R Z6046 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2991 90),Z6833,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4672 u63 63) u127 127),(R Z7791 u94 94),(R u20 Z997 20)⟩,⟨Z1858,(R Z5577 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2519 113),(R Z6316 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u94 94),(R Z6979 u70 70),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z182,Z3589,(R Z7301 u16 16),Z182⟩,⟨(R u90 Z1284 90),Z5025,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2053 8),Z5762,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2745,Z6560,Z2745,Z2745⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3810,Z7474,(R (R Z485 u14 14) u26 26)⟩,⟨Z1449,(R Z5271 u79 79),Z1449,Z1449⟩,⟨(R u107 Z2229 107),Z5860,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2875,Z6738,Z2875,Z2875⟩⟩,⟨⟨(R u109 Z664 109),(R Z4352 u22 22),(R Z7681 u64 64),(R u109 Z664 109)⟩,⟨Z1661,(R Z5494 u22 22),Z1661,Z1661⟩,⟨(R u109 Z2356 109),(R Z6094 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3073 u64 64),(R (R Z6855 u64 64) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z1063 u22 22),Z4716,(R Z7822 u64 64),(R Z1063 u22 22)⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨(R u113 Z2552 113),(R Z6368 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3314 u127 127),(R (R Z7033 u64 64) u70 70),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,Z7089,(R u65 Z29 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4935 u79 79),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1949,(R (R Z5707 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u113 Z2617 113),Z6430,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3654,(R (R Z7353 u16 16) u94 94),(R u8 Z260 8)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5048,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2080,Z5794,Z2080,Z2080⟩,⟨Z2781,Z6616,Z2781,Z2781⟩⟩,⟨⟨(R u43 Z531 43),Z3854,Z7570,(R u43 Z531 43)⟩,⟨Z1509,(R (R (R Z5297 u63 63) u79 79) u127 127),Z1509,Z1509⟩,⟨(R u43 Z2250 43),Z5974,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u49 Z2911 49),Z6787,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4551 u63 63) u127 127),Z7743,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R Z5535 u87 87),Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),Z6182,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3104,(R Z6891 u70 70),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,(R Z7139 u94 94),(R u65 Z69 65)⟩,⟨Z1163,(R Z4976 u87 87),Z1163,Z1163⟩,⟨Z1986,Z5729,Z1986,Z1986⟩,⟨Z2675,Z6472,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z354 8),Z3710,(R Z7377 u16 16),(R u8 Z354 8)⟩,⟨Z1398,(R (R Z5224 u79 79) u87 87),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5822 u63 63) u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2836 u87 87),(R Z6672 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z591 u16 16),Z3881,Z7644,(R Z591 u16 16)⟩,⟨Z1575,(R (R Z5419 u22 22) u87 87),Z1575,Z1575⟩,⟨(R u45 Z2306 45),Z6006,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2972 u26 26),Z6818,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4608,(R Z7770 u94 94),(R (R Z983 u84 84) u87 87)⟩,⟨Z1807,(R Z5561 u87 87),Z1807,Z1807⟩,⟨(R u113 Z2506 113),(R Z6276 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3177,(R (R Z6937 u70 70) u94 94),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,(R Z7171 u64 64),(R u65 Z130 65)⟩,⟨Z1242,Z5009,Z1242,Z1242⟩,⟨Z2035,Z5748,Z2035,Z2035⟩,⟨(R u113 Z2713 113),Z6518,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3759,Z7408,(R u1 Z420 1)⟩,⟨(R u20 Z1421 20),(R (R (R Z5257 u63 63) u79 79) u127 127),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u43 Z2212 43),Z5845,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2863,(R Z6716 u70 70),Z2863,Z2863⟩⟩,⟨⟨Z615,(R Z4232 u79 79),(R Z7666 u64 64),Z615⟩,⟨Z1627,(R (R (R Z5472 u22 22) u63 63) u127 127),Z1627,Z1627⟩,⟨(R u109 Z2324 109),(R Z6056 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3002 43),Z6840,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u20 Z1001 20),Z4686,(R (R Z7796 u64 64) u94 94),(R u20 Z1001 20)⟩,⟨Z1863,(R Z5582 u87 87),Z1863,Z1863⟩,⟨(R u49 Z2524 49),Z6336,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3302,(R Z6995 u70 70),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3602,(R Z7314 u16 16),(R (R Z192 u72 72) u84 84)⟩,⟨Z1293,Z5029,Z1293,Z1293⟩,⟨Z2057,(R (R Z5767 u63 63) u127 127),Z2057,Z2057⟩,⟨(R Z2757 u22 22),(R Z6570 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u78 Z492 78),Z3816,(R Z7503 u94 94),(R u78 Z492 78)⟩,⟨Z1458,(R (R (R Z5276 u63 63) u79 79) u127 127),Z1458,Z1458⟩,⟨(R u107 Z2234 107),Z5864,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2879,(R Z6747 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R (R Z4367 u22 22) u63 63) u127 127),(R Z7687 u64 64),(R (R u78 Z720 78) u94 94)⟩,⟨Z1671,(R Z5499 u22 22),Z1671,Z1671⟩,⟨(R u109 Z2360 109),Z6116,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3078 u64 64),(R Z6862 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1068,Z4724,Z7833,Z1068⟩,⟨Z1884,(R (R Z5679 u63 63) u127 127),Z1884,Z1884⟩,⟨(R u113 Z2556 113),Z6384,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3318,(R Z7062 u16 16),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3395,Z7110,Z35⟩,⟨Z1151,(R Z4960 u22 22),Z1151,Z1151⟩,⟨Z1956,Z5712,Z1956,Z1956⟩,⟨Z2645,Z6442,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z305 8),Z3670,(R Z7360 u16 16),(R u8 Z305 8)⟩,⟨Z1365,Z5052,Z1365,Z1365⟩,⟨Z2087,Z5804,Z2087,Z2087⟩,⟨Z2786,(R Z6625 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u107 Z554 107),Z3861,(R Z7587 u64 64),(R u107 Z554 107)⟩,⟨(R Z1515 u94 94),(R Z5301 u79 79),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2270 107),Z5984,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2937 113),Z6791,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,Z7750,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,(R Z5539 u87 87),Z1769,Z1769⟩,⟨Z2481,(R Z6236 u16 16),Z2481,Z2481⟩,⟨(R u45 Z3124 45),(R (R Z6900 u64 64) u70 70),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z7146,Z88⟩,⟨Z1167,Z4992,Z1167,Z1167⟩,⟨(R Z1993 u70 70),Z5734,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2679 u84 84),Z6480,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u8 Z360 8),Z3716,(R Z7384 u16 16),(R u8 Z360 8)⟩,⟨Z1403,(R (R Z5229 u79 79) u87 87),Z1403,Z1403⟩,⟨Z2172,Z5828,Z2172,Z2172⟩,⟨Z2840,Z6682,Z2840,Z2840⟩⟩,⟨⟨Z597,Z4088,Z7648,Z597⟩,⟨Z1584,(R (R Z5428 u22 22) u87 87),Z1584,Z1584⟩,⟨(R u45 Z2311 45),Z6012,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2979 90),Z6822,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4618 u63 63) u127 127),(R Z7777 u94 94),(R Z988 u87 87)⟩,⟨(R u107 Z1827 107),(R Z5567 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),(R (R Z6291 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3182 u64 64),(R (R Z6950 u70 70) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),Z3525,(R Z7237 u64 64),(R u20 (R u8 Z147 8) 20)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z5013,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2044,(R (R Z5752 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u113 Z2720 113),Z6540,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z3763,Z7429,Z455⟩,⟨(R u20 Z1431 20),(R Z5262 u79 79),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u43 Z2218 43),Z5850,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2867,(R Z6723 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u45 Z631 45),(R Z4248 u79 79),(R Z7672 u64 64),(R u45 Z631 45)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z5480 u22 22) u63 63) u127 127),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2328 109),(R (R Z6066 u70 70) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3033 107),Z6844,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u20 Z1005 20),Z4696,Z7803,(R u20 Z1005 20)⟩,⟨Z1869,Z5653,Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z6350,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3306,(R (R Z7005 u70 70) u94 94),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3616,(R Z7332 u16 16),(R u1 Z199 1)⟩,⟨(R u90 Z1337 90),Z5034,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2061,Z5776,Z2061,Z2061⟩,⟨Z2764,(R Z6582 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u90 Z499 90),Z3823,(R Z7511 u64 64),(R u90 Z499 90)⟩,⟨Z1468,(R Z5281 u79 79),Z1468,Z1468⟩,⟨(R u107 Z2238 107),(R (R Z5868 u63 63) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2883,(R Z6767 u16 16),Z2883,Z2883⟩⟩,⟨⟨Z736,(R (R (R Z4420 u63 63) u87 87) u127 127),Z7706,Z736⟩,⟨(R Z1675 u94 94),(R (R (R Z5505 u22 22) u63 63) u127 127),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6124,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3085,Z6869,Z3085,Z3085⟩⟩,⟨⟨(R Z1089 u87 87),(R (R Z4732 u63 63) u127 127),(R Z7839 u64 64),(R Z1089 u87 87)⟩,⟨Z1888,(R (R Z5692 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2575,Z6396,Z2575,Z2575⟩,⟨Z3324,(R Z7066 u16 16),Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38826 ok38826)
