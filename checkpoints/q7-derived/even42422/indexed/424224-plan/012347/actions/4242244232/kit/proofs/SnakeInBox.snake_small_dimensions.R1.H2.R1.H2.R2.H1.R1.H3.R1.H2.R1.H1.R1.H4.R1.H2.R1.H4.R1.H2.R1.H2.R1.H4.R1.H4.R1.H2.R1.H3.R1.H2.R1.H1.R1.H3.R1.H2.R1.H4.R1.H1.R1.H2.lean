import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s33981 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 221531) (lf 8175029235770410) (lf 3589)) (node (lf 5513169417) (lf 7895063669542936) (lf 5513169417) (lf 5513169417)) (node (lf 5912387943877872648) (lf 8953897401511990) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 28628523) (lf 8174887233413128) (lf 28628523) (lf 28628523))) (node (node (lf 22722974341) (lf 14590446446616) (lf 7331843934292030) (lf 22722974341)) (node (lf 8199096845) (lf 17070110579740) (lf 8199096845) (lf 8199096845)) (node (lf 109267) (lf 15971274248200) (lf 109267) (lf 109267)) (node (lf 65399525) (lf 11426238319628) (lf 65399525) (lf 65399525))) (node (node (lf 7400970914441363) (lf 15416291016748) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33201942183) (lf 34135407656) (lf 33201942183) (lf 33201942183)) (node (lf 47643) (lf 15346766466084) (lf 47643) (lf 47643)) (node (lf 33354337) (lf 8315213211259918) (lf 33354337) (lf 33354337))) (node (node (lf 81439) (lf 17070935568468) (lf 81439) (lf 81439)) (node (lf 34276212411) (lf 8739903607184428) (lf 34276212411) (lf 34276212411)) (node (lf 120483) (lf 31730751544) (lf 120483) (lf 120483)) (node (lf 207147) (lf 8174203796737060) (lf 207147) (lf 207147)))) (node (node (node (lf 83595) (lf 204137) (lf 8598066337709098) (lf 83595)) (node (lf 14105727497) (lf 14589757504540) (lf 14105727497) (lf 14105727497)) (node (lf 40523) (lf 8741142436823098) (lf 40523) (lf 40523)) (node (lf 62248621) (lf 7331836686534664) (lf 62248621) (lf 62248621))) (node (node (lf 53287563) (lf 25812566044) (lf 53287563) (lf 53287563)) (node (lf 16241464267916) (lf 7048715393062942) (lf 16241464267916) (lf 16241464267916)) (node (lf 8600133718083732) (lf 28356671500) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65400503) (lf 12113433092108) (lf 65400503) (lf 65400503))) (node (node (lf 6565395) (lf 55658068) (lf 6565395) (lf 6565395)) (node (lf 10981929802813464) (lf 7895065817026600) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 128715) (lf 16247770109988) (lf 128715) (lf 128715)) (node (lf 209815) (lf 11427313110036) (lf 209815) (lf 209815))) (node (node (lf 25946308249) (lf 21246262296) (lf 25946308249) (lf 25946308249)) (node (lf 8740698673) (lf 25818595386) (lf 8740698673) (lf 8740698673)) (node (lf 62247653) (lf 16383605267518) (lf 62247653) (lf 62247653)) (node (lf 208185) (lf 8315765919867940) (lf 208185) (lf 208185)))) (node (node (node (lf 51712645) (lf 209269) (lf 15966568216624) (lf 51712645)) (node (lf 15966585310344) (lf 12804923349020) (lf 15966585310344) (lf 15966585310344)) (node (lf 14919441935) (lf 7895894745720904) (lf 14919441935) (lf 14919441935)) (node (lf 17486886587598) (lf 5991532539160588) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 23122482308) (lf 12528863702046) (lf 23122482308) (lf 23122482308)) (node (lf 10774259678340642) (lf 7893827524258846) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 114375) (lf 15346492262414) (lf 114375) (lf 114375)) (node (lf 33484826840) (lf 15961736376332) (lf 33484826840) (lf 33484826840))) (node (node (lf 9857674860046344) (lf 15417633194038) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5660817893911712794) (lf 27693980716) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 65119) (lf 14523744937002) (lf 65119) (lf 65119)) (node (lf 213273) (lf 22322114598) (lf 213273) (lf 213273))) (node (node (lf 91811) (lf 6767239608948760) (lf 91811) (lf 91811)) (node (lf 35395) (lf 33338486856) (lf 35395) (lf 35395)) (node (lf 62771943) (lf 7327988395808776) (lf 62771943) (lf 62771943)) (node (lf 200005) (lf 8600951750447140) (lf 200005) (lf 200005)))) (node (node (node (lf 52236935) (lf 205185) (lf 31972685880) (lf 52236935)) (node (lf 6588487205) (lf 17066889341980) (lf 6588487205) (lf 6588487205)) (node (lf 41551) (lf 14519709476872) (lf 41551) (lf 41551)) (node (lf 31736307888) (lf 15964430192652) (lf 31736307888) (lf 31736307888))) (node (node (lf 12852749) (lf 13426111840296) (lf 12852749) (lf 12852749)) (node (lf 32795871380) (lf 8740314044999710) (lf 32795871380) (lf 32795871380)) (node (lf 23368217) (lf 14526155098132) (lf 23368217) (lf 23368217)) (node (lf 64346845) (lf 7331837223405580) (lf 64346845) (lf 64346845))) (node (node (lf 7616019) (lf 14594751899712) (lf 7616019) (lf 7616019)) (node (lf 21723960603692) (lf 7894104281216044) (lf 21723960603692) (lf 21723960603692)) (node (lf 58981) (lf 29976721456) (lf 58981) (lf 58981)) (node (lf 220447) (lf 31180509240) (lf 220447) (lf 220447))) (node (node (lf 10347921624810502) (lf 7049401782529048) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 20746823) (lf 8949636793922614) (lf 20746823) (lf 20746823)) (node (lf 65393383) (lf 11288263542792) (lf 65393383) (lf 65393383)) (node (lf 210255) (lf 15965226039334) (lf 210255) (lf 210255))))) (node (node (node (node (lf 9739) (lf 215393) (lf 13491852308522) (lf 9739)) (node (lf 14105727527) (lf 8951007156935704) (lf 14105727527) (lf 14105727527)) (node (lf 28104297097) (lf 7894518477127738) (lf 28104297097) (lf 28104297097)) (node (lf 65919723) (lf 14311925772296) (lf 65919723) (lf 65919723))) (node (node (lf 13764332424324) (lf 17064347627544) (lf 8319482677219408) (lf 13764332424324)) (node (lf 23801976485) (lf 17484844941340) (lf 23801976485) (lf 23801976485)) (node (lf 109141) (lf 15343538936844) (lf 109141) (lf 109141)) (node (lf 65399509) (lf 6204150601765900) (lf 65399509) (lf 65399509))) (node (node (lf 3898878469) (lf 17477875334188) (lf 3898878469) (lf 3898878469)) (node (lf 16929599868054) (lf 6768203829113896) (lf 16929599868054) (lf 16929599868054)) (node (lf 6237280849675981850) (lf 15348108648484) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 51572699200) (lf 13075775778830) (lf 51572699200) (lf 51572699200))) (node (node (lf 10069198377856014) (lf 17484863044704) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25684700831) (lf 8951422158153772) (lf 25684700831) (lf 25684700831)) (node (lf 8530729332999330) (lf 29980392508) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 203057) (lf 11704338502692) (lf 203057) (lf 203057)))) (node (node (node (lf 6836920372497540) (lf 200045) (lf 8601227433662506) (lf 6836920372497540)) (node (lf 31317118629) (lf 44060700) (lf 31317118629) (lf 31317118629)) (node (lf 19696141) (lf 7895069038252096) (lf 19696141) (lf 19696141)) (node (lf 122479) (lf 8599298724896776) (lf 122479) (lf 122479))) (node (node (lf 44906123) (lf 28496930844) (lf 44906123) (lf 44906123)) (node (lf 8737020457) (lf 8737565265909790) (lf 8737020457) (lf 8737020457)) (node (lf 45591) (lf 15349981412364) (lf 45591) (lf 45591)) (node (lf 66973367) (lf 7330462833860620) (lf 66973367) (lf 66973367))) (node (node (lf 14429703) (lf 65095288) (lf 14429703) (lf 14429703)) (node (lf 5624718865320136728) (lf 7895478133890088) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 113245) (lf 28363485222) (lf 113245) (lf 113245)) (node (lf 210187) (lf 6696732888421396) (lf 210187) (lf 210187))) (node (node (lf 25812090008) (lf 8736602387921944) (lf 25812090008) (lf 25812090008)) (node (lf 17071665) (lf 30113579066) (lf 17071665) (lf 17071665)) (node (lf 64346853) (lf 16795926849616) (lf 64346853) (lf 64346853)) (node (lf 198973) (lf 16789594468388) (lf 198973) (lf 198973)))) (node (node (node (lf 43330181) (lf 215971) (lf 7331842055243824) (lf 43330181)) (node (lf 10492234943190562) (lf 47737884) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 6020685853485730830) (lf 8953899817431112) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62771921) (lf 6695219986180108) (lf 62771921) (lf 62771921))) (node (node (lf 20717067) (lf 13426109218846) (lf 20717067) (lf 20717067)) (node (lf 63794867) (lf 7894102402167838) (lf 63794867) (lf 63794867)) (node (lf 102039) (lf 28357195790) (lf 102039) (lf 102039)) (node (lf 128635) (lf 13075507345420) (lf 128635) (lf 128635))) (node (node (lf 9857679021582344) (lf 17480967322678) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 33738815147) (lf 34136456236) (lf 33738815147) (lf 33738815147)) (node (lf 130783) (lf 29975148586) (lf 130783) (lf 130783)) (node (lf 220441) (lf 12117486886954) (lf 220441) (lf 220441))) (node (node (lf 5263725831013024772) (lf 8737564460603416) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 104131) (lf 33340059726) (lf 104131) (lf 104131)) (node (lf 62770855) (lf 9776435043336) (lf 62770855) (lf 62770855)) (node (lf 209223) (lf 6274935152992294) (lf 209223) (lf 209223)))) (node (node (node (lf 70153) (lf 26212317208) (lf 16243326221372) (lf 70153)) (node (lf 8199099941) (lf 17067426214940) (lf 8199099941) (lf 8199099941)) (node (lf 25469513) (lf 14522125405192) (lf 25469513) (lf 25469513)) (node (lf 64349875) (lf 5992632050796556) (lf 64349875) (lf 64349875))) (node (node (lf 21258767) (lf 51206188) (lf 21258767) (lf 21258767)) (node (lf 8470687283) (lf 8953894180286494) (lf 8470687283) (lf 8470687283)) (node (lf 65385173) (lf 16795911120916) (lf 65385173) (lf 65385173)) (node (lf 65657052) (lf 8319473550413836) (lf 65657052) (lf 65657052))) (node (node (lf 41760395) (lf 17068653080640) (lf 41760395) (lf 41760395)) (node (lf 8740697655) (lf 7261197895761964) (lf 8740697655) (lf 8740697655)) (node (lf 58987) (lf 28366630962) (lf 58987) (lf 58987)) (node (lf 204069) (lf 26348652604) (lf 204069) (lf 204069))) (node (node (lf 10351222038742022) (lf 6768201681630232) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 60661447) (lf 7261748993757238) (lf 60661447) (lf 60661447)) (node (lf 33481412265) (lf 11425701448712) (lf 33481412265) (lf 33481412265)) (node (lf 221519) (lf 7331840713066534) (lf 221519) (lf 221519))))) (node (node (node (node (lf 75397) (lf 221537) (lf 13491852310570) (lf 75397)) (node (lf 7663276581) (lf 8741137873420312) (lf 7663276581) (lf 7663276581)) (node (lf 31329718921) (lf 7895068232945722) (lf 31329718921) (lf 31329718921)) (node (lf 62772939) (lf 13487288907784) (lf 62772939) (lf 62772939))) (node (node (lf 13766483841668) (lf 23128201244) (lf 13766483841668) (lf 13766483841668)) (node (lf 31855040165) (lf 6766965536346142) (lf 31855040165) (lf 31855040165)) (node (lf 6128983214411523092) (lf 14521858017292) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 126583) (lf 6696731814679564) (lf 126583) (lf 126583))) (node (node (lf 9716662359303172) (lf 51211318) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 16257413687) (lf 8949634914874408) (lf 16257413687) (lf 16257413687)) (node (lf 128733) (lf 29973575716) (lf 128733) (lf 128733)) (node (lf 197891) (lf 16236883769358) (lf 197891) (lf 197891))) (node (node (lf 21650812559) (lf 39860248) (lf 21650812559) (lf 21650812559)) (node (lf 13219823971486) (lf 25012237366) (lf 13219823971486) (lf 13219823971486)) (node (lf 27576901) (lf 31197024316) (lf 27576901) (lf 27576901)) (node (lf 202035) (lf 8385584908751908) (lf 202035) (lf 202035)))) (node (node (node (lf 5511685) (lf 205711) (lf 23638077488) (lf 5511685)) (node (lf 23800924809) (lf 13766462820380) (lf 23800924809) (lf 23800924809)) (node (lf 24414733) (lf 7895481355115584) (lf 24414733) (lf 24414733)) (node (lf 25166254492750) (lf 6202226456402956) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 11811341) (lf 33328787484) (lf 11811341) (lf 11811341)) (node (lf 20899323729960) (lf 25811255326) (lf 20899323729960) (lf 20899323729960)) (node (lf 111315) (lf 15352397340684) (lf 111315) (lf 111315)) (node (lf 31779433) (lf 8597100238495756) (lf 31779433) (lf 31779433))) (node (node (lf 48050839) (lf 66649155) (lf 48050839) (lf 48050839)) (node (lf 8471737899) (lf 8951421621282856) (lf 8471737899) (lf 8471737899)) (node (lf 47701) (lf 14526159816742) (lf 47701) (lf 47701)) (node (lf 216337) (lf 19879981076) (lf 216337) (lf 216337))) (node (node (lf 30115185304) (lf 7048439709847576) (lf 30115185304) (lf 30115185304)) (node (lf 17068593) (lf 27699223616) (lf 17068593) (lf 17068593)) (node (lf 64342693) (lf 5779876012365832) (lf 64342693) (lf 64342693)) (node (lf 208189) (lf 15964957603876) (lf 208189) (lf 208189)))) (node (node (node (lf 3936775) (lf 213919) (lf 15966836652082) (lf 3936775)) (node (lf 25144153739) (lf 54041628) (lf 25144153739) (lf 25144153739)) (node (lf 8389164252632262) (lf 8741145926484052) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 62247601) (lf 11703822603276) (lf 62247601) (lf 62247601))) (node (node (lf 27824823947) (lf 15415081746462) (lf 27824823947) (lf 27824823947)) (node (lf 8527424342803602) (lf 7894514719031326) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 25473621) (lf 15972886433806) (lf 25473621) (lf 25473621)) (node (lf 128747) (lf 16236615333900) (lf 128747) (lf 128747))) (node (node (lf 29167530633) (lf 14594750326842) (lf 29167530633) (lf 29167530633)) (node (lf 17205419660442) (lf 7260510700989484) (lf 17205419660442) (lf 17205419660442)) (node (lf 30257029793) (lf 15971283161130) (lf 30257029793) (lf 30257029793)) (node (lf 217373) (lf 16240655521834) (lf 217373) (lf 217373))) (node (node (lf 44386949) (lf 25809682456) (lf 44386949) (lf 44386949)) (node (lf 22317573) (lf 34146942036) (lf 22317573) (lf 22317573)) (node (lf 119401) (lf 21510516744) (lf 119401) (lf 119401)) (node (lf 216393) (lf 8174891259944998) (lf 216393) (lf 216393)))) (node (node (node (lf 10760713) (lf 11841667356696) (lf 16244131530812) (lf 10760713)) (node (lf 14645746219) (lf 14594320924700) (lf 14645746219) (lf 14645746219)) (node (lf 30253883081) (lf 14523736024072) (lf 30253883081) (lf 30253883081)) (node (lf 25579782202468) (lf 11288800413708) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 21258761) (lf 13425307579436) (lf 21258761) (lf 21258761)) (node (lf 8470160935) (lf 24471694376) (lf 8470160935) (lf 8470160935)) (node (lf 59093657) (lf 29976772656) (lf 59093657) (lf 59093657)) (node (lf 33355375) (lf 6203738553337870) (lf 33355375) (lf 33355375))) (node (node (lf 12803069781130) (lf 15420057501768) (lf 12803069781130) (lf 12803069781130)) (node (lf 17062723127) (lf 8950047768608812) (lf 17062723127) (lf 17062723127)) (node (lf 120549) (lf 16383602121778) (lf 120549) (lf 120549)) (node (lf 200999) (lf 31985818684) (lf 200999) (lf 200999))) (node (node (lf 12529537205382) (lf 8738526533284888) (lf 12529537205382) (lf 12529537205382)) (node (lf 10890808901) (lf 8950598866604086) (lf 10890808901) (lf 10890808901)) (node (lf 33481411241) (lf 6204150064894984) (lf 33481411241) (lf 33481411241)) (node (lf 217429) (lf 12117460672554) (lf 217429) (lf 217429))))) (node (node (node (node (lf 75399) (lf 209251) (lf 16378081343530) (lf 75399)) (node (lf 14107824677) (lf 11840967949340) (lf 14107824677) (lf 14107824677)) (node (lf 8177644761352328) (lf 8739905486232634) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8812479994762410) (lf 16373517940744) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 4794436536768141323) (lf 24470383644) (lf 4794436536768141323) (lf 4794436536768141323)) (node (lf 31856089741) (lf 23126890526) (lf 31856089741) (lf 31856089741)) (node (lf 8600134121530564) (lf 15348102357004) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33353271) (lf 8315212942824460) (lf 33353271) (lf 33353271))) (node (node (lf 55915157) (lf 50415168) (lf 55915157) (lf 55915157)) (node (lf 8739115545) (lf 7894516061208616) (lf 8739115545) (lf 8739115545)) (node (lf 114331) (lf 15352403632164) (lf 114331) (lf 114331)) (node (lf 203659) (lf 11703824700436) (lf 203659) (lf 203659))) (node (node (lf 7824008820896918) (lf 15413589063704) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17480567057566) (lf 28501911606) (lf 17480567057566) (lf 17480567057566)) (node (lf 28625445) (lf 32002333756) (lf 28625445) (lf 28625445)) (node (lf 201017) (lf 8174890991509540) (lf 201017) (lf 201017)))) (node (node (node (lf 18106885) (lf 199029) (lf 16791205081136) (lf 18106885)) (node (lf 12117354301576) (lf 17065010286620) (lf 12117354301576) (lf 12117354301576)) (node (lf 11688643993831436) (lf 8951424842508352) (lf 11688643993831436) (lf 11688643993831436)) (node (lf 62772943) (lf 7328126371634188) (lf 62772943) (lf 62772943))) (node (node (lf 23122482308) (lf 11841668929566) (lf 23122482308) (lf 23122482308)) (node (lf 50684585) (lf 34132786206) (lf 50684585) (lf 50684585)) (node (lf 111255) (lf 16385202773004) (lf 111255) (lf 111255)) (node (lf 6777679273082794040) (lf 8315762698642444) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 6414433838244998) (lf 13426115510326) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16524801587) (lf 24472742956) (lf 16524801587) (lf 16524801587)) (node (lf 115421) (lf 16383598976038) (lf 115421) (lf 115421)) (node (lf 202005) (lf 22053679140) (lf 202005) (lf 202005))) (node (node (lf 26147) (lf 8948395816800280) (lf 26147) (lf 26147)) (node (lf 50691232) (lf 34141699136) (lf 50691232) (lf 50691232)) (node (lf 27577895) (lf 9638995040264) (lf 27577895) (lf 27577895)) (node (lf 215361) (lf 8316590553594916) (lf 215361) (lf 215361)))) (node (node (node (lf 18632199) (lf 215423) (lf 26324531256) (lf 18632199)) (node (lf 16103487915146) (lf 66649116) (lf 16103487915146) (lf 16103487915146)) (node (lf 8389164117101710) (lf 9639002118152) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32005804208) (lf 21511567372) (lf 32005804208) (lf 32005804208))) (node (node (lf 27690344074) (lf 17476666063902) (lf 27690344074) (lf 27690344074)) (node (lf 64309909) (lf 8950595645378590) (lf 64309909) (lf 64309909)) (node (lf 25473609) (lf 14523739169812) (lf 25473609) (lf 25473609)) (node (lf 66975419) (lf 7331424906542092) (lf 66975419) (lf 66975419))) (node (node (lf 14864921996424) (lf 17068651507770) (lf 14864921996424) (lf 14864921996424)) (node (lf 8740173341) (lf 8949360573836332) (lf 8740173341) (lf 8740173341)) (node (lf 15491736379552) (lf 16383600024618) (lf 15491736379552) (lf 15491736379552)) (node (lf 213279) (lf 13080364874800) (lf 213279) (lf 213279))) (node (node (lf 8033879178167428) (lf 30104666136) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 15694935983236) (lf 7260786921075766) (lf 15694935983236) (lf 15694935983236)) (node (lf 12673603213496360) (lf 16239307053064) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 215373) (lf 15965226037286) (lf 215373) (lf 215373)))) (node (node (node (lf 4758337233296296964) (lf 13425302336536) (lf 16386402865212) (lf 4758337233296296964)) (node (lf 14642600485) (lf 15420031537180) (lf 14642600485) (lf 14642600485)) (node (lf 30119664840) (lf 29966235656) (lf 30119664840) (lf 30119664840)) (node (lf 65399539) (lf 8314800625960972) (lf 65399539) (lf 65399539))) (node (node (lf 18702447679496) (lf 14591636559907) (lf 18702447679496) (lf 18702447679496)) (node (lf 25683650215) (lf 27692932136) (lf 25683650215) (lf 25683650215)) (node (lf 8741146621743256) (lf 58540092) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 17557085600958) (lf 11426507803662) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 9998687764228108) (lf 17481641819208) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17062196767) (lf 8739491290320940) (lf 17062196767) (lf 17062196767)) (node (lf 124647) (lf 28371355704) (lf 124647) (lf 124647)) (node (lf 208167) (lf 5992772710976548) (lf 208167) (lf 208167))) (node (node (lf 15829951136902) (lf 7894513913724952) (lf 15829951136902) (lf 15829951136902)) (node (lf 14114132489) (lf 8740317266225206) (lf 14114132489) (lf 14114132489)) (node (lf 33481396905) (lf 8596687384761352) (lf 33481396905) (lf 33481396905)) (node (lf 217431) (lf 8174891796815914) (lf 217431) (lf 217431)))))) (node (node (node (node (node (lf 5637) (lf 207763) (lf 8315766725174314) (lf 5637)) (node (lf 14103629349) (lf 8950594840072216) (lf 14103629349) (lf 14103629349)) (node (lf 5912387943877871624) (lf 7050093540704314) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29152811) (lf 12250336224264) (lf 29152811) (lf 29152811))) (node (node (lf 27017941637) (lf 14594741413912) (lf 8176268870715454) (lf 27017941637)) (node (lf 14645746213) (lf 15421642156060) (lf 14645746213) (lf 14645746213)) (node (lf 108227) (lf 15972884860936) (lf 108227) (lf 108227)) (node (lf 65399509) (lf 11426239368204) (lf 65399509) (lf 65399509))) (node (node (lf 76309) (lf 15419380383788) (lf 76309) (lf 76309)) (node (lf 13081309170838) (lf 7049403930012712) (lf 13081309170838) (lf 13081309170838)) (node (lf 42571) (lf 14522669618212) (lf 42571) (lf 42571)) (node (lf 33354305) (lf 12113702576142) (lf 33354305) (lf 33354305))) (node (node (lf 10069194215795726) (lf 17483244043348) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25954184863) (lf 8951009841290284) (lf 25954184863) (lf 25954184863)) (node (lf 124611) (lf 31999188024) (lf 124611) (lf 124611)) (node (lf 208171) (lf 6204153822991396) (lf 208171) (lf 208171)))) (node (node (node (lf 99979) (lf 207209) (lf 8387372420466730) (lf 99979)) (node (lf 14107824649) (lf 15414394371100) (lf 14107824649) (lf 14107824649)) (node (lf 61710027) (lf 8952248670928954) (lf 61710027) (lf 61710027)) (node (lf 121573) (lf 8177086256685064) (lf 121573) (lf 121573))) (node (node (lf 40705675) (lf 26222821404) (lf 40705675) (lf 40705675)) (node (lf 16241060825228) (lf 7259821627168798) (lf 16241060825228) (lf 16241060825228)) (node (lf 45651) (lf 18815416332) (lf 45651) (lf 45651)) (node (lf 66973427) (lf 12113434140684) (lf 66973427) (lf 66973427))) (node (node (lf 8139287) (lf 55674452) (lf 8139287) (lf 8139287)) (node (lf 10985779033828392) (lf 8739490753450024) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 104091) (lf 16385209064484) (lf 104091) (lf 104091)) (node (lf 222127) (lf 6204151675507732) (lf 222127) (lf 222127))) (node (node (lf 30241275545) (lf 6555171302161432) (lf 30241275545) (lf 30241275545)) (node (lf 17071677) (lf 26892341306) (lf 17071677) (lf 17071677)) (node (lf 64344805) (lf 16385215880254) (lf 64344805) (lf 64344805)) (node (lf 210235) (lf 22027464740) (lf 210235) (lf 210235)))) (node (node (node (lf 39131781) (lf 203659) (lf 16241447172144) (lf 39131781)) (node (lf 15966585309320) (lf 15416273426460) (lf 15966585309320) (lf 15966585309320)) (node (lf 6020685853485732934) (lf 8740319682144328) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62773993) (lf 6202638773266444) (lf 62773993) (lf 62773993))) (node (node (lf 45161092) (lf 13424767036446) (lf 45161092) (lf 45161092)) (node (lf 10774259140674578) (lf 8738252460682270) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 126687) (lf 14522663851022) (lf 126687) (lf 126687)) (node (lf 17144231350488) (lf 16236615331852) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 9857679021583380) (lf 15419383005238) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25684698795) (lf 28499290156) (lf 25684698795) (lf 25684698795)) (node (lf 48671) (lf 28364533802) (lf 48671) (lf 48671)) (node (lf 214297) (lf 22322116646) (lf 214297) (lf 214297))) (node (node (lf 84517) (lf 7048714587756568) (lf 84517) (lf 84517)) (node (lf 36419) (lf 34143796296) (lf 36419) (lf 36419)) (node (lf 64869095) (lf 8172413332232200) (lf 64869095) (lf 64869095)) (node (lf 204101) (lf 6204154091426854) (lf 204101) (lf 204101)))) (node (node (node (lf 43851399) (lf 209281) (lf 32779565112) (lf 43851399)) (node (lf 8200149547) (lf 17479207775260) (lf 8200149547) (lf 8200149547)) (node (lf 13040393801) (lf 28361953288) (lf 13040393801) (lf 13040393801)) (node (lf 124531) (lf 16239308101644) (lf 124531) (lf 124531))) (node (node (lf 21241357) (lf 13770111881256) (lf 21241357) (lf 21241357)) (node (lf 32795871380) (lf 8951420279105566) (lf 32795871380) (lf 32795871380)) (node (lf 31765017) (lf 14527765717012) (lf 31765017) (lf 31765017)) (node (lf 33618516188) (lf 8177086793555980) (lf 33618516188) (lf 33618516188))) (node (node (lf 7616011) (lf 15418975371328) (lf 7616011) (lf 7616011)) (node (lf 21723960603676) (lf 8738529217639468) (lf 21723960603676) (lf 21723960603676)) (node (lf 51747) (lf 15971284734000) (lf 51747) (lf 51747)) (node (lf 198949) (lf 31717382200) (lf 198949) (lf 198949))) (node (node (lf 10351222039006754) (lf 7260508016634904) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 5876288089845695494) (lf 7472305472045110) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61198025) (lf 7329637663262728) (lf 61198025) (lf 61198025)) (node (lf 213327) (lf 16240104994854) (lf 213327) (lf 213327))))) (node (node (node (node (lf 4650039322884967428) (lf 217441) (lf 16240641863722) (lf 4650039322884967428)) (node (lf 7661178377) (lf 7895888303269912) (lf 7661178377) (lf 7661178377)) (node (lf 31325522569) (lf 8738943413551162) (lf 31325522569) (lf 31325522569)) (node (lf 62248651) (lf 15961199505416) (lf 62248651) (lf 62248651))) (node (node (lf 13766479907972) (lf 17068642594840) (lf 13766479907972) (lf 13766479907972)) (node (lf 23801976461) (lf 17488066179100) (lf 23801976461) (lf 23801976461)) (node (lf 15725791765) (lf 21511579148) (lf 15725791765) (lf 15725791765)) (node (lf 64342741) (lf 6274519346467852) (lf 64342741) (lf 64342741))) (node (node (lf 11416121877) (lf 17480964701228) (lf 11416121877) (lf 11416121877)) (node (lf 16930540702870) (lf 7471891276133416) (lf 16930540702870) (lf 16930540702870)) (node (lf 114397) (lf 28362960932) (lf 114397) (lf 114397)) (node (lf 51572686912) (lf 13488094214158) (lf 51572686912) (lf 51572686912))) (node (node (lf 5155429569463331854) (lf 17488084270200) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34275686071) (lf 8741140557774892) (lf 34275686071) (lf 34275686071)) (node (lf 117349) (lf 28371355708) (lf 117349) (lf 117349)) (node (lf 207153) (lf 7330053738222628) (lf 207153) (lf 207153)))) (node (node (node (lf 68101) (lf 203117) (lf 8601364872617002) (lf 68101)) (node (lf 23800925833) (lf 12529507520540) (lf 23800925833) (lf 23800925833)) (node (lf 28615237) (lf 8739493974675520) (lf 28615237) (lf 28615237)) (node (lf 17074804303) (lf 11014211902476) (lf 17074804303) (lf 17074804303))) (node (node (lf 53302923) (lf 28505319452) (lf 53302923) (lf 53302923)) (node (lf 12868137) (lf 8948671500015646) (lf 12868137) (lf 12868137)) (node (lf 42567) (lf 13487829714956) (lf 42567) (lf 42567)) (node (lf 64868023) (lf 8174887770284044) (lf 64868023) (lf 64868023))) (node (node (lf 40185491) (lf 65111672) (lf 40185491) (lf 40185491)) (node (lf 10985779033821208) (lf 8951009304419368) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 25475669) (lf 29974097958) (lf 25475669) (lf 25475669)) (node (lf 211217) (lf 8385582761268244) (lf 211217) (lf 211217))) (node (node (lf 30107057304) (lf 22588444696) (lf 30107057304) (lf 30107057304)) (node (lf 8740172337) (lf 33334816826) (lf 8740172337) (lf 8740172337)) (node (lf 62245573) (lf 5005819820644360) (lf 62245573) (lf 62245573)) (node (lf 199997) (lf 13078728570916) (lf 199997) (lf 199997)))) (node (node (node (lf 51718789) (lf 219513) (lf 8319478382252080) (lf 51718789)) (node (lf 10492233063875594) (lf 48788508) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 28105873039) (lf 8740320487450702) (lf 28105873039) (lf 28105873039)) (node (lf 62771889) (lf 7328538688497676) (lf 62771889) (lf 62771889))) (node (node (lf 8134151) (lf 13770109259806) (lf 8134151) (lf 8134151)) (node (lf 49112723) (lf 8738527338591262) (lf 49112723) (lf 49112723)) (node (lf 126615) (lf 29967808526) (lf 126615) (lf 126615)) (node (lf 33355323) (lf 13487825778700) (lf 33355323) (lf 33355323))) (node (node (lf 21649239689) (lf 13219146793018) (lf 21649239689) (lf 21649239689)) (node (lf 13081846043802) (lf 6556823253969964) (lf 13081846043802) (lf 13081846043802)) (node (lf 114335) (lf 14525355555882) (lf 114335) (lf 114335)) (node (lf 211229) (lf 22858985514) (lf 211229) (lf 211229))) (node (node (lf 10280713976038404) (lf 8948670694709272) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 100933) (lf 34145369166) (lf 100933) (lf 100933)) (node (lf 64868007) (lf 7328125834763272) (lf 64868007) (lf 64868007)) (node (lf 211273) (lf 12116922753062) (lf 211273) (lf 211273)))) (node (node (node (lf 6558215) (lf 11222520970264) (lf 16380765699132) (lf 6558215)) (node (lf 6051088909) (lf 17479744648220) (lf 6051088909) (lf 6051088909)) (node (lf 41545) (lf 14522662278152) (lf 41545) (lf 41545)) (node (lf 64874163) (lf 6203738284902412) (lf 64874163) (lf 64874163))) (node (node (lf 12851721) (lf 12530072972332) (lf 12851721) (lf 12851721)) (node (lf 7664854567) (lf 23129511976) (lf 7664854567) (lf 7664854567)) (node (lf 56994457) (lf 29973626916) (lf 56994457) (lf 56994457)) (node (lf 33618516188) (lf 8600948529221644) (lf 33618516188) (lf 33618516188))) (node (node (lf 49102491) (lf 17480969944128) (lf 49102491) (lf 49102491)) (node (lf 8740697631) (lf 7472304129867820) (lf 8740697631) (lf 8740697631)) (node (lf 58947) (lf 28366633010) (lf 58947) (lf 58947)) (node (lf 207141) (lf 27959271484) (lf 207141) (lf 207141))) (node (node (lf 24606232199) (lf 7049676660438040) (lf 24606232199) (lf 24606232199)) (node (lf 54365831) (lf 7472855227863094) (lf 54365831) (lf 54365831)) (node (lf 65393381) (lf 11425702497288) (lf 65393381) (lf 65393381)) (node (lf 211285) (lf 8319477040074790) (lf 211285) (lf 211285))))) (node (node (node (node (lf 83589) (lf 197987) (lf 14316489177130) (lf 83589)) (node (lf 6587435529) (lf 8952244107526168) (lf 6587435529) (lf 6587435529)) (node (lf 8177645701663940) (lf 8739493169369146) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62772907) (lf 14311925774344) (lf 62772907) (lf 62772907))) (node (node (lf 71179) (lf 26217568284) (lf 71179) (lf 71179)) (node (lf 31855040141) (lf 7048440515153950) (lf 31855040141) (lf 31855040141)) (node (lf 32940337861) (lf 15346491738124) (lf 32940337861) (lf 32940337861)) (node (lf 33354359) (lf 6907838048785420) (lf 33354359) (lf 33354359))) (node (node (lf 9716662896174084) (lf 48842298) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 7664849433) (lf 7050091124785192) (lf 7664849433) (lf 7664849433)) (node (lf 113307) (lf 14525353983012) (lf 113307) (lf 113307)) (node (lf 199555) (lf 16374323247118) (lf 199555) (lf 199555))) (node (node (lf 25677872783) (lf 12527360030744) (lf 25677872783) (lf 25677872783)) (node (lf 17480567059638) (lf 25817546806) (lf 17480567059638) (lf 17480567059638)) (node (lf 27576869) (lf 31730751548) (lf 27576869) (lf 27576869)) (node (lf 210231) (lf 12116654317604) (lf 210231) (lf 210231)))) (node (node (node (lf 9705989) (lf 207215) (lf 13080339181616) (lf 9705989)) (node (lf 31319216805) (lf 14178781253660) (lf 31319216805) (lf 31319216805)) (node (lf 28609037) (lf 8951012525644864) (lf 28609037) (lf 28609037)) (node (lf 25168269071438) (lf 9776970865676) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 14861) (lf 33337176092) (lf 14861) (lf 14861)) (node (lf 25950509737) (lf 28495620126) (lf 25950509737) (lf 25950509737)) (node (lf 114393) (lf 15971275296780) (lf 114393) (lf 114393)) (node (lf 31779385) (lf 12250872046604) (lf 31779385) (lf 31779385))) (node (node (lf 48049811) (lf 66684542) (lf 48049811) (lf 48049811)) (node (lf 16525326907) (lf 8741140020903976) (lf 16525326907) (lf 16525326907)) (node (lf 24422941) (lf 15971282112550) (lf 24422941) (lf 24422941)) (node (lf 220433) (lf 16237689075732) (lf 220433) (lf 220433))) (node (node (lf 18979) (lf 7470652178059288) (lf 18979) (lf 18979)) (node (lf 11263474171670576) (lf 28504533056) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 60132005) (lf 5990982246471688) (lf 60132005) (lf 60132005)) (node (lf 209815) (lf 16239836559396) (lf 209815) (lf 209815)))) (node (node (node (lf 10228231) (lf 210303) (lf 16241715607602) (lf 10228231)) (node (lf 31590275755) (lf 55617564) (lf 31590275755) (lf 31590275755)) (node (lf 7825252091006094) (lf 8952252160589908) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62235313) (lf 12116139466764) (lf 62235313) (lf 62235313))) (node (node (lf 21243958406) (lf 15419376713758) (lf 21243958406) (lf 21243958406)) (node (lf 47008405) (lf 8738939655454750) (lf 47008405) (lf 47008405)) (node (lf 23374409) (lf 14521860114452) (lf 23374409) (lf 23374409)) (node (lf 128699) (lf 16374054811660) (lf 128699) (lf 128699))) (node (node (lf 11015690987656) (lf 15418170064954) (lf 11015690987656) (lf 11015690987656)) (node (lf 17205014647962) (lf 7471616935095340) (lf 17205014647962) (lf 17205014647962)) (node (lf 30255981217) (lf 15972893773866) (lf 30255981217) (lf 30255981217)) (node (lf 218397) (lf 16790411339818) (lf 218397) (lf 218397))) (node (node (lf 60117669) (lf 26883428376) (lf 60117669) (lf 60117669)) (node (lf 5840189336398889988) (lf 33344778336) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16267907625) (lf 21510518792) (lf 16267907625) (lf 16267907625)) (node (lf 221513) (lf 12254361707558) (lf 221513) (lf 221513)))) (node (node (node (lf 19149321) (lf 13423423281176) (lf 15970863194172) (lf 19149321)) (node (lf 14641550861) (lf 15418957791260) (lf 14641550861) (lf 14641550861)) (node (lf 54894281) (lf 28355620872) (lf 54894281) (lf 54894281)) (node (lf 13096848487663700) (lf 6696319497816076) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 18702438766600) (lf 13217267744812) (lf 18702438766600) (lf 18702438766600)) (node (lf 5588619561984091158) (lf 25008567336) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65385161) (lf 41985592) (lf 65385161) (lf 65385161)) (node (lf 33349183) (lf 11289068849166) (lf 33349183) (lf 33349183))) (node (node (lf 8194897429) (lf 17069305270307) (lf 8194897429) (lf 8194897429)) (node (lf 17062723103) (lf 7261747651579948) (lf 17062723103) (lf 17062723103)) (node (lf 124645) (lf 55343160) (lf 124645) (lf 124645)) (node (lf 202023) (lf 32791128124) (lf 202023) (lf 202023))) (node (node (lf 15829951401634) (lf 8949632767390744) (lf 15829951401634) (lf 15829951401634)) (node (lf 14114132549) (lf 7473267544726582) (lf 14114132549) (lf 14114132549)) (node (lf 65393353) (lf 11700580406280) (lf 65393353) (lf 65393353)) (node (lf 221525) (lf 6697148158074922) (lf 221525) (lf 221525))))) (node (node (node (node (lf 83591) (lf 199017) (lf 16790399776810) (lf 83591)) (node (lf 14103628297) (lf 41434140) (lf 14103628297) (lf 14103628297)) (node (lf 8177645701663880) (lf 8951011720338490) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 121453) (lf 6909211901459464) (lf 121453) (lf 121453))) (node (node (lf 37558923) (lf 26220194844) (lf 37558923) (lf 37558923)) (node (lf 31855037069) (lf 6415396690745374) (lf 31855037069) (lf 31855037069)) (node (lf 7755433910044820) (lf 28356669452) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65400563) (lf 8385581687526412) (lf 65400563) (lf 65400563))) (node (node (lf 55913093) (lf 51216448) (lf 55913093) (lf 55913093)) (node (lf 16257413673) (lf 8738940997632040) (lf 16257413673) (lf 16257413673)) (node (lf 108235) (lf 15971281588260) (lf 108235) (lf 108235)) (node (lf 206083) (lf 21513662484) (lf 206083) (lf 206083))) (node (node (lf 7824008820896910) (lf 17062862796824) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17480431529118) (lf 30112530486) (lf 17480431529118) (lf 17480431529118)) (node (lf 30722629) (lf 32804497468) (lf 30722629) (lf 30722629)) (node (lf 202041) (lf 8315628480913444) (lf 202041) (lf 202041)))) (node (node (node (lf 37032581) (lf 200053) (lf 13080339183664) (lf 37032581)) (node (lf 15966585310372) (lf 17477328719900) (lf 15966585310372) (lf 15966585310372)) (node (lf 11688645606020108) (lf 8953898743689280) (lf 11688645606020108) (lf 11688645606020108)) (node (lf 66969319) (lf 8172551308057612) (lf 66969319) (lf 66969319))) (node (node (lf 37033092) (lf 13423424854046) (lf 37033092) (lf 37033092)) (node (lf 25816291496) (lf 6556821374921758) (lf 25816291496) (lf 25816291496)) (node (lf 108231) (lf 14519711049742) (lf 108231) (lf 108231)) (node (lf 33485089513) (lf 18806239244) (lf 33485089513) (lf 33485089513))) (node (node (lf 78361) (lf 13770115551286) (lf 78361) (lf 78361)) (node (lf 8471209515) (lf 25009615916) (lf 8471209515) (lf 8471209515)) (node (lf 113365) (lf 16795915839526) (lf 113365) (lf 113365)) (node (lf 205077) (lf 22053681188) (lf 205077) (lf 205077))) (node (node (lf 84643) (lf 23125317656) (lf 84643) (lf 84643)) (node (lf 25953919136) (lf 27701320776) (lf 25953919136) (lf 25953919136)) (node (lf 29150791) (lf 9638996088840) (lf 29150791) (lf 29150791)) (node (lf 217409) (lf 7331840444631076) (lf 217409) (lf 217409)))) (node (node (node (lf 37556871) (lf 221567) (lf 27938289720) (lf 37556871)) (node (lf 8245948021818506) (lf 12806265531420) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 107089) (lf 14518635730952) (lf 107089) (lf 107089)) (node (lf 16386971771056) (lf 13078212148236) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 27690344070) (lf 17480961031198) (lf 27690344070) (lf 27690344070)) (node (lf 46745748) (lf 7473264323501086) (lf 46745748) (lf 46745748)) (node (lf 31769177) (lf 28358766612) (lf 31769177) (lf 31769177)) (node (lf 65922747) (lf 8175849842965516) (lf 65922747) (lf 65922747))) (node (node (lf 14864921995400) (lf 17479754382394) (lf 14864921995400) (lf 14864921995400)) (node (lf 8202770973) (lf 7049679344792620) (lf 8202770973) (lf 8202770973)) (node (lf 15491735330976) (lf 16795916888106) (lf 15491735330976) (lf 15491735330976)) (node (lf 215327) (lf 23932727346) (lf 215327) (lf 215327))) (node (node (lf 85543) (lf 33325903896) (lf 85543) (lf 85543)) (node (lf 8036632260609156) (lf 7471893155181622) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6489412817325690920) (lf 5851894024521736) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 216397) (lf 13078997006374) (lf 216397) (lf 216397)))) (node (node (node (lf 22722974343) (lf 13216056901656) (lf 16798721298492) (lf 22722974343)) (node (lf 8200149517) (lf 17069305270300) (lf 8200149517) (lf 8200149517)) (node (lf 43603) (lf 14525346642952) (lf 43603) (lf 43603)) (node (lf 65399539) (lf 8385169370662924) (lf 65399539) (lf 65399539))) (node (node (lf 75283) (lf 14591657289772) (lf 75283) (lf 75283)) (node (lf 25683650199) (lf 28498241576) (lf 25683650199) (lf 25683650199)) (node (lf 47699) (lf 25543353918) (lf 47699) (lf 47699)) (node (lf 17557083503806) (lf 6696457205206030) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 9998691925767188) (lf 14596220692558) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 17062194719) (lf 8950597524426796) (lf 17062194719) (lf 17062194719)) (node (lf 118467) (lf 28374507576) (lf 118467) (lf 118467)) (node (lf 197931) (lf 6203878945082404) (lf 197931) (lf 197931))) (node (node (lf 86569) (lf 8738938850148376) (lf 86569) (lf 86569)) (node (lf 5912387943877872708) (lf 8951423500331062) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8741766846058664) (lf 12112896221192) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 221527) (lf 8315629286219818) (lf 221527) (lf 221527)))))) (node (node (node (node (node (lf 5639) (lf 211297) (lf 22832771114) (lf 5639)) (node (lf 7663276583) (lf 7473263518194712) (lf 7663276583) (lf 7663276583)) (node (lf 31325523593) (lf 7261199774810170) (lf 31325523593) (lf 31325523593)) (node (lf 28087851) (lf 7330599735944200) (lf 28087851) (lf 28087851))) (node (node (lf 27022144137) (lf 15415080173592) (lf 8177093504442430) (lf 27022144137)) (node (lf 14641547789) (lf 17070915889180) (lf 14641547789) (lf 14641547789)) (node (lf 124627) (lf 16246152157192) (lf 124627) (lf 124627)) (node (lf 127733) (lf 6696456936770572) (lf 127733) (lf 127733))) (node (node (lf 3898878483) (lf 17065558470700) (lf 3898878483) (lf 3898878483)) (node (lf 16930540709030) (lf 7893828866436136) (lf 16930540709030) (lf 16930540709030)) (node (lf 38427) (lf 15347303339044) (lf 38427) (lf 38427)) (node (lf 33342017) (lf 7330463102296078) (lf 33342017) (lf 33342017))) (node (node (lf 10069198377858070) (lf 17483252431956) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 34276212407) (lf 7895890987624492) (lf 34276212407) (lf 34276212407)) (node (lf 124579) (lf 32804497464) (lf 124579) (lf 124579)) (node (lf 198961) (lf 6274522567693348) (lf 198961) (lf 198961)))) (node (node (node (lf 83603) (lf 209257) (lf 8317828309491754) (lf 83603)) (node (lf 23800925861) (lf 17063668104220) (lf 23800925861) (lf 23800925861)) (node (lf 54367883) (lf 8953897938382906) (lf 54367883) (lf 54367883)) (node (lf 121517) (lf 8317823746088968) (lf 121517) (lf 121517))) (node (node (lf 44899979) (lf 26886311964) (lf 44899979) (lf 44899979)) (node (lf 16241464264844) (lf 7470927861274654) (lf 16241464264844) (lf 16241464264844)) (node (lf 45639) (lf 29967284236) (lf 45639) (lf 45639)) (node (lf 64874167) (lf 6697144131543052) (lf 64874167) (lf 64874167))) (node (node (lf 14430743) (lf 58803808) (lf 14430743) (lf 14430743)) (node (lf 10985779033828376) (lf 8950596987555880) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 128667) (lf 14522670142502) (lf 128667) (lf 128667)) (node (lf 198921) (lf 11702189970452) (lf 198921) (lf 198921))) (node (node (lf 30249665183) (lf 6766277536267288) (lf 30249665183) (lf 30249665183)) (node (lf 8740696625) (lf 27697650746) (lf 8740696625) (lf 8740696625)) (node (lf 61196997) (lf 16795922131006) (lf 61196997) (lf 61196997)) (node (lf 212283) (lf 15964957601828) (lf 212283) (lf 212283)))) (node (node (node (lf 43326085) (lf 213369) (lf 16378886649904) (lf 43326085)) (node (lf 87595) (lf 17065547159580) (lf 87595) (lf 87595)) (node (lf 6020121941324106766) (lf 8951425916250184) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62773969) (lf 10189287729164) (lf 62773969) (lf 62773969))) (node (node (lf 73231) (lf 12803741611038) (lf 73231) (lf 73231)) (node (lf 49114803) (lf 8949358694788126) (lf 49114803) (lf 49114803)) (node (lf 114327) (lf 28357193742) (lf 114327) (lf 114327)) (node (lf 33484820696) (lf 16374054809612) (lf 33484820696) (lf 33484820696))) (node (node (lf 5047131659050690568) (lf 17066900647990) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25684698779) (lf 30109909036) (lf 25684698779) (lf 25684698779)) (node (lf 115423) (lf 29975146538) (lf 115423) (lf 115423)) (node (lf 217369) (lf 15965240741926) (lf 217369) (lf 217369))) (node (node (lf 10276865685341188) (lf 7470927055968280) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 101059) (lf 28508203086) (lf 101059) (lf 101059)) (node (lf 61198023) (lf 8383519566338056) (lf 61198023) (lf 61198023)) (node (lf 206149) (lf 11704606938150) (lf 206149) (lf 206149)))) (node (node (node (lf 43855495) (lf 33337176099) (lf 16248963387448) (lf 43855495)) (node (lf 6588487181) (lf 13768878748700) (lf 6588487181) (lf 6588487181)) (node (lf 21274185) (lf 14521856968712) (lf 21274185) (lf 21274185)) (node (lf 30729779) (lf 16789063919628) (lf 30729779) (lf 30729779))) (node (node (lf 12852745) (lf 15419379335208) (lf 12852745) (lf 12852745)) (node (lf 64047252) (lf 8741138678726686) (lf 64047252) (lf 64047252)) (node (lf 59093717) (lf 15971277393940) (lf 59093717) (lf 59093717)) (node (lf 65661164) (lf 8317824282959884) (lf 65661164) (lf 65661164))) (node (node (lf 15481371) (lf 15419385626688) (lf 15481371) (lf 15481371)) (node (lf 21723960596508) (lf 8949635451745324) (lf 21723960596508) (lf 21723960596508)) (node (lf 54887) (lf 15972895346736) (lf 54887) (lf 54887)) (node (lf 199973) (lf 32791128120) (lf 199973) (lf 199973))) (node (node (lf 10351220159693830) (lf 7893826718952472) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 54366919) (lf 7894517940256822) (lf 54366919) (lf 54366919)) (node (lf 61197993) (lf 8174062599686152) (lf 61197993) (lf 61197993)) (node (lf 215375) (lf 16377544472614) (lf 215375) (lf 215375))))) (node (node (node (node (lf 69253) (lf 218465) (lf 16790399774762) (lf 69253)) (node (lf 14107824679) (lf 8740313239693336) (lf 14107824679) (lf 14107824679)) (node (lf 29180138121) (lf 8950049647657018) (lf 29180138121) (lf 29180138121)) (node (lf 62248619) (lf 16785836371976) (lf 62248619) (lf 62248619))) (node (node (lf 7048439726935172) (lf 17480959458328) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31856089771) (lf 22590017566) (lf 31856089771) (lf 31856089771)) (node (lf 6128983214411523140) (lf 28361955340) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 125669) (lf 11701116228620) (lf 125669) (lf 125669))) (node (node (lf 11416119813) (lf 47793718) (lf 11416119813) (lf 11416119813)) (node (lf 8739122729) (lf 7894103744345128) (lf 8739122729) (lf 8739122729)) (node (lf 113363) (lf 29973573668) (lf 113363) (lf 113363)) (node (lf 26405222006848) (lf 14312731080718) (lf 26405222006848) (lf 26405222006848))) (node (node (lf 21650814607) (lf 11565283686424) (lf 21650814607) (lf 21650814607)) (node (lf 34275686047) (lf 8952246791880748) (lf 34275686047) (lf 34275686047)) (node (lf 28627557) (lf 28374507580) (lf 28627557) (lf 28627557)) (node (lf 197939) (lf 8174478674646052) (lf 197939) (lf 197939)))) (node (node (node (lf 5509637) (lf 209261) (lf 12255704933424) (lf 5509637)) (node (lf 31319216807) (lf 12804386476060) (lf 31319216807) (lf 31319216807)) (node (lf 21269005) (lf 8950600208781376) (lf 21269005) (lf 21269005)) (node (lf 17074802255) (lf 5780013988191244) (lf 17074802255) (lf 17074802255))) (node (node (lf 7118946179815563) (lf 30107549724) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 17064493) (lf 24469072926) (lf 17064493) (lf 17064493)) (node (lf 36375) (lf 14526153000972) (lf 36375) (lf 36375)) (node (lf 8953906156129462) (lf 8315625259687948) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 41759383) (lf 66649123) (lf 41759383) (lf 41759383)) (node (lf 95803) (lf 7895890450753576) (lf 95803) (lf 95803)) (node (lf 49757) (lf 28363487270) (lf 49757) (lf 49757)) (node (lf 213265) (lf 8596688995374100) (lf 213265) (lf 213265))) (node (node (lf 15418974878872) (lf 6415121007530008) (lf 15418974878872) (lf 15418974878872)) (node (lf 17070649) (lf 34140126266) (lf 17070649) (lf 17070649)) (node (lf 62245541) (lf 5216926054750216) (lf 62245541) (lf 62245541)) (node (lf 203069) (lf 13491047004196) (lf 203069) (lf 203069)))) (node (node (node (lf 51726981) (lf 199555) (lf 8600953361059888) (lf 51726981)) (node (lf 5372024290913567754) (lf 50364444) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 32132931215) (lf 8951426721556558) (lf 32132931215) (lf 32132931215)) (node (lf 62759601) (lf 11291505739788) (lf 62759601) (lf 62759601))) (node (node (lf 20717063) (lf 14590448019486) (lf 20717063) (lf 20717063)) (node (lf 63796915) (lf 8949633572697118) (lf 63796915) (lf 63796915)) (node (lf 8670640303869078) (lf 15349981936654) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 130811) (lf 14312462645260) (lf 130811) (lf 130811))) (node (node (lf 21649238665) (lf 13426116558906) (lf 21649238665) (lf 21649238665)) (node (lf 17205419664554) (lf 6767929488075820) (lf 17205419664554) (lf 17205419664554)) (node (lf 115297) (lf 14526160865322) (lf 115297) (lf 115297)) (node (lf 212253) (lf 22858987562) (lf 212253) (lf 212253))) (node (node (lf 10280714512909316) (lf 24467500056) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 22319685) (lf 30120394836) (lf 22319685) (lf 22319685)) (node (lf 60657319) (lf 7328538151626760) (lf 60657319) (lf 60657319)) (node (lf 213321) (lf 12116923801638) (lf 213321) (lf 213321)))) (node (node (node (lf 19141127) (lf 13421544225816) (lf 14319978842172) (lf 19141127)) (node (lf 14641550885) (lf 13769684058140) (lf 14641550885) (lf 14641550885)) (node (lf 49745) (lf 15347295998984) (lf 49745) (lf 49745)) (node (lf 8813030826419378) (lf 6274107029604364) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 21240329) (lf 13424770706476) (lf 21240329) (lf 21240329)) (node (lf 8470687271) (lf 6556135522326568) (lf 8470687271) (lf 8470687271)) (node (lf 59093705) (lf 28364587050) (lf 59093705) (lf 59093705)) (node (lf 64084188) (lf 21512091662) (lf 64084188) (lf 64084188))) (node (node (lf 49100435) (lf 14183106911304) (lf 49100435) (lf 49100435)) (node (lf 17062723131) (lf 7894516598079532) (lf 17062723131) (lf 17062723131)) (node (lf 6381115388755739682) (lf 14527773581362) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 208165) (lf 31180509244) (lf 208165) (lf 208165))) (node (node (lf 31052354215) (lf 7471889128649752) (lf 31052354215) (lf 31052354215)) (node (lf 8106588688450694) (lf 7895067696074806) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61197001) (lf 7329775102217224) (lf 61197001) (lf 61197001)) (node (lf 212309) (lf 6274935689863210) (lf 212309) (lf 212309))))) (node (node (node (node (lf 99973) (lf 202083) (lf 15965762910250) (lf 99973)) (node (lf 14105727525) (lf 8953893374980120) (lf 14105727525) (lf 14105727525)) (node (lf 7614145052117128) (lf 8950599403475002) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65918635) (lf 15961199507464) (lf 65918635) (lf 65918635))) (node (node (lf 11278859) (lf 83484) (lf 11278859) (lf 11278859)) (node (lf 23801973389) (lf 7470652983365662) (lf 23801973389) (lf 23801973389)) (node (lf 32941386437) (lf 14522663326732) (lf 32941386437) (lf 32941386437)) (node (lf 31780407) (lf 7330050516997132) (lf 31780407) (lf 31780407))) (node (node (lf 40184467) (lf 51213370) (lf 40184467) (lf 40184467)) (node (lf 16255315497) (lf 7261197358891048) (lf 16255315497) (lf 16255315497)) (node (lf 114379) (lf 15349987703844) (lf 114379) (lf 114379)) (node (lf 199939) (lf 7331837491841038) (lf 199939) (lf 199939))) (node (node (lf 25677346447) (lf 12802238986264) (lf 25677346447) (lf 25677346447)) (node (lf 8950050334534814) (lf 26891292726) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 30726757) (lf 31733897276) (lf 30726757) (lf 30726757)) (node (lf 214327) (lf 12116655366180) (lf 214327) (lf 214327)))) (node (node (node (lf 9710085) (lf 209263) (lf 15966568214576) (lf 9710085)) (node (lf 31317117577) (lf 14591099686940) (lf 31317117577) (lf 31317117577)) (node (lf 11688645606020164) (lf 7895893671979072) (lf 11688645606020164) (lf 11688645606020164)) (node (lf 25168269069390) (lf 9776971914252) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 23053) (lf 34142485532) (lf 23053) (lf 23053)) (node (lf 46488233) (lf 30106239006) (lf 46488233) (lf 46488233)) (node (lf 111303) (lf 15972885909516) (lf 111303) (lf 111303)) (node (lf 16271069753) (lf 12250873095180) (lf 16271069753) (lf 16271069753))) (node (node (lf 41758343) (lf 12806293058614) (lf 41758343) (lf 41758343)) (node (lf 8202774059) (lf 8952246255009832) (lf 8202774059) (lf 8202774059)) (node (lf 47645) (lf 15972892725286) (lf 47645) (lf 47645)) (node (lf 198933) (lf 11429486808100) (lf 198933) (lf 198933))) (node (node (lf 20003) (lf 7892864646271000) (lf 20003) (lf 20003)) (node (lf 25954181793) (lf 30115151936) (lf 25954181793) (lf 25954181793)) (node (lf 118375) (lf 6202088480577544) (lf 118375) (lf 118375)) (node (lf 211265) (lf 16377276037156) (lf 211265) (lf 211265)))) (node (node (node (lf 10231303) (lf 211867) (lf 8175854943239218) (lf 10231303)) (node (lf 12804953031818) (lf 58769436) (lf 12804953031818) (lf 12804953031818)) (node (lf 8389164252632206) (lf 8953901428043860) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 61186737) (lf 12253578421260) (lf 61186737) (lf 61186737))) (node (node (lf 14177456166022) (lf 17064349200414) (lf 14177456166022) (lf 14177456166022)) (node (lf 64317093) (lf 7472852006637598) (lf 64317093) (lf 64317093)) (node (lf 31765077) (lf 14522128550932) (lf 31765077) (lf 31765077)) (node (lf 66975475) (lf 16786373244940) (lf 66975475) (lf 66975475))) (node (node (lf 14864921996436) (lf 15419384053818) (lf 14864921996436) (lf 14864921996436)) (node (lf 8809174868251802) (lf 7893829403307052) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 15491736383696) (lf 16246161070122) (lf 15491736383696) (lf 15491736383696)) (node (lf 220445) (lf 23664291888) (lf 220445) (lf 220445))) (node (node (lf 45435525) (lf 27688737816) (lf 45435525) (lf 45435525)) (node (lf 15696547384002) (lf 34150087776) (lf 15696547384002) (lf 15696547384002)) (node (lf 12674634408839240) (lf 13490527963144) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 211277) (lf 12254362756134) (lf 211277) (lf 211277)))) (node (node (node (lf 19157513) (lf 51195928) (lf 16245742149692) (lf 19157513)) (node (lf 8200149541) (lf 17068231524380) (lf 8200149541) (lf 8200149541)) (node (lf 59089615) (lf 29966233608) (lf 59089615) (lf 59089615)) (node (lf 25579378755668) (lf 7329638200133644) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 18702447680524) (lf 13426112888876) (lf 18702447680524) (lf 18702447680524)) (node (lf 5588619149531696150) (lf 25813876776) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 56988313) (lf 58540088) (lf 56988313) (lf 56988313)) (node (lf 6885977045520137278) (lf 7329638468569102) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 8194894349) (lf 17069305270339) (lf 8194894349) (lf 8194894349)) (node (lf 8471211551) (lf 7472853885685804) (lf 8471211551) (lf 8471211551)) (node (lf 117443) (lf 58488888) (lf 117443) (lf 117443)) (node (lf 204071) (lf 14319999819844) (lf 204071) (lf 204071))) (node (node (lf 15828072088710) (lf 7050088977301528) (lf 15828072088710) (lf 15828072088710)) (node (lf 10890807817) (lf 8951011183467574) (lf 10890807817) (lf 10890807817)) (node (lf 65393321) (lf 6907837511914504) (lf 65393321) (lf 65393321)) (node (lf 210263) (lf 6908254392180778) (lf 210263) (lf 210263))))) (node (node (node (node (lf 99975) (lf 201065) (lf 6909216464862250) (lf 99975)) (node (lf 7663276553) (lf 12528165338140) (lf 7663276553) (lf 7663276553)) (node (lf 8177645701662856) (lf 7895892866672698) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 25028547102764) (lf 7331424369671176) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 40704651) (lf 25007256604) (lf 40704651) (lf 40704651)) (node (lf 12117892221068) (lf 6556134180149278) (lf 12117892221068) (lf 12117892221068)) (node (lf 8600134121530516) (lf 29967282188) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66974455) (lf 8596687921632268) (lf 66974455) (lf 66974455))) (node (node (lf 14588969297028) (lf 52528712) (lf 14588969297028) (lf 14588969297028)) (node (lf 16257413657) (lf 8950047231737896) (lf 16257413657) (lf 16257413657)) (node (lf 128723) (lf 15972892200996) (lf 128723) (lf 128723)) (node (lf 207763) (lf 21513664532) (lf 207763) (lf 207763))) (node (node (lf 7824008820894862) (lf 17475181230104) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 98881) (lf 33333768246) (lf 98881) (lf 98881)) (node (lf 30722597) (lf 15352410447934) (lf 30722597) (lf 30722597)) (node (lf 205113) (lf 12254094320676) (lf 205113) (lf 205113)))) (node (node (node (lf 39129733) (lf 202101) (lf 13492657616944) (lf 39129733)) (node (lf 8174891678910600) (lf 45111324) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 11688645606017036) (lf 7473269960645704) (lf 11688645606017036) (lf 11688645606017036)) (node (lf 62770895) (lf 8383657542163468) (lf 62770895) (lf 62770895))) (node (node (lf 23122482308) (lf 42810398) (lf 23122482308) (lf 23122482308)) (node (lf 91699) (lf 6767927609027614) (lf 91699) (lf 91699)) (node (lf 126675) (lf 29972569102) (lf 126675) (lf 126675)) (node (lf 17144231350488) (lf 13075507343372) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 7656974857) (lf 14592999467062) (lf 7656974857) (lf 7656974857)) (node (lf 5660817894048293914) (lf 25814925356) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 49759) (lf 14523476500522) (lf 49759) (lf 49759)) (node (lf 206101) (lf 15964972306468) (lf 206101) (lf 206101))) (node (node (lf 85667) (lf 6415395885439000) (lf 85667) (lf 85667)) (node (lf 50684064) (lf 28506630216) (lf 50684064) (lf 50684064)) (node (lf 29150759) (lf 6694669693491208) (lf 29150759) (lf 29150759)) (node (lf 219457) (lf 8317827504185380) (lf 219457) (lf 219457)))) (node (node (node (lf 39654023) (lf 199041) (lf 31165806648) (lf 39654023)) (node (lf 16105366963338) (lf 14592978742300) (lf 16105366963338) (lf 16105366963338)) (node (lf 21274185) (lf 15343269451784) (lf 21274185) (lf 21274185)) (node (lf 32005791920) (lf 13490529011724) (lf 32005791920) (lf 32005791920))) (node (node (lf 14177456166022) (lf 44123688) (lf 14177456166022) (lf 14177456166022)) (node (lf 64054436) (lf 8739901728136222) (lf 64054436) (lf 64054436)) (node (lf 25473561) (lf 28358768660) (lf 25473561) (lf 25473561)) (node (lf 65918651) (lf 8316587332369420) (lf 65918651) (lf 65918651))) (node (node (lf 79387) (lf 17480968371258) (lf 79387) (lf 79387)) (node (lf 8740166173) (lf 7260785578898476) (lf 8740166173) (lf 8740166173)) (node (lf 52837) (lf 28366106672) (lf 52837) (lf 52837)) (node (lf 217375) (lf 41973816) (lf 217375) (lf 217375))) (node (node (lf 7392742919) (lf 34131213336) (lf 7392742919) (lf 7392742919)) (node (lf 15696546595972) (lf 7894105623393334) (lf 15696546595972) (lf 15696546595972)) (node (lf 12674634408824872) (lf 5992631513925640) (lf 12674634408824872) (lf 12674634408824872)) (node (lf 218445) (lf 13491315439654) (lf 218445) (lf 218445)))) (node (node (node (lf 27017941639) (lf 13426107645976) (lf 16386939738172) (lf 27017941639)) (node (lf 14645748269) (lf 17481623703580) (lf 14645748269) (lf 14645748269)) (node (lf 58963) (lf 14526151952392) (lf 58963) (lf 58963)) (node (lf 64349909) (lf 5992769489751052) (lf 64349909) (lf 64349909))) (node (node (lf 13380115) (lf 14591636571692) (lf 13380115) (lf 13380115)) (node (lf 33201942195) (lf 30108860456) (lf 33201942195) (lf 33201942195)) (node (lf 47691) (lf 31733923948) (lf 47691) (lf 47691)) (node (lf 17556546632894) (lf 11701385712654) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 9998691925767180) (lf 15421668114516) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 25954186935) (lf 7473266202549292) (lf 25954186935) (lf 25954186935)) (node (lf 124651) (lf 31193878584) (lf 124651) (lf 124651)) (node (lf 199979) (lf 11429459545124) (lf 199979) (lf 199979))) (node (node (lf 6587436581) (lf 8950045084254232) (lf 6587436581) (lf 6587436581)) (node (lf 5911824443228325896) (lf 8741141899952182) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 120427) (lf 12112897269768) (lf 120427) (lf 120427)) (node (lf 210267) (lf 8597104265027626) (lf 210267) (lf 210267)))))) (node (node (node (node (node (lf 9735) (lf 213345) (lf 13079533875242) (lf 9735)) (node (lf 6587436553) (lf 8739900922829848) (lf 6587436553) (lf 6587436553)) (node (lf 31327621829) (lf 7472306008916026) (lf 31327621829) (lf 31327621829)) (node (lf 62773995) (lf 18269368328) (lf 62773995) (lf 62773995))) (node (node (lf 11565309168772) (lf 15419375140888) (lf 8317831799152708) (lf 11565309168772)) (node (lf 14645746189) (lf 17072526508060) (lf 14645746189) (lf 14645746189)) (node (lf 108179) (lf 16383591111688) (lf 108179) (lf 108179)) (node (lf 65399525) (lf 8314938064915468) (lf 65399525) (lf 65399525))) (node (node (lf 11416119827) (lf 17068647837740) (lf 11416119827) (lf 11416119827)) (node (lf 16930540709014) (lf 8949360036965416) (lf 16930540709014) (lf 16930540709014)) (node (lf 63003) (lf 14523474927652) (lf 63003) (lf 63003)) (node (lf 31769153) (lf 19074674702) (lf 31769153) (lf 31769153))) (node (node (lf 10069198377858062) (lf 17072546181216) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 34276212383) (lf 8740315924047916) (lf 34276212383) (lf 34276212383)) (node (lf 100003) (lf 28369779772) (lf 100003) (lf 100003)) (node (lf 201009) (lf 11704337454116) (lf 201009) (lf 201009)))) (node (node (node (lf 99987) (lf 199021) (lf 8319477576945706) (lf 99987)) (node (lf 22726658697) (lf 17475986537500) (lf 22726658697) (lf 22726658697)) (node (lf 16108059722890) (lf 7472856570040384) (lf 16108059722890) (lf 16108059722890)) (node (lf 62245549) (lf 8388192490790920) (lf 62245549) (lf 62245549))) (node (node (lf 53288587) (lf 26894700572) (lf 53288587) (lf 53288587)) (node (lf 90673) (lf 7893140329486366) (lf 90673) (lf 90673)) (node (lf 61017) (lf 14525347691532) (lf 61017) (lf 61017)) (node (lf 66973415) (lf 6908250365648908) (lf 66973415) (lf 66973415))) (node (node (lf 14433815) (lf 58820192) (lf 14433815) (lf 14433815)) (node (lf 10985778093510680) (lf 7473265665678376) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 8811378329097370) (lf 14523743888422) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 206089) (lf 11702191019028) (lf 206089) (lf 206089))) (node (node (lf 30249665177) (lf 7469964983286808) (lf 30249665177) (lf 30249665177)) (node (lf 17071673) (lf 28502960186) (lf 17071673) (lf 17071673)) (node (lf 61196965) (lf 15971293122640) (lf 61196965) (lf 61196965)) (node (lf 215355) (lf 16239836557348) (lf 215355) (lf 215355)))) (node (node (node (lf 51714693) (lf 214393) (lf 16791205083184) (lf 51714693)) (node (lf 10488934528992266) (lf 17477865592860) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 6020685853485732878) (lf 8952250549977160) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62773937) (lf 10189288777740) (lf 62773937) (lf 62773937))) (node (node (lf 8134155) (lf 13425303909406) (lf 8134155) (lf 8134155)) (node (lf 48064147) (lf 7471889933956126) (lf 48064147) (lf 48064147)) (node (lf 126663) (lf 29967806478) (lf 126663) (lf 126663)) (node (lf 33484296408) (lf 16786373242892) (lf 33484296408) (lf 33484296408))) (node (node (lf 9857679021583368) (lf 17479217511478) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 25684694683) (lf 33331146796) (lf 25684694683) (lf 25684694683)) (node (lf 114383) (lf 28364535850) (lf 114383) (lf 114383)) (node (lf 218393) (lf 16240118650918) (lf 218393) (lf 218393))) (node (node (lf 10280714513697314) (lf 7893139524179992) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 102083) (lf 30118821966) (lf 102083) (lf 102083)) (node (lf 61197991) (lf 6202225919532040) (lf 61197991) (lf 61197991)) (node (lf 202055) (lf 6696735304340518) (lf 202055) (lf 202055)))) (node (node (node (lf 52252295) (lf 21917349912) (lf 15968447265852) (lf 52252295)) (node (lf 14642600491) (lf 15418152481820) (lf 14642600491) (lf 14642600491)) (node (lf 25469519) (lf 15346490689544) (lf 25469519) (lf 25469519)) (node (lf 64875251) (lf 5851894561392652) (lf 64875251) (lf 64875251))) (node (node (lf 21241353) (lf 45172268) (lf 21241353) (lf 21241353)) (node (lf 93751) (lf 8952244912832542) (lf 93751) (lf 93751)) (node (lf 56994505) (lf 16383594257428) (lf 56994505) (lf 56994505)) (node (lf 65661148) (lf 8388193027661836) (lf 65661148) (lf 65661148))) (node (node (lf 15482395) (lf 17068242825280) (lf 15482395) (lf 15482395)) (node (lf 97855) (lf 7050091661656108) (lf 97855) (lf 97855)) (node (lf 58983) (lf 16247773255728) (lf 58983) (lf 58983)) (node (lf 202021) (lf 25543343164) (lf 202021) (lf 202021))) (node (node (lf 5299825683971458054) (lf 8949357889481752) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 60658375) (lf 8738942876680246) (lf 60658375) (lf 60658375)) (node (lf 33481412297) (lf 6203875186985992) (lf 33481412297) (lf 33481412297)) (node (lf 216399) (lf 16789862905894) (lf 216399) (lf 216399))))) (node (node (node (node (lf 71301) (lf 220075) (lf 13079533877290) (lf 71301)) (node (lf 14103629321) (lf 8951419473799192) (lf 14103629321) (lf 14103629321)) (node (lf 31327621769) (lf 7472855764734010) (lf 31327621769) (lf 31327621769)) (node (lf 65920747) (lf 13074970474504) (lf 65920747) (lf 65920747))) (node (node (lf 13766483841670) (lf 26213891100) (lf 13766483841670) (lf 13766483841670)) (node (lf 23264578189) (lf 6555859302240286) (lf 23264578189) (lf 23264578189)) (node (lf 6128138514200037396) (lf 29972568076) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 125653) (lf 11701117277196) (lf 125653) (lf 125653))) (node (node (lf 9712814068605956) (lf 47744566) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 8739122713) (lf 8738528680768552) (lf 8739122713) (lf 8739122713)) (node (lf 113355) (lf 28362962980) (lf 113355) (lf 113355)) (node (lf 51571114048) (lf 15962004813838) (lf 51571114048) (lf 51571114048))) (node (node (lf 25677872795) (lf 11840162641944) (lf 25677872795) (lf 25677872795)) (node (lf 34275683999) (lf 8953896059334700) (lf 34275683999) (lf 34275683999)) (node (lf 30724709) (lf 31193878588) (lf 30724709) (lf 30724709)) (node (lf 199987) (lf 8315216164049956) (lf 199987) (lf 199987)))) (node (node (node (lf 9703941) (lf 197999) (lf 6697286402335792) (lf 9703941)) (node (lf 31317118601) (lf 13216704909340) (lf 31317118601) (lf 31317118601)) (node (lf 28615181) (lf 7473268886903872) (lf 28615181) (lf 28615181)) (node (lf 25168269071462) (lf 5991120222297100) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 72205) (lf 30115938332) (lf 72205) (lf 72205)) (node (lf 17064489) (lf 25005945886) (lf 17064489) (lf 17064489)) (node (lf 6165082517612825622) (lf 14527763619852) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 127609) (lf 8385994004389900) (lf 127609) (lf 127609))) (node (node (lf 40185479) (lf 66668158) (lf 40185479) (lf 40185479)) (node (lf 8471737907) (lf 8740315387177000) (lf 8471737907) (lf 8471737907)) (node (lf 25475613) (lf 29974100006) (lf 25475613) (lf 25475613)) (node (lf 215313) (lf 12114507882516) (lf 215313) (lf 215313))) (node (node (lf 30115185310) (lf 6555858496933912) (lf 30115185310) (lf 30115185310)) (node (lf 17070641) (lf 26893914176) (lf 17070641) (lf 17070641)) (node (lf 64342725) (lf 11013942417416) (lf 64342725) (lf 64342725)) (node (lf 205117) (lf 14315683870756) (lf 205117) (lf 205117)))) (node (node (node (lf 69127) (lf 201607) (lf 8601228238968880) (lf 69127)) (node (lf 10492234942923786) (lf 52465692) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 32132404879) (lf 8953900622737486) (lf 32132404879) (lf 32132404879)) (node (lf 62247633) (lf 11428944694284) (lf 62247633) (lf 62247633))) (node (node (lf 20725263) (lf 14594742986782) (lf 20725263) (lf 20725263)) (node (lf 32664022707) (lf 7472302250819614) (lf 32664022707) (lf 32664022707)) (node (lf 111193) (lf 15971275821070) (lf 111193) (lf 111193)) (node (lf 128755) (lf 15961736378380) (lf 128755) (lf 128755))) (node (node (lf 29167530645) (lf 14593536337978) (lf 29167530645) (lf 29167530645)) (node (lf 17205419664538) (lf 7049404466883628) (lf 17205419664538) (lf 17205419664538)) (node (lf 12391577405141072) (lf 14527771484202) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 215325) (lf 13491876431914) (lf 215325) (lf 215325))) (node (node (lf 45437605) (lf 25004373016) (lf 45437605) (lf 45437605)) (node (lf 26520133) (lf 33341632596) (lf 26520133) (lf 26520133)) (node (lf 8671741968485542) (lf 12116138418184) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 214345) (lf 6697147621204006) (lf 214345) (lf 214345)))) (node (node (node (lf 6558213) (lf 11566789447704) (lf 15969252575292) (lf 6558213)) (node (lf 8199099917) (lf 14182002491420) (lf 8199099917) (lf 8199099917)) (node (lf 25469513) (lf 14523467587592) (lf 25469513) (lf 25469513)) (node (lf 125557) (lf 11288799365132) (lf 125557) (lf 125557))) (node (node (lf 21258765) (lf 12804950881324) (lf 21258765) (lf 21258765)) (node (lf 15986880039) (lf 6767241756432424) (lf 15986880039) (lf 15986880039)) (node (lf 65389273) (lf 29975199786) (lf 65389273) (lf 65389273)) (node (lf 130687) (lf 14315163262990) (lf 130687) (lf 130687))) (node (node (lf 49100427) (lf 14595423774792) (lf 49100427) (lf 49100427)) (node (lf 8740695583) (lf 8738941534502956) (lf 8740695583) (lf 8740695583)) (node (lf 118501) (lf 15971285258290) (lf 118501) (lf 118501)) (node (lf 197927) (lf 31717382204) (lf 197927) (lf 197927))) (node (node (lf 31052353159) (lf 7894101596861464) (lf 31052353159) (lf 31052353159)) (node (lf 102985) (lf 8739492632498230) (lf 102985) (lf 102985)) (node (lf 61196969) (lf 8174200038640648) (lf 61196969) (lf 61196969)) (node (lf 214357) (lf 12117459623978) (lf 214357) (lf 214357))))) (node (node (node (node (lf 71303) (lf 207203) (lf 16240641865770) (lf 71303)) (node (lf 7661177353) (lf 11566088993820) (lf 7661177353) (lf 7661177353)) (node (lf 8177095005538440) (lf 7473268081597498) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61707947) (lf 16236078462984) (lf 61707947) (lf 61707947))) (node (node (lf 11279883) (lf 99868) (lf 11279883) (lf 11279883)) (node (lf 31856089765) (lf 8948396622106654) (lf 31856089765) (lf 31856089765)) (node (lf 32939281045) (lf 14523468636172) (lf 32939281045) (lf 32939281045)) (node (lf 33353319) (lf 8174475453420556) (lf 33353319) (lf 33353319))) (node (node (lf 40184453) (lf 50364451) (lf 40184453) (lf 40184453)) (node (lf 16255315481) (lf 7472303592996904) (lf 16255315481) (lf 16255315481)) (node (lf 128735) (lf 14527769911332) (lf 128735) (lf 128735)) (node (lf 201607) (lf 8177087061991438) (lf 201607) (lf 201607))) (node (node (lf 7821947101064334) (lf 14588952197144) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17480567059614) (lf 27696602166) (lf 17480567059614) (lf 17480567059614)) (node (lf 28625477) (lf 31999188028) (lf 28625477) (lf 28625477)) (node (lf 198969) (lf 7330466055086116) (lf 198969) (lf 198969)))) (node (node (node (lf 18098693) (lf 218023) (lf 16241447170096) (lf 18098693)) (node (lf 31319216777) (lf 15415736553500) (lf 31319216777) (lf 31319216777)) (node (lf 11687544482203660) (lf 8740318608402496) (lf 11687544482203660) (lf 11687544482203660)) (node (lf 66969323) (lf 6694807669316620) (lf 66969323) (lf 66969323))) (node (node (lf 11811341) (lf 13422887981086) (lf 11811341) (lf 11811341)) (node (lf 50684589) (lf 33327476766) (lf 50684589) (lf 50684589)) (node (lf 126681) (lf 16236615345676) (lf 126681) (lf 126681)) (node (lf 31773241) (lf 8175025209238540) (lf 31773241) (lf 31773241))) (node (node (lf 48053911) (lf 13425310200886) (lf 48053911) (lf 48053911)) (node (lf 8202774043) (lf 8953895522463784) (lf 8202774043) (lf 8202774043)) (node (lf 59095765) (lf 16246160021542) (lf 59095765) (lf 59095765)) (node (lf 199957) (lf 11704364717092) (lf 199957) (lf 199957))) (node (node (lf 22051) (lf 8737289582694424) (lf 22051) (lf 22051)) (node (lf 50691248) (lf 33336389696) (lf 50691248) (lf 50691248)) (node (lf 29151847) (lf 6272457225279496) (lf 29151847) (lf 29151847)) (node (lf 213313) (lf 16789594470436) (lf 213313) (lf 213313)))) (node (node (node (lf 10235399) (lf 213375) (lf 25517652024) (lf 10235399)) (node (lf 16105367230114) (lf 65073180) (lf 16105367230114) (lf 16105367230114)) (node (lf 8389164252630158) (lf 8953903038656608) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32005804240) (lf 21511565324) (lf 32005804240) (lf 32005804240))) (node (node (lf 27686409350) (lf 17068644167710) (lf 27686409350) (lf 27686409350)) (node (lf 64317077) (lf 8739489411272734) (lf 64317077) (lf 64317077)) (node (lf 23374361) (lf 14522665423892) (lf 23374361) (lf 23374361)) (node (lf 66975467) (lf 6909212438330380) (lf 66975467) (lf 66975467))) (node (node (lf 14863981684872) (lf 17067437518906) (lf 14863981684872) (lf 14863981684872)) (node (lf 8740173357) (lf 8738254339730476) (lf 8740173357) (lf 8740173357)) (node (lf 15491736383648) (lf 16247771682858) (lf 15491736383648) (lf 15491736383648)) (node (lf 210207) (lf 23664293936) (lf 210207) (lf 210207))) (node (node (lf 60119717) (lf 28494047256) (lf 60119717) (lf 60119717)) (node (lf 14595424355460) (lf 34156379256) (lf 14595424355460) (lf 14595424355460)) (node (lf 12674634408839208) (lf 14315161690120) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 212301) (lf 22295900198) (lf 212301) (lf 212301)))) (node (node (node (lf 9808654857) (lf 13424765463576) (lf 16248963387452) (lf 9808654857)) (node (lf 6588484109) (lf 17480549957660) (lf 6588484109) (lf 6588484109)) (node (lf 59089609) (lf 28355622920) (lf 59089609) (lf 59089609)) (node (lf 25579782195284) (lf 8174063136557068) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 18702447680520) (lf 13770112929836) (lf 18702447680520) (lf 18702447680520)) (node (lf 5588619561984085014) (lf 26887622696) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 65385113) (lf 55394364) (lf 65385113) (lf 65385113)) (node (lf 17557085609182) (lf 8314800894396430) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 9996488740972556) (lf 17069324955720) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 17062196791) (lf 7895066353897516) (lf 17062196791) (lf 17062196791)) (node (lf 120551) (lf 28369779768) (lf 120551) (lf 120551)) (node (lf 207143) (lf 16798732839016) (lf 207143) (lf 207143))) (node (node (lf 8104935117636742) (lf 7472301445513240) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14112033289) (lf 7895892329801782) (lf 14112033289) (lf 14112033289)) (node (lf 61182633) (lf 7330049980126216) (lf 61182633) (lf 61182633)) (node (lf 214359) (lf 7330466860392490) (lf 214359) (lf 214359))))) (node (node (node (node (lf 75403) (lf 202089) (lf 8316591358901290) (lf 75403)) (node (lf 14107828777) (lf 13215362726940) (lf 14107828777) (lf 14107828777)) (node (lf 104011) (lf 8951424037201978) (lf 104011) (lf 104011)) (node (lf 121579) (lf 8175849306094600) (lf 121579) (lf 121579))) (node (node (lf 44898955) (lf 26221245468) (lf 44898955) (lf 44898955)) (node (lf 16241464267940) (lf 6767240414255134) (lf 16241464267940) (lf 16241464267940)) (node (lf 8599858840176788) (lf 18812270604) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65400551) (lf 6274931663331340) (lf 65400551) (lf 65400551))) (node (node (lf 77335) (lf 54101582) (lf 77335) (lf 77335)) (node (lf 16255308313) (lf 7472853348814888) (lf 16255308313) (lf 16255308313)) (node (lf 108187) (lf 16246159497252) (lf 108187) (lf 108187)) (node (lf 208131) (lf 16239310198804) (lf 208131) (lf 208131))) (node (node (lf 7824008685366414) (lf 6062590089247768) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740698681) (lf 34139077686) (lf 8740698681) (lf 8740698681)) (node (lf 26511909) (lf 15971288404030) (lf 26511909) (lf 26511909)) (node (lf 207161) (lf 6697284791723044) (lf 207161) (lf 207161)))) (node (node (node (lf 43324037) (lf 205173) (lf 14317294483504) (lf 43324037)) (node (lf 15965644998792) (lf 12530044393500) (lf 15965644998792) (lf 15965644998792)) (node (lf 106063) (lf 8951013599386696) (lf 106063) (lf 106063)) (node (lf 66969295) (lf 11015017211916) (lf 66969295) (lf 66969295))) (node (node (lf 45161098) (lf 51199006) (lf 45161098) (lf 45161098)) (node (lf 10770410849977362) (lf 7471615056047134) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 108183) (lf 14521858541582) (lf 108183) (lf 108183)) (node (lf 33484826856) (lf 14312462643212) (lf 33484826856) (lf 33484826856))) (node (node (lf 9855475836790792) (lf 14594749278262) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 5660817894048289818) (lf 26888671276) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 48719) (lf 15348110221354) (lf 48719) (lf 48719)) (node (lf 211225) (lf 16239850215460) (lf 211225) (lf 211225))) (node (node (lf 87715) (lf 6556133374842904) (lf 87715) (lf 87715)) (node (lf 99907) (lf 30117249096) (lf 99907) (lf 99907)) (node (lf 27037223) (lf 6905775927597064) (lf 27037223) (lf 27037223)) (node (lf 222127) (lf 8319476771639332) (lf 222127) (lf 222127)))) (node (node (node (lf 43848327) (lf 203137) (lf 31703726136) (lf 43848327)) (node (lf 88621) (lf 15417615608860) (lf 88621) (lf 88621)) (node (lf 25469519) (lf 15343537888264) (lf 25469519) (lf 25469519)) (node (lf 32004743344) (lf 14315162738700) (lf 32004743344) (lf 32004743344))) (node (node (lf 3938825) (lf 13424769657896) (lf 3938825) (lf 3938825)) (node (lf 64054420) (lf 7895889108576286) (lf 64054420) (lf 64054420)) (node (lf 31765065) (lf 14525349788692) (lf 31765065) (lf 31765065)) (node (lf 65923821) (lf 8598062311177228) (lf 65923821) (lf 65923821))) (node (node (lf 8141339) (lf 13770118172736) (lf 8141339) (lf 8141339)) (node (lf 11122667829090332) (lf 7471891813004332) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 54885) (lf 28366108720) (lf 54885) (lf 54885)) (node (lf 218399) (lf 25543343160) (lf 218399) (lf 218399))) (node (node (lf 13838864935) (lf 6556820569615384) (lf 13838864935) (lf 13838864935)) (node (lf 101959) (lf 8738530559816758) (lf 101959) (lf 101959)) (node (lf 12674634408300584) (lf 6203737748031496) (lf 12674634408300584) (lf 12674634408300584)) (node (lf 221517) (lf 14315952306214) (lf 221517) (lf 221517)))) (node (node (node (lf 27022135943) (lf 13770107686936) (lf 16799258171452) (lf 27022135943)) (node (lf 14642600461) (lf 15420836846620) (lf 14642600461) (lf 14642600461)) (node (lf 42515) (lf 14527762571272) (lf 42515) (lf 42515)) (node (lf 125683) (lf 6203875723856908) (lf 125683) (lf 125683))) (node (node (lf 47000211) (lf 14594746656812) (lf 47000211) (lf 47000211)) (node (lf 25683644055) (lf 33330098216) (lf 25683644055) (lf 25683644055)) (node (lf 63069) (lf 14522132745252) (lf 63069) (lf 63069)) (node (lf 8989227831901374) (lf 7330050785432590) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 9998691925764108) (lf 17070927179860) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 25954186911) (lf 7895478670761004) (lf 25954186911) (lf 25954186911)) (node (lf 120515) (lf 31197024312) (lf 120515) (lf 120515)) (node (lf 203051) (lf 11429460593700) (lf 203051) (lf 203051))) (node (node (lf 7661178405) (lf 7472851201331224) (lf 7661178405) (lf 7661178405)) (node (lf 5912387942937561096) (lf 8952248134058038) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 29153899) (lf 7330462296989704) (lf 29153899) (lf 29153899)) (node (lf 212315) (lf 12254899627050) (lf 212315) (lf 212315)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c85aa0229b9a7049c0a7099b821d5866a875620f6fb836e0899bfe0dda22e7098542883808a3398ef63bf85b216a8e2638c9b9a7049c0a3c28f221d5a21e15885ce175843e6f69c462e3817600b83ed883e20e6fb622f6fb9c2688ba20f19aa20d88bc5366e09c266fb836e0899bfe16c9b9a7048756875505b390905940cd032158622b4268edd40ccf120f18ee738c8ee5305cada3909031304cc123058a4d339c4be0898ce66ff6217158a1ff3b7909a3c24ce733984926e08c0214d9c49339c12a132848d2c5cee220ed09e3be4227089837620e844a87b9bee3399c3a2c583b200683e217c9c0a87f866a70961ff089883a87b9bee1128ce670e83762c583b200683ea2e49c4e30183e217c9c0a0229b8204a85ce891a1fe6e6a21e3c89c2638c84de3bf8499339c83a891a23e88a4b1787f9b9a2d89c52089883a112a1da2d3882e8859c127118d6a2c58ade87b9bee8919c4201b87820dd83e60fa809e0319b9604ba23288e9c3a17c9c0a07e8cca0058ce688b8e2188cc5ce87f9b9a2d89c52089883a112a1da2d3882e8859c127118d6a2c5a24688a9c3a17ca23187bc44a0dda2420ec8ade2b8a1ed891c44a08983760db83726fb9c0a89083b22b78ae20f9858a12b6243006801e0fa8aee12c623f11282260dd865a88e9bee12b84aa2b8801e0ec623b1989c2588ac22620e844a0dda22a007802e0ec8ade0fa622b88aa237022817588cdc0a332a21e3398f1a88bd09a41c4e2b38a86c188adb8287f9b9a089883a112a1da710a22a71489162cd9c12709873e87782ea1b18f5a38c907a33b8d6a3289c4588ac83a112a1fe6e6822670483762d883b2007808a16a9b827029c260ba81fa19785d21cf857e3c68e263d486be14384de7129bee889cc1a12c621f07e857d883c5aa70261d70ba812a13786be38ac48e2b5e20a3d4483b8839c528879c26712883a6fb84e23009bda0daa1fe6e69c1216a9c0a07e85d619a857e3c88e323bfa1d6126483b8839c528878b626f6836a87f9b9a0899c120dda2260ec83f611985aa7119c0a07e85d688a8126052813e6e59b8202a806220e8ee238b8e2a3c780162b5858588adb9a70281fa2dc836a12a865a15f8f1e38b8ee20f16227712808a026a22387c9b81887dc268839c522d89bda87f9b9a0899c120dd8ca2711a1a61068d6e8879bee30684b2007813e0ec9b8215c82ea526621f8839c526f6836a87f9b9a70485aa70281fa175866a15f86463c6909a3cb620f6f682260dda20e71184662d3a1da0ec808a328a1dd883dc1235a8b1e1068b728838bad886c78a0268b661ec62172448916710a2131e2809a2d987b5883dc1235a8b1e87f9b9a40e8e2e41d8cee24489167108e7b1e2809a2d987b938ece3a39e61df6e0a1de710620b4268ef5880cb722eb61ff0898376024a2027128b5a0ec846616985b27119c0a7148b1e87f62074278f1d880c0920899c120dda2026e085a616c9c267029c520dc8cca2caa1fe0ec8ade2b88b4e7118d6a33890723898ede3c6a1fa6f6a206160865a19a9bee04f84b5881c5ce0f961fb0dc841a175a1f987fccca0dca1fe70462030899c1216985b27029c520dc8cca2caa1f2876a1ff0fd844a1199bda71185d635a8ce241c8e263b78f1a87ec83a87dc00e16161f32199c4187bc3ea879c02e12c61e30c98351089e1e27108b6614b9c4a709852a6e085126fb83aa04a8c0212fa1e66e6822670285aa63f878a1ec87ba273a1eb29d8939089c0620ba878a04a836e19a81fa1268ef63898e6a08989121ee61e7300836e16985b27049c0a714866a2ca8cca1268ef63bf8e2638c8f5241c8f221b08ce21888581878c52a6e0852e877c86671261db0dd809a2d983b1875c12a6e0852a049a1d30228179873c76a6eb61cb1759c11871d056870d0863b361bf30b815612d502b38c902a2b661bb30984b186dc36e02a83c986cce5686bd0aa3ab61ab2d58dc506dc95e3ad90923fb41b306c802e06d61a7709875a70461a30298b720f25c1b35b8d62706619f31e8b11866c14a30684b9865cb923038c81864ca8a2a98dee29088a1863c4c619a96753e8d06e3e85bcb10483fa6f2614f2a3a14d862c13e1458171861c6861688afa12e61832be84ad1a2ccd60e085fa16886861a2815985fcc2a12c617b1a98dbb36e8db62c461771d5864120ecb720f3482f20e896a20b61732c78d622ed4c233088c1e293616f27a82ad2efd0a23f64bbb2ef8aba2ee616b299891e0bca1673f7a1634248e9d857ca5e0bc8a9e856ce9a428900d855c84221b615321288b1853c7ca22b614b36c8df5851cda637561436f39bf61069c0184fcc2612e613b0a3869b3ab90aa39f42b7354872d0a9c2b625c82a51a5c69a292869584dcc0230e61332db8c06318612f84b94ce1ab948584bc6b21ae96c1313ca860afa121310cc423138b1184ac2d60cc61270428831848c6de847c24e0c2414329688da21b413b04e8142293611b0db866212461170d98391) (ReplayFast.packedGroup 6 0x87cc09687c625305284b188eca7637343d33b78ef60f4622f88b81a587de20a3b161cb00681a53e2d0063e2618f0019bc61409c2563fe22a3b1449314084d21419b826fb9c4a04f8c1a63f43d319884921238aca00283d1846cb862c458ff14584b5420ced2418907e338503f1e089161e950330e08aee2be83f200c85a13d4dc4e70e8f23301a119390ceca894856138cc02e00f83f22bc85a11eecb520019bc6015807201a9c426e6878a24b87b9389c3662ce838d363cbfe30e42273b390863d686c1001c0060e782267094ad73909081089c2266ff9c121d58e262b58aca2af80061149c4670498fe0fd82266ff85623c48e3235b903e2eb4ad70018e261149c468638b6e7139c263c88f5216a9c3a40c865a2b54d7f35f896e363618f709800638984527119c1263f83f60899bfe1d58f2216a9c522c78d6a1588bae3c4a183421903d40cce2617c800670484527119c5235a98fe0dd8b925a383f200c85a23358d7d3d4d0326fba23a2b54f2340c9bee702866a2b5c2266ff8ad67044f1f0b782da0144e2f03183f11d0c36e19887428754e2740c9bda6fb836e63f80060fd9c123c88e2670285d60f18ee238b8efa3c79c2619aa2662b48491389c2267049bfe860a26a3c8a18e40c9bda6fb98fe00183f670983a21699b9a8729c4a300a26e3898f5289e86c9872c00608984823219c4e0899bfe40c9c12001a1ca63f83f66fb9bda3c88c0687da26f0db8ede3bd83ca0028495872c2261d89bfd3c8c0060e780060e89c2687280060899bda2b29c1240c9bee0db98fe0fd9bfe1d58f22125800a88583c187dce2689b4f230899bfe704875687280066f690326fb836e0fd8ef63be8e2638b8f2e3b886460f0800a3c89c0a16a8d6671461cb40c8aca8639bee0db98fe8728e263bd849604aa275872dc126f69c268729b9a8638f5287da27b0baa27705c9b812b5c75640c9bee0db98fe2b5849187dc2266ff875663f86c93c8d0326f69bee0db98fe00183f62b28ace1258efa3bf8e2e38c9c123b88f22175a1f60f062573bf8ee686d618f001839e04990320899bee0db98fe6ffa18e196848e3bd8e263d49c1270987561b061cb169a1ca702618f00182261209c2670490326fb98fe00182266ffa18e70285aa7148d662fa968d388ce2200550330899bfe7049032860c75670950330899bfe89590326f68006114a26a089837612c8c1a3098cb540cd03270ea26a704837689d85d6702868612a903270e9c1289d85d67028686173a26a0dd803e86085a189dc2266ffa25640c9c3a89a98fe0dd84aa59e86fa59c627303184b22bb83f140cc2266ffa25689c8e263b7903270480060fd82263068c267138cb61149bda0da85da2de83c589cd8fe00183f60899bfe89bcf0a158625704f814a8959b8140cd03289ac39e00162670da85d616062634218f5988bc3266eb58ff12f82266ff837670984f613184fa6e09bee712813e88950330dd84b13d5cb6e2eb4f1b30a8a4d391c9ce24e40070899bfe0dd800612f8e460ec808a6e084f67094e4700184be0899bfe2d69c4a13f84ce6e09bee0228dcb04f818133ad09a3c64ce73918e91001c0067044ac73728a2237640077098f5671482266ff87560019b8263f8cea2af8ac62cd9c4287685226fb812a1258ef63898f5240c9b9a1698ce540cdb8270982ea1b24ceb63f8b5a0019b820899bfe70987563d59c52339a26240c85221699bee6e6836e04a82ea1b28f523d68e2638c8ef641e84962b4a22e33a62630019b820899bfe70987563d59c5202680927109b9a0ba89161b28f5a38c907a888cd6633b4ce73d59c0a339903202485bd339c37263f82266ff9c261d585223399bed877c0ce26658ff888809a1e282266ff9c261d58f567149c4a87783ae2ca80066e087ba886891227398fe1699c0a3328cea41e8e323d681661b258ff63fa1e9888dc4a001a221896cd663384f873e1a24f418907d877c006876a1dd001c2266ff9c261d5808a40c851e6fb836e0019b9a1699c0a339c66a3398ad72b586c1001c08a40c8f5671483ae001a22f244891671080131e287b9001c2266ff9c261d5808a40c85363d59c527128b2a1479bee300836e88b8c3a41390563898e323bd8e7241e849633b8006004863e088622f3d59c527128b2a30082266ffa20f30e8562894905140cc2260dd83b22d38b5a3304f57709a20e88b851e6e090320899bfe16c85aa6e69c1270282ea01887560dc81fa1af8f523d58f5a3898e2e38c8f1a3c38e728878562189821d40cc65a089a20e88b851e6ff8376896814a84f84ba7138aee8979bda0da8b7a16a9c127028756102a24e40c625f03183e9896db820899bfe895c1c26e562534278f0d893c5ce175a24b6f6a2470f883e600b8aee12e623f0f9a2332e39c4588be20e2d882266ff83760ec85b216a801e0229b9a7049c0a6e082ea1d5837288b86be3d48e268908f1a6f685d6887622f0dd865a12a620f2d882266ff83766fb836e88383b2)) (q (ReplayFast.packedGroup 6 0x31d8b118a6c9ee0aa629742a90098a4ca961c1a28f09b83318a2ca960d19c45879c9ae23da1e5406d01a4078f798a1cd4289dc9e62f98d89214c85228450a742a90a589bc1be0bc626b162860d899c71209ba1293bec7163be61cf2a2a1cd898c7ca20d624b2a186d60b3830988fc1660399b5d88cc80688bcfda3e6d0a23e661a727ba1a587cd0923f761e72488286878cfda4288e81873c9de71161bb2488fde4248e9e0bd61a70d0825a0aa618f2e08ded862cd3a2a48bc22c48dae31b8ded861ca923668d3a37b8c7631b8d82714ccf23408b113afd01e3af5c4f4288e99711ca722ab4f6b3ab90aa3da5c1b0988d521835c130af8c4e6ffc2f66fbceae42a8e956f6ca7627489396f1cd3a3449b9b2748d81577c9ba2a7439301c8391576c13e86e507f2e68b962664efb36c8ef73548df13b7cb1e3588bad2c0cb022bb80be0fa4ecf02181811eecece421905630e42273798c5d061c7ba0899c120019bc60619bfe1088eca4278f0e1d8856138bc01a05d47bb0619bfe0019bc613a9c25127cc1a04f852612d44931768b7a89943d32e38e2d089dc120019bc60619bfe10887b9061c0066f181866e080661278366089865a863838a3b390863d6a27670942270e09c26124849e1ee8ec64268eca427903a3b7907e6fb8ef67138c963be83827098492127a1a608983d2001847e87395dd3bec382709849212787ba3b1909a3b2909e40e8ede41f9bee3bd9c4e08985f21268ef93bdc2263bd849e70483820019bc60d98c0689b85326f69b9617c849a03183f27118b6a2c9908335b8bad41fc49e08983d20e080066f1836612a84ae00f814a2be85a28619b961739bda02a83c13d4c1522934e330e08e313bedc462e483f200c907d127c22670480066f183fe10c9bda1269c45089c2268639b82061c3d205fc17e0078185089c49e16282251cfe2623b342271cf8efa0fd849e0019bc63d49b8201982253d4cf523be83f6127865a70e83d270480066f1836686281726fb812659c848e1768efe6f690861168ece7118b260e34f531cf8efa0fd849e01582271ce865a0019bc60d9838a0899c253bec73e1ce849e1968efa70982261ee4f2327b82ad3bedc120e080066f183fe10ca23e6f6473f70e83d27049c261cf967938acb92309a1e60fc449f70e83d270483821279c261cf849215c9679389cc1a12b449f70e83d20e08e261279bee70984921989675389dc3a0f483823899bee709849219895d9389c3d20e080066f18e2612a84ae04f8c1a6e0850a7124e270f495d5127c3d270483820019bc60ff84ae6f68aee127449300184926f1449f12a802e0fa449b0e085f22e3845a0f943d30f49bee12f851a71285166e08e2609d849e1269c51127c0066f183667049c262cc80660e68ece4218f5a3b2909e3cc83828698d661b08656192865a0fd83fe173a249126c3d26fb85ae87c43d315a849a6f680066f19c120ff83d2869a1ce57a449b70480066f19c2612f83820d9849a12784327118b8e6eba26a6e59c3a04b8e29127ce2609d84be1ee8ec63b2909a4278ef63cc8efa0e080066f183663d483e600c80c62bc8b921689b96713865a04b8c06127449b0019bc670984be0d983f61ee8ec64268ef61268b923c89c4e6e58533301a279126ce2609d9c260fd84be70480066f187ba3b2909e3cc8efa3b1909a3bd845a71183820d983f200c80c66e5812e41f865a1268c027128d6e14c507f00183821688cd21729c1a4204efb70485ce17c86421cf9c39389c3823899bda3be9bae71180c66e6907e6fb84be70480066f19c263c883f217385f270e873e89f4f230318f526e687ba3b1909a3bd8af20f68b927138c063c89c3a878803e88b61e30e080066f18366168865a126812688b4f536e687ba3b1909a3bd83820fa83e22e485f23d45baf2e3845a8975b9b70483820019bc60fd843288c83e93becefa6e5453312f9c121ee8ece4218f5a1d685326e086ca1b082ea19690826e64efb41f9bee04b84be0019bc60d98efa1ee8ec64268ef61258c023019c4a3239c4d1eec0066f183661ee4efb70480066f19c263899bda41f9bee12f83660fd84327118b8e89a9c3a38ac73e1988e29389d07e6fb84be70480066f183fe0f49bae6e580aa0d98e260f28aba2b2838e87da279389c3663b78ee2426909e3b18efa0e38abe89e43d30019bc60ff84be0d99c3a1769c260f4909a3b187bb0e38e260e28b3271487ba7125baf873a1e26eb619325a896e8644f5f4188f5d420c1fe0e080066f185a23318cd27148b3a4208e258a0cd9a373627f0d98b2635b838e1918eca4278f3189ec12e125626f2dea26d89de1a61b0626b0e085f20f9622329b893941fd07e87cc5166e09c266e682ea12f851a71280066f183662cc8066709839a3b390863d6a1a61b2507f12f851a71285166e085ae714a1f241f61870e085f2168a1862bc802e0fc507f07f80066f183662cc8066704839a3b4906241f823a244a221899c3660ff83c5) (ReplayFast.packedGroup 6 0x3698dce3378e064e4a3765c3639f299a39b085a1e53becfda29ca3de3be638b03a81f15b3dc4e3db5383303a34d3becfda2788a722a28aaa4e088b654f8e8e3f68a722a195d68d288ea3be96f25c0855e06787c221096ce8f14efb05f8fda29ca34a54f8e8e2a28302575855e3be96e6067816615d81b27184efb15780ea5b890aa3ab8c4e3be819e8dee3c207b8f9e4248e5d3bed7063be96a15b8c0ea39596df05981f14e0d53e3a38fda57586e629c8a8a2aa82be2a188ea38190975c08fc3157819e0c3a1b28f14ebf157819e3af87653a3cfda29c953e36995d63f08e8e8f796dd3a3d38209182be2a18302271a39e39f8e8e42a901e3ab90960c286ce4e0863e2718a722a2a34225b8df28f496e18d0ca8a0d48aad5b4c7c22004fc33f68a728f78fc15b3c88a8ef8e553f0d6de575953e3f08fd95a6ca6a8de4fc32788a722a28aaa22d8a868d288ea5a696ce5b48f9606787c221090aa3f0569b8d288ea5b3a3c25b44fdb54f8da6575a3fe3f6969a8d0938e18c82468e2a39a3ab638b0af8a86313830a5aa86e68fa97198d0d69a8ffa34226889ba8e293898d0e3fe3f6a3428fa8e0a4848d0a16285ba16f80920ec8b5a2b163438ff8fda3428e0a8d0a3a647a89d25a163a75c4a38b29da3dd8d0d53e3f6969a38282be8ff95d63428a86369a40e8e986ce47a89e68e2861a848824e3ab90aa39fa3424dd638b2a1969e4de80ee18c82468e2828d903c2be2a193965ac86320918216892a1215a6e3fe27b969a4809206902cd0a8e361bb299a1b9901c9ee360569b8ff969a3f6640335096db3428d815b5c37616e569b27b8d0a3828d8234e9216484a38d47acd3a36051e747f91f68a84fdb47996da8ff953e5758d0a8f78ac629d96d626891ea4e08fda1898d7e5a68b42162a3a316ea3a216f63ff8ff968938dc0164018e35706c71670663ff8ff968d24ecd1e24e63ff38396798fecb422c463f709182858fccc862b163ef038828d847ca861bda11d8faca923be63e323d820624863a302483b18e7c24618fa3a18b8c7ca8b84fdb29d96d623d8a5e0af8a8609182168e88e823a190a24248e9a3f690120bc891e21695dd54fe39e29ca3de54f63d77138e5954fe39e8f5955254f8a722a295d68f983528f88ab18f9d55254f8a8a57589e22aaa3e315788b68d288ea550954603aa3c20598fa607c8e673df8e658f5ca728f7a3d53f0cfc222263bf42a8fc1819c5768efa0658f7cda63428dcd8f5d67a0b595d68f5863618696ae1c4a3d98f5e3528f596798f6cda68a963d729c95d615785768d2a227575811e6fd938703880ea4e142930dfa22509fc292254827d8f4cd2629c8dce337a34a35c8ba65b3635329c8a0f2a283468d449ff28389fe0bd63cf8bd8f7187ac90287a63cb2338a5e29e88428f18e5639890aa41b8fc2405888a2528a9d253c95225385ed8f1c16623081e98f0cba626f80ea1f088ca20063bf59c86e25a463bb38197198edce0e8ecce0a5c763af25c899636063ab34f8bc235e639f8e7a3aa54c5c1b1629c198ead68a59e871a3838da65a3a3a72a48d3a37c63a30a1828e081821603b96d65b38e472408a763478e458e7d6928e7967987acd0687a639f38296898e6d0aa39f8d0a3738a765c2a39726ba3418e4dfc62179d0524ec90229d893947ac9ee34291e9850dfa2111a14147ad1e647aa38f2b18d823118c3e8bc5bdb3429bd98e2c69a0c2638729aa1630598e8685882f18e0ca9609b82d60cf637f29d8dd58dec1660bc460b08b8051181c60626586098ddca6608582468796373354a2a98dbc26227582a98ccca22289869d899ca968994fdf23d8a66085a2ca3a790923f7a3318daca8a8d4636722681b18a3ca26285a28d8d8c71689a635f2a48d9a354870a37c4f4b4288f498d6c8f61e689198d5c07605e4f2742a8f258d4c9e22ab4feb42a8fea257634f3518d4e2c4634b2a288ee2768aa93f3d06e3f36347039828d88ecd1e88e634308582858cfca8a711633b092862e8cdc8f629982160a18e824288fda8ccc79a247632f311a32b3468dc584aca961c6a12924ec23224e632716285bd8c8c90a293631f3508d818c6cbd68c28b118c5e30a2c48d9e37363132568281214ceae3ac90aa4288e963f58ffe0bc8852247630f03982818c2cc3e3688dc58c0ca968c0630726c88de2a763031bfa1296f6c9026f66223240a2213b0cf7e3b062ff2928dcd3cad0923ca62fb404a2f74248e858bccd3e8bbcd362c462eb29ca2e73698dcd41ed08641e62e331f88a18b7ca921c383322928df18a5e2963ab62db36b8daa2c462d72428daa33662d32a48db21c68dfd8b3c90224e4ebf3de8ebe0c3493324089318b2c2ca1ac82f58b1c2f68b0dc4e3a05bff0af82466ff8309892c69a0a14123091a249047c11e00681218afcd9a8aeca72373618b2f5a1898a8cd3a2a48cf23408d9a8a862b7085a1bb23da1b98acc58a1a562af34ea2ab2a48d9a37c62a7162869d8a8cdee8a7cc6e))) (q (q (ReplayFast.packedGroup 6 0x3fb413342a81313d1d0aa3d14e3f3d98e3d401cf6643150033d990693ffcf664124e4f4018e4d3fed0624304f3b4188f3939dd06239d4adb4268ad9388d09a3884ff7426905d2b6d0262b64ff340b8ad9284d0022844fef3fe8a113e4cffe284495f3fc895d3e3cff62574e533fb895d1f1cf8e1f14e3f3e487c504cce5204c401738f801590bcb720f3c36a0f3641b093830b2a183098ffc9ba2a7ca7a2a761232a1a121863ca9286363f327ba419711ca9271143d30de83d114cc36e14c62530dfa251897c37a89755db0df95d9866c37e866617f0dfa17d852ca9285261532a3a15184fc37e84f47ab1e287a91edc78a1ed4cdb2428cd9080c90e08043b30dd83b10fbc37a0fb43f30de83f112ac37e12a4ab32a28ab12abca8a2ab4aab2a28aa90fac37a0fa43e70de83e50f8c37a0f84943240894124dc90224d493f240893d213c79221347af1e287ad1ecc78a1ec48a72a388a52adca8a2ad47db1e387d912ec37e12e63e70df84ad12dc37e12d44b30df84b122aca8e22a48a32a388a122bca8e22b48b32a388b137fca9237f4def2a48ded37dca9237d5c0b0619c09168c382168433b2a583390cbca960cb43332a583310cdca960cd4df32a48df137eca9237e63831c4a3818b5cd468b5449f0df849d6ebc37a6eb61bf0dfa1bd87bc51287b63a7235a3a58f4cba235f631b3608d7e8ea8d368c64dab36b8daa31da18a8eddc5235f433f2a5833d1f3c7ce26663b30c18a0a22255df09289ba29e828e8be95dd8dec9e68dbcbe635e62c701d810d8a3c71e8a3618f353a18d889cd1633ea29d87acd9a3bd606730fa34d5aecb862fd4ddb3118d1a376553b6dd9d061079d9d4e1c71209b860d3eed01e3ee4f9b1f0a1561fe8f9a3eb50e309882ad3f0e2c609f4f770d1a2653abc2328db4e9b2a182460c24e9329982168b24e8f3688d9e2c442e759e95d63ab82e627b8e8e18c93753a3ceae0b9899e27b89d259e89de5758e8e2798fc23a68d9a25b896637b8e92575899e27489e627b8d9a25b896637b8a5e1ac8c6e31d82ca3dd90e24394f9f4248f9d247c8f6085a2ca859891d438ccde71491f68ad90e1439e3f235f4fc35bb96c25c2938e3e5c0ee18ca4353a6ce9a18c8e0a4e54e9b3e58e0a90f42e73ab8e9a0b94f7743991fe90e91ed3a6cd3a5b64e872c49c5234d8d79397cc468de42e70b9a41e3ab42e73ab967a3a395d63f0a06654e82e639796f64e580ee047817e0599b71397d67a3ab95d61b68e5e8ee8a7259e95d63aba0662a58aaa22d86b215793861d98f7641b8e625b74e5f81996ee4e380ee90d970a87a820609f8e824288e9a29aa2c90b9d67a3ab8fc25758e8e819953a5b2937e5ad96c22a080ee2a28a722aa88b623a811e5ae817e1578a6a210816662c9b6a07c8c9a3958e5e3989b8a42a909241b8de63788ffa3a18f76284827e0b9876554ed53a3e560671868632900937954eca5e38296f64e5a43e03ba1ea081a3fd3f0ceae59e8e8e575a2263f0953a186a0662a28a722aaa35205fa4021ca96b2059a4161b6855e32a9d49819e4025aa553b3a3967a3ab953a575872e900855e819553b59ea2268d496893f0d6ca5b0953a2a08a8a29c8aaa0af86e623a8fc25ae622738296913e5ce0a5b24eaf59ea3b23ab4f7f5b387653abd5d63a3967a3aba3b690a8f9688995d53a4cc7e4df96b65af96ba03b82161f0827e22e879a3a487fa3df8fa53e5cd9a25b896637b8c7e314899e27889d65bb97165c296fe2e98a7e1f088ba210879a2218f961fd63b78ed89da3af4eab3df8ea98ede3e68eda43290b89ca8f4a43e38193925bca43a5c3643f4e596f65c4a43b03ba43729982168ffc27e8b0a2c98f9c9e23af4eaf59ea3b23ab63bb29ca3413abd5d659e8eae889e3d2575855e15da2253abd67a3aba3b390a90965a2637b30f8b115b8cf6e5a8d0a23a68fd9425ca728d24ebf3afa3b25c54ebf383a3b93abd67a3a395d690a90962a48eae5bb96f25ad8a722aaa35218d82ca1ac88ea55096e62a186d63af4eaf4258a9259e8e8e575a3fe29c8aaa8d488ea8f98a860af8eae5b197021b58fc13abc2be2a188b618d8ba690d8d5215796a28488eae42a96e15a8e37a5a864373668a9237b8c92326855e81a509759ea42a42596f238196f5425d5d63a3967a90c82ca90b8a8a29c8aaa8d488b623aa3e62a186d64258e065c1855e8dec19e8de64335b18e065b2642f8ee971554ed6c28d4953990ace0e5a3642734ea42327b96d9861c9ee861641f2f9a415906cd4236264173428d7d904c16672f637b03aa379903cba235c63a72e980ea1e6880524ec9d624e4ef72a5871e3bd4f978ef8f958ddc1ea10e81e554fc8f62474fdb05982f93bec16621088753a3cfda29ca3de5758e8e3be953e3f68a722a283028d0896e272a3a68f48da63738cde33f8d1a8dd8dee47391d28a763774e5a3765c463a73f6953e0c08a723bea3425758e8e8e9a3d318d86324e463a73f689ca29c8efa54f8e8e) (ReplayFast.packedGroup 6 0x34e8df236a8df9340cb8e0fc469b29c834a55291f647f8d024e0970e5afa4821a6a4f94e0cd9a1c093828b9646b00781118c3c9de90056f326b821629c8a66091a26e337a2e699396c691aa4da5bca30e3ad664f277a31d89bc2460af89ae0858a668c189223f58fe686b8eaa89b83058c3e2f68c3664b3d98e9590eccde90e66470918216299862e938a1e639f8cde86ba2e693ea2825b24d0329c8d0191ac2be2768aaa238816691a9701340c9de3406643052805141dc14a41d663f5c7a4e25ac663b1be876d98dcb422b166331c3a2ad035cc16035801598bc7060b5a38216286961a7814a85f662b30984b1989ca623e4626b29c8da61bea26a374876e988cca62aa661f92a8891986c57212066172878aa9984c706983cd0a1dba5d39748ac5982c3020d566079548cb9980e2aa37d8d46954a29e97fcd1a2b165fb366a2a234e90e637b65ef97b939597de35e5a465f38bd8281875d00e875901197bce024e465eb380970d8fbc63e8fb65e7236a5b5978d68e977ce025a465db04f84b1975d48a380948d8b1c0be8b165d33288d7d973e552972e29e37b65c7323876d970c08200465bf1e48a4d96ec5721db47e31f889195b9cc7e5b965b72958a9d96ccc7e2284d033668d3a37b91ea3628dd23408cf22e0a5a196bcb822d18b1189ac97225b86fa89a65ab0b5a3d94e0cdd22d4a2aa4e08df5969cb52968cc0e2c4659f87b8695966c58a36c869d93dc19e93d888d965c19e07965930678305963d0128bd900a3c9824a0a1828e08180d216f848215e83b617a64db0b3a4d9962e58a4e289ba5c2658b26b89a24e3658703895dd95bcdee37c8c521b3a56e22465830afa11d95fc2be0c2657b1f6899991ac19e91a647f067a47d918c91a918887995dca62855a46224665733d98fa995bcfd23b0830d95ace9686ba3be93fe4fe0c165672d787a9777c19e777656331187b1957c7ca228655b3a38dc5955ca5626888d21e6a501954cc46819654f2108f65952cd36336654702387ad950c9960aa653f2faa41594ecb5e1ed6537067830d94cc9ee94bcbea362652b03183f1949e2962a76523366a51f34e8ded946c79a945c166770651325a89920ab4be32f88b11943c10a85b650b2368a9d941cfce405650354f8bbe4038a9d93fc95a22264fb1ba82ce90664f7282830593cc1661e68f9993bca7293364eb71382f1939cda637462fb8bea271929c16692964e3092862e8e564df1c7833188cc79a298a23254f64db1bc8e993f2e2f63f264d72658331921c8e692164d32fa8d7d200c7c206788023f263078c18921200cf9e20064cf2768aad932c3da3558b9d931c0820444f171588e363c564c321da4bf3ed8ea12fccd7e2fc8be21ec64bb02d811121ac9c21e6821621a8a0a42764b71c6a4b336c8df192bcdf237b86ce3148312223a4ab3f38eb98f8ccde8f864a729a9c4e3eb82f2928ca0a21b649f878827d926cd4a1648cd9925c95e3e88801924c84631c88a188bc2d60cf5bff01e8111201c806163e22e2464267099858d3f2ceb63f29bfd923e34e37b648b01d817a00b8111227cc22227884d921c7ca22963178eaa315920c24a18b828d91fc7c2222647b02087ad91dc13606064732778aa991bc96a2aa646b0bca4676fb830521ac79a54f886a918cfb63f86243272a33d887e2423418a768876243341a241917c0d21fe645b2e88d85163c58e08064572d787b1875cbbe3e7a2f62488282337895a8754ad72b58f41914ca722ac644f2778ab5912ca0a22264472c9a115910cb920fc643f250a21a172643b30d8ac519cc6723d964373668df590cc79a54f4ff338d8ff1061c18600185b98f4ca722768aa98ecc7c222163a72d287b18c1e1e20a062e329b89ca2aa62b731fa27f3668ded889e22637b4887210888589ec5a6114861189cca5e8ff621f2748d7e24ca2ce2f8a21d891c9328b382361ec62432fc8d7d887c0961ec61d78f48801868ce8e37b619f1f28825577c626577616b0308999857c86a221a3be3ea5bff29fa3b16f2cc0e86750c72a19bfd430ca668ad50ab10ca27d428c36e875509f23da16929eca7a857509b269a3a5089cb6e089468b00f8689424c8e68b8508f29ea3050e4cb3e0e44e270de8e25421c37e89150770dfa27141bcb1a363506b0df8e25418c36a89e4e2b0df8e29417c40e6f250530dca21d412c41e868501f0dfa24112bc37a12b430f2a1830d0f0c36a0f045870dc8585160c372160457f0dc857d0f2c36a0f243c70da83c5125c36e125448f0db848d1e9c7821e9438f0d9838d0e6c3660e6488b29f8889248c8f6248491b23d89190c5ca860c543072a183050c4ca860c44deb2a08de9224ca7e224488729f8885223ca7e22343970d983950e2c3660e24ea74078ea51f1d0861f14e734218e713cdd0863cd502f42790753e0d09e3e04e6f4278e6d3b2d09e3b2502742790513edd06e3ed4e6341b8e61394d0923944fef424908d3e4d0a23e44faf4288fad3d9d0aa)) (q (ReplayFast.packedGroup 6 0xbf66f329d8c463458dc59bbc88e9bac9fa2a766e737d8dfa353a2d99b8c08e9b7c13605d66db04f81759b5ccc22268cb137fc3f23538b9237f6227374a22637366d30da837217a4b472d1900d9b3c6961a782de12c4a07281888993ae4ea3ac66cb27182859b1cc4237466c30b583559afca2228986a19aec84a01466b7291833d9acc4b23098c1a32e66af021808e24d66ab3a38dd1889cd9a954a2259a9c13606b62fb8bea3959a8c8e631f8cbd9a7cbb29a6cffe3b64fb31e687c22958fb19a5cbee32f4efb2308ef99a4c6fe0b5869d9a3c2d60cd499325c899220c668b38093399a1c6fe0cd66832688a6623681662a78a7a4038a0a3eb8bbe21da43a2485047393904599fc13e99ec07605d66773128dd199ccda61a7486b092886999bc0e609f666b0599c7d892c21626b82be892665f26a89be4ff64d734a8d2653162df9358aae25b89728b764d72898a221c3a4d61c38df13ece15695d8fb23e78d621fd649729f87c2925665b3e8895d8e6ca66092a399995c2be3a666533128ac5993c9c6039a481987e61e0c566472928df1918ca621e6a461892c24e892a41998fc9722ab66373128549982d75297ace025d665c37fe8d627fc658b962a5e69709fe21409d11979c4c213b84ea74765c313484d6751658b8fb9f2a73584de7c163ef8fb9cd213d9f11956c4c213c84ea80b64f313484da82163ef13284c673863db8239d621379ff98cee33a55686f25c8633b1bb86f6557616326da1618a0cc4a14f626b091a24a3a662330258011858c9aa2719415628ca622484b872e28b8626656bf50689ba62856b71cf8e8d2d1cfae21d473f2d1a6351b2c38e1cf86c95a9cc4a05e569f2a58a921cd51fb092828547dcd2634a97f547ccd2634a97fd3c5c01e12c486b09195851ffc8ea2ac452714982911a6c566152421326d8a79082d67a51e87fe4e2886a0d2954a1a696a68c3970e59ea35e5c490965ba80e627082460af91fa47ca26a5afa4da3ac8eb63ae8a6a05988d6713a2f639881e60bca3ee07c818e06582120828f151a6d0965ba80e62708a720d2954a47d91fe1a697129608eb68bda4825c38d0a277a319551cd7e2638d0e20d9543970882521ad38a5c2a60a552886a8d797121c1a60e97a486b21a970e47d91fe5508d9a1c3a60121aca5e5a98d0a5a7886a35f80e62fa95de5755543380971121ad1f647fa38e27988d25ba47ff1ff9375214dc4e0be47ff59e87fe0d2947a299821626b8a7242588528d7a2325519556554917245d954234980e621a96b62488fd63f990a6339827e18f95d6376857296e8dd23a386ce3648bca37a96f33148cb15adccde2b1486b2998c3605988d621a55474258a7297d96f289b82460af89ae0858a66337a2e655196b6039a1620a05547091a4da3ad8d668bda395214d09626b834a8a095468ce8a72091a26e337a2e62148d668e58e7e86ba4da9609695214c9ae21455474258a7226b834a299a47222d88ea8f6954255180e693c63db29ca47289b8cde35f8c9e2b162834258a7226b834a8f6a2828ced536554a33a550628389b8cde956a6468a096b1956e2825c763db29c834a277a472994a26e337a3aa35f91ea2f58c9e4849216956623326b8216277a64e3508cde89d8d8a2e88bea575a26e55080e2235a2318c4c6f659c47ff1ff93758bbca26875c6fa8f65dcf2f08d7d76cc9e68dea3aa8bb571b8a5a5b51ffe58a51e967a5c6a1d676c87fe5c5821629983561c1a5ba05995d618f80e209f8e8271382f20ae82ca8f696c11ffc2169628a66350a2765bb8d0a35f8ba22fa95d603b879a54f8fe23f98fa2339a3121ff5db3085a58a299a5e60d587061dba65a2b18ca605f81662369dce3799db1879ce0255448532a0821629988f655496c60af8d96214a4d9875ca820858a6623d967a875920648096aa0928d3298f971618ba4e28798e7e3a08cde86b8fea7138fae96087be5538ac630d8c4605982f20ae8a0a0b288765b088b62308da68b986fe1a796fe287859a6f288a198fc24a98f862694f95d598fc216299a1e63378d7e2f9a3365bb61d759ea1d60d5a65e085a65698f862618b95d615c876e1bf96c6999c2ca998c8da0598a79997c24a98fce025ab61d70858a66875969e979ccde979569f35f8bea2f995d65a7a5fb03888da577571b51e82169628a6659ea5fa98fa35e5c6971e0d58706997a5e72488bbe403a5e5997ccde1dba5ba2b18ca6575863e059817e2369d7d98fc216299a63e48192025aa97165c6824a18b8d2a9388d9a8798e7e3378f262b18c46954a2aa37b86ce8a785e615ea2d598fc35698f824a59c663f299821699789228c18fe60388ce6575a63e15c870e1db665f997870e98fa2f6404a5e5997ccde99796b25c7862e995665f3668df6996c76e3238ac5995ca668e5a2f6404a50997ee656481920297e9719995d67a51ea58a0858a660d5a632875a41e5bd6653555917245da5f9875c0e642388de87553832798be62094dab) (ReplayFast.packedGroup 6 0x2bb84b19a6e69a2eb5aff1309a2169adb2a6b084f26885a572d68dd5680cca29cb9a566809a3a0ff9a69680c41a10c9a01695da566bf8406686687f022a72da1ecae20ec68770238011a1ce84e0e5686f04f84a9a1acb4ea19c08a0ec68632a48a9687b867319c8731a17c73a9fb59d764799d614099f164ccb8e0f95927a16993265284ea649685ba169a1213d9a21a16c4ee1409ac1a15ce0a5994e9b0b38e993ecc9be3ec68532d3846a63ac07e0ec58cf6339a1a63a84366bf684f3938ed5a12c81e04568473478011a10ccfe2c454ef53994ea38094eda0fcb8e0fb683b0679979a0dcac2161683302f83eda0bcc02125682b1538cb119cc986262861618486729e459a35da9772380976d663cb920f9426708a826562fc3f6663998210c842e668a81262f67e7261898a18567b703183e18cee33a2a48a965dca7e6641a7b5a09c19e5d867b79ed95621b895599edc6e61bd97258ceca922a5a33a5d686e6557633b2a48a961b586da55c62a72a48a968ce95729ed973d84cc88284c590728c8a2e8a958cf633844610b9a39633d90610c98cda08c07a045681f2e3a7e9a06c0be0fa681702f83e1a04c0bea03cb8e0fa680b28b8a1699d6807380946da00d5fa5808e0257f67ff16a8dcd9fec5d651567f763fa7bd19cca922a586861cb466f19b8671613c9b261367f32ce8cca33855771b986e21b695759fbca8a2a5835d67ad9f21d699e99fac3ea00e8b119f9ca922a5974255886f25dc67e3029a7ad9f7cb920fa67db2a38a9606c67d717683c59f4c0a60f367cf63f838d9f2cc0612567c72c98b6e9a7838d9f0cb6e2ec67bf02aa7ad9e4ca922a5a7921cc67bb02f80519edc6ea5d667b32a48a9657996021bc95199ebcb7a0f267939e4872d9eaca8e2a48a9655c819e5e5633b2a5a3395d2ca8e2a5955e06797499e9cc262e48c819e8c14a84f679f0af8a5e0bc679b402a7959e4ca3228ba7919e5c9a296d679316286a59e3ca2e2858dd19e2cffe3bc67872e4a25d9e0c0660e2677f27b8d899dec5ba24b85b59ddc05e845677303380c6229676f306851a894676b019a1159d9c812886676304a84959d7c0769b767372748a763418931965cc7a1f488a1918c8162d280821ed60ab230a595828c9228599699800c9a69185f430318dfd7cfc94a2568a9e8a583097cecd2a2e98d7175bdd467ca850a8215d678f984ba04f8549477c0822d288161ec5123147a1d1060e35e366a2aa35191de4489f0a2ba80460138afe00aa7363748a7629ca5ba1db856e06083b212ca6be16885b675b820644991fe9a09205736c3b296251bb29d8011448cd9a37d9122325876d448d1ba448837e0dd8026010856605d8539448c37e0dd80260108382477a2ae05e9cda48291220599d65743c026010817146ed1de0df83821a5837646e9f3e7ce9d0e4895f3f7d0837a0e084067cf5f430df83821a5a0a282aa00219892256f3cb562d78ac53ecc8d23ec5bb76f3842a10484426ed5bcf7d084361019bcd7d0df426ef61cb87281759d6e75a80a9f62130a0819d6e75a13184ea7c6675b7cc84d27fc675731f88f23305fff15b817d7c2e7028aaa55297f5cdb7369f0a7ff85027455f0b13484d675a5cdb7c29f3a1379cd99d4e7527d784d6766675313784d273a674f8099d2a1409f159cac5ca9c6c1fe16867038aaa5c73518d9a8a78df5803e00e9719d1e1369ce1971c4e69c0600f7689f66135a02d7e9dfa613785027c75fa774c84d273c5f8f05d85457cfc4327e95d0f7cf86627c2526b139a0e9478c01e00f823900cc01a00c8239477cd9a37da5c6366a72615ea2aa3518df63748ac68cc8d1a74391de9c98d9a374a35e8aa8df64788ac615ea332346a00e49a9f8d743c16a9c98d9a374a35e8aa8df64788ac615ea332346817e8039d0e49ae5ba49a5d0f7439cfa1389d057e3e72a7e3865e7e2526b35383e5478cd9a9c9857a8aa8d4637da35e47885e29cd8dd22b1a332346a00e31b926a197867605fa74e74783769c6816e44da34d9d3c17e19d865e747a02e7c4850a9c6674b10184127ca67470c681460696723011802a060600f0df8c269c884b5478e72615ea2aa3518d9a37da35e9cd8dd22b1a3323469d7205fa03e4789d929c685d682b51e305fa00e748866a477d1de478a29d803e71a175a74219aa00d9d0c166520603f9d0a74680f84de76e6747138850e7486743834a01e1399d919cfc29a043673b00d803a8d36737366a5c637d673301fa72f2d683b19cac66a19d9fb59c9c56e1db6723011a34d9c7cd6e75d671b059947d9c5ce6640867130d083315c6c9a25c6670f0d3a33d9c2c2169a0670772884d272667031429f11214c8523ac66ff05894d186ae5260c14d1729d8d1686a89319bedc4e0bb66f785682f949ad26a49ba29d801c0f60145f431079ef575ccc268f95d6f75b9f4213684d675c5f437d084e67365d6f8019f0a1429d15759dd6635b9d6d94ac02600aa34d0bfcb9294a42ef0bb8a02)))) (q (q (q (ReplayFast.packedGroup 6 0x162876e181a59e16d643f273a43d9cfc37616d659b1b786d65f0557755da59a566672f006801e069626327688e289864ab210819e0c1a4aa22267132f28bde8b65e037cda3627fd5def7889dee1349e019c3c39e11c66cf8058d6a81466bb1e38906266663f165a63d758dd622459c85997cae22bb8bf598fc2560806627258897e0aa654325ba541979c3820de861196de07a823891679765b381ea07e215a085966c6d696665ab02d8076045515323da62544dd15245580511fdd13644c8051163c58e1fd518717285b633485a1460d18246180510cdc3360ce8a2698f6433298a431966c6d21b6958994dc37a9fa65030dea81d93cc42a9f15f3b18a9f39937c16a9d04fdb29a8fd9227ca1e2275b3b2719b39920c4ca9d863ef01ea73d8d8c4c293c56bf85896bd8cee5e68fb47171c5a59938fc9c692047871e18e3d1f1c7861f15b332a49b3124bcb5e24b62c7115a2c58c4c25a9c4512304f91218c0c9c699762df05284a98a9c9de47a509309ba4dd389c71296a43932a490910d9c3660e4451b1468e258a6c51a41a62972688a569405f770969f752f8c9ca2f861e7278a70d867c34a8b7615f29ca471849cda688e6093166a2d57f4c8ae22a87d69ae58cf16283a60e898cd7ddc3428c05c43293889f053889d6edcd528d85b47210a15d6cecd2a18b8d71405c8da21e90169e55b33241878e27b8d3a2665b2382f9d766c4c86682c52231ba92216bfcd0a2b15acf2728a6e24c5aaf455914e05aa0016a9cd3a9df5a9300a8aea6a2c4620ec59eb2928dd1417dbb667a905e7c084266f75a7f9d4a74d69ac5722fa8481691c5721de5a430e1a00e1419fa51a3c68e2935a2b235a001688cd6e7c65a13759853d682c9ea1e2878e2fba125680ca92241878e660cd5266059fb3698a4d4b6c6f294d52d722d938222f88d24b64b4729688be2108b469e550173ed90154b4d2d23838e0a4c552d34b48e024b559f31e4878e96c59eb6ed9c027cc84027e853831e2878e4e059e3295a6f69e559df4a499d727ba401666c466a1a599727b89061e38d42660c262266597b096a2995c6c70e060430b5c6830965ac78a9cd595309b861564ec39e159848563cc52e2b158db4bc879a4c258cf18183d60f68f1e36e869d62fe0927f4840e0fe9c42a149f755d2c8e68674be329b893524bc92e1ed4bd32f48be1430c9ae43057072e08c1e2c456ff2789c45553c19e5a04efb052a629261c98a149876e5d2a80a2618a922a28a962598efa555954e5b6a1e53bec6ce3bea80a5d289862a48a8a25994865238e025b694893beca96149898a1de8a8a0d582bea02974a2a38a2e2618a1625996da24e8dd230d97065bf970a0678a660c38eb23eb8ef95c1ca8e5c18e025c0970e233819e26898bd5c1ca8e2a497065c79712233819e26d98bf96da2960c3574b14999265d2a896606d81a62f9a9213a9a0962fc4c66bf581b6b09a121349a7d05ec01a00b81795d2da6a5d284ea1419acd5d2da1213e9a415a7c08e28ccb56004498b9fba80a67a967a14999e267c898a13184fa677a89667e498b67899f213d991d164d81a6048e02605452728c8a2e14999521b386a28ce85726548a3228b85261b386a28a9a7e69f6837a261898a18385925a7a7b264e98be5d29a8a682842e6ab84326369aa62c08b42a07574b28c8a2e1b386a29ec98ce02f83ea2e398f2198974963cdaea6c8843268858cf633996a13498f210b9ae965ada221388ca2690593b6548a3228b85261b386a29eca80a8a9a7e6261898a183969e285898216a993a69583b164ec08a01f997a65a99821119aea1379939660d8ba13798f165ad96a1379b2165ed8da6a984466a241bb2a38a96006801e06e59536548526660a7921da8a8e2a581b265e59832a38a9606c9999654c98625996da2a38a8a2a5a7aa6548e0255a9973067978d654ca8e2a599135e4819e55b49832e3844a2d383b200683e9149e80a28b85269e3a76e3068c8e8f9a6ce12c859a007804604f89826449a2a6c4999a65485023239b462a396822208ca66ce5913a02a78e3238c1a8f9852628ba6ce16684b20078046260813e9db969e6659972660850264459739e38c8ea028c1a12c813e8f9852628ba6ce166801e01189825a7999667599721409a45260cb5a26084660ec5997323a76e6659b32675cde69ea569fa028a922a595325a4a3121bc990659d4983306837e260898687b8b5a2e78b1119cc4aa8f9801ea1e4527149876a9fb45279e3852687ba80a19c99ea41a8c1a12c802e04f83e21bea85d149ca2e2858dd2a0286721498c1a12c801e680a72ea0299d65754527285813e149a89919cc67215ca86119cca922a5969e15c86715a7c456a2785f21a1969da27c98a25982b2a028a2e16da78e30684b2007803e88e8239a26ca2e374685f675967967ae85e67a689704f8525a24c3820df86a56abdaae6a484da6ca5aaf13485066ab688f30c8b11412c36a412688b1628731a21c0be0436883) (ReplayFast.packedGroup 6 0x7c9df267d284127be5d6fa689d6e13a84ee7685d6fa689d5a1409d6da68c50614284f27515e0ba689e0a735850e75b5e0b13e9e09a68df3673c84f67d9657b41fa579a67cd3217b697b30aa3e5a58e3be86ba4fda28ca763668dc59ace3ea35484ba30a8ded224c8cea6588920c4d00a0c465df36c8ded736cda68b98a26a248ac627b8d8235f899634f8d361cfa5de1da817ea288b12011802a3278bea9ac9cd9a28cafe306a17a962a85216982ad977cca21de626b2718a728cf9096272967e1ff96861e6968229880e6394cd7a059947930bcd3a94c491b30b84b10e4d47a38096920af89b60608d9a1b3839288e93765a1862e1f8c21689a43931f895320e4876a51e8a5e24696761c0a5dd246c9b647491ce38096928d7967293ea1ae4028a9e42388ce59fa6a25a043931f8953251e839224e96851f8e8a25c696910e4c9aa29988f62a182be0e4a1e65a28e025a481828d786ce59ca41a0938d2a2468eb23ad8e520c2967e2ef87e1950c6ce0609691246c9ea34a824e0e482be2a189aa29988f6879968a38096920608d9a1b3830a90688b63ac8eb62ef8e521de892224687be081879695088263258ded0e4c2be337a1e65a2a96259c824e38096920608d9a1b38dce0c28a1e23488be59f83925a069638d79692a28ce0287996899bbc21643164f71b3830d619c262350a5e5602d80a1bc86d6619580b60286e660d43130c4830e254a961252e3be86ba4f5224ceba9bb8fce252889155de59a55d5f3b26f9f39227ca462276433268a9798cdc9a690c503330ba8a138cc5f21a18e3240c84b9633c37663360a3299a0a1201c9a6201630726ba3353e6c9ae8c14d7b22e8f992f3cbce35e66eb26c88de067a6e9a66c9d2341a31d9e6c19e5e4651f1b79739223c8cea65a7990c1c19e0c1888d92bcdb29474a0337c86ce06788ce2808952252a4ae282a61d9bac7c29ba6997233a989782c4fe738563f039963d577dc720759e092b6cada338428f038828d03bc0ee577428f189828da64c03a011878e06988a5a63cbd635f698b8efa1ae067a44b0c4830e256a449a61c10a2fb89912f1cbda2f1499327a89920ab4bc72f18b1196fc90696f608f83fa036133a08d9cfc3829cf698303ea16da5fc63a4ef697b2958919a5dc55a15795d5a5cc0d20ab696f2fb8825a5adfde1379d413e0cf8240e64f7067a4f5a59c0d264e64f793d895a22466eb3aea1ae3f3900a9ba88899a5c5729a54a0337b8df231486ce9bb830e2808a0a2a7a506223650b2338a5a2a7900a86ba3bea576323296a50936ecb1236ea321a58ca022a74dfb354870a37e695f210a4ff067a4fda56e3be402a3fd9bbceba86b8fce402a6ed986c3b62fba6198b5e2d68a769571ad9679a54c21624865c7366a6f2971694f1ada90d971e5c637c563b58c8e0258e694b188863a4f2492f025892d4c9c62218e9325a51c6de5c869434008ef10b6c22a0b6693f13e8875966c6e6966693b13aa4f1a4dcd1e8886933711896e8aa692f103a7e1a4ac3820df86958dfcd1e8df643f29da43da49c6baa4347fb1f088ba1fe692337ba0928a7691f2d58b5224c691b02182390c1cfd23b08305a45c0b601456cf5b382f9a44c1661e6909d98fc05e0e542db0b6a63d27ec9fa0be4adb2b69071a43ca6aa4261b386c830d9dec3829de52db0b392d94c7d31e0e79319a42c1620be690703181a5a30c79aa30a3b1864e19231f88ea2878a22228898e37b63b322ea3b192fc84292f886da40c63a89a656b067884295a82f9a3dc55e51468c3a30a8f5a3fc79aa3d68fb3998fe5a3dc9aa2988919a3ccc7e5e347cf35587cd18dc6361889609a3bc51e37247ab2d587a9a3acd9a1c88df1a10cd1aa1068e706793a9a38c8ea8b84fbf3ef8875213cc2e21368df230a155a36e0da2199d9991fc8d6210a47d888c9ca88847cb27687ca23888293efc1ea3998fbda35ce5607b554323887ca276954289861b386c81e9864cc7e23a87fe8648aa9a33ca86a3368d33548deda33c84206788c292a83062558f923ac688b1a9a88a1a868cb38d8eeda31cd9a99d68c33f38fe1221c8428ef8f662558885a2fc6d65d447d30fc87d22e488b1832cb921205fd77dfa0ca0ff9fd5356caf62c18d5a9ae68bb11c83d212168b702d81a59dec3769de68b303a9365159c5661de68af3228deda2ac79a4f6672b6f387a9606e72a16e413b6068139a29c5b28869acda28c15612e689f30684b521ec3760df853921cc87227e8879a26e89a1bc86ea5ff689b61186f65ee643f347a43da1dc96e25c86111a6c39e1a663a7203a3a5a18c56e1de685f25b8972183681f02d810d9fbd41e1e694059facb6214aa8659f9c5f216867db2d7a87517ec24696445f717e85f626667c73548df99ecc96629367ab5ea86f25d466a331fa6a19e4cd9a374678f14f8da275966a30e4a6a229088462f6a48d9d5e75632c676323498899b3e6ce81367531c0876d9d3c4569d0c0be045643f90fa2cd967c6fa)) (q (ReplayFast.packedGroup 5 0x16e849a73695fa7db83fea8b9fcd7dbdcda7dbaa2f359a5d25e96a2b10b84167bf5cdb15b968a1da9ba252a4703a8997a612f94aa1ad97521c086fe1bea126736a2e65ea956a5cd979a4ec8a520af8216847816e93a6a27a8aaa265cd6a2b1beaa23a889751a89c62aa8960f7359a0f5a89c57257e6a231ad94a9201c8d61e68805a87c77a0a9857215b98e997fcc4697f661f31ca55d952c7c2232819e9874cf733d859a9526a1b0c981b13e0cf3a41047a70168b1e1fb89161e98f822ed676b586961e38396119a1cb32142a769973c34a9a164971f089c69258f8e35b8ce68d14ddb3668a728af8dd23768cfe9736a171c08181a84c4b21a96a0f29ca8c5a82e552323a27d941c9ee90264b39418a9d710c71a92c8df6265897a710a22da81ca728f76a0303383e90a1c24a18b82857ade34e89f5e973129afd78dc97e25882ad343cd0e2d08d7d6e8deba6e89eaa13184fa13d9e356e8dba279c8506134850278ddec67a5a89672b5ba36e89e360ba817e72b5ba302485b27b2aa020ec85a611284621199eb67a09ba27b08cca4128b1e3b8902e3588ce1a80cae22d69ec6138850e7a5a5da72b69571aca955895e25641868b32e3a25da23c9062428a3628ea88d3e1cb363e1563fa2c80e258f68b3a2c93fda7fcb4a1ed4f87245903e3e18ceda7ec5ce4144d8f09889ea1f3439b2cc8506363a1c60e669d3205a9d19fde7f60e569f700b801e04569f3148a851803c02e007810d7e9e00e7e9850e1389cd1335e07a7d683fa7ee45c73338cd617169ef3328585a7acb3a01a8395a79cb260e564a7175a4a5a78c3fe0e569df3bc8f06002c3ca0028495a76e6e29d78829a75c6e643151fb18791f9a74cb4a2fd6347270a345a73ca5a236a3fda72c0b69a968230cb80b6a08695f0d3a369927e49e8cd64bf8efa1ae0afa95d888ca6a8889ace081879692f82eda71c1fa087679f21188b1919c2be919a79da70c14a12e61ab0af89b6297a1a9a6fe71607a69bb121847602f83f1a6dc71a0b5a4b285289963be833d929e22a33aa7d22b38585123c48e2c583c50c5c2ce09386ea0c55e0b02d811200781ad75bdd6e7825f4303a88d60014dff37f9f4209a833d59dd67a0d3947a4dd820a8b888b6347a2e68889ace59d82061e5a4da9298eb1633c6fa63369b3102a7d50e4d68a59c968e0e4953130acc2a12d69af1c18771a63cd3e34d8b12714a98da6acc7e94847d722888aa1f581a5a69c02e0fa69a302a83c9) (ReplayFast.packedGroup 4 0x5a44eab23d8e923aa8f8d394cf4a4dda24293b968659f89ae298879a3d3968e91388ea0398e525a04f4f3d2a26a4dd4f4b29ca3693abe3eaa5e9d7237b4e9b8ec89b2296a4b11c2c70a956a3627f8470b7ca9f661339f111a0c9d229da315126c6825e98d0a126470303889ae84e8e991a0dcda35b857215b849a337876a57e863e18a93b25cd8eae1c186fa5e6956a5d489aa0b38682081a0a252a46831c297aa1be975236586ce349968a3d28dea314876a126870655a8eae5e68d1a1c082ce09895fa0a982aa25a89ea5dfa9f612aa8b642b86823d38f9e42650af32a8ca222b978e06788ca77b9e1a1419de93d2c76a126870a5ea8cde1c1956a1be97523ab979a26a8d1a1c082ce365826257e90ae42c8f4a2ef8f9e62882a60aa868232a896a27a8c965dfa9f68f0a8b622b978d628c206628468309886ce16d82a60aa857a17c89ea19e8682a7d84de13484e273b9fd601d96a51c0c5b2a87449b12698f21c08d7e5e9876a5a2aa267b08d627b26a271c08d7e5e9aa267db6a2f00885a11c0c49a63c849a11995fa1da968aa14898252a9ba21c09e861059ba583dc6fe1c185a1126dcda126870215b9689126dcda1268d7e5e99f6f35ba0f5126c572))) (q (ReplayFast.packedGroup 3 0xaf89e229c8d9a2aa88b623b88ea59f968255387c295ba4aa354824e59c4f4b394834e59e947a0d19532381968e85788ea05f81b255381667194d7b5a2947a3d2968e2778d7a092a40259c4d7b3d2968e8578f4a5a389de22d90ae59f89c203988ea5a08a6a0598f9a35e96861e5a7353e6c7c229f89c223d82162998f9a0a08cde39f8e8a3fa8fa2348a45a5b450af3948f4f2a8a3493d2c2763948f4a1ce820a29b8f4e8d2967d3d3c2763948f4a1ce820a0d2953229b8f4e59c967697d4f4f394947a0d295320af82469938e7e86ba57e847a5413d2d1d2473967a3818dda) (ReplayFast.packedGroup 2 0x42cca9266050af097a1693e6c6d6a514e531399f0519dcb3a98f45e319d85e25c84d7b5a28d7a4dd89e23948f4b29c8aa9394cf4a394834e59e947a0d1953222d87621d388ea5a0954ea628e568f14f4b3d29692394947a0d19532))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14315832778760),(2,2753864836703255810087),(4,30657317508),(5,7316170302288301060),(12,28494080647),(53,141381939357200257403509543428),(59,1750639125022396953),(71,26887663753),(72,19662509981209),(76,7442553117661992971),(78,1182624551793360192738861),(80,22827904829452),(94,45161095),(95,88205),(96,66945726),(97,16795505303560),(108,54082703),(109,5174290599591316502),(110,58531461),(128,12252775786643),(130,7470928281763884),(132,2183160605197215756),(137,25166254494271),(153,24602292883),(159,19248976242696),(161,9859951067148820),(163,9857678891561494),(164,31854777994),(169,21515020424),(173,8703759729913502),(182,49099411),(185,13217269045277),(187,19524392069132),(191,32125832847),(193,1984404024589038614),(194,1750392832935080982),(195,19662099985422),(196,7432001592866913806),(197,19661703626254),(203,11016497343630),(204,13078217176214),(205,15487425658510),(206,13078217174158),(207,13078081645710),(217,20075359784997),(226,20072003291652),(227,20079520534565),(228,4475465417031236652),(229,20079519484420),(230,7642507659780),(236,15691170269828),(240,20210784423430),(241,20217230544935),(242,20217226874374),(243,10351222039006726),(244,31320526479),(248,24471752326),(249,30917873831),(250,30914203270),(251,15829951401606),(252,30917873286),(291,941830685858268728842),(292,10351841726713381),(293,20492642702858),(294,15419116970592),(295,31858448013),(298,25009673866),(299,16105367230119),(300,31452124810),(301,16105367230090),(302,31455794826),(326,16311526971047),(329,114353),(332,20493313791503),(345,25949459104),(351,21035958691346),(352,21043475934259),(353,21043474884114),(355,548755403131451269745732),(356,4584398364667838522),(360,16655125669522),(369,33215563924),(376,6556808622396967),(381,4006810751191576243),(382,19664381686809),(385,25549431974),(386,3500503713234621574),(397,4041640382981767737),(411,3810949247288091113011),(412,12804953034917),(413,20081801185801),(416,8777706860020898),(418,4456676824486320267),(419,2309849960702910756523),(421,25550480554),(422,16243745968780),(434,1803695848566049308),(448,785105595571998831126),(450,8315629300906029),(453,34274635418),(463,119525),(464,2220813917628941),(481,14327059314675206),(489,1108916030425909963273),(490,31865278661),(491,28506688132),(492,30654171780),(493,15696547383940),(494,20149464254508),(497,13975215593786886),(498,15489718126728),(499,4169151857939541654),(500,7297070828166278),(501,8388202044406922),(502,15833181032070),(504,813190148400054809625),(509,3283766948358286364),(510,11546531981461512),(511,30256766624),(512,960818779090142899208),(513,4088546358235656),(523,15970888681608),(526,201515),(531,27702154890),(532,10104245042033676),(538,8738252460667415),(540,22829382797324),(542,23667754636),(545,3811454284592108838426),(546,11757088458443790),(547,6677218491423),(548,3876957338484238),(551,16453806429839),(552,16383207118022),(553,14321487285390),(554,16383207117966),(555,16383207115918),(556,16383071587470),(582,27291375242),(583,850138489812765391385),(584,11970670340647444),(587,32935873173),(588,16797136956100),(589,15147331848340),(590,109209),(591,16796599290004),(592,16797136160916),(594,28395928854047),(595,10913279717174822),(599,7642263195390348310),(608,16035439791781),(609,114340),(610,114368),(612,8176613286291592),(638,9997523694662668),(639,19532855917076),(640,4602484632720809503),(641,11757294752402446),(643,30256742041),(644,7786519121491432474),(652,31865277060),(670,1750498381620848652),(679,24202299093072),(682,30256771280),(683,30256771232),(684,30256767136),(685,30255718560),(689,125164),(693,191289),(694,1108916347364581606434),(704,31585291913),(709,153383),(721,7434744929804),(737,8213862748890262),(750,24755145314344),(751,213845),(753,8530729728574626),(755,8777846451187913),(756,4494115958587740834),(760,30254925972),(764,17143950561924),(772,8354875116201114),(773,7335878509758284834),(776,8425243860378778),(778,17273598334602),(779,34290881177),(784,8530935482505890),(787,19662508932637),(821,3537025986808805417),(822,17212950832818),(825,221977),(826,199475),(829,33619830459),(832,31320526470),(835,65395429),(837,33614573781),(854,4584398230452530326),(862,45137964),(863,65399016),(867,8142873914863257),(874,17556937735330),(878,566865534806481813436712090),(882,23130348164),(886,34284602530),(890,13449173917031486),(891,34291182830),(892,34291182782),(893,34291178686),(894,34288009911),(895,4602480794112179866),(904,7009925527627107332),(905,49114783),(906,16448427742887),(907,37033095),(908,25682597543),(909,7298155903778819076),(910,207637),(911,19257708261896),(912,20143409485864),(913,55939732),(915,207625),(916,1626381703966952278029),(919,16661983364258),(920,217873),(921,221969),(923,201493),(924,203541),(925,204565),(926,55675557),(929,2300843185038520583330),(931,17279518606498),(932,9998211568384537),(934,7572182572617),(937,219933),(938,285751209068872729145651734),(939,17556532189355),(943,8953903050687020),(944,221983),(946,201509),(947,23124581002),(951,24754742676520),(953,203559),(957,34291150495),(958,32123213455),(965,31452124805),(966,4241209726855632538),(967,6838640511356036),(968,17131724417160),(969,211767),(970,215863),(973,203577),(974,204601),(977,211771),(978,59093200),(979,30253879969),(980,4511425704497862283),(981,12674635214932008),(983,204605),(985,7444245549811274778),(986,164639),(989,15487029034649),(991,10032021148561456),(992,185145),(993,4230174511213060),(994,207685),(995,7786378383466204182),(996,7516303143849202714),(997,1533796807164049945),(998,12806267371039),(999,215881),(1000,217929),(1003,213837),(1004,4263986241245708),(1005,217933),(1006,219981),(1007,1948797508759067660),(1008,849633063622406318088),(1010,5064866169173584910),(1011,217935),(1014,38133578266),(1015,1588262765723400729),(1018,7444104811786046486),(1019,215929),(1020,276136600307031751799606276),(1021,199535),(1022,204673),(1023,208745),(1024,208751),(1025,208769),(1029,3806590345185292),(1030,181057),(1031,11842745355909),(1033,201581),(1034,7155734524663464994),(1035,201589),(1036,53310635),(1039,5840788570236004868),(1041,185097),(1042,39487557129),(1044,21035958691349),(1046,208749),(1047,8174891275718697),(1048,10492233063878159),(1050,31858448555),(1051,25028816327212),(1053,12530075127439),(1054,203637),(1055,8142874722520726),(1056,12673603213488680),(1057,12806295212199),(1059,47270115401),(1060,17548070436506),(1061,115401),(1062,22556251034153),(1063,1588262417285523468),(1064,2255999497677325),(1065,211839),(1066,3698764780427301),(1067,4439367835569164935),(1068,8986886527348377),(1072,4087236378506265),(1073,1659510221278818836),(1080,14868009003144),(1081,65399023),(1096,44911245),(1101,3824198903642761244),(1108,14680279575991322),(1120,1681505132091699915806),(1121,12806293366930),(1134,30659676804),(1143,61180553),(1144,28494080651),(1145,4602449393339115564),(1146,34290919640),(1148,8952248132759136),(1149,8951423499038292),(1150,9857680237408788),(1160,13424742135327),(1178,4258721903255246349),(1204,17488084303969),(1205,17138849727057),(1206,19670836737567),(1223,5815872671201304),(1225,6414017338044956),(1248,33474843331),(1249,16930138055839),(1339,8953903055929372),(1358,4185190698962670092),(1359,11969020535539732),(1360,8178472619974345),(1361,4494291740732268745),(1373,8949636802314815),(1398,32123213453),(1399,3753197116437044233),(1422,4583551737476186152),(1423,7472853366646793),(1446,38125450260),(1447,31865277069),(1448,28668385573402),(1449,31846634628),(1453,17279921783970),(1454,8742729321386152),(1455,8741145934869076),(1459,11300513693053964),(1461,64054435),(1462,65400024),(1463,18702447688200),(1464,22071315806746),(1465,4602094451848417324),(1468,31736291439),(1471,34284585113),(1473,4530145099213014178),(1478,66945695),(1490,15971963998916),(1538,4582918421183233567),(1542,16800081865892),(1555,3826102565609973824),(1561,33468270233),(1583,1102233388918692525410345),(1587,6839056191017637),(1590,8951425934359621),(1594,15691170269833),(1599,151333),(1601,29980456631),(1604,17070120562703),(1609,15348108695597),(1612,31320527015),(1614,15968868061832),(1620,16930540702879),(1626,65383107),(1628,15420836822543),(1630,17132666303124),(1635,32125833383),(1637,17140997254809),(1638,16035439790733),(1640,17488091906112),(1653,65367705),(1655,8953967872900150),(1656,1750392832666121228),(1658,61978779),(1660,34280152771),(1662,7826077127374490),(1664,17552508808857),(1666,27028968089),(1668,8319617181244068),(1672,4185333083704415268),(1674,7985977135628),(1680,16240650246693),(1681,50680480),(1685,17212678453413),(1690,17137098116232),(1695,7330053753970733),(1698,8034223312409220),(1700,13424099674761),(1705,34290913433),(1707,1958964620453642000924),(1715,32808217284),(1727,127724),(1732,13483662929933),(1736,16244139915320),(1740,17556937978518),(1742,13237654558633497),(1745,1985390081178635332),(1766,33484826837),(1768,11841239538205),(1771,31319215759),(1773,34274635414),(1777,66974421),(1778,4367909821395862690),(1779,117445),(1782,65383060),(1787,147229),(1791,13764335571590),(1794,14311925769224),(1796,1659615777616837140),(1798,34274635417),(1808,4602482998240951962),(1809,34284613792),(1811,213789),(1812,8777776389260450),(1859,45172365),(1880,2253678528049456635916),(1881,8319617181243044),(1883,16241461893165),(1884,32126884011),(1900,4494186326662677666),(1907,65399015),(1911,7329363590684191),(1920,4257602202076471341),(1922,14183095672457),(1933,28360124552),(1957,127661),(1965,8988401584932002),(1986,34276474018),(1993,4185544333147001380),(1998,13237654550507049),(1999,1750639124755791386),(2000,14315832775209),(2011,16798722586681),(2013,25953123993),(2019,8315423142515844),(2025,8315216172440100),(2036,2198916836179791387780),(2047,50684557),(2048,4088820295307788),(2049,1792384318899919327876),(2051,22588495497),(2063,8316591367289901),(2073,8989020462875810),(2083,4403828865601927213),(2084,34289608379),(2088,4087445892379668),(2090,18702309005320),(2098,8425038898352776),(2109,8527906587098770),(2117,10280714513697284),(2118,4458087161577702562),(2120,19662508932634),(2121,109243),(2122,17548607307414),(2123,7894104281219645),(2124,12885122160547343),(2125,25028545501227),(2127,32126883466),(2128,2142998696647255413286),(2129,32811104443),(2130,34288008379),(2131,16383207117454),(2132,16383070510219),(2133,11687544483514380),(2134,181021),(2135,65389264),(2136,15421656855129),(2137,174877),(2139,13833189533832),(2140,12674428250394664),(2141,5622642505926594584),(2142,2125489689979423114394),(2143,33733826186),(2144,203625),(2145,17556937720985),(2146,8989158574228642),(2147,34291176167),(2148,66962127),(2149,17486887361703),(2150,31858448015),(2151,34284602015),(2152,4602343361617167522),(2153,17137095488148),(2154,2183160605466438670),(2155,211743),(2156,1443336614530522124),(2157,10351220562611727),(2158,2092772301059929108),(2159,27295045803),(2160,203557),(2161,187173),(2162,21243959946),(2163,65389216),(2164,23128775306),(2165,25953136282),(2166,26486067365),(2167,4439367835572841607),(2168,174873),(2169,59081369),(2170,66940575),(2171,23801450149),(2172,215893),(2173,153381),(2174,5522757997423781415),(2175,156455),(2176,12674634408284199),(2177,201523),(2178,199467),(2179,1967305861525428264),(2180,28506688165),(2181,20280848439336),(2182,52529829),(2183,65383081),(2184,2254563516436630747660),(2185,8989224335672482),(2186,199463),(2187,13081841052814),(2188,30657317525),(2189,43326090),(2190,128213),(2191,5639138533718553),(2192,59091616),(2193,8600684415003336),(2194,1533409160056289817),(2195,204661),(2196,31452124815),(2197,1913118077396995599),(2198,25579378755641),(2199,30914203279),(2200,15973171958408),(2201,25146769567),(2203,7982875949593),(2204,24202295917081),(2205,65400009),(2206,4439752590419635349),(2207,66972910),(2208,23667758244),(2209,65376951),(2210,30255693465),(2211,17553176739999),(2212,13287462878874),(2213,6677218756628),(2214,31858451115),(2215,8988677133927586),(2216,17556951106722),(2217,34290919649),(2218,66972862),(2219,66974398),(2220,25550483114),(2221,66972879),(2222,65661153),(2223,66971873),(2224,146201),(2225,12185801661065),(2226,9998692604721684),(2227,16797136956052),(2228,17556546614943),(2229,4602273061315110050),(2230,8989294401258658),(2231,25009673871),(2232,59091664),(2233,64075963),(2234,64078523),(2235,29712807607),(2236,8777913827689634),(2237,215833),(2238,1750392832129249814),(2239,64075931),(2240,14595412521561),(2241,2995695673160214),(2242,64083676),(2243,65389239),(2244,13288402138265),(2245,4494185913276007586),(2246,8777705787065506),(2247,33484288183),(2248,92324440),(2249,32798240404),(2250,33616415452),(2251,65653468),(2252,29712021170),(2253,45656347156),(2254,11704359477805),(2255,59093152),(2256,7931631046311064),(2257,19251266073110),(2258,59095241),(2259,8989020060222626),(2260,59063961),(2261,23122482313),(2262,11970670340647497),(2263,66945719),(2265,32132906127),(2267,17144231342281),(2268,66944183),(2269,9575654427466764),(2270,33484826825),(2271,65657045),(2272,25146769038),(2273,37722797076),(2274,9575656576799244),(2275,17143955555490),(2276,8314938057848870),(2277,9857472864203286),(2278,4087235848452633),(2279,4087235841634838),(2280,8600678766301346),(2281,31327619716),(2282,33484295896),(2283,65398935),(2284,44857597513),(2285,8777020206580898),(2286,15490923707544),(2287,211791),(2289,18702313470478),(2290,6676405041678),(2291,164633),(2292,59089097),(2293,146193),(2294,4401717386933198893),(2295,65386683),(2296,11979542804607061),(2297,31455795371),(2298,66942647),(2299,11566520275590),(2300,33481125529),(2301,9857679023157780),(2302,4367839247170372770),(2303,24202299088921),(2304,65384631),(2305,33484826777),(2306,33476936866),(2307,6781620129186754616),(2308,14315162738717),(2309,127720),(2310,19662106279450),(2311,127689),(2312,65399961),(2313,66974361),(2314,17065541141036),(2315,10351428197436934),(2316,23380216818244),(2317,66968766),(2318,60013),(2319,109204),(2320,32125832838),(2321,10281058111080964),(2322,6026877340761996814),(2324,59089056),(2325,32935873156),(2327,5913549028156804164),(2328,31328406153),(2329,1748489366777371660),(2330,13764332950150),(2331,30256767175),(2332,33479309520),(2333,23123008132),(2334,28506688137),(2335,44849467935),(2336,20492644013581),(2337,27836125838),(2338,13767020714633),(2339,4602484099642393762),(2340,31595798214),(2341,293118156068691208950787080),(2342,33618519735),(2343,2995695672109064),(2344,11687544480609804),(2345,7009610039469810697),(2346,2820188009149462),(2347,34290916539),(2349,34290103967),(2350,13764333998724),(2351,28391902035485),(2352,10034980117845004),(2353,13770376155782),(2354,8389854532038313),(2355,30256763552),(2356,65398953),(2357,17479206497820),(2358,19670831480345),(2359,25009615885),(2360,9859950664497689),(2361,61978811),(2362,10104240880494604),(2363,59085472),(2364,3912690523461669),(2365,19679414072334),(2366,38401764895),(2367,6026877340765142554),(2368,8530729735639207),(2369,33471153305),(2370,6677621128730),(2371,13835337804948),(2372,26749511816),(2373,7331837223405597),(2374,3753900659057922589),(2375,8738247345995295),(2376,66974446),(2377,19735533105232),(2378,17556679805061),(2379,33484812457),(2380,33484788377),(2381,8530729332986023),(2382,16864778488452),(2383,127657),(2385,28506688141),(2386,1984368426289476630),(2387,7444245549811277338),(2388,17556680574114),(2389,13041439252),(2390,16240626391589),(2391,16383207118025),(2392,31862131332),(2393,32939020485),(2394,849994162964129920012),(2396,6003093669052716058),(2397,2092772303757412364),(2398,1163753641891093769170054),(2399,19662099986966),(2400,19670830431773),(2401,3419217036333593),(2402,12117487982637),(2403,854656029068549358358654489),(2404,19664381686806),(2405,31058927306),(2406,8949636777934367),(2407,25953136276),(2408,4367909821669803170),(2409,4422058708693517474),(2410,13766481484425),(2411,4422058708291650722),(2412,8317831816968240),(2413,4402421487757457456),(2414,50691241),(2415,17209723291290),(2416,4403688128114876458),(2417,17552105897122),(2418,4602484650471949474),(2419,7929771719472270),(2420,65398961),(2421,8953896051693596),(2422,31452124813),(2423,34290130107),(2424,17488078225964),(2425,33065617046),(2426,17479743357498),(2427,4584394785862998040),(2428,14818671324571656),(2430,6678151713305),(2431,229),(2432,17557071953058),(2433,4602378543027544226),(2434,17484860682810),(2435,65372862),(2436,33470901919),(2437,30255718603),(2438,13838563217447),(2439,16177048687817),(2440,16316772757681),(2441,28361962132),(2442,32123213450),(2443,13288005785759),(2444,34290893471),(2445,23667755148),(2446,25953136304),(2448,3500820990655270020),(2449,34290105499),(2450,5138402540597580826),(2451,19257712995865),(2452,125101),(2453,19662099986969),(2454,5930895336989559830),(2455,17074032578728),(2456,6677608018964),(2457,6677615884820),(2458,11015017216532),(2459,19251266073108),(2460,25550480538),(2461,65648813),(2462,37033097),(2463,44898953),(2464,13041416724),(2465,20080727443981),(2466,8947292136814616),(2467,13081841319566),(2468,17205822317727),(2469,16383205540521),(2470,10317281478887464),(2471,10316250283544616),(2472,8986266843046050),(2473,27686410886),(2474,8319347952026786),(2475,15147331820165),(2476,17555458446986),(2477,13975596903566),(2478,16934844335766),(2479,29712021162),(2480,15418303788696),(2481,4512130080474487458),(2482,9859946764315668),(2483,4403832713893959722),(2484,10915271776421398),(2485,16248989376655),(2486,44898948),(2487,37558916),(2488,51715725),(2489,8988400770710690),(2490,19735529689631),(2491,1660319603168655897),(2492,65653461),(2493,12426413599896588),(2494,28664082475020),(2495,8738522222057997),(2496,17554119163042),(2497,3068228997557279244),(2498,13041416729),(2499,12117891959944),(2500,8989294794986146),(2501,181009),(2502,16655125669525),(2503,9636994643980),(2504,51206285),(2505,50691245),(2506,55677125),(2507,41492101),(2508,16309645560457),(2509,65383108),(2510,17556679805063),(2511,83604),(2512,13766487773828),(2513,21649759878),(2514,6203733590430247),(2515,13767695733380),(2516,34276210352),(2517,8988263876497584),(2518,8174891812573229),(2519,37558921),(2520,4583130069123508305),(2521,28103232137),(2522,4475465348847531048),(2523,31856088719),(2524,14321487269511),(2525,10280714513697289),(2526,55937699),(2527,33484820633),(2528,20072003291661),(2529,32122162831),(2530,185127),(2531,8847520201530020),(2532,66967772),(2533,47270111824),(2534,17070110555663),(2535,16386830994574),(2536,32126883471),(2537,17486879217319),(2538,8952248663047711),(2539,20218434833926),(2540,8811240487490714),(2541,24471752335),(2542,3500680253165605508),(2543,20218434833935),(2544,12674015933009960),(2545,34288008375),(2546,20493313791498),(2547,20285678964773),(2548,10351222039006729),(2549,10351223251423271),(2550,32939018893),(2551,32122162822),(2552,20218434833929),(2553,8527768477060754),(2554,16860072462989),(2555,4583130072620763672),(2556,25579782170149),(2557,2003119425784651268),(2558,3284535427102428700),(2559,33612195493),(2560,17488091893800),(2561,7892861297381404),(2562,114349),(2563,31316856454),(2564,31316856457),(2565,24471752329),(2566,30914203273),(2567,11565310743172),(2568,1847706466767188077193),(2569,14181998804495),(2570,32005804081),(2571,20493045356042),(2572,15829951401609),(2573,21041730053650),(2574,15345955413535),(2575,16036109831814),(2576,16867739141282),(2577,32943213188),(2578,8212343651896452),(2579,150281),(2580,31317904009),(2581,4475463691648664104),(2582,15348108646925),(2583,29175148210),(2584,50682528),(2585,15691170269837),(2586,16034767653517),(2587,25009673869),(2588,18224093612548),(2589,29173310630),(2590,16172206606980),(2591,16309645560461),(2592,31049471626),(2593,11567326368388),(2594,4584466533713525914),(2595,4295746193206367394),(2596,33603536538),(2597,62215821),(2598,4583551327031819807),(2599,16311525660298),(2600,34289604821),(2601,15490523155093),(2602,3825607232395179032),(2603,17557085608657),(2604,31316856463),(2605,21243958409),(2606,6415673073933960),(2607,7894094072544799),(2608,4265295268322889),(2609,66959533),(2610,5316572067735800836),(2611,4298826198037526),(2612,34291178679),(2613,28323174423560),(2614,7331837231013948),(2615,22827235051532),(2616,59091663),(2617,14176621441039),(2618,8988945692585118),(2619,22994557572),(2620,17555603374158),(2621,22565642780),(2622,174865),(2623,23380892887625),(2624,1117615574777223197204),(2625,22455852682),(2626,9998691929963034),(2627,19524396268058),(2628,3102075704849428),(2629,3500503231390880388),(2630,14588969297037),(2631,16317309628629),(2632,2356472141179077097122),(2633,19525067356698),(2634,49903267),(2635,20218437193225),(2636,34284600480),(2637,59091604),(2638,3912690526609957),(2639,3063819660741866445324),(2640,188199),(2642,4041639283470139961),(2643,19524262050330),(2644,6128983214411495961),(2645,13217241003549),(2646,23034067984409),(2647,30256759449),(2648,14536653853441562),(2649,15968868061705),(2650,3176525109852659757),(2651,7614145052117161),(2652,14863981684745),(2653,23129522737),(2654,33737496747),(2655,1718831175732067594806),(2656,13833189533831),(2657,13838965879444),(2658,28391902051359),(2659,17144362927266),(2660,14321487283870),(2661,28394183752735),(2662,65383095),(2663,5588936221332884502),(2664,20217226874383),(2665,30914203275),(2666,66974415),(2667,25952075935),(2668,10351223251427879),(2669,17548610459295),(2670,8178604278108836),(2671,24268725296140),(2672,31455794831),(2673,9714395154229764),(2674,27686410889),(2675,92324377),(2676,8741766837915785),(2677,1173027864454951612948),(2678,7614145052089997),(2679,7317582353594601511),(2680,10280716258265604),(2681,20080190573060),(2682,20081801185813),(2683,21043877537298),(2684,16317833628297),(2685,26887657097),(2686,21052736955925),(2687,16040144767620),(2688,30922330279),(2689,65389243),(2690,17555327115938),(2691,66962093),(2692,4511845644917355658),(2693,66945723),(2694,27699004047),(2696,15418152483373),(2698,5851883828957705),(2699,16655125669509)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33981,get4 s33981 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33981 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x73557034ed95fe52b86266e856d75b5a3a15bee60a5d54c173808c155bbd4b238094ad5bad7a2380979d305e1e652a436b0da8b7a30556e76f0840e7bf4d0311c8d0212156c71bf87715b0c7ce320539318786224e456ab0ffa0695a1ccfe8f04adb8b3953e2cd8ad959fccde8b3555b350a52d3f2c23224f4de3230a369255cfaa21d480303989be091880235b8fc90c1ca6a0af8a8221088c292aa5920c189563ac8de23e45547277a34a23b8be689d8a6e551548f23aa15d521ca6608586e6a75875a1f854331c7a7c53f2c19e23287c20918fca8d152130de837611d485329a81660af8852848520f0618a9a35e520b1f8875a9bb5207877a579163c9a61e688ba1f0858d47bc61e8e6439308580e68cda8fa5b7418735e8392978818624e8d7a6758d0a6bfa4169018d0e34f8d36479a53e30f8c9e2f9a72a47b8b1247fc3825b551ef575803a47f91eea0f88da1e698bd480cd7a0e4a5e1476c45ea0451d709885ae18451737a2843279a4313067a6eaa6583113afcd3e2f08d8908dc57294ca4d22fa8d3e16ca9b9061c392061967a3af8236556948508dc18659e83923828ebe556948d061c73a45c820a84991d61ce917208281860e482364e589ba484921688e8d9e34785ce97fa43e4738e8e9c6971e8e88d2a18b85722f2a58ea7342371ce9172082a23a3678d1e47581861738392380a5fe90f82069c6823616e83b293496c6a8da66626ea5ed475c73a45c820a061938e52196c20b2824a4819202473a43e5c5820618ba3869b2517335e877a0e491e697841871ce839206196aa47591da59f418735e920a061917250c41871ce8706061820a1dc41870e4a99a97b870609b8d1e88ea43e1dba5ba2b18a4a08d95d6329833ea0780e22368185482cd7a0e496725b9920a5c4a99a978520b5b98e025a1970e482a1265b1520b0e4a5ee483920a380a4da86b900a975a27222da5fe88e8a423a388be5c05687a6696855b9c392978873a244820a4cfc77a479cd0a97451d31be8771473ca762748d068c6517345c933d0e4d6e659e91e624496ea082877a5c6a35e47491ce0e4a2a297456eb5b9967a5c6a35e90983915b9cd7a383968e34290e635ea52290a51e7a9891e635e970e383967a8d7971a0e451e735e8d3a9488c524799b9a90191ea4e289e65baa2b65b996ee5be6a67187aa5da98cd9a88e6a5f092aa5b3a4a2c28e556e31b496e21d96a572efa335a94cc6e30c68a3347a8a1a93e9b65b4427300e804e09ca6b9a92e3ce8d16a477ec842a7e563bba8a9bd57e4c7663da8c4d7e1df867e6866a7e456ef296a3b95b9d6ee23496e51f8c2be26b87e10a3c9ba092828d483d216380920da8ec3e66638d4e89f6a379759485482ea3648242e3011804e0b8a5bd5c0e5965c0655f239a55d5aaea3a5aa65ef97b938da90ccde8af480729888050a2e1e20a266ef299a6eda8fca6a77a6a3b5ab8e025ac6a374808e024846a330d4a241406c766406a795889ca76366a225a89c8be89c51e734191e55bbc8ba22f96eda56ca5a2a763bba56a3b11f5c9de8ee432b25ba341051c32a05187d606c6a1f2298c815a0cb7210680aa5a069531128575a51c27a01680f1412e22a412502f40ba259a37c65a168685735a8f8701b8f8540fc06e40f64a707ea4a59e2e22a41c663f16c8ac57a8c5ce1684b3b7a89cb272884e273146772ce87ee10d86763b48eda8938ffe3388ace2ed5eef05f9cb17a6cb725a05a8b01f9a8979bdeee79b85027a65eef13784d679d50472ed904603c5ea37bb9ea21379edd7bbc50e1399e997b2e63e7b28d6e7bb663f3598d627b05e9397d9ca77299e9213d84ca7a65e9372c84c67285ca797d9e9272984de7ab65f712f817d95be1823bf49fb06782be058855a07a8e56396a96271389f98f3e3ce1d948e327688e2985a55d912cfc63aca44995ae85659b40df03181ad035c0de03565430d8835e096a22d892c6de187a24992cca6608586d61ac90c5916c0e623281e5913c1365a963c3367a49954fc21654f62a7342a2a58b3ca66a54611f2778a6e8b88d128b3893208da11d8e2cd1e6b360a308589ae828636b059a4be395a0a98d8c02e05d62eb29982160bc626b337a2e986dc34a8cf616b29a8166a3761572a08a6623d82ca3a48d96992613b29d8a4d847e3a635f5fd73109afd7bac7de1e688d672fa5467ba5f13155a38978bc1020ab5def08196995b6c9965b65deb0af8166230a569736c84295ca1556e5c4fe70b59833658de963cc3820de8605628cde658056d30b58db21c686a15a2cace0f3400b2de8c06002506388aa20a86d8aca41856830f2a78a2eb567778b9b961fb9e29555cc4a93955531c6a2ad552c8d29e5553786f8c1a3d484b545cd67659e827645c955238095568d78d9a54da23a092862e55288da8be517359e917645c967f3429afe3438682082a5d21de56771ce8e0e554955b94f82e5553c6de1b597bd54cc3820df86a90cbc25a0cb4f9b3e6955a1b4955d) (ReplayFast.packedGroup 6 0x2a88f6636482e14afc9de86d90d93d3dace4b090fa4518216013802a08e804605d88c205989c27259c7e3d392bd521d23e29c878a9cd82ce0c08a8a19682e23648d9a0c292da81c8a6a0a052db0b38a620a0430b21082ce29f91064b691190a0c246a334187061830a27799ea0a0a40243b428367a830a2a28282521923e1e2802a013804600e99969cd87f649f86b22999de967ad23e0a094860c28a8a0b3865a84899ea3649e8b29c82e167ad9ea0b38eb23aea1de3f3a47d0c2c282521830a061923e4439e8a8b093117a2e09a36588420b38a7e4b6d1523ac92d90a0c30a061923e7a282826779312365915e1ac82ca29f884229a8fda3a58f6623da0998e2ca7e2108a6a3f6816605d8e966458f657a2d10e67a9ace43490fe44186b20b28fda1e68ea23eda169677c34687354870c2923e469878a67a91964478a6a05986b20b282fa3a88fb685a879a4b5e736467430b5219e8a196830a27b873a241878e38291b634e90b2a3a430b5219e8a1b582ce38292d60c2a2c2871430b0c2823e0939b3267762c31e3890627b90b234e873a196a8e97a2c18643a54873829486871916a4b582ca9e5900e713a92677bde964835487061878a0a090d29cd92d61ac82ca4418fdf9e5900e254dc4e3f642830969b31061d23e521a2c22a5818608f89520929e8a0a092866799dee27992fa3f792e18dac79a2474283521923e8b081860929e8a08f8e0a0a08e92713900e4b5a7950a0ca968718d3a9ae89d287a927d061c28281c828248f94868b0a09a0b2923e521a2c24b59e9689c818640391c7713a9250a0d23e521a2c226ba36a17399e62799e8a1ac82ca4308e920858a66a968cde3a79c4e24786328bd900e35f82822fa91ca47187ea9e55e8b4578e0a7a291698dad23e521a2c28da915e382916a34ea5224b58c529e5900a8ef8d0a8dea3b2453636b1ac82ca430aa5a337861e18ca4d246f62c36b389de67999ea1fe8e8a3e8d2dea9992753a2cfa2092861e3a24fa3270927d3a2c2ca1ac8fda8b0a3451fec02a013804600e87f644d914e092861e26ba346039879a3a28fa21fe59eb23b9381521d486196a36a67a8a8a29c82e2366a1c692c916967ad9ea826a4b245759eb048a1ae40299ea81c92d689c59eb0b386d667a638722fa9598dad23e521878a46d8d9a9cd8a92467865a44782e23a48a7271391a6403aa25521c2761ce8e0a52187d6469548709d873a1f58e0a457948682661df29f878a9cd884245492dd871c78a9cd9309826c78a9cd92f981cc78a00a804e011803a9cd91357a2c02a013804600e87f61c7a2ad79ac61ea965acf1e28d126b35cdb3699cd977bc9d2350a6b924fc9d2344893d3f2cd123f25cdb2a582d696f5ba336682e13f2c9d63f25b9b1e2a38967ac2464b58309679cd4265aca9609ba6b962fca7624d5777369974729ca6755c7ca3a28b8999285ca162868b855c5cbfe2cc8c3a871a7755c0cc1a89456fb1d398755bbdcde74684da76156b7a6f8a9d4eac6b6a424c6b28999e9319cda64ea4acb3198aca31a55ef5ad8dd14eae33237453a729da30a24c878a2c4522781a8d6682652037638d6e77551f735ba07144ae3d65b7449b1db877a0acc326a2d428b126834a6918c16126834a93b86fe579828a4e7825aa5789e228982b2a0882a90a2c6fe305849a0d2a4ee5d180ea890974e1c19722092862644a89a60a2a33544ac2165254e2f04d8e2e9a9509f527879a5294c17126a1e6126834a890a4ee1c1870e873a1b629c87fe2678ab222d8c164ee93224e993ae4ea8a8236582ca29881661e688f6736486f3ed886d305cc1652b94b2524949e529a4d65288a8209280e61e688f61f0a65a1fe4c1730597325e8979e47d977a5e2824a2a0862e03999e69254c170b28c165e0972a5e197769388a8236588424548e81270c2ca2708c171e68166085909d295ca564d580e657b4a5703880ea4e9449b1bf870612683421da8a565cd97524ec94aa30597a6493924a6bf8d0a7a5906a934a38e35f8d7a05f95fa2798c9e962977e0479f41305c2ca092862e3058e82713912a5e6a39e8ba8cde058a65235e512b77ba43d305c62e092a4e29b2979a081a43d295c49a0d086fe1c38c1629597025bb82ca26e912a48097a290f8206998520326e8216998512b0b289ba380a662081821690f979d295c34229593226bf8d0a7a58d7e4dd817e32786b605888da7664a571c18a56524921a5c4a70a5cc4a57480912a5c494a62958d0a934a5fa514520348097129dea735480ca5e4808216342a4d297e95f5480c2ca26ea661305d22a48994964e7a60a5d591ce9c2974d126c6fe1c3933e5be92024cf849a1c1870e5c594ae30594b15c5d7161de856e5a386b60589eed5c5ce025cf877a15c856e580969218a9ba15c0d7164ee52034cf87061c3849a5c0973e52c97ae4ee862e1de9eba15b86b648057031de857215b8e025ce97025a3571738093b55c4d96a473449b12687795c3dcfe75083fe)) (q (ReplayFast.packedGroup 6 0x13878e00e89b6296a386402900e71385f64478a9619982720ae9152084913509cc2721c3a311199cd965c6916917dc65a0b281663f6991e645866e3d99caa19985a217d9cb51dfd23e230802a01181762108236035865a2bf8342284911e4698a5e05989b68e1900e7138fae3f688761ad8c3645d856e12e85410cec236035923e011803a23c833a0d08a1206a877e447919646981663ec8212467477f00a804605d88421e288c2067a96271c9e2a4028862059914e423915d0cec23623c923e011803a254877e244823623c833a44791960599ee90cec0d6011803a09681ae0a28339273c16a483477f08d88f21df923e011803a254c30206a88c2777477f48f823623c821200a804605d92fa45588be904421308d923e1e289d629d8936081830a23082110c2c0d60618a96096971a35687064754213284911e46981660844237035a1e608d42738a4877d08dc30a035923e29f823625490d243690fe0b28a6a867834a210911a8908d9644188f61e68271254c23600a804605d830a03588fe0d2911e46589c26e6919d23fc02a00e81121e2804e011a24208e88fe45391361e680e66ea48ff23fa23e4b748ff085a6690c2ca8a196923e0c082366e69e8a3648d9a0c292da45592de0398de123ec04605d47030918701231e4fa17e90ed20ace0246946d78099fee13a9f15035c8c6035923638388fe1b5882a42582ca1ac928644386221b49a0a472855e1d989523db482b20a88fa1fe90964be48fb18eaa5a09290964a1482b27a89da2738e0e23f9286a52910ea9792f91b5c8fa38388fe4258aea3548a9244386d627392fa92ca1ea46946d7271863a0b2878a9ae996a08f91a6a9686d6a4092fa08198bd08dc78a00a878e00e89da08d88ee20a4aeb4258a03381931123fd09645748fb241878e27a90b23818e0e4259311231c0d648d818648f88c64c391660b286b222293022338fdd231d096035488b27387fb2c18b0e2bd8aea280477f0968d590c5c61e8d140d748d818648f88c63e880d6459877e2a2865a29c8d9a0c582e23bd90d26e687f91dfce0645a40d70358a8a1968a7236683160b8a1ea6e68e8a43a40d748880d629a82ca1ac878a3f69dea3a88fb6381a16a46d98da2f889ca081877e8a291191dfc63a0398fc1035c02a01181760b286b21f08a7e1e2877e00e90ca4c5884222e8a6a0598fda77a8d963a591ae8e2a3be3d988860d1888a23e88fe65b99563168c5604491160648b2e03598b149ccc4a483522330d82ca1ac8c4a483884222e8a6aa43816e9304fa32319236061923e4bb8fa238192f13e8d14e0b286b221088c229a8fda0599dea3a891963ed887630da35243f914e87aa8a23e848c748d818648f88c645bce0e49348c74c392ee26c88c645986b20b28a5e2a796a24034a0334793a520ac10e20a493f26da5090c5ca9229c8d9a8d482e109ce57285a42371e2878e27688eea5b418724f8d3a2a482360c5818648fa2ae94886ce3148a024b2910e8d7a6324a191a609c824a0b389e695292e1280c93e9488c523668d3a2a48236061923e00a8af600e92368d7a6320fc8272279811269a90ea296802a013804600e8a02460a5fa45b51bf0b28a5e89c81621ada6f524fd23e46f88ce061831608d893e3658a7e1e28842296922243ea3fe403a7364b091520b29145488d23e46f88ce0618236196878a00a8afe0118aea9cd9afe3429e965a9a4d235f933e12d83b23279a7e08251bf48f81860c5823624f8b060138aea4b2910e8268d0a46f91a69839e96934a0f65b551bf36592d924fd11a4c488ce24f916917ec2ce17e493f0b2a2724039c4e5a6878a081821624f930930bd00a8e149470a299f508dc94608d4c173128cb1251c65a0138b0617385a22ba9e9694f8d0a5b543ef48383136909fa508dc9ee0c5818648f804600e823649c9996679919206a835ea0e42370c583ee2518236350a53108dd28648f88ce1b3802a013804600e9a0a49d8312460834208d9979251c3ee0c5923e00a804e011803a67592862338c2e68291d64a4927646086f20c443ef27b802a00e894647583ee0988d428a1a31e183811616b82ad0fbcaf600e91be0fb8c15475c04600e834209681ae0ce4c170c5928648f802a013804600e81aa460922206788ce7849df6a658416102a8d5251c31648f802a013804600e86ce47592862338946265825a89d91820c49275251d1d60c592861b3923e00a804e011803a6cc929236589463059181251ca5a21088ce29f82ce067a44a94289463e451d727b802a2bd803a0988d428a1a31e04583ea47582ad4afe52695f4f4f1e292d5284c2ce0b2911d0c5c18648f8f4e4af831667791910c5ca8a66592721968a7e1e283020b3819e0c58ec29cd8a7245182e24b08d9223d8a662108a114afe1e63d3c9de061923e5218f4e6b392be86d919d4afd23e52181863d392be210802a6b3804e08e8a8a1968a7e01188f6298a1ce0d2911e05d82ca08588c2059969a7258e96) (ReplayFast.packedGroup 6 0x459e8a611f51572db805e10d87f29a7a115454c03a01181a544dc3261daaa1a44d88ea0d7514f269a35944fca1e22851370c9876a44bc7f60d75127017838aa1380f1447c722a34872d0adc2b61c84a130d98a128384b17301a7e22c584951a3c6921a34aeb1158ae943fdda67da850a83e50f3352a11943bc1fe08e50eb7589d4d061d0ea49590ee49381863839235061d0f243a925643b924e5c6818543cd0ea49590ee49380d61e4878e011803a06988b231f818543ac0d643c87921e3804600e90ea06988b23229afd43ad0ee49390f222d878a9cd924603588e648e879a43f92368a5820686990e943fc0d6a6a926643b8e0a49350eb43a821644b50f33ec926643b924e1e2802a011912e38092569cd938205d924648e88da94650ef43b948e03550ef43b80d6864926649590f2381923543cc0d623a834a3d350ef3fa80d5436c7ee71250d319186c2173a8dd037c13622680dd0a1c9c60a142b305282b1163ca621634daf36baa51432ca5a97e50b326b953d3abcd523ab4893067889127ec4ce27e503f26ba2cd211c84698750172cd903d3faca721ff4f4f1e48f4d227ca362274fc314a99993edc536a1f484f055884d246c1562464fb367c80d53eae25e2bba2513e8cdb2a48488729f88853ddca5a4054f4fa6480d53a6dbee3f64e8b34f8b8e9df4d5b29792bd316c6baa424c2f01da475305dd6e2f8c54a4834b0f1d485612c1c27a03c4aeb02fa7dd2a4c7260a28735284cb3284549fb04ba82d24fdf4a3589f51222c88a24fa14210f843a6f7493f2229bd27e584427ec488b222893e1038412705493f2229bf6107a069222c40a1068416700482b222882a7c9840a1069f31222c88aa91842210c9fa1222defa7bd843e7c0482b0fe84065aa477f2cca7750c3c56287f83c509ce12a265a2d106ad27a49f8e0a38397f65fca2a29488d3a3148c7e8de97e622f8e9a5f540d71df81aa09c830e0359146457aa1606140d703582be06a923e24f924e0c3c0d61df977648390963698a7248f830e8b988c23749b9a3378c366ab430f5dd920e05b819e2108a6a230a4be77a8e563eaa93e8f142731df80d60c0923e1ce82720c387f622d97761fe920d1fdca7217ecab23d289e20d4430f425914e22e87c222282ba00a804e011803a067a47e92a8fd20938ec21fd830e8fa86e645a427345b81a908dc96e89f41873809265035c0d620a818609c85fa4aa89fa4a6834a29ca4ce00a90f2011823527ec27203585fa06192aa06a882a27e913e43ca19e4a6863a6e68d9a3bd92a249b8a03a90a39927ece064ae45fb061924e17e8829275c99692d427320a8a9606a8d5e096827227589fa2788f7635649fb275882a09c9f7606181aa28092c9275c82a09c825a011803a1c681ae88b427320a818603592aa278834671180d64ae81aa09c8e064a642732a589e20d18d5e09c8a26a5741870618829259cd2a0928fe924dc93216c8935254ca7673648ff950a68d061c1aa35780d6011803a38388fe4a692d20b5871a92d899606148ff06a8e0203588fe5c692b923fc1aa3809f765c6916a4469cda29da70a4c2482b06a88fe035918e469882a46daa16383919123fc0d646381aa48fa26a425919626f9b9a425919622e911e3698a72467879a95da67605b9175231c73a1f5488b2a287922418a7267e48770af830d218d77648347fb1ae89f906ac1aa49580d6a81922906ac1aa49345fb29c9cd907bc9b28eca3be30b41ab49587fa00e804606a8a9a48f878a1e3886223c89e62f9883203485fa23381ee3d38a5a268911e2a781664088e6607941ef07b8de281c41ef37888ce9e5900a408894a3998c5282a81ee05a854e3059125218c78a2339382218819e78a878a9cd92461e69239218c78a00a80463d391961e68176945911d1fed256011803a1df82d61fe86fe06b833e25c96d91fed23649587fa38292651fed5521dfc0d648a466f2798831199c6fe98345fb067917d0cec206a5c430b1b3a57d0b3c21647e423705d88fd084c2d6973418706b833d035c18649582ce08d915e0b2821244380d6196923e29f802a011884229a816623081760ce830a22293124be8d9623da64a8ba433b443802a00e811223c92e20399b810c2d15e2a4971a060a35e36691a61b392860b8862e29d87e24be42cf0b38a5e26d8212035923e2338a9e402a1ae380830a0ce911a5c6a35e23190d90ceca5e26d88ce2a790128bd900e2ef900a86b91be17e833a485930a59fa6510cec02a013804600e971a8d7919e93891810c2ca5e26d88ce2a7900a86b865a0c291be17e8a761fe89660ce971a48585f7347a6510cedba246d430b196911a2a48a765c69ba10b3ca5a48f80d608490d2233a3fe402a1ae17e911e5c68e0245a421308d923e011803a0ce9a0a08483020b381aa24f82ce00a804605d884245791ca05988c2067a962395a37671942130ce89ea08d82120c291a5084c77e0ce89ea00a804605d923e21080d60618a7e2c18906))) (q (q (ReplayFast.packedGroup 6 0x48d47a76a1815a63599ae01680a2681890225f896209e82ae3e283f611284666929aa20298b722c78d6a1e99a9a88487de4114f8b05698d609e80a268189028769a9a2459366174c4161119a4a2609aa1056c0a26818376118815a493992a1749a8a8768b5a48a45d305680b60289a0601f846204390d298991366a599ae0dd924e64a9a8628f8a3a25e897e6a386a20ba8f8a16a9a8218385d219794b53e2c0a23e29a05434c0a2681815a02d84628fb99d9056c0a26818a3a286815a16c90d26959a89434c0a2681815a16c8f8b28e8a1a14b8dd5056da860289a0601f84620dd8a3e28d8906240890e25e897e66b8f8a14a852e64a815a6a39aaa0ba805202f9a4a40585aa1849a8217594561069aa291888666a6501728e8a1a3754f8b66b9a860289a06118890225e89626a2a8528768ade2d89aa26a69ab6361891635a965e106a81a6924b572dca9a1160cb823e2439b2409255037ca1a258a621028da861609a4a0289a7a10880de0e68ed23ce8b553e2c90a2418b429684b5769e8f8a66180c66a387562d54f8b07081ca074992a6359a9e3b5c07602f845ea124b572e383ea0fc845e17398d619081d609d827a49b99290e6c0a269e84226a384ea0e2838e0e68b326aa40df0289a7a6a384ea0e180de14f920d037c0de676439b24080720199a9a5a79929037c0de63589020e6808228c439b03798d60289a7a6a384ea6a883866a6839a19dc53a483439b1609a4a02f80a269e84226a384ea2c9838e3b48f3a01d923a66b839a1f7811209d87ad0e6c0a269e84226a384ea2c9838e3b58f8a1609a4a0de890a241a93a4059ab26ad8b9296940df6a880a269e84226a384ea0e189020348486575923e14e87ee5a79a99028c582692837a24289060e69ab22e48aea63580a23038b122d08b522d59aa26ad9a9a35a8675028d2be1ce8582692839a6ac8aea635842e0179a8e0e192160e28ed23ce9266028845a49f9931028c3861609a4a0e69ab22ba98d6017842e4af9a8e485838a4998ed28938f5e3ce873a242890e6a880a26a680de6ad8d6a9fc90d26a040df240a7d9028c582692839a6ac8aea635805e10b9a8e485838a3b58e4e6aa87ee219885664a9a9e0379986028927644952ab28e8a1a374527f173864209d827a49b439b3149a8e1609a4a28e8a3625d897a25892aa0e688b26eb9aa210c8dee362875a35b966e15c98750e6d2aa49f8c521609a4a28e897a2588dee0e6a81a2e39aa2362843235b966d0e6da8e3148a3a25e8dee25d8a1a25898d6017842e0e696566aa8ca63289a9e2aa883623288ce590527f1609a4a0fd845611698d66a8805e49f52ab4aa92bf6a38582692875a4af8b8e116a81a635842e57a52bf25e89626a88d8a35b976d4aacde66a5876a676527f2c9927ba798b6e48852571f787ee9519a9948fc582692a4f20729ab29e1998548dc7ee591522b6a688666aa47af35b876219546cb115a811160c58224086ca2cf8b322c99a9a6aa9aa25a7a46249f99291b2c6ca64a87ae04d858267691d70c9a1c91ebd9da49591d61759a8224285ce24385a26a3865a3b48f5e1eb9a7a1d584ea1b047af48f92561eb9a9a01c858247585d66a0890a173890e1689a8e1968ed23d7876a48d922948fc3fe49587ae6a68072661a7f66ac98d607381ca6a78c9a69e523712f923d475da8e1b2992a4958ed23ce8ec688a83fe1d6864209d91d666ba73e09e98d6493998602a83c11b2d9da49e83861b2890e172807a24092351b2c3860ff927a6a385024aa9a8216b99ae0ba875a1b252ab0ed8a3e28e8902243897a25f857a18486a64aa99ae01e92bb08e829a67652ab2438206461527b49f8581499c54648347af499992a24087ae49e98d6204a47949ed27a160527f635927b06f81d666199da44d9a791ebd26664a83fe6a787ae02092791ebda9e64a8eda3ff890249f9aa22dc8bb21f787ad49fc902918927b07698d5499ceda3ff8ed639383fe240808e4999aa2918a9fe63587de01780a603c92772c1827649bd1d666b5267240808e2dc8bb22eb87de35aa53a6ad525749583fe240926d160c3fe24085823b88eca499926f2cf8b326a69aaa5a7992a9e085026a352671608ee23b29257a788056017806a63599ae2aed23a67645836a585da0ff89021608cea3b1925690b83ce6a88abaa7880720179a9a91898d5495c3fe2408002029a9e2a7998d62cf9aa29189a99160da8e6a585da25e897e0ed86160ff8a3e28e890a24386a21689a82197857e160800e5a2524f01d8906243924704da91548fc75a1b0522b15d846e48a9aa148ec90224392370a6823948acb262dc83fea7992233b68ffe420521714184d26aa51d7240890ea4651b766f827a63d51a766e827a63b5197634827a66a5193258a7b1463cb7a9ef9183a508c6145fe4a639251771319da145bd16e45d9d121389d4545dc50e1399fe145bdd5a7fd84de821516b45a84ee13f84ca7c7516b45a9cf21309d3145ac4ce13c9cd1) (ReplayFast.packedGroup 6 0x16a462670436f132812a1228a3e28e857a0db866a1a98ad266d85b61d5848e673a7ca3bfa20a3b98f0a38e839a66a99ca2e3883a0da448f0db866a28f815e28e848a15e86a62b499b69cf85be132812a1538e6e2da8b822e499ca66a843e175848d39bc83239ac5424834ad3132848a153815e0ba948214e839e516855e428436f0db838615e85b520cc90a241a5a50dbc36e68743cf30d8c0e20c436f6b9857a132848a153815e242890625f89620dd836e0f385be6cb8b622e48b1220e8c0e0ab91a6150937520ec44ea0643cf6b9857a25e897e184836e69683ce17584ca122854e057854259c43cf175837624289062d69b2e3038b122da83ce3b8a20620ea4822b4858607e99b90dbdae6132812a9f28efe3b9836e38e9a59392ce7a6984e3b10285d62d4cb7a0f143cf10285d60f1436f04a84ca9f28f023148b5238e83ae0ea836e2e383cd0dbc37604a848a0db8902a238a3266e9b1601881fa1e08e3602783e938ecb5213295d610f843a6c7a85263b4b531138acf07598ed2aec41268d483324289060de8b920fa8b120e985c22d49a3d1e9c43e35a8bad189c06610883890f3c4ca04aa7ca8828f0a1d89b1e0e6c43e158436b1d581d642898c1016c0a2016836a0e68866642439b0578002132854e15095d610e88666c0436b000839e056c4ca483405b00084ca0288b361e0812a0dd890225f8962160815a0fd84520e7839a016820624582ae4e2827a465990e6318b7a9f2820a3bf861e3b983c5016c45200084ca04a805a301a7ca3c181d663098d2169836a33298e1016c39e114800228f8a3a25e897e6739b2e69ca27a16986a66b8866a016439b6399b062c59a51056c376160800213280a22cd878204a8b4e0db890a241839a0f399b66c180921698c069f283b20569ad10f3c0a2000839a0f381d6174c00228f8a3a63098ee16986a6638866a57943cf0dd8b4e242890610e840a63098d20248b8e31083b10e6ccde245896225f82060ab890216f839a0ba874251a932e0f381d663943cf240843a46d840a18998d217c94b90e6c96225f82ae2409ae663b91a610e9365087c91624082ea52940a30288c4aa14415b3328efe40a8b6a31040a33379015000c0a268187a6000405b1759695000ca3a2868dd220c80a26818fb614d80026a3815a69e897a25f9a861d5805a16a9a82087a8521139aa269286121758d0a35b97cd087d9ae0289a0601685aa6a081fa28e8a3e1a9800220c85366a3815a69e9a861d5967a240969e6a6806e3ed83f625f896263582ae09e93d21ad8d0a08793f639a8d6e9299aa21149a49016da8e0569a7a6a1875620c89025a79a9a0289a063ed853600099ae25f89626ad805a2458b364fb839a0ab40030289a0628e8a1a9ff80010e6c3f620c80a26818376493a85211399866a89a4a35a8b569e28ced016da8620c8a3a2408a1a0169a9a5a78dd5016dab628e8a1a37580a2681883209e98d609d8536a14a48a6a887dea15400366b9a822ae80020fd9a861ce88320289a060dd827a635924e113846a6619a4a6a885d62d58eea3ce8d6e19140032ae83f60e699ae6a081fa6a1873a0169a4a17586423cb8f3288a8cea39b8586a718ace00083cd016caba0fd839a6a099ae6a1815a69e80a2681844e11498d66a8805aa718e3a3cf87ad0e6caba0289a060e799ae6a38a3a28f86a66a09a8620c897e258920e1ad8e4a1759a4a113845263582ae6a885d209e839a4f54e4b0289a060e783f66a1873a6a3815a69e905233a8f2e191a17635b827a6a8a8526354abb0289a0620c8a3a2868fb6374483339288320569a7a6a18f8a2ae840aa049a492aec8322408f8a9189a9a6a18e4a64a9a8e0289a0625e897e2ae99ae0ba946a2459ab616a90466a04abb0289a0620c807e2ae50474769a4a184a7f93e2c0a2681883201f890224392ba0569a7a6a19aa210f8e4a64a9a8e25e896266b82ea3628d6e51c4e4b20c815a69e9a8e64a84f60289a0625e89620e7844e11a9a866a88e4a66b82ea3e285aa6ad8d8635a94893e2da4a6a1897a25f9a8218485d651f4e4b6a89a4a6a180a2681897a25f896216c85a66ad8d866a0861235a85d65ab4b070e7920d20cd92a635815a0759a791e9ca3a16c8a1a37345d324089762588e7a20c415b0289a06174852e28e8a1a3759a8605698d60289a06174852a64a9a8e12f897e25885b266b82ae0ba827a4c784161119a4a6a89bae06f9985174c15a63580a2681897e25887a616c99ae2c1a7ea6a3992a0ba9a860ab827a17493192c1c15a63580a268187a616c99ae01683f611284666929a866a880a62dc8f8a6a687ee2c18e4a88a83ce17585aa6a04f8b02980a268185b266b805a240a2121f785aa2c1917e6a047a705680a268189026ad87a63e283f611284666929a866a88b1e35a8e7a6a88b7263580a60289a066a687ee2ed903688a83ce17585a66a04f8b0289a060249ab6635897625e896287683b26a69a862d39aa2361883235a8446)) (q (ReplayFast.packedGroup 6 0x113837278d91a63af93b5123cb060ebc062028836a01680020eb95d6148a8290ebc4be13d83aa2d683b201f8acd082c36a018805a000897625e820a0eb84be0ea8b5a0f383b24078b9d0ebc05a00080a208295d614892a9082c39e082920e0eac4f613f9b250dcd9b66b982ea13d9479082c39e0da8062016800225d897a25f89620f38b9e932844e0ab820a0ea9ae5082c54e240820a13d8d6e6c7420b357837259e820a1de437318e93924de436b286836a28e8dd10dac0a201680020f385222f28c9e575a1da13d9b162169b19028c05a000837202883ae0da83fa1029a15028c36a0fe840a685836a1029b0202888666bc43730da840a13f9b0212f836a10383fa10283f6685a732639436b0da837213d9a590dcc3722408e7a0da848e69b8866698448f0dc805a00083af148920d0dcc36a67f8422694415b0df890a24181590dac3720eb8b8e123836a68d448f108842a6be43af0dc83f6a0683ae632843a68543af1088426639437301680020eb83ce0fd837e0dca9a6123990a028886663e448f241890e01fa7b90dcc3f610e84426bea8b20dc43cf0df890a2418c1a2d68b110ebcb8e0eb843a1109af90ebcb8e0eb990210f98e50ebc05a000807e241890e0df80be014814a2e381c2667843e662415b306a3f9018c15a01899b5056c0626b983ae0ba875e056805a000837e1538efa057a7a21528582018839a12f865a128848e17486be0f38f59174c3fa2ae448f12399fe0e28ed23d7875e1af44a32e48832172448f0fda78667f842a69943cf870a78268543af01883710eac4f648343871048b550dcc1c2662415b01680020df8c2612880626be99b624289066b984f60ba947a0e783ae2c48b92694841251440630168002309837e25e897e05683860ea84be13d84fe3be84a21239d7212c868600b812666e9b266649b1e6b583ce018843e0dc81fa696861202a8b56175921ea32448f016800205683aa12f8a3e28e848e16a869e75c44a324289062e08b4e2c4448f25e897e01680020ea84be13d848e0ed861615389621d88d826cd9b0e1db8d6617697cd123c5be6969d721628e290eac15a0168002309837e24289060ea8b922c483a60eb8b62663a32675c43ab056805a0008c260df890a24183aa2c483a60eb8b4e17495d50eac6762e0815a48385d201680020df890624385220e783aa128805212380b6514874207598c11d0c9020ba9b262198ad119dcb82174815a01680029e89d720e7848f1238676189c1c266445d3102843e699415b0168002309837e153815e17484be172854a05688322da8b9211d882a1d085b60168002196858a1a187a61899a1e66999fe68982ea17694551e9cec63b4a22a3d78836a6c9b0e1e999bd20dda5a66a87a71d582ea1af4743153805a000837e30985ca05685d2057854a20c8b9220a847612f890e9e8918617387420709992667875642a474368799a619dc2ea51445d30168002309837e15385b61729d721628e2a0568676087c4ee13d9a1d056c90a241a5ad016c15e087805a122854e174815919dc47620a95d5174cc8a150439b0198062669436f240897625883990dac43e685421f0878382016836a0db8582671890225d896221699c20e6ca321ea808220d436f05784ca122854e39a436b132848a153815e39a821e0e0805a132848a25e896216081de6c69b4e0ba867616a9af63619b5210f8d6a522839e51c421f0db821e0779ad9087c05a132848a153815e3228e69028c90239e405b028836e132812a0169ae26b59a4e9f2a20a3c29ad21d5840a158405b1d080a224085aa0da805a08799b5016c0a21d0836a056839e01699ce69c82ea1029451016c0a21d0836a1d585aa132812a12289029f2a20a3c2839a1749a76699805a39245d313280a21d0836a1d5812a9f2a20a3c2839a3bf8ee605683aa0e7848a242890e2de840aa4b83c69eb85ce077809e168865a42899ca174a84a671436b16a84ca04a848a2409a5a6cb9b366b9840a0da8b166c798ee016a4626c54743132848a19dc54e0578675028c36e0289ad61d087a6132812a6cb9ae6687a7ca87d86251e9c5aa6cd4743028848a24087421e99b1e0168ad339e9b151e9ccde1724743132812a0dacb1e6cb9ae69f2a56e0da46632db8b1e1e9436b2db87a5028c36e028875666d9ad20ba8756132848a153815e240836a16a821f39e9b0a0879af10dac53a51e40a30db84ca04a836a2e380a267399ca9f2a20a3c2839a66d40a3132812a1d090a219686629f280a28829ade3c2839a6b44663242890e2b4436b0db836a198865a4284ad36b8a7e66d046630ba84ca122854e05780a207598e251e883a14e40a31d084ca04a890a24385a217c9aee6d0a7ca3bfa20a8708f0a189839a68981d66cf85aa63d80a26d2436b0db890a24399b22b485a20da85f219899bd2b4c36e66c858a0fc80c6123c1c265d436b04a84ca673a7ca8828f0a3bfa1c20db99b2122890266d86260e699a667285aa674836a) (ReplayFast.packedGroup 6 0x5e8a4da3ac9c4e4ea920e5d1978a061924223aa5fe45b494739881e5221e1925e242830a390961598282563866660742830a385660a09565199c19e378a47e58f8fd296e8ec293d428329c8a6a0a0aa3e36486b699d920d17aca820d2884217a8f66379894517ac8c222145670af82ca563428f52985660a39416a859216199828e5058566a85941a485428f159aa1636981665e688daa739022399932e0b586fe1a7857a39aa5ba983a9ce404a2f617a8e020a345eba7390128bd900a3c998aa5fd862e34aa64e38f824a43285ea57180d2986966139ac6fe8e0a5ba06281e6038963e598a28639a532f5e68566a8583564cf96e93bac51605f45671598eea541932e597a61252e90ca94f94693bac5665e6968a4f68eea342a61293497b643296153bad68a56385665e693da4a7963a564983e5ed86f62368ee95a2d79a1598166236967f3429afe7a58d7e483817e32796731ad9d99597d41a159563b34290e694855933428d7e6bf968645d8c9e3d38e5d46fca1e2908dcd159d4a65d3979a58e93ae29a88daa7391be404920e3fba2f69948c4a337856656496560a3559338097f69618e3e5649b39159c8da5c681820d586ce1598eea54a90ca55f565715c96470e7869a14f813e05d801a01d8d0158ed79a8d796e90cdc18a0a28335578c7061db55d70bba3d607c55c76218e02622428f5fc828e59755932e8a96659853ab0b293a9553ce065e8553f9c9920d06ac1aa5f15217485941d522c10211c548738295c5520c8b2035545b5208e0a516548361b8e0261c547f0d5877151ec97e88b4cdb8bc8a1e288a5967148cda2c4545b61c8e0e62a545705882ed506c3564cf49d7275a129200c8ca20053a70b58a967104a0f5d1920d0d1c3468a38a0d390ce424d8520748193a67d8850e73b53a7141850a76752077749f7e140a0ed180c84e1a345ff17f8602481493788689353efca5a05a88da3ef4037009803627b89e6044453b962853a57553931019fad4e2dc8e79984e679353837148ac54dedc528c652df4b7a5694ddd3763838e0a5eb53775ea8e065e94907241a0165bb84d67d3536f58e96354b7ce0e38196694b6e2d67ad46d71b592de13492d94b7d2de7d753676fe84d26f8531f7219b6a09e9d414c5cda61a9530b2bd83f14bedff275584de82052f381e9d4e1379fe93e1cd623e152ef13284f680a52e31379fee2169fe94b7c6d61319f2d4b6e026130a07d4b5c6b658652c31e3879222880d54afd20e1c2c70a4af92c213184fa7c752c37cd84e27c152bf1c2a55a1419e01449d12648344ff13f92be75084fa76152bf14384f681b44ff8189d7613fa0bd127c13e1278c2b30a8dd14aee89a56095921bb95cd4aac2caa53527f369a97949dc13e12d526f22892673be891a2294f173c583b10c2c24640f8fd61dba1ae0c25257298914d493ce02566523fa2a93d548ecc76a1052379e3a67548ad06aa5e8dd1487ccba2e08cc133eca763678cfa37352173809419476e68a4cd51b75718e0257051a7009804a08ea73d465e7aa55a517f18fa39d45dcd0a77351738f6917276a84ca80d517313d84c674e516f290a5963a3512745b912645c84ca45d5173449a02e13d9d31449c4fa13f84ce74750d34dc8e024db50ab240a139428c9ee3af9c52a63a405414c5566e74bd345a8bd1411d1de35f494329d8941394c2620ab896e1834bd32f490461428e51411dcd61369d1140acb862fd417300f802205c5017a438fbb856a3853e2ce0252a4f5f38094cd3cfce025124f3315381e207295dd3cbcf2e45c9e813cbcf2e7b083fe79e4f2f101841a79c4f0308da33d1f8c63e1f84eeb09189ba3564ea702d81b206b82d28c4a00d39bd07ea064e6b380965d392d5e257986ee580406301895e1390c79a4d9425f097a981336c59a3364d873a6a581316c1627c44be30938d5920de2a220d4bd345a9f367fd84d67564b570598ea63eea4a23f64ad35b387652b3cf7e3164abb55395861b4959528cc4b2246a3e60b78a4d243ea168f949075bb84e61429f0d20dc9e634ea36d20ccbd235f47a7859a3351d5c0b622686bd1d0c5da175a05d1afc14a06b46772c9843684546275afa16226889ae50845d333790c1087c21e6f545831e380d64548c7e22c44a3297908d123c0aa7a643cf2e38611087c21e7f043af14e839b962920d0dcc53e1c2920d0dadbfa107a081087c4367bf420b27ba31d028c97a25f860d018d6021bd9519016c20a087854e0578be20188a3a25e8dee028820a0e6821e0da838a3b18cea01680020dc873a1d7875266e9b0e67b8626866832619686861cca9fa6b54373082839a028821e0da8e420e2436b087820a483836a66980a201680021539a1e0ba81c265f94520dc814a12699390dcda1e6858756526436b153820a087836a0dc43ab1d8945d0dcc15e2f8436b08299a6028805a0009a1e0ba94522f28159087c21e082c062016800225d897a258836a08283ae0e7848e13d83aa0f38b9e)))) (q (q (q (ReplayFast.packedGroup 6 0x221cc4a15388860e790938a0a636684813e05d8aee00683f252250271c6a92a3eed4a644aa4352aed63a5e94a034098c39050c626096963a48386ba5e9aa4e21a81420b2816a23699e1050d63a22f89a21ae86261ce8a665efa6fe2368a9e40699e2403861a2829c4e3eba76a0bb8142081879a943982522fd37e5d5488715795fd21ac55a5a3475308b9e2d189d63a21a9112445875235486263668a725a1a32e972486b26b8752189963a1ce8a6621a8a0229ca37222186ce22fa6ee565a36a56b48bf58e86b222f9595280e3ea1d448bf92c975521ae1ea1d4c62658e87524459112376475318988be280963a21a8aba1d4a6ee46a4a03189963a5ce861e89aa39922fc62658e88be28097be42589c25f74a03092861e3ee49d708589ae092861e47eaa5a3a0aa5660948bf0a386251d4d63a1ac97be1878a01189d63a4ed89d61d4963a244862622f909146ad58679a9595424d63a1609092561a51e482509358ea24a187a39a46a8cdea828ac5275d63a1ce89d6424928a50893e20b286b23f7c8da3f75093354871e37c8a4a0d890914a2c2161ce89d658e8912189954e4ac963a1ce8752275954e15389121898a664a286ce4ab97be0b286b2247901a2168ad14abc24a3eeea5a5d5475358e93b64ab963a24486261d488bf354a3ea22fa2aa1b3920a565a2b63a48fba56e48bf610a4b257247534ab963a50287522ae920a561861e22f47534ab963a16087521b3920a46a9586187a39a337a5fe2b1a0663e847531ce835a4f68751502d40a5fe52af58e92ae4ed54bb994920d4abd63a244862608594ba1c6871e55392ae4acc61e99997bd4abd63a553973a22fd63a09288bea96a2fa8ad8c7e4ab92b222da60552ee1ea52e928a1d687621d3a0754a2d63a5538d9a90d8c7e03588be4a2a60122fd63a092aa5a8be88be60c554f610aa665fe54bb36c82d64cb953231f80d6529cdb2980546b09b9bb5502e24a57253db1d8874e7ac47537aa87527af53cb354a6460cf53af299a39687890b14e9c0b61af537f1b497394d3cd521c799514cfde3a7b489167b9532f1c6a1494c0ca1e30c52ff92d871a265a22d1aac71a0b586a917ac8c217a52f701da9f605d52bf2c8848d4aae0be490e0b2215a0b5485cc6aa2451b70df83760b99d0e2f4519f4679eb914fc53e4af519f1d89ead466c6b21ae9e964df502340893c9160c7921604bc335f8bc22f5a18a8b6a49944acc7e035502318693693f4c382009804a0dd85c308e85c13f3e4ae31f80d636c8d3a342a3de97f8a26a248fa13d9dd660dc4e57186876527dde9248349675e793ae281896627d4cf389fa34e1298dad259ca06259954e8648212559978a29c90968d0977a25ba2aa89f86ce314a6563ae8fce8ec49675e7896628182123958cf2275c3622754cf32818966395821233c4e570a3954d259d79e4eb8a06553974e25989f73839799259e1925e28a7e87a90965cc977a0928d2a0398e569938966232a4963a081c227d9c4e0be4a070849765259ca7e271a64e23287c239fa3be281896539ad2aa2359129395c6b218ea64e1b4a3cd0caca720caa8e933cce0651698a50bec2ca1ac82f923fc71a23f48931ae920d221c352933428f3698a724e941ab06a97ed0a0c3fa7d7421352982120a09f76221919a467a5060a3488708482820afaa16221828e2248eb2713969a08189b327b8d0a6bfa4169cf90e68e38c9e4b048935e8a5825cc428f0a0828ea8596e9221c28e0a0aa161bea60e5ba469b0e7869a1ffe6da14f428308482821ddc3420a287710ccc342a6b42835d3821287981660a095be236833259f91b50ccd19e46682120cca18657043338d7957e084a1e656f88da467919a29a89b634a8a9e40390127138fee4aa920e312856e2b18cde97f8cfe595a29e54a8cb218aa40d0a0c21229a87760a087369c9920e4ea8e9686b83310a0c28267596e91ddc212159a35e060828e1b3877627ba9aa94891ea6a98cf20358c5286288924bd477729a88da7cf973293e824e3aca4aa3569c4e26d89b24aa92fe4c09896621920e15ba6a10cce4fa5cc428f0848283879979909ad81e07b982d084d4a64eb828e0a087fe0b586fe0d282120cca4ee25c826a2ad88ea05987769a99e0a15c963e6d747ff0a38282a858da629c90965dd920e374817e05b87fe15c8ca63238ca258f811e8579b8a6e1a4521da9b726de8de635b98a91ffd0962218da629c8dd230f8dce5dd920e2a287fe23a8f4a3d3896228ca58a0dd85aa4c58a4638fe596a1049571998d01221c0e65de47ff5598de25e24667006a36117ac16629a884292f89550cdce5607942835d393ae0b2828e0a0816629c834a9338a6a5de828e29c834a1ffa19e5e88d965e2834a17a8e560cda4590a0c28e1599096059828244091064f6934e4ff88d6199940a23a8e3d0a0d74e0a081660a39096221919a46795b656a88ea2358e3f38f9746312856e45b873e3304e3f483817e59c48870a382822218a6a) (ReplayFast.packedGroup 6 0x598264ba92e609043470858345050c7d68d48016050867e1f5942a26b909619e467f1f5a3521f580165dd920e05a93b61f5977622482160bb8e9e87ca26a40f467b0058142299984a50aa36a624424385586da36582ca1ac8e923a58f4619f8c0a430867a3328e9e87c90a629989ae2478b362a08ce22b6907234b8cea37aa9ee2dd82423aa4f6b3698dd23299d461d89d7539fcc4a5d1856a9e34a7f29fa54d289ca268bf4e3f239884638f4e5744585b91b9c6e655b4d330af82ca56547d700581424dd455300581425eb40171f5873a15480152aec162751461b453a1660be455327b8ebe3429e96905a53e34c40171f599d6395861a1ce801694f9e9690582e62f98aba39f855238297ba0e497d939fce0a5824017005861a3829569395ccda1f5461b05080161f58cda27b873a3429e96905a53e45da4022f995761868d338578a7223a8c9e32aa30a03591b64de461b1cea53e7a582e61aea40218682bea438e96713a1ae4038c4e5ff954a5f8461b1cea53e7a582e61aea40257395b2562952e18685522349019336cda6342a422905a3de2f590e62b18a2630f8c9ea2492c28bc4b573278caa3054ad33138f6a39547d7005873a1f5835a1ce9e9694f82e647986ba46748df3429e96162a5fe5b5417308590c5005c14205c80150d1c1660d14787058874305f9d4105cc9ee3afa3521ce9e96908a416900a53e2d5a9760b98d362f986ba05887260f9857605c87421b886da5c8474305f9d4905cc73a15d8726a5d8a661e188de3368ad27e79d4a1d081721684cdb1b49759237d7c25f882ca23799e12b4ca662b4901a0b288de60a478759a97fe61186d21868785315c50a72c4b579058d0a36982d64398ac6a248c9e4b0a50527fc56a48347a715786251e8c55e57e42cf497805306180510b0c55a5a4401705082c2005aa068c3a15e23a80d622d89de29c90962998d0a7a5919a94f920ea5d93ba0b393d64f093620b286da1868acd0b3ca661e68b563de82ce4ef935a0e4c0ea39a42cf1b88e56437a319005c2c28c381420b3821685788b64259e9694f8892483801605ba9760e495d603896050b3e30e08590960b38e9e7a588690b3c2160b347870b28ad1189c8d603a96dd0d1c7a60bb42cf8bda1f20b3a3365f842c70858a660b1816e0bb8e9e8bda1f20b3912a42c42c75ac83465bd42c305082c21898e0a0b193b1189c2c64f994260b286b23428626350a37a50188d27a599e205b9395189c6b20b28a664f386d20bdde9693493964dc91aa05b87850b1c2c638282c60bd826e18986b21ae9e965b2462735089ae0858a66244873a3429e96900a4d25a1a37a25a82e645da5e635f8bd618982ca3a4891e71398da4038b122a788b6924a556405987d189e55660a42f777b89ae29986ba0bd82caa99891e1e5879a40597e218997e90bdc21644697c10b1c2c60bd8d420858a661ce8d0a7a5a4d28dea12e0b994563a7a1f205ba33660896420b286da18c87871548ad1189cbe627997490bdc73a3429e96934a12e0b982f65ee960a1b68e9218c85523df42f70b3aa661b8a2f63dc96190b1d8460b286b2a9990c25ff8cde35086250b0c14233682c2382910a44389121ce8d0a7a5a4d24e3a5fe2b1936a1ae8c3e154a2f28de94029ca879a15da0790b0c14246b8cd9005c9ae0858a8229988f647b824a0b3861e34c86e20d193ae39f8e823398f8e1e08b361e88f264299c4e179a99e9b482f627f8cca02c8b7e0b182c237a80163fc8c561e151af0b58da61ce8d0a7a58e269348ac697fa8920b98c3e38286ba085816e0bb8e9e8bda1f20b3a3364a19db25f64f733dc8e55446c24a0b3861e4eba2fa3a0885a9be4cdb0b58da6244873a3429e96389a4d297f8ac6a2482e630f86ba336911a8bc816e8dea72a9fb817e7654cdb1ce9e96342a4d20b986ba2b18c3e30da5fe8f78a6608589ae46b91c62a788b605b8b460bb8e9e8bd82ce4a48cda5fa51c708586ba4039c4e51551af4c497fe8bc83468de988d189e37a934862546ac61e186937144bcf96184512b1e697e1431d20a1d182be29982f63a7a2f626b90c61d3a3f533dcda633d51178f885b53e5c99a41faa0121ac892515920d189d846509988e3e5966906dcd322a0a58209381b50b3c9ae0b34347092861e8c14143189873a0508262354a5e621a89e268083465a196fe44b8ef73668dee29ca5ca322a32921ac1421899c1a58e8d9a3bd886a0af97561ac8fde5e9486b58e8142354862689f9686098a5e646ba5fe8a74143050886aa83889121ac1423668a7237486262788f4a58eaa0e483886a058817e3299d45269c9a6a44414358e873a050911633c87223668582494a60133cc8863668582a318c4a97f8a1e485a29e33c4e571548e55445d20e05086ba1ce816e0d79eed2aec2be31388bf4718eb1221ccfe8244143189963a0508aba409888642488be1ac975522fd63a22f91121ce97be9da88da1869019424cc4a0e7856a42451130b28fdd)) (q (ReplayFast.packedGroup 6 0x188827e1ac975909fc73a1caa0ad090c27e27882423d2427f1ce81aa0c083523698a728cf8ab2374896e5dda8ae09f82c2180427f1ce81aa0c083528cf896e3698a723748ab207a80962599776a2b82c506ac1f209f828e3668a722a281aa8d482e22788f4a1898d5209896869798ef5189c1aa8d4873aa3a8d4e2788d9a29c8a8a0b88f4a1c88df631b8c8a186cc923268dc6a31a84248491b50bbc55a2b341ab07a8096259873a0bb86b20b281aa86480d63668a7287aa8d21fd8c7631b8c8a3718cde43090d6a1041ab0b286b2864909607a80962598a6629c8016a31920e15681624ea8e9e3a8a1f239881aa2b3862218e8d6649593c106ac6d25ca972e06a93990bbc73a1868a720bba8c6224461b86480d6354a1ea1fd918a5a18ef50bbcd9a29c8016a31920e15681620bb861a1d986ce8aa8df625b8f4a3268741186c622a5f42ef07a80962598f6e713886a085939d09fc6260bb909607a809625980164ee821618e886a3a7a2f609f80e65e142ef0a381ea0258966425a6523378016186821618ea0a240f82ca3f98ce60bb461b0598a664f9861a501428f0a3977620d428f0a3a352189858245e8dd9189e35255c428f5dd828e180c8923698a721ce8e2637483521fd8ca67ab428f5dd920e29c873a189828e0d487f6a4c9c463c089622a2a19232686027a4462718997760b1c89248381ea425a72a05f816e0b1a7ee7654837156920d1f5c71a3ee462707a809625981ea8d495650bbc6264f941eb24e89ca29b873a8d2aa32a388aaa22d87d6347a12624da93624ca30a891a6528f98c462d28d1605f920e224916a2f48a4a05a857608182ee3a88e6209b89ca2408a8a57581ea034818a45985fe0cf47d72728a6e2aa88b6a3880161f5862218e93c63478166994889288847d72728a6e8d280163478932891a6522d2817e483816e7638d6276047a72de8c611e4d2c27f4478f36992151aacdb21aa467701786751d7c2125384727023a3a51b9c8e621146e328a889d1b7ce0e005409735780951a0cc7631b8c7e0358b1119fe52231b8c76a6a80d6714467b3418681126c14a1264633105a4a5051ca46051462799b9829159c88246341f3381801506ac0e623281f1005c096005979e06a85f622441ab06a89ca29c8aaa22da8e202597920598d1e88841ab02580165e7893a06a455f0b58db21c69532254a5c50e4cdb21c695323ee43473148cb906ac09606a93750b9e12625941ab0058096a988965050ea0a3298fb1048c78e1e49481025c016025812284788c62778a8a050955a61999968fc95463af8bd606a82e62248e8e5d142e70af8fdaa8f8ea2398a15e23a964e1e9987906ac14255189de556816629a952a56a855e1898e5a71382faa81958d050c1425598d0a06a82be361aa3e52397e5050cd0a06a814255941ab9948891050c852a8f97f686497e5048c09604889d290081aa0508a5e9cd878a6f682061ce9e9694f83920b986ba7048e0a19e41ab0509bc65c48e0a46c414324e81aa1ce835a887a1260e48142a26872a7af41ab9cd878a46891cd048c016025873a3429e9694f82e606a8d4290099d68de88de3f4899e1598a6aa498e96713a1ae40383460488a9e382a761048d5be505812260e4347342a9aa0358bc106ac73a7a5a53e0b983460e494860afa9263a5a1ae31381a90e4cd3a3f3a8e90d1c6ba56f97ee59686de2b442f71b79f9109acd1209a4143050902109ae3ae18c40970058096847a3520598a728d2a15e3429e9694fa97605f963e0479b6a32a8d7d025c016025826a38282f624e983a24ea4162fa8be67a5965a620970aa5d83910bde09a0bd979aa66928247342f71ce83628268dde17386e20bd83461ac87267b3434729d89d234292a68c642f71b8983a50582ca1ac861e7a5a53e5c2a97629a8acd09ac09600585523829799025c0160d1826a24e80966f1a7361e282f5025dbc6025984509ac26a629983e29a81660be9c4e403908e907988909ae4265e68a5e059826a0be9c4e403908ea7393fe441910220d426b4a8826918ccd1218c434700585520d1463308c8fca4118f210d1d55262995520d18cda507434729a95520d1455325485510bddbda0818d062748a5e90086320b286b28b28e9e8bd867a1b482f626e91f919ecd0629d89d24a3a31918ccd0629d89d24ada3190d1d3068718e26342a53e5fda5fe2b1966230f83468bca37a622409729a9bda081a2ca7138f6e3a7a2f63a58f261aca7360258d06274942690097fe47e86d2187894e1d9827e1038bf259a455336982d6a248a9629d82d62409bda9cd809634189d233da1469588c12a47a2f22f38b110d1c8d203b426ba6aa522314929e20d8269050c61e18c9609005c1421f580161ce87f622d88ea0d18d3215486e6059867a9e6a1b25e4875ea8f467b005814255b43471f5873a05087f6090ca725dd8892483817e05a8f69050c7d619f81428d480161f590964ed801608589d609080e60d1875a9274243) (ReplayFast.packedGroup 5 0x4688e06573a5fe36685d117cc6de0a38e2687a824209d81aa0058096381a6526118cde34786b20b290c225945d31a0a8d10a3c01638382420a381f20b286b209d81aa02585f25ff8c4aa28a652174896517cc2420a38276025aa660f5c5f6259428f090801618e827606a80963838e060f58d9a88e896605ca652337a39a5ee828e56043d70058e06383824218e827606a809661197fe99495563378a768e689650e4c3627a142431b7801638182410b0ccf2483424309082c21ac81aa5d442c30f5824206a85f20b0a8be35482be06aa27e0e48e9a21d42c30b0824206a873a0d791961cb9ecd17cc2c206a873a0d787223e69ecd0f5c1aa0b095690e4c19ea3c424309086ba0b081aa5ea8cf235e42430b081aa1ce835e0909eba0e482626ed97a90e4c01618881aa5cd42c30058e060b0427f0e78c4a15a854a8a0813e0e7827e17c83d618285b50cedbfa06f9e050b0c6de0b042d30b4833d0cacc0602982e32de83caa508c5d0b1c6d25d442c30b182e2090833a0caa1ea0b042fb35aa0810bbe71e76742c305b825a0bb86ba06a801618897ba0b2893a5fb8a6a26a82fa3a78d6687ca1baa3f82060b042ef24e86ba06a97365d4979a1b482ca29982ed0cac242096832a1c7934e50ca7864f2433b0b1871a51a8db20b58dfe1ce81aa23f82e215684be09080160ce8392058860275086225cd460330b813687484710e4c71a36c946a12f8df225b873a06a88fe096875291d80160e486220a343931c68db237c8d460b5953212f932ea6d8c8e1a083a6241433b51a832b06a801618d84be1ce857615687850b8c6de0b8427f0e7827e9c342e30b8a1ea0b142e30b8824206a9736005862248381aa4248a6a5d487a21ac82ca5b842f7a108ac50b8c2d60e482c706a97a90b0e50e5f6428f5ff92821f5427f522a005090c1aa0058e0e4ec41ab0058e0606a41eb23a87f506ac24209f81ea06a83021ce87f629c8a8a36682e2a348d523668a721cea8ae31d8c6e18641eb09081aa0c081ea005873a0a386b2224983e312909626a8ac61fd982a33788b623a81661e6a57660d428f09f824206a82be0c081ea005873a42587f622d88ea3f6aa3e3a58e9e626983661f980a86b8f9e26aa4b21e689a695f9412081895a278a45e438427f09081aa0af830207a873a09f87f622d828e483889215687fa0b090960caa8ea23a89e226597b25f997d239a833a26942c300586220bd428fa83827f5cf81aa0c082429668016))) (q (ReplayFast.packedGroup 3 0x6adf46142a0bd05cdf6a76984d680c4097352859e4e140171b782420b182460af828e00581f23668d524838df21b388be95f401702581aa09082761ce82c60c0835a005863a3e687227af4097090827602582c605c82e50b1c2c600581aa38395690b1c1aa02582c687a93750b1c28e483801638381aa0f5975207c97360b282c6a498e963a78f268bd8d9a0908016271863a09d809634a824a93891fa1798966081857a29da6f23478e46250a30a1e287b200992d90f5c28e06a8096a93937507cc1aa07c97a90a3c6de0908276025828e05c83d50a3c28e5a185f206a8016) (ReplayFast.packedGroup 0 0x7cdd76))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(2,5378642594998538279),(5,33309),(13,33477183113),(20,11152187264132),(22,28358763021),(24,8949360045358632),(37,32664022687),(40,28369841842),(53,105667),(55,31868692145),(72,62490254),(80,34287739554),(81,16383202899599),(86,16317849118379),(92,4293419477325346861),(97,195),(106,8314789874915853),(109,2290930479854796317),(122,30253351070),(123,14789418569),(124,8314800613388333),(130,33484271257),(132,55673428),(135,4185192348230111782),(141,66968793),(151,27017947271),(154,65383065),(156,17555459489951),(159,1792781375916424639122),(160,3752770632618889767),(161,19257708261908),(162,50691743),(172,13148413566601),(173,16999530722462),(176,34274622508),(179,8946882111408254),(180,13078080593035),(184,4440872982695430),(187,15961740834828),(189,16249263850658),(190,4185541234463371824),(193,8737984887318),(194,3482979344693606937),(195,1839724165220814887),(196,16240656586797),(197,9856649445257750),(202,4440864526978569),(203,11016497345166),(204,25952075417),(205,28323165509640),(206,6202225922695181),(209,31729999983),(218,4185542257601958439),(219,16317709918405),(220,16241463478332),(225,20217631886863),(228,7894515807451174),(230,12117758003340),(234,6766951976423452),(235,23666968716),(243,8671398224290966),(251,16240926607500),(291,4229353627995663),(294,13286526230153),(295,15143294555789),(296,47270105629),(319,16241455558701),(334,6204154390321192),(335,31721608356),(340,33476146847),(343,34281453215),(345,3912760448536079),(352,66946718),(355,7985440267849),(368,4402984577314923652),(378,14516239901),(382,15491464790174),(383,2051487105161052909223),(384,6204291964018317),(396,13690644608068105),(408,12674429056479793),(409,72327),(411,8776878598490248),(413,20080191621641),(414,17141807285410),(415,34290920098),(416,17556010027170),(419,4006951489216804523),(422,8316798339732100),(426,17548612031647),(431,27693751942),(434,31319215753),(437,7330466882428973),(440,62756495),(441,61710025),(448,1533409366351560217),(450,16241463478317),(457,31327619725),(469,16452051345033),(471,28476211228),(477,50675353),(479,10281332988987913),(483,61961891),(484,4294759441364491396),(489,25166254480423),(491,10984747300048920),(501,34274624671),(504,2182737157393496601),(509,30253613214),(511,8315629703600772),(512,8325679037977),(513,7985440264712),(522,15966584522793),(524,4494186877221950114),(526,30913940105),(531,54105771),(536,59078188),(539,14959691086465036),(541,19662099986958),(545,66971323),(546,15966584508457),(568,32002907849),(574,51190404),(579,17554924198059),(582,53303467),(591,8600951751733284),(592,32805062804),(593,29216518707208),(597,6415673073932936),(601,17070924277789),(617,5850961032212),(620,65352340),(624,5850968898073),(627,88077),(637,23667496096),(638,20493046666767),(639,46486060),(640,27021411928108),(641,55617600),(643,65651244),(644,2697482933075846384132),(645,16042700419222),(649,125083),(652,4511848055746156715),(661,26887663625),(671,14539541818416666),(676,34141467830),(686,6202078280047133),(690,49156775502),(698,32124522121),(705,44386860),(707,20899189512232),(709,2001149307240846345),(718,16240655538221),(724,20218438504487),(725,31327602828),(760,1750498386057641501),(773,31721605260),(778,8318655107520138),(779,23123008137),(789,5639134906440229),(790,9575656576012829),(793,31725287090),(794,120987),(822,65369753),(830,124629),(832,6415673073930374),(844,8738527338576411),(854,1750498386051349014),(875,17555203658922),(888,10611341832),(907,54075021),(910,10351840919839271),(911,8634423258219682),(912,3826100923719241752),(914,8949636804935208),(916,6697630292060296),(917,11974940612931669),(923,4006810747158736009),(927,15486892200612),(930,33480855193),(937,7261269054791305),(939,34273581227),(943,65392344),(949,16039733435017),(954,46487181),(960,34288026272),(965,8248834239844517),(971,15965241819177),(972,14312746803721),(975,8736599026449436),(979,54625950),(983,7894098247971868),(985,8319617181239356),(989,7434744924172),(993,8054290549269),(994,30098125340),(997,4439367835573112470),(1000,4602343773656676002),(1002,11842745355919),(1004,66953411),(1005,31853726349),(1007,3806587919555086),(1008,31319214733),(1015,6677213493786),(1018,59088544),(1033,66942623),(1034,1173300048544921586585750),(1035,27022487767097),(1042,52238241289),(1044,6203462869340680),(1048,13689750181400079),(1060,12806295736985),(1063,28506622492),(1064,17142607594649),(1066,17209721459866),(1074,13033558553),(1076,4584394510985089048),(1078,2180467588098120782405),(1082,2254039801739206746124),(1083,14592593963652),(1084,4457805617201508002),(1087,4295741645883209773),(1092,6677213509149),(1095,8812474077639838),(1097,16241464005772),(1099,2272956331815449743510),(1101,25682068111),(1103,16384952213190),(1108,51199119),(1109,2003299476452690441),(1115,8846973406643362),(1116,8597104271353901),(1117,127719),(1119,2183829453475688982),(1120,20287171644494),(1124,17209454072986),(1129,55658136),(1135,125131),(1140,25953136288),(1141,13147066669706),(1142,8953893367330840),(1145,127665),(1149,8597097688388144),(1151,125091),(1152,8600948530538508),(1153,8319476780027949),(1155,88108),(1159,31736045744),(1160,10316250283536936),(1161,8600953362370608),(1162,29576747179),(1165,8318655108569764),(1166,8988883293930658),(1167,3826102160669832216),(1168,14319986440248),(1169,3500503231391666820),(1171,4582212388560073758),(1173,45664479817),(1177,8423386415454379),(1179,7332601490135211),(1180,121388),(1181,16105367230093),(1182,2003299473230416388),(1183,65886379),(1194,16245765208120),(1198,4583551327048089663),(1199,4229349467246095),(1200,62496963),(1205,2069391931958013218845),(1206,4602272717717726370),(1207,8953903049638440),(1208,1921998409913650403853),(1211,8174470607165965),(1212,3537026258465480749),(1213,26887658121),(1214,4185544604816269357),(1215,34274623118),(1216,8812479994772138),(1218,26220252806),(1221,25145463962),(1223,3175751063730926092),(1227,34288006815),(1231,8598477320792636),(1241,3176524833227033096),(1243,4584398364663119912),(1245,34156429377),(1248,8777157913969826),(1250,4257389580781640212),(1252,5847829379568165),(1257,27693751945),(1258,19528694913565),(1286,17141265153176),(1302,8953901445333588),(1310,14525360062094),(1311,15419116698776),(1326,124972),(1357,2310120247737564354731),(1359,50691116),(1361,65389257),(1362,47270111817),(1364,34290890399),(1365,57767597),(1400,25952084127),(1403,8319554378892450),(1422,130809),(1425,8316799145826985),(1437,2143576213353649967630),(1440,4229353632452111),(1441,124599),(1453,1750639675715886092),(1456,615265124229504842242289302),(1457,25953124511),(1460,34274628767),(1461,16798200715432),(1465,2996169743511343652),(1470,4584396156768910905),(1472,31854777999),(1475,3176386032232845836),(1476,65383074),(1477,3912961640909321),(1479,17281662946454),(1489,65651373),(1501,59078317),(1576,17477324799528),(1596,49901219),(1632,13449173378038843),(1698,15691842407049),(1765,4256187252598905352),(1833,12117486934061),(1915,127532),(1947,11704364718605),(1956,23666966573),(1958,4229353627995654),(1960,16655124866103),(1970,32810025081),(2017,3212767088782106662),(2037,8777569684511394),(2088,7982875423769),(2185,34281456802),(2217,66974433),(2264,37031556),(2286,2996169743513440806),(2323,31847160452),(2391,31998186697),(2429,72237),(2447,61950613),(2641,4758338403678032390),(2644,13217941245605),(2695,2347050187581398027406),(2702,34273317031),(2703,10618945053),(2706,674479280155281863190),(2707,34274629791),(2712,130773)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d98c4e2298452150839e1804deb4dd94ed371c3723098f65361c8667414d7ba3d94992a3cce62a34d4b52b8e0652c442b10a83fa1049f6110adefe10a9fc1351d3766684d438faa7a134bc4be8f94d17309998ea69a63a12e4d1376581c278545f317c9dd9341c51e5764cf732088f22778ebd33cc1b292da7a120ecb9220e4ce707881d67664c572e08b4e2fd4c4f9e88c2640caa1d304c86a70981d26e44a832a09dd9203d62e5899636a3096291d4c07ea2143d3219885e81e875281f406f9448355016c05a32c8cba82183d201b9d463048866203a079304e21a231c86681e406f016a0623048cb232ea08682283d2448a86a1c99fe212fa07a2cb8ac684d85b216a904e4159e5e816a20a39c806e14c88c6781a75e6fe4c1301683d232c8bee886a07a1149f9a11a9bfa0fda08a8218c0a049c08a448817e05d9fe212f81262c54c0b2199d452fcd2d24c492ca381930d016c05a32c495b0528959285c96a25b8b9e86843ab052a90502ec0ba04382961de40db20787a20488116047877a03080ba0a8834e23ca79e22c8a3642ba2f240a405b0f480da0ea846a32e807ea148b4e20787a2a02811603080ba6bf881e0478bf62fc89e240a8a166508aae0a680592fcc8f222c8bcf2878a42374489701699410eac8960ea880e32e48970f4a21a0eac3aa22580da1db877a2f0a8b22f0aa1a21f88910eacbce2f983a92f5dfce7ee891679043ab0f48896036a21a2f0a8b20ea4bcf22583d20368bce32e4bd32f0a8b20358bd52f3cb4e0dd8bce0358bd220388ee2f0a8b22df8bd70759d0675d9cb21038762a86a7024db4bd32d3a21a2fd8b8e0eacb7e0759d0675d840e0ea4bcf2d3887e239a21a2fd8b8e224c8922df48972fa88952dfdb7670b88667084a8f6dd81de00148970f484522d380da0dd8cba2fb8bca8868b7e1db877a31a889623a8a72035a6a9225c8f22a3887e2f088960c991523a390aa224909e70848930759da676888927414bc32b69b760709b912dfc0da0f48bee8869b221d88bca2d38ba20dd94da45194ea3598e8e3748a761d7879a2018b770759d95150c5424494b4b6e59b752b6c1ca0759c69036c0da32c4a2b714a2f2362896a2e740db03683d211a92f62078cb91c8c11604789ee42b40db0f4808aa3b8a2a05f817612f813632c8ada5148bee52787222a7856207280da3c49e2677c8ee69eb4adb2b69bd62c3c40a7034adb1038ad310e9fad2b3c8e60358bc52a7dbe670c9bd61588f123c28ee62a1e20a00247231d89c0e830a0be7eba00a2ff8b7aa7787224168c3a2cb88c282ca3a682d4a2b0f4808a28a817600b8a4a0fda80d2a0c1ca6e94a4b2929c2a10ea0b9292c44210f9c0d28ad4520f4845232c4a136f99c2e27e9b91280d51a57e95f222395f5267dc0e0729e0d22fdc2a0729e1d095c25639b43d330588be2679f2a0f49bfa10ba061275c40a7d1499f254899d274e67e30549c72719bc21109f61271c42a1099c29267c3d22679bc210e9f45267c3d2109842270347bb5b984260fe9bd50f4cc160f487ba22f9bf9256c326a41495330588bf01d88bd253e0d20acc2b27b747bb0f48372305813e1eea67a70c47bb0f48372305813e25384be05d805601d808e6f09c2e2848bfe2cc87b9253d20e372807613cdbc213c9c2d24dcb6e2de9fc124cc7263b59c220d98eca3c385621d89c0d247e2de894a9060b58f19241d03a3b2a9e50f4ccb230583d232e4903215a07921ac1e20729e190f4c3d221a817d23fcb7a460a7e1224cbfe1c8486b029872612f877e7caa08a0178a123b1a22a9eb477f12f88fe224877e0729e251dfe92e3b88eca1df886923fe0fa7d9a92e01798fe284489312f88927d69f6a2cb8bfea4b8a023b8489312f83720178a123b18eca88a8f0ea4b8b0e83588927b8489f2279efd231c27aa7143d30f4817d227df9a13c9fc50f4c3d222788c67e681ca77c48df0d9a0e1231cb8e0fa801a22fe6da0dc489f12f8372a2c9f9a7bf9fc61df8eca3c38b0e7ed9e86224c13e47543d303484722f287260f488532149f2a21ac1ca779485321484be0d98eda4168b3e0dc886a2248bfa30e81ca82148932b1813e0df817600aa84121ade265c59e21214e07a0729e150f4cbde2fa8bca12f837204f80c60f4a6a6069a6b223a885212995e205d808616d861a38ca0d283597167d548530df9d661c480961db8b124b4915d211d06a3698a3120dcc261fec51697647a7117a8b11e8c0b604547872e48c26226a7a20bfa3ea320476788e8e791d4c80e886474301da8491cacb722ec8ffea774723a4ba9421e946df2d6852e6a246db1448ef91aed0623b183651acd31a039946118ec5da90b40b32df80b20f2463761a879a614462752888ba527461b526860b52586da52c45f729ca79117ce82655845e704288f1174c19e52843d730690323d484b90b1c8420b1435b2c69e990b9dc7e72e891673242c72a18f923ac8fc693f428f75d9f46135a009090dede3159e75) (ReplayFast.packedGroup 6 0xa02811e04596ba0309ae639b9eb93e3cb0e3e2cf0e33d9abe6b0807e2d3881e04781165ae80c239b9ead3c3d21e330a9d220e4e4b08789d63928412102a0ba3bae86a1478e45392ce4a2c3a062396c07e106a0824318175392cb0e4878cc2a74a5b210292a9352e08681f8c332179d452c3cc321038b0d30cdbfa105a061275c21e2759f9a7bf84227eb49d70878c322759f2930cc3fe0fea0612dfc7ba3529f29294c41682f45e37419d761059b75087dafe2b18a5215b821e396a1da2d89a8a30c85e232a8b7ea004c332b18b620ec802a33f8376a85a792366868219c8a1e30ca48d178ce5a294856e2b18b626a285aa876920e0878eea319860619ca03e1788e4a3c384166c84eeb0878a5215b8e5a483876a2ce86721bf8fba72c9dda0719ed5396ca5215b920e08783ee3d18e5a3268caa43f8f8a3de8f666288d0605b9015396ca5215b821e4838e5a3e28181396c21e0fb8a5215b883a6f38e5a98a9d7200791ba9394e5b0878a5215b920e43f90866288f8d294ceea294851215d4a532b18eea0df821e4449116366867e3748e5a2948a76005963258d962e26d854e236a682059821a7689d067389d9a5ad8b329fd8c9a769511720391134448c963a85113087908632a8ea1421ccae20e91de421a39244384027d9885e738510f70b910b2179b75441df8a80284166f951030dd8ac631a880ea31867e29d8e5a16a80164c5962e58c911258450e744d9e853bac21e0fb8e4731a8ac60dd81862f6a22619f85aa391931600597425d991125da4bdb2b18d0a351480f6bf8fc5087ceea087a7ea2b1421f7ff85762f690e63148c963268c6e31f8c760878fb24e080420098175087cfb2a318ac629d8cde9f6821e01d8176010a841087c21e20b8e5a005880d439dafe2f68c963a88fc52f6dffe2f650df5da801652a4bdb6bf8bda39180163a895e92f6c57632a92c235190d62f6a8c6366a27e2878c328d3a52a0108175435e27e1cf96b9431c81ea7d50af2e4998e42b83e9430ce8a42ccd8a279811d37ecaea37ea81542bc02e8faa13d42ac0769d050a70ffa0bd178dbe66f59c1e1789c05421d086709508f423a3ba7eb508f4238402a8a9f45423dbc20ff9c0d3f2c0c61af4ea33a88fca82e83fe7d850877d784027ef506f7099b760719b91418cd6e5a05047031a6a5136c4da6f0503f83b903380a84e67675023408a0de1fc9c21408c7e61fa9c29406caea3258fcd405dce21019d9d3fccb1a2c99f65136c4da6f94fe789d90a20474fcb3f28ea13f3cfce7d89bc21119f453f3cfce10b843270a4fdb57a960238295f93f4d25e4928e0a48c4fcf82e84367034a2f28b8a3a8b1a816a0680be045826220687cd3f2c41a1019f453f1d2de4db4fbb894a72ea1e4ef7897a72e2b783b10f9c3e60f88ade00683b12dfcef62df8d867f1483b20ea0ea39c9da13e7e0e23e6dd96139a0212dfcef62df841e83b88667674f0f7f19d062199fb9129d0860f883e6129a5de2b7a739087cf0e0874f9322c88f13e3cf7a3e2c76a0904f7f7889c6a1429de53dedf568348f731429d913dbc3e20f9802ea204f6b37ba5dea5e4f67852a97a37d4f5344d82413d1c5467f14f0f3c384061079bc13c6dde61369df93c4cb2610da69a19d4f0f7d89c2a1009fc13bde0de708841e7ee4eab96a88e6a724ea37f09efe10c9fad3a5cbfe30e906e2cc9f6119bc8b219b88f139cc85a8384547741850a7bf43ef15183ed302e0ea300df5e1429d9920ee8da2178856765478b6eb8b8ea069e220739c2d180e0261369f5d016ce9629c8dd23698ac6180a08639a805a425878a8208cc223a80d63718b628868e8e81e8b6a2e49f9a302883a3004c0b302a085300c08a448817e05d9fe212f8136300a256781478b01686023a58a723748d9e8218e6a324873e5c1a07e1e2890120ee06210684467e6883a6fe4d7b9d29e99352c4026fe433b0ce9d4533de082106a061307c1ce78146033a586028578a723748d9a0168c1e42588ea33d46033a586024258d4a35ea1e60478a4a5144d4b3a5860233088ea29c8dd2366805a3a88d4a39c8542022869a05f4e7329c8e713a8c372305a7a604fa67a11e4d4b3a58a723748d9a35294993a5cac63428e953a6d4aa52c8e0a5264e972b18e6a0168d0631b8c7e31d80d6a104e932748371267c8be35b899d39ccdd2939839ea5e4e6f0a882962664e6b0dd837e0dc4e5b51c945e383946d07bc1ee5404e4752b949a37cce0e52a49d30e7817d180c05a2e08ac632486022748c6ea858fb23718376a1049d31cf805a2e08ac62748d0a37c4dff0df8c264e04df32fd9096341d4ae340cf8a52c4c4f51c8c23a019475274c60201689d20168c9230849d332489d211a8d062a349d33058dc604f8176006807696e86fa34046030168c9235e8bea1808c6e31f8fb22748c230dc854211a808a9b78c11274c73e0dfa34e33c8c1211a89d1180cd7a0168b8231a8dea2a28f4a29c896225a8dd23088a423698c82)) (q (ReplayFast.packedGroup 6 0xb8e02649a9d99015c02215a877e015825b2739da1036c1be70b40ab326a0e9015c02215a80da1df920e0c383f602a8efa8b782e2118832a029899e05a8b1a2dc9da675da71e0158bae0969036175a22a90b499f029a0f2015a0ce44d9ed90cac9ce6dd42e33be920e0fd920643f82e23fc8b724838efa43fa2522fe814a0fd80b60d681ae35b887e2eb90363fd8c6102ac77e008830e0ca846202a8c9a0f4c38641b425b75a868676440ab008830e1df80da0ca846215c83f602a81220df848e2b183620d78b6216c825a0ab8f222858d4502adc2a6e49c0e2c680aa0f4432b15a920e0fd92060d6920e3df80aa3fc83d1036c77e008856a48385720fd83ee11880da80b9c2e768832a21ae0fa32688690cac32a37781623a640db036877e008856a483830e40f8b720fb84620fd8b1a2278bae40da22a240a7d222485da80f91362ce48932249d75240db761399be5036c0221df83ee11880da78888fb70b81be76840db008877e0fb846215a920e0c3903e0fd8b1a03680a62279e9922fcc9a0e1489f35ba71e224c4e680240db70a9b920369c0d0c3c0220c3846615a920e05f8f450c3c0221df830e768846e70b8caa21ac1da83a477f008872397d89fd142e0d244d9edd0c3c30e00844f309d8361123dcb206f9dd90e1c38676681be786438707681ce71a436b12f890d0d6df461429d750c3c46e11983f615a8caa325920e05f8c0243f8bfe1598f7e0b8c21e02980563d48f79087dbc21429b75030e2160e140236bf821e0088cb20308c7e31b8c7603582e1030c0c2a0040db2c69061008c21e03680223248fb231b8b820b8ce6a0bd402300880da2e0a9d232480c20878fc6254876e0da8839036c0220878cba20790d6008821e32e80c239a8fc61cf90c60b8807ea14a80a03642e399e8c15008dafe2b182e200880c20878e6a016830e0d69bd67e681ca7a19df29b5aa1a1db435b08780c200882e213c805a39a8ac60c3848e02981ca1de876e0d68642788435b19088be2678359123cac60168e6a0c39c2e70a8b1a1de876e7038d6e1239b92190e6d6a86463335b8f1113ce0866fea0822c680a681883d335b9e990c3c0164708fc631b92390b8c0220878cb1008c21e0089bd67e682e232481e27ef42e30089fca0879fc67e69bd6030805a00582e22ff81ca0759df2741a6e2a1a9fba12f8b2e88342e37f1889e5c59efd008dafe008408f89f8fc5008c08e008830e3248a8e0c380222d380c20878e6a0b8876e0dac6ce0228b82030821e39a8ac634788faa108c720a28a010c3c30e02380222d380c20878e6a016801632e836a0f4876e1de8ada0c9aa1a9cb887e8e988910f4d1c23f190d69a88bd10dac21e00880c2a1a851e440876e1de828a0d586ce02280c22b18d1e16ca51205d81368548a010c3c08e00880c2087805a0059c0e0c38c92001910e0168016022a86a12f851e1588f0a882a6de284430f70b9c322de8bfe0da85422d285620c38f0a17385da1758ff67079c0631786863778a910dae86a12f851e2a742e33f1826b2b1812733f8681023c21e6fea08600880c20238c9281f8c32324a07e6fe808a9b78c1d023e08a0499d460f4a085015cbfe37982e1008c21e03080220159c2e305837204f81e205d817e83a8c9213c405708780c2008826a1db821e030826a0dc8c169b68056023836a05f84f23248c2675986fe9cb886913ccc16023877d0dadbc213c9c222cca1163b6905a30e88562ff9c263249c3109ace6a01680164708fc61cfa226366a70258ba18e2fda6a258a8fc600596323f7aa3e0b295221c6a769008c3723059bfa7caa062017826a1db8ac68219f2a2cc805a005a6da01780220219e5e09e83963b18ed218c8f3a816864233486867a8426b8218b3239a805a00596324708fc62b1873e8898d9a9f6a18e81e8bf6215a6a281f962a324a08a9fda3c9080c36a104840e70a40c327589022b49bd601f9a5e696821e7e69fc639a9fae10f9fc22d3a85212f80c23578be604781161c8826a00e8d768bca4627f38bfa2ca8c3a415907a8968cee3328bd61699fa9030cac608789d62408ad26f59fae7e6843e7f080c201f80ba16c85aaa149f9a7f18e6a31a8d1e080a4627ee8b2e36184be01f851e23e9f8a84d904e88289fa4919df1030ceea2d3807e6979a5a0878f0e207811e04596ba7a180c239b4ad308789022b49f99240c9d60878e4a2408b0e2e18412102807e1de9ae66baa0ba2f9811e1c8826a0a68d76084a462798a0c6245a0b12e1dabe6b08b0e01f877a818841a8208be6047872209a829a35d8212918a5b5240ce4a275821e3e389023e28412102a0ba01f80ba2d3a852a02876e1de9d7682f9ae60a283560a8902a2059b11240ce4a3e3821e2758902104840a82e821e01f80baa1a8b4ea02876e1dea0be6b9828a0d582a22e1902aa74881e490490333da0868188e5a487a07ea7489013e3c21e2c34e4b6bf89d60878b0e3928f0e3e38412102a0ba01f8b4ea14881e) (ReplayFast.packedGroup 6 0x57883560338bf608285b23c840cf98f825d015c05a0dc809600880561de876e2568cb20fd8c1632e87262e3832a05f40570168cb200880563054097016809633080220bd830e1e180ce0e4844e44883390e4c0ce025805a25484850c3c05a1508e92033426b8bca77d033c0220bda7860168b92033a81a0ce40cf008899e0bd40970bd8c9209a8bea2f780960168022114837237180ce4bf8c7e0d78545025c05a00884520dc8dc6309845e2e4837a9e98bf257b8b12287a7720fc809601680220d783aa0c3426b00882f6016837a2f690ae0dc8b4e09a438730483926fe42f70168cb232e82f6008805a3058452a2c833a0d6c452207807e9d0432b12f88523b59bfa24c9bc10bdc2f604f80220168cb232e8ed6448832a0d683869aca8b90e1c0220168cb20d682f64488cba3b5832a0de81229c4a8d2255435b0ca80220168cb21cfa8b20488b8e0dea2daa3499310cac05a32c832a2fa8d450cac05a32c805600842f70168cb20dc821f0228022114a362a0340cf35082fd016c2f6008805a87b856a15c920e033883638a8efa75ca3820ca40cf0bd8022115845a0fd805a87b80ce7d9a0ee82f9c2e83e805e3fc9279033c0220bd845a15a920e15c805a87b80ce3ab821e8b783aa89987120d8817e8fc90fe481835a3de8d6e37996f9087c02201682f615a80ce3ab85ce116920e15c84560fda1ee0f890fe481835a0878b1a2db8d6e2eb90423ce83ea8fc83850facdea005865213c848d0f8c7220bd40cf0bd856a4838572008805a87b80ce3da8b960fc802e05e84aa4cb832b0d78241033c2f615a805a0089076246845611683e20fc801a00b80ce12ca17e2b8832a32b877e19b43e301680220bd856a483857287b8aee2e587fa0caa5320e1c362090432b0bd857235142f70ca802201682f620d83850bdc3e215b82f50f8c32a83e8022016a1ee7d99b266ca857612f851612ba0ee32b8b6e2759c2e19280bea068b022e68b960f8826e1f38f96007881a12e811e39ba2650f8c35e7b7432b008805a87b82f615b832a4068b9242b8fc60fa803a37f432b0bd832a03484a6016874e9ac802e0f8474f034805a145856e12b802287b880d129c05a145856e12b802287b84a6203432b01682f6145856e12b8022192832a0eaa25e2bb8e26a70432b0bd805a14584ae12f802287b874ea0683291d3c2f615b805a14584ae1928cae0088aee2e68b960f7874e1f3801e02084ba8e0835e72c88667b447cf045810e20682625c78dd2a028a1a1f3474f0bd805a14584ae12f802287b832b6dd9bc270c874e0ca8ed91d3c05a0bd851612b802287b8fce9a1464b008805a87ba816129874d12bc0220de8b8e6eb8caaa038122006873e57b91ba20e42f7008805a15d8f6e31a82f60fa802e87584a90bdcc6a2bba1d612b425b01f80be1d48d8e045405b0bd802201683ee112825a0e1caea9e18c9a0e19c2d096c25a15b82f6008805a0fb864a83b9b266ca844a32b885e70b9102224c44682f485f02f875201f89fa045425b01682f6096478b05a9da1192c44a1e242f7192802201683ee11282f69e188bd192c02201682f62ba9b76326885e70942f70bd805a0fb856e39142f7016920e00883ee28482f6240903e1128a2e0f9864a0fa801a97f83b1192c5ce1ce920e0fba1da3e787ee2c68ade2da83b2024938a224889e09e864a3e08ba928bc05a008a9520fb42f70de9a926a28ade2b882f5284c0226eb812201683ee2d38b8e0de8ac657b8e8e4c0a841016c17e15a805a05f80222848aea326a78670ba0ea0739e21284c56e14a9f6612f9b266ca802283e878a83b8cae2db89d670ba2c642a89fba06a816098881a41f49d710d8f123578fc602389d3354aa391e2ccaa1e2a0e9180c43282f405b7ff8059136c6660fc405b008805a2e484da1c8a25d136c05a32680222ba89d2112856a48384da3c681ce18049d30168022267cb9219983e9231e3f23a283f1016c722016480f3f3880d016c05a32b802215d852a231a2c642aa81aa05807628b8262206a80a3748a1a41f48c71d386660f8c0220f883ea355a27d1d3cfce3f6432b4168e95016c0221168057199a80d008c0560169f9a008874e0ca85423059d0611a8cc232c87560709df11d3c05600884820169fc601580221d38c167418bee219a21a7ee477f46e8dd10cecbc20ce474f00880569c3817d17ccb222eb405b015832a008874e17c83f632c85423308756305805a9d9877e344816621fdd9e71aa71e4af477f82188c675145f301585f21d3c0560ca8022305839e00880560ca8c1611a8bee01683f6483874e324816e23c9da26dd9da621f8bfe23f474f305846a2a38d4917cc4820084547016801637192fe17c432b0ca89d2008432b01589520ca4393307a07d0cac02201584710c3ca827ab405700885720159fc60c39fc22c680220fd856a483877e1519d0611884e66f59fae7e28d6e0ca81be77c8efa7f289362eb90423ce86561d390e67ed432b09d8391))) (q (q (ReplayFast.packedGroup 6 0xe4c0ae0dd802200d8c8a3ec8b5a9c084ee31faa1a303a34e33c8c8e0e489f513bc02200d8c8e3228045135c02200d8c8a3238459129c07e31283b1126c4ee45644874fc862e5f2426b8399c261fba0d9056dbe61359bc102bc02231280ad011c0460568499042c04614e849902bc4f20088036323826a2d684a61db877a0dd8c8a02b8efa02d8326a86a7463d39bca5a18736166931502bc02200d826a129807e02b84f205f8c8e2d683b21de876e0fd920e321828a0d58d06042893a058a72a12144777dba00909ac02200d8c8e483817e9628c8608784a611d80223118c8a3be837e4838c863238c0e177826a0a445df313816201145c73238c8611d456b1329d99129c0360088c8e32284a5151d6265928e0a59045371e6945a18d44f30088036321a41635144ef00592c50fec4c2808409748384ee05a80470fe9c6900dc02200d8046025449b78181c681f40470df83e231280460a4442b30688450fedd460749d9902ec01e0a44097025803600891220fe83f602e842a32f852248384829d9970205a8487741887e765442b0088ca600da76e02586de30687fa0f443fb008803602585220eacb5a0ea420300ba469025c0ba025847602e80960088c4a3118036306837e0fe820212c826b011826a80342030088c4a08043fb02580ba087a801025c02231180ba00d8c1a0df8ca64b0809628a8d7d025c0963a8a8010eacc1a3c540bb008803602e83aa448a9f232784590eac03600880ba1488b4230684663c540bb0088c4a02e415b07781c278640bb0088c9e4b08ca20ea848600d8c1a0df80ba2f28bee12684b200b801e00f87921f680223068ca212c801e00b920ea2599260df8b422c4815a1de81120a685c639b42831db80fb1bea3e502ec02232792c20ea848600d8c1a0df842a4288022328920e30684ee12e99264778c9e0df84f220288222f1810603e8cfa02e899a33382820848c4e05880b28fb9cb10a0ccd60fe885a0a044f3a7d84b110acc1a80384b10eac3aa12180360088c1a0df8b4232792c28bc8bea0088c1a0df8fe50eac486008803632791de10a8bca2fb837e0088bf23978cfa312920e13b8dea0ea80167669d96236863510ac022328842a12143fb7519d060fe9ce110acfc60088c4a00d842a13bc13e8d544bb6879abe13b9941121c02231284860088c9e129c17e11644873288021116c45a121a07e3399c25121c1da0779bf9116dd463399b75080cc1aa2584b2052833902bcb5a312a53e0ec403702ba41602b820200880362fa8c4a3278fb6a1484d9080d1e602b41e72259abd02bc02200d837612980ae05ed71a16083e102cdc8e765891676a40af129817a080803612180d21168cbe22d83f612e873a0088c4a9d9920e13c8536062854640d904288a8f3a3fe816a6519da6741993e0799d9e75da7ae02c8b52398a71e1eb80ae1778e1e26e895d151c546132a032808a02a80289362c89081151dda67659d9e24da71e17c4537344853614ec1c21329df914dc87e74144f305a9d45121c45a080817a120445b08084ba05e802200d846a32784d9080c486008803605e84ba2d68c4a48383b201fa802080953a1169f89136ca8e6fe9d46076a07d121c022327803605e84ba312920ea1484863138a8e2ae4487121920d12ec02200d84af14d817d129c02200d8d460dd848f89f818695444872c39106178845b1329f99114c08a913442b312920e0ea855675143ab05b8de905ec022025802200d8ca64b0852e2d683760ec801a00783aa10a81a605e870e9b9417b00d802214b8b5a0ec801a00783aa05e842a06986de3298ca2876882e48384520d08a5634181626dd445300d83aa10a8036008852e2d683b2006801e069a9ae5b18a921dc442b00883eb14b85750eac02200d817a32986de0f4417b3ed809715c817900dc3aa025856a0088ca60fa92c2328857205e803648380960088fd230f8c468bca5320fcc362082417b351817a05043eb1c8809500dcd3a11f8d0e362803628543e3954a27d0eac37200843933128021025c02202583730bd83ad0cadf6276784d680a40cf7d5a01e1359d91025c0ce15b920e0088ca602595fa7ff830f2369a7d082de6e72c411b9af8dcd025c022312809605f83ad033c0ce046853a0088c3e3128c469c89d0e082a5223f6420b3f1a34e023411b00880ce0878c9e4b0820a30f8c4a483a58a046a52289fa55205ed24a48c8e0e494411b01d92c23f48d462f9817a42881190bdcc4a05f428381f82827ef421f10a9f9a9d2a081082cb7e1ee9f99033c022032cc4a15d40973288ea1016ca4a820a0621119bf9015c9c67ca9bfa10da081008c05a01580ca008844e03380961db877a190833a032808a015817e025805a1a6405700880562e48096016820a3458541082c0222678055033c0ca00880562e480960168452345805a150821e032c02201580960168c163718b921db86fa1364057008805a32c8cba015835a0258b4e1148b8e1dea80e64c80ca) (ReplayFast.packedGroup 6 0x36b848a5d98a9a00886b60b284d600581669a0821a08395ea26da3224038bbe90c879e1e0900a3c997622108b4630e972648b904e0948e220648131128cd5e1358a9a351418b1358a9a008a956146a65233fa5fe31289b6357865a02e8a5e128a1eaa3186824248a1e89f96ba263a75632b854e22d88f222c818a05996b5128c4d62a68022a55851a9948cde3808d5e005945a61684a2148d00e2ef9255146c4d62a68022a5580167a5976d13cc7fe15244ef15c9e91135c77602e42d7a1882d5129c4d272844876068b5a5b544831b3a7250fec39254f40bb02e83fa1209e96366a23a259a70a02e80164e844830059e96121a652347a70a25943fb0feaa4e0fe801602e967a2a680221ad82a24f4929a889a70a60343fb02e80160fe848284989669c284874fd8e024fe44830fe80ba1208016154a70a5d944830fe801602e967a43d90fa34285529028ac64fb89e630d816e4fa879a23488723eb900e55243fb00580ba59e8a9a0fe80221ad85910fec3fa00580ba59e8a9a00886b64a692963428ac697f971230f980e8bc82168dea55660143fb00580ba59e8a9a0fe445341aa37d0fec3924f440bb02e857211742d70e4920d02ec0ba09cc28a9c940bb09c82d61bfa62ea93920e114a60e369a12605f816e1a786a208493ba08583fa02e9c8a18f862e58340bb16b90ee02e8ac5114ce0209c86fe114a1269c28211114e60e4ed42734838a9a11784523808482153971a0e482725884483483971a0e493e5117c28a1db44530a2876e114920e1538a9a00886b6479961e09cc0e2a73a71609c44532a6802248386b698393e10fed66e432980109cc8da5b740c709c80c65b443f3a528485030c412030428f5dd8e7d094c2520a3419b22e81990fac01618240cb08480c90f8c45642a43d311387510eec6fe1db43931ad8021041c9ea0414373366911e90d436f5f2801652f42d38b782d212a4333568801651142ff268984d0a8c3820df86aa4a5428f34a862a0ee85ed087c01a01fa442120419b1e68a620664107098822e04182ad06ecfe2282886d066c7c26d1417b2528de6a62414f187824a1b4aa49043d856495986d042ca7e3f540cb567801651040c73bea68d025c1d20779b55023c1da718405b41fa25d015c9661d7403700d9d2a0739c5d00dc1be0769dfd008c02200d805601684560328036015805a1158096a068b9aa0580221b78aea9db9bae153818a30d8dfa0428ca615b808e483870630b80ce3a9832a05c8de6965883e0a38d6e3ef98ad023c1b2a41814e228405b008805600d837a050808e351805600d80223238ca64b08c3e0de8c4a023805a025a76e428817e0fc920d023c05a0258022015a76e00d9bae329857215ba7b648382f6056832a69f87f2023832a3f3828e35b88da599408f8a18fce2369641016c0360258056008805a11283e9016c44a14b83e68978b962d683b206e8092007a1da6eb80c61358ca63bd81ae20ba43e09b833296589f228d8f95015c02200d8096043805601680c6a03a78632f8c4a3ea8eaa0eb405b8978ade129405700d810e025a25e2e580c6a03821e9e1837a00883fa0168fb6a2580560238c4a5c48cbe483969e066a6a62398545016c03604380969e183fa8978af6031a80e008805a05e83ad016c21e04380223128059087c10e02580360088c4a3eaa7b605f83ae5788ef5043c0360258022043844e087410f0258022043821f0dc817b3129701043c096008845294f803602580c60de8022043817a3518d9a0f8a8d24c2417b3228459043cc3e312810e2d680c60de877a1dba746a8683260699152053821e05ea55e88682a20f6968639742a34838736369a1261a985aa169821209ac16a02c421f0de8b920bf9bca3a3a84292641234088269043c5225c0410ba068b9602fa80e23190b1025c0360f480be00880961158aea1b7a81a2c0a816a0381220fe8b9a2e58c4a329920e15d821e05f810a146901e474a74204382a2209836e39b816a652410b483832a05c85760a38d6e082876a0338de65eb409700d83d200884ee025a81a2e483fa3128d46a068ade63a8b0205f83ae0e4876d025c4ee00d837a008809604883e235180360f4845e0258cbe0088c3e312876e1de82f611380be0eb906a03e891a1bf87d21798355025c0220f48c8a312920e02582f604244ef00d83d202f802213ba81a2c0a80e2bd821d13bc3d200d845e90543d30088c4a05f80220ce8ca60f4421f0de8d0e8eda2f2430419b087a75a1fb8199087c21e6fe405b00d837a0088b5a0ec807e0168fc645d8c3e8ed44d7260a4150fec9d289f439303e8f6d056c15a6dd421f6f984c26f0419b7d683fa81e40af18d85366168e02615403702b803631f839206680229a9813600696a5066c0360088c8632384d608780ae0e4a89631f8c8a13b95fa57c88ce81f9e1a8399f5e1b59fbe0668b260308e0e35e44ef13580361718021135c02212b839302b803631f802232384d60e483ae4e984ed)) (q (ReplayFast.packedGroup 6 0x3298c8e72b9cba1749cc272fa14e35b87e653d418b0048d1e08b96d605fa43e05a85a69c1402b128a35e004920e2a680ba02b8a5e0e4a99a062947e1b3a43e05b820697a802a4f8422fa5e8451086c4de7f9420f75ba86e1c2420b052891a85f8a4d041dd6e3728709035de6e9c1820900ec20e53186ea513402b0afa4ea99540137a5801200aa1e615ba8620d2a6523378d1e08488f62989746364821a97f8c4a09381060358e8e48788b600e94ae34ca0a100ed3364d4940e34c82c500ae652347801200a80ba5e9402b52b8013093a80a15b8c4aa18a72697fa6523378d1e33f80128798a725d190960d291a69e4821200e839e0ef85aa041802a08b946650b931a200946108bc22e5479526270934108be26e4d5410723a8f4e45b402b425839e047a3025d18a3a29c86ce31280d606c84d64878d5622d8aa617f912e222823e2e8810600a917e4d0402b29987e2a39a57e0b38eb23498bbe00a892205782ea0ce41074c8863e0b5403b0048c4a29ca792a18834a9c9824e1cd402b3ad8eba3fb8e628dd8d71004c27215b821a08b8c4a31aa726a18824e0d58736099801209f802a1a6401308ba652347801230880ba57e40139948d1e08b830615b821a093822e9c98736a188356312a6523478cfe1b3a5fe34080ba0ab8a1a28782623308cb28d9801223c8c7a31ca5362c4888a00e802a045401333088b632ca80a04188e614d84f2004997230985b2264887615080d23ae815e251426315b821a9948d1ea188356093822e34082ae2878a1a02ea7261cd826233f86ce97f8c4aa02853a16c85aa0f38afe99789ea85b8e3e44b881e3488cba314997221d8ec242d97aa660a60914ec56e312824e68484f2041a65d0abe652093822e9c987360988c4a33fa5fe15ba80a99d83be28e8a4236885aa0f38cc232ca36614d88f206182ad14dc26227aa4865b043cf940861243c96ba2b38f4d0abe65233fa5fe312856e13583be31e8d5616a83ce32c422f9948cfe97fa862312856e093971a8d7835608690921a0a27e32c8cba25b89965ae881e0ab822e16c84f114bd22635891f50efc24e48d43bb495977d093c4be1ce865a369a126093974600886c23d89006387825302e94ad093e1261288da6a85865a12f873a15b8c4a5d1a726555a6520ee878e00886ce28786c23d68f624018252093830714880ba55a424f084873a14b8e160939735094cc4a15b84a2591424f09391f226a88f633794aa96081b63ac8eb62ef8fee3ca853618a9f3a09485ee0ef83061f1453733791ca0c192565948e3e590452f02e8519148d44e3cf9445146ce0252c439f0e7828d135ce8e9b1448750893521359335120d426135933904cccde04c43fb17281fe16e42d750d870252542cf501858e504425f5358f5e534421b010802605d8879083c6f21bb9439065d49252586ee52c418f26b8921062d24e56540bb0b38212063818a128aa1602e89a20978e025cf824e2368482356418f4838162062817e128aa160b382be02e82122688a9a0978e025cf925a498824e236a50a9a08d5a86a821a08386ce065818e96e8e36a0090661db862a2b29d7e3269d89097d7ae5ce88da1bd8be1062c2120b3818a06086ce22380ae160a35e0b5920e9948cde15b89a22368132356824e486972e9a89729062c2ce08482d6483a652337a26e0628e0226880ae5d693ba8c8a72609787350b5c18a0b382122688a9a0e4a5ea8d781821b388da356824e5c8418b0b380ba08482d6483a6523378cfe89b82be268a32294281324038bbe90c818649493b65e097921e586e62f181890b5c0ba2a683925d542cf0b5aa1602b82ce38095710b5c0ae55785220fe8182121a5fe02e82122a683920b5920e1daa652312909233fa682081a73e1a0a27e32c8cba25b899614696b9148c21202b8a9a148920e0e4a70a4d145232a68356a1843fb12182ce38080ae2a687360fe9599121c2ce38080ae8d795710b3c0ae02e956d097c2be29789a24038bbe1219c4e4ea9692061a652312a50a9a08cde31a979608181320999786041825e38f884a0b3451b20782ad02ec0ae2a680ba3369419013d9d6342a42234d981a34fa3ae47f85be3c885a2a14804e7f544a3369858a1be99068bba2b20288c669c98c3e28c44870e0837639542ff0439419062c9ea5d24133148954902ec0ba043c9b234299d66bfa4227a5a53e08a8d36168848502ec0ae2a6941902bc0ae02e932e31f80d6135871a04c80160a89f0902bc0ae00584d65dc40bb1358132005974102bc0ba24e84d62a680ae3778d4502be41e3808dde1358a9a00582fe059a3224038bbe062986e02b810e90e8f75062c18a33680b9062cdde04c84d602e8a9a00592964a6a50616441331358a9a062813201080260dd837e122cc4a7e3413302e893a04c419327b867e47a418ba55802104cc65a13580ba2a68016008a9561468c4a97fa6523378cfe06284a287a8d9aa31868237d8dee4248a1e95786ce35380d6a108bfa) (ReplayFast.packedGroup 6 0x9ac036006801200e8b62a19920e09a826e0138036004803a34785aa1a58a7287982122d8a86663a85b2876920e8d282ce29582e90bedd1a09e9c810badb5a6df821642742cf0b39b6e6d99b7e19a923d0b3c2ce1ad93210b3d35e03a93d509bc04e004803a2d8a86663a80226dda1e629ca34a295426b1da8b3a329a451046c0e2313404f00489cd00dc01200e8b620ec801e00d8a7201382929394037006a1ee004803a2d883b200798ea16a85b2483802200daa1609a850e0a48c661da82a67b19bb278f811a7a3426b004803a00daa16006a1ee14985aa09a876a99ca3323198a3e10a426b004803a2d8a86663a85b20a99cae6d79c7e727811b10580b100dc01219c401b00d826a0468036004803a2d883b20078a72006804fa278c29006ca728d2845e004803a3478b620ec801e006a86663a85b2876804d069dfde09e9e45013c77a0d381a60ce8012483804e1558a56028426b004803a2d8a86633f83761a086721238541046c01200e845e1de83560088036342823e19c801200e8b62a1998ea3478d0a16a8cfe16c8376150811a16f423f004920e09b92d6313411b004920e0468b8e08f80a209a8446a5a426b75584de7fc423f13d84c6746843e74b411b004920e08f8556004920e046825e7e180a2105816a75040a30289b69046c01248380ba1ad816e61097ba18a9d4102cc03a347821234285b2313821618140a31379be1024c0ba4b54037004803a2d898ea00da4e629ca86615083b20078d1e34285aa31a80b23098a1e48384fe16ca59e1db83e61bfaa161b3837632ca65e17c8092155a801024c16a6da9cfe1058a0100dc01200e85b2967876e0f986fe1de8b620ec801e006a86663a8d1e16aa1da4838dc20a4931629181a602480229b0a51202880363278c8a2648f91028c4f61319b660729c5d024c77a004920e0d3a34a024888a3278556004920e00dc33a00d84de7549b6a0739c6100dc0366f84093004920e0ce804f05a804e1318a566d9404f4c78e42753403b004a1da4838ac62d68fb60ec96d60078092250803a1db821200c8686a27403b0048ac62d683b2007811aa27a1da02489425b5857a63a8fb60dd920e08480a246f91e600e8a2214d804e0d3a34a329a59609a80124838a5670286261ada4de57997564e7863e6dc426b004826a483404f0048ac62d6811a008803a36782ce00a804d00ecac62d68012046920e8768fb60ec8092007a89e2508212028876a06098ea8ae8022323803a01380ba00a8ca20659db67249dae6de9dbe1fb8f85013c0122d698ea876920e01386b65868ca6328882e7d09821013c0122d698ea876946e3298ca220b9f4253c403b1da8182250801248384de00e9e527969e567928de6359804e02e8392611404f479951500ec942084801248384de06082ea013a01a6fca042815827a3799512535933a00a834200e404f060891680e9bea804a04609e8d6637995164ce804e905411b004a1da2b18b5a0ec80922508fb64838da608482fa028876a04642fb00483aa2b142e782f8d6a83b426f0d5826e31340b33698012a8440a34cf82e61379e9e78c89167a9403345c803296d80b21329e4e245a02100cc03202890e90abc2ae97084e282382fa818460f4ae826e00e825d182d3320e493dd181d36a02e9bdaa9890d117fe22a2a141870618e8517cc18638f45ef061916d179c1864b645e306190a1177c1868bc45d30618831171c1869c045bf0618e5d168c186889459b061a841163c186941458b0618dd9160c18619e456f06198cd154c1862f1454f0618db9152c1863e845470618f1d14ec18636a45370618e8d148c186714451b061a34d135c18685e44cf0618c41129c1862c4448b131a6cd0abe0960aba06d11dc41a733440710c8406740445311484324e444537bf841a7d143df004920e13785027c69a3610a42430908c090f3e0e61439dc5090c242141850e73a43bf1319bb9083c012083920d0e7c5061439cdd0e6df221409d35090df7a1409dc908bc22e090431368b9a32293430f122920d0c1cca60fb42ff0df837621e83990b5c1860dfa6410b4c5027c642cf60696d6a8b83b10b1c1862b18d0e29c89de8c542af35aa09d09fc7e670f4273603879a601426f24e80b9099c4fa1338475098c41a880424f6058016534410f57a8016514402b00a893a02ea35e128810e146825108fe876438417f004817d08bc22e1418502731422f726850e79f418b05f9d6d00ac4a22a6802a98482fd028c4c67208916749403313d84de79189167fa402b00a9686128a35e004920e97f80321c1826e57898f20b4a5ba05f80a23298c8e4b08e5e355861618383de0c385aa0628a260cf41af7349d1a10c9d2d062c5aa0ec91be007a59606b40a309b8a9631a8ac60c4833e16a80a2a17805a18140332a6a5fe008801248385220d5877a15c818a476920e05f803205a9c7e72b827a6d79a8a8039c9a12a84a500cc17e48391e200ca23212a81a62ce816a7158ca2)))) (q (q (q (ReplayFast.packedGroup 6 0x11d472382f841a7f1471383b889270b460777284de81243e30f8a74201f83ed0e7c01a035432b0ca9d2e143a04d0cac4e21379dd107cc39e07c42d30ca82d213786051a3df0e7468502802467b8b984c1145c0121458d6e0ca451700485161c446071349ced145c01214084de68841eb29c86f9046c11a1de801297d81ea1459eca328822d145c1ea046877a1458ca27b24517046877a07a801297da4ee15c8d5e7b2a65e2d386062ce449f1279dd63599d81127cd6248041eb046877a15c801a04681e906ac72206a434b2e99c010c1c01297d83ed07ac012914a5f607a82ef0c183ad07ae33e3fa8a72160884e127870636f815246441477469d421319d75046c11a145876e0d280120bb814607a884e0a484c2054869219aca724648f49051c2ee046801297d81460eb801205684d712d84d9051c01297d811a0eb815a12d851632182ee8b88e7a2d6876e0d2834e024868e05184c60789d29051c3ae12d809239e82fe74492f27509d521fa8d6645c85aa19e80a219a81ce718aa1a051a72e1f2826a4f58bca135468f13d92e10bbc11a145876e004a5f62a888ea327868e056c15a05a82ed056e5f605a815a75084c6746415b0568d6e1b4c4c6755468f97d8a8a21384c21a3816a64d8d6e6594517004a5f6150851632c8cc23098aa29398d2d145c01297d8c162d3834a15081ea21382fe2a285162a886d22d380120388d2e18181522f2854d145c01232e921e30984aa9d48c81046c516046472b15c80191c8d20635b839f0e79d861409f4d06ad2069c78d6e06a415b35b9d2d046c572004a5f60d38a8a29c909600685820fb811a056870e1c4cd6e73b84d274b470f74684d2737415b00483de14084de35b9f0d046c11e97d8fce0ca815a046a71d160ca720048a8a160a4e60378429145c572004a5f63288a720068dd293985160fb470b7dba0ba358a0c50b4c2d274b470730680e11c0cdc210a46fb1898dd1127c012939849e30546d32bb86d11bacdce1ba8ac51b4cafa1b4419b30d81991bdc75a008463b106863903ec0fa004436b0da8011038c0e2004460b0e08cd2129441305286090f6c4121ca425b0f682591bcce061ac86ef2778f4a3429dee0b18ac697d8ca60bf46eb36785bd1b4c5be14d8dd11b0d5ae22e95b91acc01652b461f18f8c810e1d3666ef4047011861e0e146ab155970d19cd85600594f5082c20a07a409723a809507ac8ea07a809700484ce15e896a3d2408f023800602586726e3420b23a8f4a3fa896225aa49208288a629084ce283420b29c8a8a0c6820a218a9c1194c0164c9408f194808d1a7c8ae22a896a985454715186a5025c0963cc80051a6d8b662e8a4d1a5dac66b28a4d025cf32025467b16c84b64c740c71c680c519cc1d20719b69194c1ce194408f57781e2023418730f818519bc05e0e246533cc95de06f9d51192d81200594cd190cb9e129463f2f2a0c918de07676484ca80744bf12f9275189c4be49f420b12f8209062c4be062410712f810513cc4f24834013004920d031c4be031461f12fa489185c4be3d9442b12f842903ec4be03e461312fa865183c4be3db460b12f891d0a3c28e483429312f8291181c4be3c545f3424920d177c4be499449f12f849d160c4be48a457b12f926d15dc4be30b452b12f9535149c4be5c0451f12faa4d145c4bea5e451312fa2dd133c4be24644c312f906912dc4bea1444b312fa86912ac4be75c448712f8ef9120c4be91d445f12f90750f9c4be89443b312f8ecd0eac4be86f42fb12fa17d0bac4ce48342cf147920d0a9c52a4834283144920d09bc516483426b12f83b1097c4be15d41a712f84a9057c4be12d40e312f84b1000c00203884c61309a1d038dabe1349a0d02cc25e069801248380e214084f6006815e9629d6e306890e09b826a42580b20469bbd09bc25e0698012483801a057a58a75b8c1a243a1e609ac162313425f05782fe00680124839d6e9628c1a34385de908801a004920e0579d6e34382fe160a58a30684b200f801e08e8d0a17241a7004920e006815e9629d6e306828200681a620a8012483801a0578f6e96241a7004920e038850200684f60579d6e3279f2e004920e038850213d801a057a58a75b8c1a12c814a0719de1046c16e1ac40e30578012483801a9629d6e00884baa168a7210a40b3879909604740a30289d3e1319d15028c4f61379fd900ec03a024c0a213d84c66d9403b00e84f613781a500ed31e13182f9006c01200e8b62a1998ea16c801a01380b2024876a72b9b5e09e9c7d024c0b209a826e0138036004803a34782122d8a86663a8d0a16a85b248381821a5825e04680e2024425f6db9b666d6866a085825d02cc26a09b804e00d801200e8b62a1998ea34285aa16c80b206087721a582a60d08e5208f860e0f99d7a6de841674242a7004920e51f83021208486380860902cc26a0138036006801200e8b62a1998ea16c8376483876a2ce82a672b9b5e71f814232880b21119cc1) (ReplayFast.packedGroup 6 0xd7888697f80d61a0823602840d70dd837e03540a397f835e97d8682123a27e0288ac626585b20aa40cb03189e229c8f4a9e4a5f63228ca60bf848d031c0c603283020d48a721fd8f02322a791032c0c68a9801636ca3ea8ae851e33783524d295a655ea24218b824a8e780c9031c362031813a0cc88da005934a058813e085a126032413f297a3fe404a2f626e801629e82ba1c5957a0a1963a569413b00593a243782460af816229789ba04e82f29198a7a3a781ce97c413b085801636ca23a5d9400316c80020eb804e6498701000cdc236f85b200083b204f8139000e896000405301d8136014421b041a6ae30540e329c80e106ecca68b8411b0469506383875d06dc2e2181850e1389d2905ec17a70ea1021fba10905ec17a70d87f2841417b1fa827d05cc17a05c41af14f854218484b22d882ae05e826612282e505ce08e05ca09d05ee08e13e84c681441731389ff905bdfee1379d51025c16e4bb92f900dc63600d8095059c9762428641051d76a02b9499046d50a005986d03fc16629a89a68cd879a06e40fb0dd837e14f40f7113a831011c04606b40e70228481038c2fa37440cf7f19e225a0a0ed02cc47602c850e1419ce502ccf727d540a30d7822d027c09e02884e6143a009028dd1a1388451027e01676184de82f404f01384ba13d8502683405302d8051018c0f6014404f08f84b9011d2f213284f6808403b19780a100dc68e086403301380360bd801231180620dd803a3238c0e3228c8605b814602c803216c85a645c85e646f8b1e0118cca896907288a8cea87e80e6910a77286540470289d6900cc01200e8c0e018801a3238c860bd80e200d876e02c821e0fd815a05b8c8a0dda43e0848e7a00c85aa1668dbe31d863e2e48c7a039aa1a033809e03f80f601181ae2c89e99033c5462a440b300e8c8e00480360bd806200681460fd8c86056873a173802a38790be3cd864500ec0120bd803603380b2038806203e81460fd873a05c817a04681b6327815a05b8b6e00e80929d981ae2c88bae4108f3a19582760a2835500ec012051873a0348252028829e45c85b200e86563d08ffe2ee87de1fba21a06b429f2c78ede332902e40e4253004873a16a91723b790423ce85a600e8655039c0e673e41b700482f600d80ce05c817a01880e203ea69688681ae32f8bca12d811a05183f6004837630f85be33181b645c8b36359873a02383260d582763388ad619541b70dd8599046c0ce01880fa0dd811a32f8bca30f8a72067c59a1ba411b0468a9a05e80ce0bd803600480b203e83f6018873a32788ee05ba21a2db819e06bd2f21319d25067cb2206740b302c9d35067c19e2eb417b03382f600d801203e83f6018873a76980222a6811a05e8c9e23b816e8869d962c88f56067d0423fe8e1d05ec0121358cbd05cc0ce1db416f74b86d276740fb0068061039dcfe1319d0502cc0b275740cf1ca806102cc4c6769409718d868e7524063025857202580e21da8c8e90d80120bd8036038809632381721da80ce379870e1ce8ca20b485162db8e1242fa18201880b22af8c0606b8bad018c0122a6802a00880e651d80ae01840e7106a81611140cf0339d221349ce502ccde638690ba3fd8225025c2f60eb8037025816e1db80e202c8a26025816e0d08a96004a76e0cf897e00d8a7610a4037004857200d829247885c902cc09605b8a960048dc202ca76e130947a10a40b3025816e1db4097004816a02c8c1a02589de0df82c63af8521025c0b204680b20048a7219e8c1a0da80e202c834e30d9096025858203e81b64cd944a54094f606788c205e80e60cd41b7337825256b86c280081b5094ccde17a940e0c281b7347821103ed89e54585ea57440b30388356306837e178893a02c82525e940b3038835600480b2306893a08489aa0da803696e80fa1c1815605288f634080ba55a8c365ea973617a81b65e387be22c8c8a15e40b300480b230680e215ca76e3288c8e1da861632984ce22a829218983560df85e205484c20bd80220a7839e37083be140840635b9a3a0f744076869a1629343bf004862613383be1019cde35b9ced101c01218984ce26184a2293860e10199650efc9861288a4e018994d0a7c16a6449c7671e9c5a7199c6e379843259b40b3306836a0bd801264980221c1815605480b236f8dc205a8a4e08fd92e13a992102cc76e1c1815605280120bd80220388356172829a0a785ba1a18e321a2847236080b21aa823d0e7c70a127850224f8d6635b9f8105bc0121bf84c1038c39e30680e205481560da82f60049a461de877200d8ca216080fa8a686861a4860e3cb898647985ba3138dc205b991a293439f00484ee0bd839e004439b809856a81f417305c839a13784d273d43870e184ea0ef9bbd1a3c4f61319d21111c44610c84d21a344471cf84de1c384466d8473f1a384466ee470f1c39d7511ddf7276e8502834445382f84e675d441b114847614084de1a3841a7bc44771c38406)) (q (ReplayFast.packedGroup 6 0x788812e03d9fc611383d29d0835a09d87de204a0ee82fa0e22c8a7c240d90428828f3a9f280ca06b85ce19340f7788a08680b8c0601c800a0ed8b7aa68a2563b88ef212da2063ffa0ee82f866283f85b216a9e6682985d607e85862b08d6e03340bf03c80be03d9fc502fc00a0b39da201f807a8219b266ca844e02f83d29d089ea0709e2209582d503dc00a03c82ce768807a82180f60709e2103dc07a03c80f688a8f0a821a0be01c82b2834874a15840f78218b7a82f8072a6ca7be83482b278840f301e800a12d96f1035c462091407b002807a0a091221e2407b01c800a80b807a1188466112a0be70ba0ee7f18936029a7e23bb8ef23938ffe035a0e22c887ee2eda9460b9813e79940d701c800a0268b6603da94679985b285ca0fd01edede0088aa6035807a70b40d70029ede031825e0a99da204a8c0601c80d67f18b7a895a7ca7888efe44d8ee683481620f140d7002807e00888ee9d3407b0029ede031825e0a99da26c99b2a03581be7f19e22016807a0c881b1035c07200282a62c5812a768407300280d60fd80f2031825e0a080d2768807278881c683a83f632a802283b88ee0f8872103cc00a03583f601c9e2203488f9035e0860fd80d670ba0be10f840a83ba8127f140d704ea08501cc3f601c9c2e03c80d682140f301c9c2e03c9bae08d40f31c480730fd800a02d807e0458072034a086087a0ee207800a0fd8072034a086087a0ee036c00a01fa81e02d811627a880aa7640d3031825e0a940730fd800a6c99b2a0349da200280720fda0ea01f80b6045872283b881639c40730fd800a6c99b2a01c80d3897825a9ed407300283f602d807e045881e01ac72283b400b7d9807200280da01a9c2e02d80f203483ed03cc3f61d0860283b406b10d84261008069036c0da07d9fc601c8c1607fa5f603c41ff9d79c2d07dc0da01c853e002807a3f240f30368c16821800a7d9a92e63f823d036dede0369c2e01c800a03c83ee01781f607f9fc602983e62fe913683483ca3bc90022d5822683b41ff13385120529b266caa90611784128998aa2008405f2de8b6e01741f703c9da201c9f6607da0ee6eb9fc607f8ee23b2a78107fe0be01c82627d941f70369c2e07d9f6503cc0da70b800a01c9f6603c823e09b8ec680b85fe7f19bae83b8b6e07dc63282f40f3031825e32a802211f88ea41140db03683ee01c80b6002807a9a940db01c80b600280d31af807b23a8021002c0727d9a0be002842210c83fe01ae086017e0ee6eb9fc5002c0720179c2e82f80b67d9807a799806a00280da03ca9ea034839683f8b3e83888169188082045892a249846e08640f30179c2e01c87a67f19f663b1a22a124894d036c00a7d9807a799806a01c805e70b80b683aa0ee2c98b6ea798ed23b685ca39d8ffe2ec87de1f9a0e20208b5e1eda4c60b5891209d81f6088400b7d9807a799806a9cf80720179c2e83a83ee01d805207d800a83b8b262dba9e63b48eda1728e763ff8bb21f787e692ea0e209d8b5e1ed8912088400b14f80c6002846e3b1825e034407b82f80720179c2e02d9f6601e80da83b80f23b181fe14f80c611b8116097881623741ff0179c2e01e807202d87a60b59fc607d81fe82985d62d48ee2094a206a0d40f3036a0ee0179c2e01e807202da22a00287a60b59fc601ea0be01c80f216ba0a608a8e3aa07846e821400b882a22a01ca02e14f80c66eb846e7f1825e00240f302d91fe0fe80f1036c0720179c2e83a9f662e88b262db82523b68ffe2eb8bb20b980da83f42537d9838e0e5806615d9da103cc2d601483ed036c7de1f9892e83840d30e29f65017c0727d980d201780da82180f20949bae7f1a0be423838a7d980723b1a22a098c492142425383aa0ee2c9915503ce0ea03c81da7684247031825d03ce0ea036a086098825201c814a6eb9fc60299f66100805e9b8a0e22cf87ea82f8246a1c80f1094df6601c9bae7f18402017a02e0fb8136094a7e23bb8e4e30180a603c88ca23f42637d9805e83aa0ee2c98b6e10d87f22418bb1036c1e283a4073788807282180da0729c2d094e0be091c27a0ec9e6508fc6760d9a0ee1c9a0e1036c0da01ca67e14f40730369e227d9823e70b8076091826e80b85323bfa1c23b9825283a82627f18ed69d3a0ee204a0be2c9a0e210c80728454263429a7bd094c24678880da09ba02e14c8f064008c0608f9c2e220a13283b8c621b28b7a7f1424797d80d908fc0da7889f6697d826e80b85323bfa1c219da0ee08f836606ae0e21c981ce83a40db7888c160918caa7d9a0ee1809da2036a0ee2db9f66768806630581aa11580c682f8b26097922291141ab7d9a0ee76880667f1a7be3b88ef23b28ffe911a0be7d9a0ee2c981aa09842477889da2071a0e908fc42e82f42372949fc5087c43e82f4163176a0bd04fc5b283f413b10ea0bd03dc7de1fb87b283840d710384427f1a8b283b40cb01f80f61138ade09a40c7004a5f61e240a303280c6147a5f6) (ReplayFast.packedGroup 6 0x2428b0a2b98c7a2a286e20c685362934077235807502fc00223a85f902ec0021a986a2167873102cd05e11e807902bc0921fb804502ac2f649c88ea31180aa02b8c8e0eb804e02940af23aa2e23119542004869e32fa76e235808102ac3761b78cbe3038c7a12983763678a721668dcd029ca8a49c8a7210a40870568055020c2ee69f40732f989e63429afe97fa3aa061406b04994b9018c06220b8011006c01a8ad86e697f8519015c6b2000976d00ad096004401b3668072004a1ea00a8a0e8d4801a01580161ab855a194806a44c814e433406b17d8142818405717d8c368af8cde3668a0e8a9aa6205a9a2a015401b00a801a162402b01a802a019406ba98800202080ae35780120468e0e00080ae45080863148c7631b8c7e166806a0668ac5021c00202b914212381322b14083000801226fa1ea01c865a126836e1688d2a02094e661a80221ada5fe49c94ba3378cfe49586822ef908a7ce963227f8cb22e88d7217c83f1020c00234a849a16889be0058622541a5fe00886ae49c94ba3378cfe49586822ef908a35c9f3a2e8807a27f8cb101cc01201c801600a80821c68086157a43614794ba3148c7e2188cde53fa8c2541408701c8e0e00a408301c8016525407300082a21f5803d01ac00201a94dd00fc0025d0403303a807900ac016004803200a950e87aa35253093368af8cde00580723a08bbe3479256542402b000a2a6554802a19240330008016004803200f824e1c6a4363148c7e07b403f0058012554913a064803e94f932a52d8a5a23480ee01e403300c86b100fc71e14e401300f8012020803e005914a16294f9020c03e1bc801200fc0025d740130048e0e38280220208002005914a53e867253286ae00f408300080123838e0a005914a53e867219f8d3a97f8549004c002004985101ec002043407708580fd01cc24a0c5406f81f9bfa1faa079019c00205140631b5a75a1fc8386048404b30584be14f403f49c867e2b140332a6802b00886ae77b401b0008d9a0e080260128376018a426342a23a170401300594f1000c03e00c802a9398a76006801297d81f2305800215c802aa858d0600a80ba5e995fa128862a5cd403f00c801229c8dd218980320068305000c02a0068012479876e000868600c853d000c5b616e80023058086041401b006817e15c803200f801207a854100fc032006802a1ca877a15b83a20e983f600f8da69a4aa1619680121cea4e62b184fe46e85b200880661b18f5a0d58f3609d8d0219540672b18cde00aa126084876e1b3877a02e8356a61956a0af80669069735019ceb22ef83b900fc5aa00c8ac500ac02a52580322b18d1e02e975100ac07201b801a00880121ad80322b18c6a062803e00a94a900fc19600c80120c1a5f6069851202c801e00f876a1cd91860cb806501cc06e00681820048032083a5f61da822d01be5ba00c8ac60049a4615ca5f6062854216c83aa12a851232c8cba11a8bee23c88b20a2806d01ac01602b9861019cd1e08e40634b38016458405f4429c25016c2da0184053199a441003dd061399f89002c022014800e821800a83e805a70b81ca0759e22768889a38b405b0168076014800e821800a83e8c9223ba0ee97da75e4bd84f2788844e7f1a0be1d880c1016c052003a086002a0fa768854207087567884053003a08683a81de76881d278881e207f400f031800a83e807270b8c9683b800a83e8c9a01e9e2202d80527f18b7201a800a83e80a60179da283a9ede44da0d202a9f660fb8066911a7a23b18eda196a22a33a8ffe82f85da18e805a003a0e215f808282985960b540ab118810d01ac00a83e8052325806901ec05e768800a01ea0f9029c05e768800a83e825e01c9c2e11883ee1219e2201ec1c602a40730179da20028869017dede0179c2e97d80527f1a0be10580a6002a0fa20da02e0a99f6601ca0ee01e9e2244da0d217683c23b88eca19b407b1ae81a901cc6764128ec5017dede014800a83e8c9601ca0ee82f8d6e017407311880d1017e0ee1c8a0be7f18b7201d9f662c980ce44d8482834a0be7d985da9f383c5016cb261f98bb1014c00a83e8c9a014800a83e8aea70b8b9283a81ce78889fe8974053002a0fa2ba9c2e326a0ea076a5f6768400b01483460179c2e016805283a800a07681ce76880e6788405f01680d6002405b014a0ea01c800a6c99b2a01e9da202f81de076a08670b9ede0a0805e118807e02d913680ba81e045a0be8348c0604a89ea0a584960168efe7f18ee69f540bf01e9da2014a0ea0719e2101ec05283a800a0a9a08601e81d2788407b00282a60148c5201e9c2e32d800a014846a036407b00282a602f40530149c2e01e80bf82181d676881ca788813688d8009014c00a01480f22c140530149fc603280b601ea08602fa02e3018542002807e1e887421f7881283ba0e22c880e60f64053002837601e80be15080ca014807e6c99b2a11383d29d089ea09540cb01e80be80b800a01f8072))) (q (q (ReplayFast.packedGroup 6 0x729400b001804600280fa00e8dd29e48ac63688da63678cde0128022000806a32c8036187403b002803300180461be8541002c00a004c006011a5f6013400b97d8032002800600e83a20009096004810e01780ae025405f00e83a200c80460009096043801200d80d6001884e0a4815210a8626017816a029403b00e9096000403b311826a007803200180120208d0a01e805615580ea0d240330dd8c3e0018046327803a3ed808e0198552149800a00c8091020c00a001804637382fa01e80ea02440672bc8cfe1ba404312d804d00ecc3e2f2819d008cb4e02884b1001e5f60328022118846601b800600e81b6000816a42580fe010403b00180ca00884620028466329809e0ca8d6e00086ee015400701186260018ca63744007189802201b80460018dd62d8803a026a84500ec0ca11980b6118800a0198042004850e037400701b80ca00884620018626119a76e1d980bd008c06e0118082189a5f63748ca600e808a008408397d808102fc066010801206f967502dc3ce844408b0a4815218984ce011831202d8502658842901bc06e235801101cc66a000406f00088b68f440670328462119882d011ca7200040437709b82771882e02240271bc80030009dee97d800277ba53e03282fe163807204780ca01e80c62959051006c8d603a8ba642688063e98cde3998c5a52e400303c801a40980d200086f60b0816a97d9cad000d0260008075006c0420098022015aa22383801a1ad803d006c02297faa2238380ce17180468ad801a0364047008a5fea888e0e03385c61b3aa621d780be223806601b4043038802701580260058df1009c0f2009806603d4027011804200983760df830d038cd064dd839203b40df436a10d02dd95e1408311016c10201640a765987ee656405f00298de13d8699003d4a200580b5002e5f6002800e0fb81ea008400f017800e037400b01780de002800f32980a5002c02207a80de017800a3e6800e0028caa21581b5003c00a038800e03980de40c841e04140e3037844a03240a732880a5017c02297d80de03283f6038805e00880e207a405f0fb844a01740e3037811a03887a9046c1ba00840df97d80dd045c0d614a40e34258021037c33a037854205280e200840df0ce80de14983ad037c116039845a327809600888ee004a21a03787ee2dd41171498339037dbfa037a081043e5629158ac5041c05e00840ff06e87a9017c05e01e89fe11fa5f603f816a767a71e0159546004a21a1fb9d9503fe5f6039c16a6dd405f3288caa325802200280360399bd670c9c262ff85666e48e2e01740e73288caa8b8807a27f84662fb8ac6004a56697d824207687ea76540df1fba079029c82e0488011028cbca129408b1fb8011013c3ae649804e10a406b0228fb609a8ae2346a14612f8171000c0020b0404797f806900ec0de0294037082803500cc032004403700e80360fb88ea0118bce29c8f4a374a59625a8da2229813605d8026166404700d8ac500eca7200e837600d88ea2b18a0e2d885ed00ec04600e803623a80e602880ca118a26223a803600e8046039801232b80a21b688d606d40a332d8486150400300080a103dc0020dc40f30008d4503bc00216440db00082b5035c00226240d3000835d033c00245040cb000825d031c0020d840c3000835102fc00253740bb000985d02dc0025d840b3000972502ac0024e84077000949901bc00250f40630009561014c0025dc404723a80362aa896a2f388a500ec8ea91ca34a00e8046212805211a846688d808d014cb4e2fd8c562e288ad011c8ea91b88a500ec8ea00e8aaa2788ab23258c7a31c8b4e00d8a8a00086e20dd8352068831a153a7a288d854100ec20a00ea34a2d388ea91c803615084662fd8bce965403b23a80363f08cb900dc00223a805232180621a780360c9a1921cb92723698f4a149896a2288a46a22403729c88ea0148c86238869e2d08aaa25a89e2924803602d811e6ff8bca11a85ca18285b500dc05232188ea2aa896a2288a46290896200d80a61a840372a288ea0148aaa2588c8625a88a229083d623880128b887aa328803601b927297d84da8ce403700087aa49c91be97d80460eb80361d1827216a8039014c00286488ea02aa262004a2e21ea8052323869e9db806244d817a29c8aaa91c85fa25a89e20c688a229086a201d40632ad8ab225a913d014ca7200080aa02c80be23a8cbe898a2e21eaa1922aa896225a80c201880a602e872e1cc8052167a87502ec06223a8ab202f80aa0c984ae023405300088ea32f8ab217e8db686488ea0c9831e014808d018c8ea02aa2628b887aa32f8aaa25a806249c405302ea3820144063177806102cc37a0dd80b1030cc7a30380c502fc8ea32f8c7a30380aa898a2e21ea801205e80be29c8aaa91c896a27880c2a4a80c70ba84a61778b5a01840c300088ea02aa262004a2e2864807718683ea25980764e840bf29c88ea32f8ab22aa896a25c80be030a6b622940c3) (ReplayFast.packedGroup 4 0x680b9003cb0600b8001002c00a007800e3478021003c056003801625980aa02c862e8e68cde008400f002801602a803a38980320b2800287a805236580223378d1e00d8a0629a800e23d810a063403b00080160818216a4d8a0500cd496005803d00bc0060a340230048ac5007c00677b40130019271002e352000400797d8032000800a0048022306815e007802e0019096044400701180120088a8a00ea5f600186ee0158042012804e36f816a127404f306815e05483aa14a869613d9965010c04600280120088c1a05780422ab86ee015829a2a2803a97d80061c28dbe0798529012c022004803a001804635b804e13d9aba012852d013e5f6008801200e80461279936012cdbe045404327689e20804023008a5f6001803a0118dce0568d0a015402397d80060eb8b5a002807e09a803a0bf8da23678dbe1748085004c03a001a5f60bf800a0118da6004807e010802200b804a15185aa8b9404b0b780d62d6807e09a844e0bf8c1a0558a4e25e8c8a0594023002800697d82fe0048b5a01f826a016829200e800697d8022a818085010c04a001a5f601b8041012cda60a481520558071010c39a05b84f61319d2900ec00697d800a0118041008c0c6)) (q (ReplayFast.packedGroup 1 0x2c076001c006002802a000400b000800e29b89ca002801608c80c22ab401790f800f005800a018801e0158002005800e01e80ea3788036) (ReplayFast.packedGroup 0 0xa000802600485f600194b1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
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
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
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
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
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
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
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
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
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
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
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
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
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
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2331:=zu 45 0 [44,47,37] (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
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
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3288:=zl 63 0 [62,61,55,47,31] (by decide)
  have Z3289:=zl 63 0 [62,59,55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3361:=zb 4 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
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
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3587:=zb 27 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3604:=zb 29 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3645:=zb 34 2 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  intro h8 h16 h23 h38 h64 h72 h78 h87 h90 h92 h94 h102 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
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
  have good : Claims4 f s33981 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 44 5 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z992,(zp true [11,35,47] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1862,(zp true [26,59,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z181,(zp true [11,41] [16] 1 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z181⟩,⟨Z1112,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u126 Z2983 126),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z455,(zp true [21,47] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1404,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u23 23) u87 87),Z1404,Z1404⟩,⟨bk45.1.2.2.1.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 Z3270 64),(zp false [6,20,53] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z724,(zp true [41,59] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1602,(zp true [21,38,59] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3524,(zp false [17,18,51] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 51 3 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1008,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨(R u45 (R u38 Z1892 38) 45),(zp true [28,47,59] [] 0 0 (by decide)),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u126 Z2769 126),(zp false [3,33,39] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1145 u94 94),(zp true [14,21,35] [] 0 0 (by decide)),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2206,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2206,Z2206⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (R (zp true [22,41] [16] 1 0 (by decide)) u23 23) u87 87),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R Z1434 u26 26),(zp true [19,35,47] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk109.1.2.1.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3328,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z809,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u23 23) u87 87),Z809,Z809⟩,⟨Z1627,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u23 23) u87 87),Z1627,Z1627⟩,⟨bk113.1.2.2.1.1,(zp false [30,54] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3587,(zp false [17,24,53] [] 0 0 (by decide)),Z3587,Z3587⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 57 5 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨(R Z1040 u92 92),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2006,(zp true [35,41,47] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2839 u87 87),(zp false [5,9,20] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [14,26] [16] 1 0 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1276 u26 26),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [26,47] [16] 1 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1492,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u23 23) u87 87),Z1492,Z1492⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [20,24] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3433,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,21,31] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [22,35,59] [] 0 0 (by decide)) u23 23) u87 87),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,5,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3633,(zp false [17,51,57] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 63 3 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z1096,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨(R u38 (R u8 Z2053 8) 38),(zp false [3,9] [40] 1 0 (by decide)),(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,⟨(R (R u120 Z2892 120) u128 128),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u8 Z356 8),(zp true [19,31] [32] 0 1 (by decide)),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R u90 Z1357 90) u92 92),(zp true [14,41,59] [] 0 0 (by decide)),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,33] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u126 Z3201 126),(zp false [5,33,39] [] 0 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [31,41] [32] 0 1 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [21,28,47] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3467,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R Z957 u23 23),(zp true [11,26,35] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,28,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2659 120),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3680,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 47 2 (by decide)),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk1.1.1.2.2.2.1⟩,⟨Z996,(zp true [11,38,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1876,(zp true [28,31,47] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z189 u72 72),(zp true [11,59] [16] 1 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R Z189 u72 72)⟩,⟨Z1122,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1122,Z1122⟩,⟨Z2155,(zp false [5,6] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨(R u90 Z2988 90),(zp false [5,20,23] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z470,(zp true [21,62] [16] 1 0 (by decide)),Z470,Z470⟩,⟨(R Z1410 u92 92),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2312 45),(zp false [17,23] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [47,62] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1610,(zp true [21,41,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u113 Z2521 113),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3547,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 53 1 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1019,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1019,Z1019⟩,⟨(R u38 Z1950 38),(zp true [31,35,47] [] 0 0 (by decide)),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2787,(zp false [3,39,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1212,(zp true [14,21,59] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,30] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [22,59] [16] 1 0 (by decide)) u23 23) u87 87),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1438,(zp true [19,38,47] [] 0 0 (by decide)),Z1438,Z1438⟩,⟨Z2329,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z2329,Z2329⟩,⟨Z3361,(zp false [9,20,30] [] 0 0 (by decide)),Z3361,Z3361⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(zp true [11,14,59] [] 0 0 (by decide)),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u64 Z1634 64),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u23 23) u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.2.2.2.2.1,(zp false [39,57] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3598,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3598,Z3598⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 8 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R Z1064 u23 23),(R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2021,(zp true [35,59,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u120 Z2872 120),(zp false [5,9,30] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u8 Z304 8),(zp true [14,31] [32] 0 1 (by decide)),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u90 Z1284 90),(zp true [14,28,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3105,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z591 u16 16),(zp true [26,62] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1507,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u23 23) u87 87),Z1507,Z1507⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3439,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z3439,Z3439⟩⟩,⟨⟨Z906,(zp true [11,21,59] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [22,38,59] [] 0 0 (by decide)) u23 23) u87 87),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3651,(zp false [18,23,24] [] 0 0 (by decide)),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z141⟩,⟨Z1100,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨(R u38 Z2060 38),(zp false [3,18] [40] 1 0 (by decide)),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z363 8),(R (R (zp true [21,22] [32] 0 1 (by decide)) u23 23) u87 87),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1361,(zp true [14,59,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.2.2.1.1,(zp false [9,57] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(zp false [5,51,53] [] 0 0 (by decide)),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [31,59] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1573,(zp true [21,31,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3493,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R Z962 u23 23),(zp true [11,28,31] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,35,38] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2663,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2663,Z2663⟩,⟨Z3688,(zp false [18,33,39] [] 0 0 (by decide)),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 47 5 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z1000,(zp true [11,47,59] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1883,(zp true [28,35,47] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z193 u72 72),(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1128,(zp true [14,19,31] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z2178,(zp false [5,17] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2999,(zp false [5,20,30] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z483 u26 26),(R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1420,(zp true [19,28,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk109.2.1.1.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3317,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z755,(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z755,Z755⟩,⟨(R Z1619 u87 87),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3557,(zp false [17,20,54] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 3 (by decide)),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.2.1.2.1⟩,⟨Z1027,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1027,Z1027⟩,⟨(R u38 Z1961 38),(zp true [31,38,47] [] 0 0 (by decide)),(R u38 Z1961 38),(R u38 Z1961 38)⟩,⟨(R (R Z2810 u23 23) u56 56),(zp false [5,6,23] [] 0 0 (by decide)),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u8 Z261 8),(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,39] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u64 Z3063 64),(zp false [5,23,57] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [22,62] [32] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1468,(zp true [19,41,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u45 (R u38 Z2334 38) 45),(zp false [18,33] [40] 1 0 (by decide)),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3395,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(zp true [11,19,35] [] 0 0 (by decide)),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u64 Z1643 64),(R (R (zp true [22,31,38] [] 0 0 (by decide)) u23 23) u87 87),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,5,17] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3604,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 7 (by decide)),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨Z1076,(R (R (R (zp true [13,22,38] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1076,Z1076⟩,⟨Z2043,(zp true [41,47,59] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2879 120),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z341,(zp true [14,47] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1306,(zp true [14,31,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,51] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z609,(zp true [28,41] [32] 0 1 (by decide)),Z609,Z609⟩,⟨(R Z1516 u94 94),(zp true [21,26,38] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2476,(zp false [20,51] [40] 1 0 (by decide)),Z2476,Z2476⟩,⟨Z3455,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3455,Z3455⟩⟩,⟨⟨(R u90 Z923 90),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u23 23) u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u38 Z1749 38),(R (R (zp true [22,41,62] [] 0 0 (by decide)) u23 23) u87 87),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨Z2628,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2628,Z2628⟩,⟨Z3656,(zp false [18,23,51] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zp true [11,21] [16] 1 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u8 Z158 8)⟩,⟨Z1104,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z2080,(zp false [3,24] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨(R (R Z2968 u26 26) u62 62),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u8 Z372 8),(zp true [21,28] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1371,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z1371,Z1371⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u64 Z3213 64),(zp false [6,17,23] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [35,47] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1579,(zp true [21,31,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.1.2.2.1,(zp false [24,54] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3500,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R Z983 u87 87),(zp true [11,28,59] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1838,(zp true [26,35,62] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨Z2669,(zp false [3,20,23] [] 0 0 (by decide)),Z2669,Z2669⟩,⟨Z3712,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 48 5 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨Z1004,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨Z1887,(zp true [28,38,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2731,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z218,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z218,Z218⟩,⟨Z1137,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u23 23) u87 87),Z1137,Z1137⟩,⟨Z2202,(zp false [5,23] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 Z501 90),(R (R (zp true [22,31] [16] 1 0 (by decide)) u23 23) u87 87),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1430,(zp true [19,31,47] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk109.2.1.1.1.2,(zp false [17,39] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3322,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩,⟨⟨Z773,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨(R Z1623 u87 87),(R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3582,(zp false [17,23,51] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 57 0 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.1⟩,⟨(R Z1036 u92 92),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u38 Z1966 38),(zp true [31,41,62] [] 0 0 (by decide)),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u120 Z2816 120),(zp false [5,6,39] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zp true [14,21] [16] 1 0 (by decide)),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u120 Z1245 120),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,54] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3076,(zp false [5,24,53] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z559,(zp true [26,31] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1473,(R (R (zp true [21,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z1473,Z1473⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [18,54] [40] 1 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3415,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,19,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3616,(zp false [17,30,53] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 62 2 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),bk1.2.1.1.1.2.2⟩,⟨(R Z1091 u87 87),(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2048,(zp false [3,5] [40] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(zp true [14,62] [16] 1 0 (by decide)),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1353 90),(zp true [14,35,62] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,24] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [5,30,39] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z616 u92 92),(zp true [28,59] [32] 0 1 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1522,(zp true [21,26,62] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨(R Z2485 u128 128),(zp false [20,54] [40] 1 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3462,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z3462,Z3462⟩⟩,⟨⟨Z932,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u23 23) u87 87),Z932,Z932⟩,⟨(R Z1780 u102 102),(zp true [26,28,38] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2651 u56 56),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3674,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z165,(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z165⟩,⟨Z1108,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨(R (R Z2097 u72 72) u102 102),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u126 Z2973 126),(zp false [5,17,53] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(zp true [21,41] [16] 0 0 (by decide)),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1397,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u87 87),Z1397,Z1397⟩,⟨Z2294,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z2294,Z2294⟩,⟨(R Z3260 u128 128),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(zp true [35,62] [32] 0 1 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1588,(zp true [21,35,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3506,(zp false [17,18,20] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨(R Z988 u87 87),(zp true [11,31,47] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1856,(zp true [26,41,59] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2674,(zp false [3,20,57] [] 0 0 (by decide)),Z2674,Z2674⟩,⟨Z3721,(zp false [20,23,51] [] 0 0 (by decide)),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 4 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z993,(zp true [11,35,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1863,(zp true [28,31,35] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.2.1.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z182,(zp true [11,41] [32] 0 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z182⟩,⟨Z1113,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1113,Z1113⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u126 Z2984 126),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z459,(zp true [21,47] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R Z1407 u92 92),(zp true [19,26,35] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk45.1.2.2.1.1,(zp false [17,20] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u64 Z3271 64),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [41,62] [16] 1 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1604,(zp true [21,38,62] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3525,(zp false [17,20,23] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 51 4 (by decide)),(zp false [20,33,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1009,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨bk109.1.1.2.2.2.2,(zp true [28,47,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u126 (R u120 Z2771 120) 126),(zp false [3,39,51] [] 0 0 (by decide)),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1146 u94 94),(zp true [14,21,38] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [5,29] [46] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [22,41] [32] 0 1 (by decide)) u23 23) u87 87),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1435 u26 26),(zp true [19,35,59] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk109.1.2.1.1.2,(zp false [17,54] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3339,(zp false [9,20,23] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z810,(zp true [11,14,28] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R u64 Z1629 64),(R (R (zp true [22,28,35] [] 0 0 (by decide)) u23 23) u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.2.2.1.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3589,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 2 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.1⟩,⟨(R Z1041 u92 92),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2017,(zp true [35,41,59] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u120 Z2867 120),(zp false [5,9,23] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(zp true [14,26] [32] 0 1 (by decide)),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R Z1278 u26 26),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,20] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3102 u92 92),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [26,47] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z1503,Z1503⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3434,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z883,(zp true [11,21,35] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [22,35,62] [] 0 0 (by decide)) u23 23) u87 87),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.2.2.1,(zp false [3,5,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3637,(zp false [18,20,23] [] 0 0 (by decide)),Z3637,Z3637⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 63 5 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1097,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨Z2054,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z2054,Z2054⟩,⟨Z2893,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z357 8),(zp true [19,35] [32] 0 1 (by decide)),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [14,41,62] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.2.2.1.1.1,(zp false [9,39] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R (R u126 Z3205 126) u128 128),(zp false [5,39,51] [] 0 0 (by decide)),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [31,47] [16] 1 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R (R Z1542 u26 26) u62 62),(zp true [21,28,59] [] 0 0 (by decide)),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨bk49.1.1.1.1.1,(zp false [23,51] [40] 1 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3488,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R Z958 u23 23),(zp true [11,26,38] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1807,(zp true [26,31,41] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R u120 Z2660 120),(zp false [3,17,39] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3682,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 47 3 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R u1 Z18 1)⟩,⟨Z997,(zp true [11,41,47] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1879,(zp true [28,31,59] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z190 u72 72),(zp true [11,59] [32] 0 1 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1124,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1124,Z1124⟩,⟨Z2175,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,⟨(R u126 Z2989 126),(zp false [5,20,24] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z472,(zp true [21,62] [32] 0 1 (by decide)),Z472,Z472⟩,⟨(R Z1411 u92 92),(zp true [19,28,41] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩,⟨⟨Z750,(zp true [59,62] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1611,(zp true [21,47,59] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨Z2522,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2522,Z2522⟩,⟨Z3550,(zp false [17,20,39] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,(zb 53 2 (by decide)),(zp false [20,54,57] [] 0 0 (by decide)),Z35⟩,⟨Z1021,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨(R u38 Z1955 38),(zp true [31,35,59] [] 0 0 (by decide)),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2801,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2801,Z2801⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u8 Z1213 8),(zp true [14,21,62] [] 0 0 (by decide)),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨bk43.1.2.2.1.2.1,(zp false [5,33] [40] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1439 u26 26),(zp true [19,38,62] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3392,(zp false [9,20,54] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R (zp true [11,19,22] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1636,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u23 23) u87 87),Z1636,Z1636⟩,⟨bk113.1.2.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3599,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 59 4 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R Z1065 u23 23),(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2026,(zp true [38,41,59] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u120 Z2873 120),(zp false [5,9,39] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u8 Z305 8),(zp true [14,35] [32] 0 1 (by decide)),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1286 90),(zp true [14,28,59] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z596,(zp true [28,31] [16] 1 0 (by decide)),Z596,Z596⟩,⟨(R Z1513 u94 94),(zp true [21,26,28] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [20,30] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3451,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z907 u26 26),(zp true [11,21,62] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1731,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u23 23) u87 87),Z1731,Z1731⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3652,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(zp true [11,14] [16] 1 0 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R u8 Z146 8)⟩,⟨Z1101,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨(R u38 (R u8 Z2062 8) 38),(zp false [3,20] [40] 1 0 (by decide)),(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,17,23] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u8 Z365 8),(zp true [21,26] [16] 1 0 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1362,(R (R (zp true [19,21,22] [] 0 0 (by decide)) u23 23) u87 87),Z1362,Z1362⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u126 (R Z3209 u94 94) 126),(zp false [5,51,57] [] 0 0 (by decide)),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31,62] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1575,(zp true [21,31,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3495,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z970,(zp true [11,28,35] [] 0 0 (by decide)),Z970,Z970⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,35,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2665 120),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3707,(zp false [18,51,53] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 48 0 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨Z1001,(zp true [11,47,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1884,(zp true [28,35,59] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z194,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z194,Z194⟩,⟨Z1131,(zp true [14,19,35] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z2195,(zp false [5,17] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨bk43.2.2.2.2.1.2,(zp false [5,20,33] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z484 u26 26),(R (R (zp true [22,28] [16] 1 0 (by decide)) u23 23) u87 87),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1421,(zp true [19,31,35] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.1.2.2.1.2,(zp false [17,30] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3318,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z758,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨(R Z1620 u87 87),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨bk49.1.2.1.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3572,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 54 4 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨Z1028,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨(R u38 Z1962 38),(zp true [31,38,62] [] 0 0 (by decide)),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R (R Z2811 u23 23) u56 56),(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1238,(R (R (zp true [14,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z1238,Z1238⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,51] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 Z3065 64),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u87 87),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1470,(zp true [19,47,59] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk45.2.1.2.1.2.2,(zp false [18,51] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3399,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,19,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1646 u16 16),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u23 23) u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.1.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3613,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 62 0 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨Z1077,(R (R (R (zp true [13,22,41] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1077,Z1077⟩,⟨Z2044,(zp true [41,47,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u120 Z2882 120),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(zp true [14,47] [32] 0 1 (by decide)),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1341 90),(zp true [14,31,59] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,17] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R Z612 u92 92),(zp true [28,47] [16] 1 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1517 u94 94),(zp true [21,26,41] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2479,(zp false [20,51] [46] 0 1 (by decide)),Z2479,Z2479⟩,⟨Z3456,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u90 Z924 90),(R (R (zp true [11,22,35] [] 0 0 (by decide)) u23 23) u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1755,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u23 23) u87 87),Z1755,Z1755⟩,⟨Z2648,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2648,Z2648⟩,⟨Z3660,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u8 Z159 8)⟩,⟨Z1105,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨(R u120 Z2081 120),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2970 u26 26),(zp false [5,17,30] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(zp true [21,31] [16] 1 0 (by decide)),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1383,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u23 23) u87 87),Z1383,Z1383⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u64 Z3220 64),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z677,(zp true [35,59] [16] 0 0 (by decide)),Z677,Z677⟩,⟨Z1582,(zp true [21,35,38] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3501,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R Z984 u87 87),(zp true [11,28,62] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1849,(zp true [26,38,41] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u120 Z2671 120),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3715,(zp false [20,23,30] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 51 0 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨Z1005,(R (R (R (zp true [13,14,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1005,Z1005⟩,⟨Z1888,(zp true [28,38,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2734,(zp false [3,30,33] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1140,(zp true [14,21,26] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z2203,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z2203,Z2203⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,20,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u90 Z505 90),(R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1431,(zp true [19,31,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3325,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z774,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z774,Z774⟩,⟨(R Z1624 u87 87),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3583,(zp false [17,23,53] [] 0 0 (by decide)),Z3583,Z3583⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 57 1 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.2⟩,⟨(R Z1037 u92 92),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u38 Z1967 38),(zp true [31,59,62] [] 0 0 (by decide)),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u120 Z2818 120),(zp false [5,6,51] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(zp true [14,21] [32] 0 1 (by decide)),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1248 u72 72) u87 87),(zp true [14,26,28] [] 0 0 (by decide)),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,9] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3080,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3080,Z3080⟩⟩,⟨⟨Z565,(zp true [26,35] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1477,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u23 23) u87 87),Z1477,Z1477⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [18,57] [40] 1 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3417,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,21,22] [] 0 0 (by decide)) u23 23) u87 87),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R (zp true [22,35,38] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3617,(zp false [17,33,39] [] 0 0 (by decide)),Z3617,Z3617⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 5 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z1093,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨Z2049,(zp false [3,5] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R u120 Z2889 120),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(zp true [14,62] [32] 0 1 (by decide)),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(zp true [14,38,41] [] 0 0 (by decide)),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [5,30,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z617 u92 92),(zp true [28,62] [16] 1 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1527,(zp true [21,28,35] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨(R Z2486 u128 128),(zp false [20,57] [40] 1 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3463,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3463,Z3463⟩⟩,⟨⟨Z936,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z936,Z936⟩,⟨Z1781,(zp true [26,28,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2652,(zp false [3,17,18] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3675,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z175,(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z175⟩,⟨Z1109,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1109,Z1109⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,30] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u90 Z2976 90),(zp false [5,17,54] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z406,(zp true [21,41] [16] 1 0 (by decide)),Z406,Z406⟩,⟨Z1398,(R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z1398,Z1398⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R Z3261 u128 128),(zp false [6,18,30] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(zp true [38,41] [16] 1 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1591,(zp true [21,35,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3517,(zp false [17,18,23] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨Z989,(zp true [11,31,59] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1858,(zp true [26,41,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2678,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z2678,Z2678⟩,⟨Z3724,(zp false [20,23,53] [] 0 0 (by decide)),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 47 0 (by decide)),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z994,(zp true [11,38,41] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1873,(zp true [28,31,38] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk49.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z187,(zp true [11,47] [16] 1 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z187⟩,⟨Z1114,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u126 (R u90 Z2985 90) 126),(zp false [5,18,30] [] 0 0 (by decide)),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z460,(zp true [21,59] [16] 1 0 (by decide)),Z460,Z460⟩,⟨(R Z1408 u92 92),(zp true [19,26,47] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.1.2.1.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u64 Z3274 64),(zp false [6,23,39] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [41,62] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1605,(zp true [21,41,47] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3545,(zp false [17,20,24] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 51 5 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1016,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨bk109.1.1.2.2.2.1,(zp true [28,59,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u126 (R u120 Z2775 120) 126),(zp false [3,39,53] [] 0 0 (by decide)),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1147 u94 94),(zp true [14,21,41] [] 0 0 (by decide)),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,23,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [22,47] [16] 1 0 (by decide)) u23 23) u87 87),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1436 u26 26),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk109.2.1.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3351,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z813,(zp true [11,14,31] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1630,(R (R (zp true [22,28,38] [] 0 0 (by decide)) u23 23) u87 87),Z1630,Z1630⟩,⟨bk113.1.2.1.2.2.2,(zp false [30,57] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3591,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 59 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.2⟩,⟨Z1042,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z2018,(zp true [35,41,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2869 120),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z300,(zp true [14,28] [16] 1 0 (by decide)),Z300,Z300⟩,⟨(R u90 Z1281 90),(zp true [14,26,62] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z589,(zp true [26,59] [16] 1 0 (by decide)),Z589,Z589⟩,⟨Z1504,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u23 23) u87 87),Z1504,Z1504⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3436,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z3436,Z3436⟩⟩,⟨⟨(R Z904 u26 26),(zp true [11,21,41] [] 0 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,5,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3639,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [59] [16,32] 0 1 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.1⟩,⟨Z1098,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨(R u8 Z2056 8),(zp false [3,17] [40] 1 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u8 Z359 8),(zp true [19,47] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [14,47,59] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,51] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(zp false [5,39,53] [] 0 0 (by decide)),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [31,47] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R Z1545 u26 26) u62 62),(zp true [21,28,62] [] 0 0 (by decide)),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨bk49.1.1.2.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3489,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R Z959 u23 23),(zp true [11,26,47] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,31,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2661 120),(zp false [3,17,51] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3683,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 47 4 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨Z998,(zp true [11,41,59] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1881,(zp true [28,31,62] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z191,(zp true [11,62] [32] 0 1 (by decide)),Z191,Z191⟩,⟨Z1125,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u87 87),Z1125,Z1125⟩,⟨Z2176,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z2176,Z2176⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z477,(R (R (zp true [22,26] [16] 1 0 (by decide)) u23 23) u87 87),Z477,Z477⟩,⟨Z1418,(zp true [19,28,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u64 (R Z3289 u56 56) 64),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩,⟨⟨Z752,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨Z1614,(zp true [21,47,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3553,(zp false [17,20,51] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 53 5 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨Z1022,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨(R u38 Z1956 38),(zp true [31,35,62] [] 0 0 (by decide)),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2804,(zp false [5,6,17] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z244,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z244,Z244⟩,⟨(R u8 Z1215 8),(R (R (zp true [14,22,26] [] 0 0 (by decide)) u23 23) u87 87),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,33] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3047,(zp false [5,23,53] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [22,62] [16] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1466,(zp true [19,41,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3393,(zp false [9,20,57] [] 0 0 (by decide)),Z3393,Z3393⟩⟩,⟨⟨(R Z826 u78 78),(zp true [11,19,26] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u64 Z1638 64),(R (R (zp true [22,28,62] [] 0 0 (by decide)) u23 23) u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,5,9] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3601,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 0 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1067,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1067,Z1067⟩,⟨Z2032,(zp true [38,41,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u120 Z2876 120),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u8 Z307 8),(zp true [14,41] [16] 1 0 (by decide)),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u90 Z1287 90),(zp true [14,28,62] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2241 107),(zp false [6,30] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z602,(zp true [28,31] [32] 0 1 (by decide)),Z602,Z602⟩,⟨(R Z1514 u94 94),(zp true [21,26,31] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2435,(zp false [20,33] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨Z3452,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R Z908 u26 26),(R (R (zp true [11,22,26] [] 0 0 (by decide)) u23 23) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u38 Z1742 38),(R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u87 87),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3653,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u8 Z148 8)⟩,⟨Z1102,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨(R u38 (R u8 Z2064 8) 38),(zp false [3,20] [46] 0 1 (by decide)),(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,⟨Z2942,(zp false [5,17,24] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z366 8),(zp true [21,26] [32] 0 1 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1365,(zp true [19,21,28] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [35,38] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1576,(zp true [21,31,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u49 Z2505 49),(zp false [24,39] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z971,(zp true [11,28,41] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1833,(zp true [26,35,47] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u120 Z2666 120),(zp false [3,18,39] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3708,(zp false [20,23,24] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 48 2 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z1002,(zp true [11,59,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1885,(zp true [28,35,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (R (zp true [13,22] [16] 1 0 (by decide)) u23 23) u78 78) u87 87),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1133,(zp true [14,19,41] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z2198,(zp false [5,20] [40] 1 0 (by decide)),Z2198,Z2198⟩,⟨bk43.2.2.2.1.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 Z488 90),(R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1422,(zp true [19,31,38] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.2.1.1.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3319,(zp false [6,33,39] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨Z764,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1621,(R (R (zp true [22,26,35] [] 0 0 (by decide)) u23 23) u87 87),Z1621,Z1621⟩,⟨bk49.1.2.2.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3575,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 54 5 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.2⟩,⟨Z1031,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨(R u38 Z1964 38),(zp true [31,41,47] [] 0 0 (by decide)),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R (R Z2812 u23 23) u56 56),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨(R u120 Z1240 120),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,51] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3067,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,28] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1471,(zp true [19,47,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u45 (R u38 Z2338 38) 45),(zp false [18,51] [46] 0 1 (by decide)),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3412,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3412,Z3412⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,19,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1659,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u23 23) u87 87),Z1659,Z1659⟩,⟨Z2575,(zp false [3,5,23] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3614,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 6 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R Z1089 u87 87),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2046,(zp true [41,59,62] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u120 Z2885 120),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z348 u72 72),(zp true [14,59] [16] 1 0 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1342 90),(zp true [14,35,41] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.2.2.1.1,(zp false [9,18] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z614 u92 92),(zp true [28,47] [32] 0 1 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1518,(zp true [21,26,47] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R Z2482 u128 128),(zp false [20,53] [40] 1 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3458,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u90 Z926 90),(R (R (zp true [11,22,38] [] 0 0 (by decide)) u23 23) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1778 u102 102),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u23 23) u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R Z2649 u56 56),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3671,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (zp true [11,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u8 Z160 8)⟩,⟨Z1106,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨(R u120 Z2083 120),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [5,17,39] [] 0 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(zp true [21,31] [32] 0 1 (by decide)),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1384,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u23 23) u87 87),Z1384,Z1384⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3237,(zp false [6,17,39] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z688,(zp true [35,59] [32] 0 0 (by decide)),Z688,Z688⟩,⟨Z1584,(zp true [21,35,41] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3503,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z3503,Z3503⟩⟩,⟨⟨(R Z985 u87 87),(zp true [11,31,35] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1850,(zp true [26,38,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u120 Z2672 120),(zp false [3,20,33] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3716,(zp false [20,23,33] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 51 1 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1006,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1006,Z1006⟩,⟨Z1889,(zp true [28,41,47] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [3,30,39] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1142 u94 94),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2204,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z2204,Z2204⟩,⟨bk107.2.2.2.2.1.2,(zp false [5,20,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [22,35] [32] 0 1 (by decide)) u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1432,(zp true [19,31,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.1.2.2.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3326,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z775,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨Z1625,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u23 23) u87 87),Z1625,Z1625⟩,⟨bk49.1.2.2.2.2.1,(zp false [30,39] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3585,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 57 2 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨Z1038,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1038,Z1038⟩,⟨(R u38 Z1969 38),(zp true [35,38,41] [] 0 0 (by decide)),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u120 Z2819 120),(zp false [5,6,54] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (zp true [14,22] [16] 1 0 (by decide)) u23 23) u87 87),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1254,(zp true [14,26,31] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3099 u128 128),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z579,(zp true [26,41] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1489,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u23 23) u87 87),Z1489,Z1489⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [20,23] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3418,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3418,Z3418⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,21,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (zp true [22,35,41] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,5,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3618,(zp false [17,39,53] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 63 0 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk65.2.1.1.2.2.2⟩,⟨(R Z1094 u87 87),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u38 Z2050 38),(zp false [3,5] [46] 0 1 (by decide)),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R (R u120 Z2890 120) u128 128),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [19,22] [16] 1 0 (by decide)) u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [14,38,59] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk109.2.2.1.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z618,(zp true [28,62] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1533,(zp true [21,28,38] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3464,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),Z3464,Z3464⟩⟩,⟨⟨Z944,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u23 23) u87 87),Z944,Z944⟩,⟨(R Z1782 u102 102),(zp true [26,28,47] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2653 u56 56),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3677,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z176,(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z176⟩,⟨Z1110,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1110,Z1110⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,33] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u126 Z2978 126),(zp false [5,18,20] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [21,41] [32] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1399,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u87 87),Z1399,Z1399⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3262 u128 128),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(zp true [41,47] [32] 0 1 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1599,(zp true [21,38,41] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.1.1.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3519,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z990,(zp true [11,31,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1859,(zp true [26,47,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2681,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩,⟨Z3733,(zp false [20,23,57] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 47 1 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.2⟩,⟨Z995,(zp true [11,38,59] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1875,(zp true [28,31,41] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z188 u72 72),(zp true [11,47] [32] 0 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R Z188 u72 72)⟩,⟨Z1115,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1115,Z1115⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u90 Z2987 90),(zp false [5,18,53] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z466,(zp true [21,59] [32] 0 1 (by decide)),Z466,Z466⟩,⟨(R Z1409 u92 92),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u64 Z3283 64),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [47,59] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1608,(zp true [21,41,59] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.1.1.1,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3546,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 53 0 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1018,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨(R Z1939 u102 102),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2778 126),(zp false [3,39,54] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1201,(zp true [14,21,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk43.2.1.1.1.1,(zp false [5,30] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,23,33] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1437 u26 26),(zp true [19,38,41] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2328 109),(zp false [18,24] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z822,(zp true [11,14,41] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R u64 Z1632 64),(R (R (zp true [22,28,41] [] 0 0 (by decide)) u23 23) u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.2.1.2.2.1,(zp false [39,51] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3593,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 59 2 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.1⟩,⟨(R Z1063 u23 23),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2020,(zp true [35,47,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u120 Z2870 120),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u8 Z302 8),(zp true [14,28] [32] 0 1 (by decide)),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1283 90),(zp true [14,28,41] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [26,62] [16] 1 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1506,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z1506,Z1506⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3437,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z3437,Z3437⟩⟩,⟨⟨(R Z905 u26 26),(zp true [11,21,47] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.1,(zp false [3,6,23] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3645,(zp false [18,20,30] [] 0 0 (by decide)),Z3645,Z3645⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.2⟩,⟨Z1099,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨(R u8 Z2058 8),(zp false [3,17] [46] 0 1 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨bk113.2.2.2.1.2.2,(zp false [5,17,18] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u8 Z360 8),(R (R (zp true [21,22] [16] 1 0 (by decide)) u23 23) u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1360,(zp true [14,47,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,54] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(zp false [5,39,54] [] 0 0 (by decide)),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [31,59] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1572,(zp true [21,31,35] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.1.2.1.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3491,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z960,(zp true [11,26,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨bk107.1.1.2.2.1.2,(zp true [26,31,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2662,(zp false [3,18,23] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3684,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 10 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z999,(zp true [11,41,62] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1882,(zp true [28,35,41] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z192 u72 72),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1127,(zp true [14,19,28] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z2177,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2177,Z2177⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (zp true [22,26] [32] 0 0 (by decide)) u23 23) u87 87),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1419,(zp true [19,28,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.1.2.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z753,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z753,Z753⟩,⟨Z1617,(zp true [21,59,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.2.2.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3555,(zp false [17,20,53] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 54 0 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1025,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨(R u38 Z1959 38),(zp true [31,38,41] [] 0 0 (by decide)),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R (R Z2809 u23 23) u56 56),(zp false [5,6,20] [] 0 0 (by decide)),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z247,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z247,Z247⟩,⟨(R u8 Z1218 8),(R (R (zp true [14,22,28] [] 0 0 (by decide)) u23 23) u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2225 43),(zp false [5,39] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3052,(zp false [5,23,54] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [22,62] [16] 1 0 (by decide)) u23 23) u87 87),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1467,(zp true [19,41,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3394,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(zp true [11,19,28] [] 0 0 (by decide)),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u64 Z1640 64),(R (R (zp true [22,31,35] [] 0 0 (by decide)) u23 23) u87 87),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3602,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,(m.conC 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z88⟩,⟨(R Z1068 u23 23),(R (R (R (zp true [13,22,35] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2038,(zp true [38,59,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 Z2878 120),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u8 Z309 8),(zp true [14,41] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1293,(zp true [14,31,41] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2242,(zp false [6,51] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z604,(zp true [28,41] [16] 1 0 (by decide)),Z604,Z604⟩,⟨(R Z1515 u94 94),(zp true [21,26,35] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2457 u16 16),(zp false [20,39] [40] 1 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3454,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u90 Z920 90),(R (R (zp true [11,22,28] [] 0 0 (by decide)) u23 23) u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u38 Z1748 38),(R (R (zp true [22,41,59] [] 0 0 (by decide)) u23 23) u87 87),(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨Z2626,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩,⟨Z3654,(zp false [18,23,30] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(zp true [11,19] [16] 1 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u8 Z152 8)⟩,⟨Z1103,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨(R u8 Z2067 8),(zp false [3,23] [40] 1 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2946,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z369 8),(zp true [21,28] [16] 1 0 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1369,(zp true [19,21,31] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3211,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1578,(zp true [21,31,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3498,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z3498,Z3498⟩⟩,⟨⟨Z982,(zp true [11,28,47] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1837,(zp true [26,35,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u120 Z2667 120),(zp false [3,18,51] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3710,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 48 4 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨Z1003,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨Z1886,(zp true [28,38,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (R (zp true [13,22] [32] 0 1 (by decide)) u23 23) u78 78) u87 87),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1134,(zp true [14,19,62] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z2201,(zp false [5,23] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk43.2.2.2.2.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R u90 Z499 90),(R (R (zp true [22,31] [16] 0 0 (by decide)) u23 23) u87 87),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1423,(zp true [19,31,41] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,39] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3320,(zp false [6,39,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z772,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨(R Z1622 u87 87),(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3581,(zp false [17,23,39] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 9 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨Z1034,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨(R u38 Z1965 38),(zp true [31,41,59] [] 0 0 (by decide)),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u120 Z2815 120),(zp false [5,6,30] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u38 Z267 38),(zp true [14,19] [32] 0 1 (by decide)),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u120 Z1242 120),(R (R (zp true [14,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨bk107.2.1.1.1.1,(zp false [5,53] [40] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3070 64),(zp false [5,24,51] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,28] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1472,(zp true [19,59,62] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk109.2.2.1.1.1,(zp false [18,53] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3413,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3413,Z3413⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (zp true [22,31,59] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,5,24] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3615,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 62 1 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),bk1.2.1.1.1.2.1⟩,⟨(R Z1090 u87 87),(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2047,(zp true [47,59,62] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(zp true [14,59] [32] 0 1 (by decide)),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1343 90),(zp true [14,35,59] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.2.1.2.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [5,30,33] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z615 u92 92),(zp true [28,59] [16] 1 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1521,(zp true [21,26,59] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R Z2484 u128 128),(zp false [20,53] [46] 0 1 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3460,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u90 Z927 90),(R (R (zp true [11,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1779 u102 102),(R (R (zp true [22,59,62] [] 0 0 (by decide)) u23 23) u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2650 u56 56),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3672,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z161,(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z161⟩,⟨Z1107,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨(R u120 Z2092 120),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R Z2972 u26 26) u62 62),(zp false [5,17,51] [] 0 0 (by decide)),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(zp true [21,35] [32] 0 1 (by decide)),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1385,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u23 23) u87 87),Z1385,Z1385⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z3258 u128 128),(zp false [6,17,53] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(zp true [35,59] [32] 0 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1585,(zp true [21,35,47] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3505,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3505,Z3505⟩⟩,⟨⟨Z986,(zp true [11,31,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1853,(zp true [26,41,47] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2673 120),(zp false [3,20,39] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3719,(zp false [20,23,39] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 51 2 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1007,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨Z1890,(zp true [28,41,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u126 (R u120 Z2762 120) 126),(zp false [3,30,51] [] 0 0 (by decide)),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1143 u94 94),(zp true [14,21,31] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2205,(R (zp false [5,29] [40] 0 0 (by decide)) u94 94),Z2205,Z2205⟩,⟨bk107.2.2.2.1.2.2,(zp false [5,23,24] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z512,(R (R (zp true [22,38] [32] 0 1 (by decide)) u23 23) u87 87),Z512,Z512⟩,⟨Z1433,(zp true [19,35,41] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3327,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3327,Z3327⟩⟩,⟨⟨Z776,(zp true [11,14,21] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1626,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u23 23) u87 87),Z1626,Z1626⟩,⟨bk49.1.2.1.1.2.2,(zp false [30,51] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3586,(zp false [17,24,30] [] 0 0 (by decide)),Z3586,Z3586⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 57 3 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨(R Z1039 u92 92),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1996,(zp true [35,38,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2821 120),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (zp true [14,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1275 u26 26),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.1.2.2.1.1,(zp false [6,17] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [26,41] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1490,(R (R (zp true [21,22,35] [] 0 0 (by decide)) u23 23) u87 87),Z1490,Z1490⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [20,23] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3432,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3432,Z3432⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,21,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1678,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u23 23) u87 87),Z1678,Z1678⟩,⟨bk49.2.1.1.1.1,(zp false [3,5,33] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3620,(zp false [17,51,53] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 63 2 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk65.2.1.2.1.1⟩,⟨Z1095,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨(R u38 Z2051 38),(zp false [3,6] [46] 0 1 (by decide)),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u8 Z354 8),(zp true [19,26] [32] 0 1 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(zp true [14,41,47] [] 0 0 (by decide)),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,30] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u126 Z3189 126),(zp false [5,30,57] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [31,35] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1540 u26 26),(zp true [21,28,41] [] 0 0 (by decide)),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨bk49.1.1.1.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3465,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z3465,Z3465⟩⟩,⟨⟨Z945,(zp true [11,26,28] [] 0 0 (by decide)),Z945,Z945⟩,⟨Z1784,(zp true [26,28,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R Z2654 u56 56),(zp false [3,17,23] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3679,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z177,(zp true [11,35] [32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z177⟩,⟨Z1111,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,39] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u126 (R u90 Z2979 90) 126),(zp false [5,18,23] [] 0 0 (by decide)),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [21,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1403,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z1403,Z1403⟩,⟨bk45.2.1.1.1.1,(zp false [17,18] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3263,(zp false [6,20,39] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R Z697 u16 16),(zp true [41,59] [16] 1 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1601,(zp true [21,38,47] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3521,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩,⟨⟨Z991,(zp true [11,35,41] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1861,(zp true [26,47,62] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3735,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
