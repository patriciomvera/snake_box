import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s40291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 96766418878476) (lf 57349)) (node (lf 125906229502117) (lf 1144026468625399884) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 112163071557662) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388457) (lf 1135043459230400588) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 84122371432581) (lf 3359103) (lf 91270202982438) (lf 84122371432581)) (node (lf 130304007577771) (lf 9150341744470226436112) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178595473) (lf 1008911880922333224) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 1004399483322499084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26939175854089) (lf 12080930846) (lf 8560090982201348735014) (lf 26939175854089)) (node (lf 8929043885775664726162) (lf 9372062961325334003728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120901657) (lf 1144027566593523790) (lf 8120901657) (lf 8120901657)) (node (lf 9298276040563618513076) (lf 1044957720103157796) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3691192343) (lf 100067639058486) (lf 130854635290686) (lf 3691192343)) (node (lf 17047216310) (lf 9150503878454858579992) (lf 17047216310) (lf 17047216310)) (node (lf 1013431976446263456) (lf 1144019870683217974) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555359906676926) (lf 14966833214) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 792721504877281294) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1117015865977405536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 1080977167783411742) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 1135030265627541588) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 98966986424336) (lf 114359947362360) (lf 13624254603)) (node (lf 7449485355) (lf 1008905282241953808) (lf 7449485355) (lf 7449485355)) (node (lf 1728707) (lf 1135023665604886568) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 950340894765252622) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88520417992841) (lf 136347495456798) (lf 97867943788586) (lf 88520417992841)) (node (lf 93694038668630720082395158) (lf 810740302104297496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 105565331554358) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 1004399485335765034) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573011789929414664) (lf 16912908451) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 46734412128261) (lf 9371954879332323426328) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 9371954895824997842998) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 15571083368) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 8781442890692871716878) (lf 13221601413)) (node (lf 57727112224777) (lf 810731505474273296) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 138555109081118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 1144052859924365424) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95117487743109) (lf 138549405024272) (lf 6494001601647080685604) (lf 95117487743109)) (node (lf 7449600015) (lf 954868683783176208) (lf 7449600015) (lf 7449600015)) (node (lf 974937) (lf 116560313548884) (lf 974937) (lf 974937)) (node (lf 1085498367919390896) (lf 14966439950) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7674638247921714299016) (lf 105564391890984) (lf 1062946276330897456) (lf 7674638247921714299016)) (node (lf 1107989974220062870) (lf 1116987275789402136) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 927853685504589900) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933528) (lf 1004410480854859824) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 172045) (lf 1080971125167358006) (lf 172045) (lf 172045)) (node (lf 1695943) (lf 1116985074618007582) (lf 1695943) (lf 1695943)) (node (lf 15638241445) (lf 1080977173152399438) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 747672308692598792) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 6494001592850987663380) (lf 11208417415)) (node (lf 1044931881915957412) (lf 918813493921300496) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62128917192783) (lf 954862088324022312) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574823) (lf 950367282642059272) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080497675) (lf 954852741401444376) (lf 104464611000356) (lf 2080497675)) (node (lf 132503030833297) (lf 9150512881256066826256) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728711) (lf 113262583971918) (lf 1728711) (lf 1728711)) (node (lf 139104933028083) (lf 14966587448) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99516071190675) (lf 12886310979) (lf 8707718984583891894322) (lf 99516071190675)) (node (lf 1564735) (lf 7822239225953552613400) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 1117015864970772576) (lf 778271) (lf 778271)) (node (lf 139105000128748) (lf 14161428530) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 417827) (lf 131954281152579) (lf 417827) (lf 417827)) (node (lf 15638077577) (lf 112162266251294) (lf 15638077577) (lf 15638077577)) (node (lf 16040911015) (lf 138555109671032) (lf 16040911015) (lf 16040911015)) (node (lf 3244337) (lf 7674512144379207122956) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 9395699724) (lf 1204357)) (node (lf 8412526040113556504708) (lf 138552291123278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162635) (lf 131954281152542) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803241) (lf 8855392031758801862734) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10268778629) (lf 3473791) (lf 11141382182) (lf 10268778629)) (node (lf 97318390243469) (lf 819749699845537808) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 1144019869743693864) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788374734) (lf 1004407179904008204) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 44531361882121) (lf 12886237214) (lf 8781505954281794551846) (lf 44531361882121)) (node (lf 134702322573477) (lf 98966247292952) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368537) (lf 138552693588052) (lf 14564368537) (lf 14564368537)) (node (lf 9298276040562678857908) (lf 1004396186532397094) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3691241495) (lf 13087801524) (lf 130857453863016) (lf 3691241495)) (node (lf 12953567392) (lf 8265069170114444247064) (lf 12953567392) (lf 12953567392)) (node (lf 1892581) (lf 1135019268497834038) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 1062972120760156228) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 936836692953399310) (lf 4630585349)) (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629901) (lf 1008922871206674462) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 9372026969911710318676) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 105564056190992) (lf 936853186835775550) (lf 11476885643)) (node (lf 4228259855) (lf 1144013271063314448) (lf 4228259855) (lf 4228259855)) (node (lf 64327135043605) (lf 1135030262674751528) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 1004396184921784334) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88520417976457) (lf 16913031198) (lf 7674701312056231444522) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 8264898033328603856920) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 1080963978207559734) (lf 1810587) (lf 1810587)) (node (lf 66528440295481) (lf 1044957720505810986) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88520954929301) (lf 139650057355331) (lf 88520954929301) (lf 88520954929301)) (node (lf 15369609413) (lf 1135043455740739608) (lf 15369609413) (lf 15369609413)) (node (lf 7315726437) (lf 1135043457754005558) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 15973736558) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 936826793187803150) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 7600743184681767469072) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 819749701456150568) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057627309) (lf 1004379691844468744) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918813498284261508) (lf 1144021517400522768) (lf 91270471270436) (lf 918813498284261508)) (node (lf 11142328850567661928462) (lf 138551351181328) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 679959) (lf 16912908460) (lf 679959) (lf 679959)) (node (lf 7852679219) (lf 950356288330924052) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 1008913530189774888) (lf 8707718983484380266544) (lf 1204243)) (node (lf 66524279021593) (lf 105565197107224) (lf 66524279021593) (lf 66524279021593)) (node (lf 761941) (lf 1117004869854494796) (lf 761941) (lf 761941)) (node (lf 8523833451) (lf 1062965522348212272) (lf 8523833451) (lf 8523833451))) (node (node (lf 1288081174635470862) (lf 112163072270412) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 13893165191) (lf 100067101294622) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 1008922877649223764) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 792708304966385672) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271623) (lf 3228021) (lf 96766955749396) (lf 13745036271623)) (node (lf 1044931881915941000) (lf 1116971880478392336) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 53331750395921) (lf 138550546071592) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523751535) (lf 1062972116733624328) (lf 8523751535) (lf 8523751535))) (node (node (lf 113809185431691) (lf 1080971123154092056) (lf 6567806593440074252326) (lf 113809185431691)) (node (lf 132504104607889) (lf 8855391997673941401616) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023647) (lf 136352328155256) (lf 2023647) (lf 2023647)) (node (lf 139104664576181) (lf 122609506451536) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108257235077) (lf 116559776604244) (lf 127555295051826) (lf 117108257235077)) (node (lf 516127) (lf 1135007171856482328) (lf 516127) (lf 516127)) (node (lf 1843297) (lf 138554572701808) (lf 1843297) (lf 1843297)) (node (lf 139104597410012) (lf 129756532932664) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1466531) (lf 16913006755) (lf 1466531) (lf 1466531)) (node (lf 1044953874094915720) (lf 131953475846174) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908841) (lf 8265069198701746569292) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 87970325921804) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 127552744914956) (lf 1204359)) (node (lf 6912663591) (lf 1080980469741125716) (lf 6912663591) (lf 6912663591)) (node (lf 59928820162573) (lf 954875276826345502) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 8855446074954330406990) (lf 1925227) (lf 1925227))) (node (node (lf 11342651529) (lf 734170311808974864) (lf 96767761121328) (lf 11342651529)) (node (lf 792728653582860428) (lf 1008900884195442704) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206673) (lf 9371864816135868874792) (lf 15101206673) (lf 15101206673)) (node (lf 62129856946281) (lf 1044957718492545036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389073414974177288) (lf 113262784528414) (lf 6567833617236861780010) (lf 10035389073414974177288)) (node (lf 134152566751396) (lf 927825091356770328) (lf 134152566751396) (lf 134152566751396)) (node (lf 2040025) (lf 138553498894432) (lf 2040025) (lf 2040025)) (node (lf 8523800631) (lf 116009617260582) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159251) (lf 116560313475156) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 8265096191712208519192) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 8265096208204882935862) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 1062972121565462608) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 6125057700878335901710) (lf 4630683653)) (node (lf 31338833174537) (lf 138555109433464) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132620) (lf 1144030862041055262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639371844329750628) (lf 9150666047623862812768) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1140957195) (lf 954870333050617872) (lf 1062963872007028816) (lf 1140957195)) (node (lf 2886000655) (lf 7822239221555506102288) (lf 2886000655) (lf 2886000655)) (node (lf 134704470204565) (lf 9372026945722454507560) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 116008006647822) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114909770817677) (lf 94569275613224) (lf 8560226092389193351210) (lf 114909770817677)) (node (lf 135802505322675) (lf 98967590469656) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728715) (lf 112163072409676) (lf 1728715) (lf 1728715)) (node (lf 113643491687329514818043960) (lf 14966669354) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 119307817394313) (lf 918841538581725238) (lf 119307817394313) (lf 119307817394313)) (node (lf 15369543813) (lf 98967321116702) (lf 15369543813) (lf 15369543813)) (node (lf 7315693637) (lf 954875284074168396) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 720654014831771656) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 8781505941087655018510) (lf 4765048839)) (node (lf 97318121824393) (lf 9150269686876188377104) (lf 97318121824393) (lf 97318121824393)) (node (lf 8191291231262545068174) (lf 1008900885806055464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 1004392885984198664) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 107213927677976) (lf 8560081973902582349860) (lf 1171471)) (node (lf 7583703057) (lf 8265060158517142978576) (lf 7583703057) (lf 7583703057)) (node (lf 581655) (lf 927841590339813430) (lf 581655) (lf 581655)) (node (lf 16577880243) (lf 14966489108) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 138551552704552) (lf 114361021104176) (lf 12013707411)) (node (lf 516147) (lf 1008905282778824728) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 1008919578309034062) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 14161412144) (lf 16980599027) (lf 16980599027))) (node (node (lf 123708011454617) (lf 113262583201859) (lf 123708011454617) (lf 123708011454617)) (node (lf 15637995657) (lf 116559775957022) (lf 15637995657) (lf 15637995657)) (node (lf 7449944167) (lf 1144030866470584404) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 1044909887320424456) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061028098481635332) (lf 3408249) (lf 747687708834709540) (lf 9740061028098481635332)) (node (lf 129204227498123) (lf 810740301567426576) (lf 129204227498123) (lf 129204227498123)) (node (lf 123709085573325) (lf 8264961092519480180776) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927759) (lf 14161084424) (lf 7449927759) (lf 7449927759))) (node (node (lf 927820697673220230) (lf 1144021517937393688) (lf 7010555472807673069606) (lf 927820697673220230)) (node (lf 1466419) (lf 8855446040869469945872) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 1080976072298594380) (lf 2023575) (lf 2023575)) (node (lf 136905641205973) (lf 130856850292846) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954846693886673028) (lf 131954482970736) (lf 1062963868517138488) (lf 954846693886673028)) (node (lf 8523341879) (lf 954868684320047128) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 139654889635966) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 134154579509304) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10773348921001831055364) (lf 927853686511222860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 105565330522142) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 9150539935839179931724) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359035) (lf 10738565132) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 81373390077966) (lf 1335435)) (node (lf 819747502366670982) (lf 138552693776468) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827885064449117683724) (lf 138552155930654) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7181262891) (lf 1135043459364618318) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 756694357259911184) (lf 1071953479075741744) (lf 5033271307)) (node (lf 1062946280693858444) (lf 1144008873016803344) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 696403) (lf 1135020367069954088) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 1071979316256817164) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 79724190736521) (lf 123158389325854) (lf 7010564482205951082538) (lf 79724190736521)) (node (lf 1499191) (lf 1116976278524903448) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 1144046258291196016) (lf 1007709) (lf 1007709)) (node (lf 16712130743) (lf 1044951123167608870) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 131953476264048) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630403) (lf 9371900836136794882072) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 9371900852629469298742) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1062977069569114216) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 91268994875406) (lf 11074084997)) (node (lf 26940786647049) (lf 139654889758846) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028197556295) (lf 1144037459110920222) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639757) (lf 9372063005305799114848) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797105876965343236) (lf 1008913528579162128) (lf 15570567272) (lf 9887797105876965343236)) (node (lf 7449436175) (lf 1135007171319611408) (lf 7449436175) (lf 7449436175)) (node (lf 9002984002601856041108) (lf 100067639132214) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507191877809) (lf 1004417075643023374) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114910844559497) (lf 98967321337896) (lf 8781451916583824146480) (lf 114910844559497)) (node (lf 855784546461073558) (lf 927836091439497240) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 131954281709680) (lf 1663131) (lf 1663131)) (node (lf 136905641238745) (lf 122607358115888) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972861642219094152) (lf 1008913531129298998) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630279) (lf 927833887449874462) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 138552156880972) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 87970057486344) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 130851414065166) (lf 13355786375)) (node (lf 128104984289445) (lf 94567663910928) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 1144008874627416104) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 950356287525617672) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140973575) (lf 878301993096364056) (lf 97867541135396) (lf 1140973575)) (node (lf 97318390276241) (lf 9371864802941729341456) (lf 97318390276241) (lf 97318390276241)) (node (lf 1827033) (lf 1116992774689718326) (lf 1827033) (lf 1827033)) (node (lf 66528306159701) (lf 116010289201200) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1677893651) (lf 100067102187574) (lf 134152230699056) (lf 1677893651)) (node (lf 1007667) (lf 1144013271600185368) (lf 1007667) (lf 1007667)) (node (lf 1135030266232471756) (lf 1117009267901005908) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1144052860663513322) (lf 950373882530496562) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 123158188531864) (lf 123158188548192) (lf 123158188531864) (lf 123158188531864)) (node (lf 14564237449) (lf 16912842782) (lf 14564237449) (lf 14564237449)) (node (lf 15638257863) (lf 1144037463540351072) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 127552476479496) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9731907719) (lf 3539321) (lf 1044925284241702948) (lf 9731907719)) (node (lf 1053936882281627786) (lf 7600815242275805528080) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16174948559) (lf 9371765736944066543656) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735783) (lf 116009215295500) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187857) (lf 11544059934) (lf 96768163708966) (lf 1187857)) (node (lf 100617462112403) (lf 9150666003643397701648) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120901717) (lf 954876382243618894) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461493) (lf 1004393987374891044) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 16913031340) (lf 15972810808) (lf 1237015)) (node (lf 12886466742) (lf 138551351246872) (lf 12886466742) (lf 12886466742)) (node (lf 1013431976714764496) (lf 1008911881861857334) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 140204578824383) (lf 1004417078864248894) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 125905692598437) (lf 1080976073842098252) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893214411) (lf 1080963973643681822) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915945) (lf 9150593979034708475980) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 6567806579146423091212) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 7010564465713276665868) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 954876383787122766) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8634004080183119200394) (lf 113262583201822) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016101) (lf 9372062994310682837068) (lf 16712016101) (lf 16712016101))) (node (node (lf 92918464454789) (lf 3383707) (lf 855775199403425830) (lf 92918464454789)) (node (lf 95119232770189) (lf 1134999474738102288) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 1080969474960392232) (lf 15101206733) (lf 15101206733)) (node (lf 9372026984762366017742) (lf 950357387305697292) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44531361898505) (lf 12080144414) (lf 97867675353126) (lf 44531361898505)) (node (lf 1089970077883973778) (lf 1144052853481914384) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 15101272277) (lf 1008922876307046484) (lf 15101272277) (lf 15101272277)) (node (lf 9298276040563618382004) (lf 1071972720797663268) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 2080563219) (lf 107214598996022) (lf 127557308317776) (lf 2080563219)) (node (lf 106115691323553) (lf 1135019266484568088) (lf 106115691323553) (lf 106115691323553)) (node (lf 942187) (lf 7822338321638029361206) (lf 942187) (lf 942187)) (node (lf 1148553160883421374) (lf 950373883738456132) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1089541) (lf 3424597) (lf 801728704132038670) (lf 1089541)) (node (lf 1384489) (lf 138553498820704) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1117005965339246622) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 9371954912317672259668) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403045515) (lf 107214464483344) (lf 127554087092280) (lf 10403045515)) (node (lf 4228259879) (lf 1080962876280012816) (lf 4228259879) (lf 4228259879)) (node (lf 1990867) (lf 9371900844932887904296) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 122606285078542) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114908697059465) (lf 136352529055774) (lf 855777391849963562) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 6715371531134182948888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 918834391621926966) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 122606955462698) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988180) (lf 16913031348) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11953940561512599404548) (lf 9150666008041444212760) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 9150666024534118629430) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 1071986467847127148) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 96766553096206) (lf 11074183301)) (node (lf 31339370061833) (lf 6715299469142098378768) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929432590) (lf 1144050653250650142) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 1144052860461236344) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552868493) (lf 138551552507920) (lf 6567788577942053109796) (lf 112711552868493)) (node (lf 11142112670088564097038) (lf 1008911879311720464) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 729111) (lf 123157383315552) (lf 729111) (lf 729111)) (node (lf 1085498367650955440) (lf 116009215361044) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7674638256168252850316) (lf 107215269986344) (lf 11811618864) (lf 7674638256168252850316)) (node (lf 31339772715033) (lf 138550009069592) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321741) (lf 954875283268862028) (lf 6510321741) (lf 6510321741)) (node (lf 136905708339416) (lf 950373882396278832) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 156136825323532) (lf 1116999922186387510) (lf 156136825323532) (lf 156136825323532)) (node (lf 1892551) (lf 138549739716638) (lf 1892551) (lf 1892551)) (node (lf 16443613413) (lf 1117005970171428942) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 8560036922513145774088) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 8560036929110215540756) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 954842291477135376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750412305) (lf 1008905283852566568) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856897103) (lf 1004417075240370184) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2080497671) (lf 954870333587488792) (lf 114360215797796) (lf 2080497671)) (node (lf 106114751733905) (lf 1135020365459341328) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023635) (lf 116561118855252) (lf 2023635) (lf 2023635)) (node (lf 136905641320661) (lf 116011228725310) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108257235091) (lf 13087801516) (lf 104465550524466) (lf 117108257235091)) (node (lf 516151) (lf 8264961083723387158552) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 138553498959968) (lf 1843423) (lf 1843423)) (node (lf 139105000128732) (lf 116011630624824) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1351843) (lf 131954483134576) (lf 1351843) (lf 1351843)) (node (lf 1044953874766020804) (lf 113261777895454) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16577781927) (lf 1144050657679884408) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 81373255860236) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 8560145011103226118156) (lf 1335429)) (node (lf 1368103) (lf 1144027568137027662) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 136352327729182) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145129) (lf 9150539936938691559502) (lf 16175145129) (lf 16175145129))) (node (node (lf 92919001391241) (lf 3506559) (lf 936842191719497770) (lf 92919001391241)) (node (lf 130304007577765) (lf 105564660170768) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 8265060171711282511912) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262788341966) (lf 950367282910494732) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44533509398541) (lf 13087801374) (lf 104464745218086) (lf 44533509398541)) (node (lf 134702322573461) (lf 819738698689265688) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843417) (lf 1144030865128407124) (lf 1843417) (lf 1843417)) (node (lf 2023543) (lf 950356289538883622) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 112162266964044) (lf 130857722298476) (lf 10268893331)) (node (lf 106115624206496) (lf 9150512885654113337368) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925349) (lf 9371864823832450269238) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 14966882372) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 1071944681774759950) (lf 2483134469)) (node (lf 31339370061863) (lf 1117024662070427760) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898132676) (lf 1080980466318344222) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 1135043459767271508) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 107215269789712) (lf 12751994942) (lf 13624500363)) (node (lf 7449600049) (lf 864791193677381648) (lf 7449600049) (lf 7449600049)) (node (lf 102762974726248130400632900) (lf 9371954888128416448552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 1004399483456716814) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 97316510998665) (lf 139646432731166) (lf 8560145027595900534826) (lf 97316510998665)) (node (lf 93696104730988573316399126) (lf 8855193843688383250456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827019) (lf 1116992775226589238) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 1071979318270083114) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520954929289) (lf 139651064430718) (lf 88520954929289) (lf 88520954929289)) (node (lf 13758931077) (lf 9372062965723380514840) (lf 13758931077) (lf 13758931077)) (node (lf 7852597349) (lf 9372062982216054931510) (lf 7852597349) (lf 7852597349)) (node (lf 3358995) (lf 16376291444) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1044913185855307790) (lf 1006706695)) (node (lf 97318121824421) (lf 7822104113566684741648) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405666967695) (lf 105564660367400) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 1004380791356112904) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401546) (lf 89620398456856) (lf 6567806592340562624548) (lf 918828891648401546)) (node (lf 1450033) (lf 1144019868133081104) (lf 1450033) (lf 1450033)) (node (lf 778311) (lf 139650057732222) (lf 778311) (lf 778311)) (node (lf 16846332147) (lf 1004399483859370004) (lf 16846332147) (lf 16846332147))) (node (node (lf 10109185075051545919507) (lf 1080971124227833896) (lf 8781505959779352690736) (lf 10109185075051545919507)) (node (lf 1405154423445192728) (lf 918833290231250968) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 761933) (lf 138552156782668) (lf 761933) (lf 761933)) (node (lf 1040507) (lf 1071972721602969648) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777367054) (lf 112163273834572) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15637995717) (lf 12886310942) (lf 15637995717) (lf 15637995717)) (node (lf 16443547813) (lf 1080980471687282772) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 8560081958509419560968) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3277173) (lf 9932570644) (lf 13745036271621)) (node (lf 1400875) (lf 138548129021968) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 1144013272673927208) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211023) (lf 1071972718918615048) (lf 7584211023) (lf 7584211023))) (node (node (lf 113809185431687) (lf 1116999920173121560) (lf 7010528451209908797478) (lf 113809185431687)) (node (lf 1080961228892078224) (lf 9150539902853831098384) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1826967) (lf 16913006764) (lf 1826967) (lf 1826967)) (node (lf 139104933028069) (lf 127557510103144) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117110136316053) (lf 116561320181844) (lf 134152364916786) (lf 117110136316053)) (node (lf 1040447) (lf 9371765728147973521432) (lf 1040447) (lf 1040447)) (node (lf 12986944728738600517712) (lf 1144046258828066928) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 129757338239032) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 16913031360) (lf 1351717) (lf 1351717)) (node (lf 1044953874766020744) (lf 136351522422814) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 66528037642343) (lf 8855365009061525962828) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211577) (lf 936836692819181580) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 130851279847436) (lf 1335431)) (node (lf 100616656707719) (lf 1080980471888609364) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551661581) (lf 1008918473160097822) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 9150593980134220103758) (lf 7449976939) (lf 7449976939))) (node (node (lf 6198790635083801870468) (lf 878285499884830736) (lf 882802294725836848) (lf 6198790635083801870468)) (node (lf 1062946280693907620) (lf 1080958478233501712) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948497) (lf 8265069178910537269288) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946257) (lf 1062965519932293132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10035389090457605750796) (lf 116559171977246) (lf 7674638261661448142890) (lf 10035389090457605750796)) (node (lf 134152566751380) (lf 954846689523646488) (lf 134152566751380) (lf 134152566751380)) (node (lf 1777817) (lf 1144037462198173792) (lf 1777817) (lf 1777817)) (node (lf 16712130803) (lf 122606687027238) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 116561320247380) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 8855392002071987912728) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 8855392018564662329398) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1071972723750453328) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 90169483231246) (lf 4630814725)) (node (lf 57728185999399) (lf 138555109695608) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 1080987063388209182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429734148749317144652) (lf 1135039062526001248) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5167489035) (lf 1008885487810928656) (lf 1071971071261786192) (lf 5167489035)) (node (lf 7449436199) (lf 8264961079325340647440) (lf 7449436199) (lf 7449436199)) (node (lf 9003002018649834406084) (lf 1135043456814481448) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 122605076414478) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114910844559501) (lf 107213927809064) (lf 114360618450986) (lf 114910844559501)) (node (lf 100617327796375) (lf 819749700382408728) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 113262584037454) (lf 2056403) (lf 2056403)) (node (lf 13872496543862660726840) (lf 950357389721616432) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 720660063086346376) (lf 927848737836482614) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377247941) (lf 819747494782369822) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 1008918479602712652) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 6124958618387998687240) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 104463134605326) (lf 9597689991)) (node (lf 128104984289447) (lf 1134990678644949008) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125297806) (lf 1080958479844114472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167116) (lf 950350789967396872) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 17043571204107) (lf 98966986489880) (lf 96768029491236) (lf 17043571204107)) (node (lf 62125695639569) (lf 8855355968876922372112) (lf 62125695639569) (lf 62125695639569)) (node (lf 974871) (lf 954863188104085558) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 122606553661476) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 1144021519011135528) (lf 127555160834096) (lf 12013756563)) (node (lf 516139) (lf 1080962876816883736) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 138552291000398) (lf 14832804045) (lf 14832804045)) (node (lf 16980599019) (lf 14966718512) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454609) (lf 113262785462350) (lf 123708011454609) (lf 123708011454609)) (node (lf 15638077637) (lf 123156845821982) (lf 15638077637) (lf 15638077637)) (node (lf 6912794663) (lf 1080987068757049440) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 9127264264) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740061028098951421958) (lf 3424633) (lf 792723705108496420) (lf 9740061028098951421958)) (node (lf 94569476931722) (lf 6715371526736136437776) (lf 94569476931722) (lf 94569476931722)) (node (lf 132505178595533) (lf 8855256902879259574312) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735119) (lf 14966390792) (lf 8523735119) (lf 8523735119))) (node (node (lf 113259362508938) (lf 92361661374494) (lf 7674638259462424887334) (lf 113259362508938)) (node (lf 3691405331) (lf 9150593946049359642640) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002143725928598) (lf 1117004869317623884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641205941) (lf 134154579869812) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 954862087250813074) (lf 136352529481848) (lf 13959299128) (lf 954862087250813074)) (node (lf 69823216672799) (lf 1008911879848591384) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457315920) (lf 918839889314283574) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884494345342271550) (lf 1728568) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1315106069256880132) (lf 954875282128011340) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5167996939) (lf 918834384642424862) (lf 5167996939) (lf 5167996939)) (node (lf 16175145191) (lf 1135023668020805708) (lf 16175145191) (lf 16175145191)) (node (lf 3391803) (lf 747674507715854348) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597579) (lf 3490127) (lf 738678309348737038) (lf 1597579)) (node (lf 1035927981128999074) (lf 1144030864524427348) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939109294114947084) (lf 1144026463994478622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 9372062995410194464846) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 878294295977984016) (lf 11812470832) (lf 9597722763)) (node (lf 3288686631) (lf 819754097892048912) (lf 3288686631) (lf 3288686631)) (node (lf 942163) (lf 9371873823335123632168) (lf 942163) (lf 942163)) (node (lf 62129722695761) (lf 1098994316951322636) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417992845) (lf 131954482479134) (lf 7674647268860702900266) (lf 88520417992845)) (node (lf 34638441930803) (lf 138548665892888) (lf 34638441930803) (lf 34638441930803)) (node (lf 1007699) (lf 138555109507192) (lf 1007699) (lf 1007699)) (node (lf 17114783987) (lf 1062965521677123622) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301641) (lf 131954483036272) (lf 31337759301641) (lf 31337759301641)) (node (lf 1663171) (lf 8855446045267516456984) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8855446061760190873654) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 1062977070374420584) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 8781415869095107444750) (lf 13221568645)) (node (lf 57727649128485) (lf 684626310210977808) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197523471) (lf 1117024657037197342) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639725) (lf 1144052858850623584) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743115) (lf 1080971122617221136) (lf 15839002732) (lf 95117487743115)) (node (lf 4228177935) (lf 9371765723749927010320) (lf 4228177935) (lf 4228177935)) (node (lf 9003002017000365523092) (lf 12886376620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 1044957718626762766) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114910844690577) (lf 107214464679976) (lf 97868346441776) (lf 114910844690577)) (node (lf 1107989974220161190) (lf 954857689203769368) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056347) (lf 136352328220792) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933528) (lf 950363986791481392) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972865490711134344) (lf 1080963973643681827) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 6912860231) (lf 954855485616750622) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 1144026468424073292) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 10738532360) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 801728704534691860) (lf 10134610055)) (node (lf 128104447385737) (lf 98965710422032) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412365) (lf 819754099502661672) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1004399483054063624) (lf 1957999) (lf 1957999))) (node (node (lf 2080514063) (lf 107215269855256) (lf 855774093315080228) (lf 2080514063)) (node (lf 132503030833321) (lf 7822347307946563190800) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777863) (lf 138550680322102) (lf 1777863) (lf 1777863)) (node (lf 66528306045013) (lf 122607358967856) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5704425491) (lf 107214598930486) (lf 11945836594) (lf 5704425491)) (node (lf 1007659) (lf 864791194214252568) (lf 1007659) (lf 1007659)) (node (lf 794719) (lf 138552693653588) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 1044951123972915250) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 123158188531856) (lf 123158390112352) (lf 123158188531856) (lf 123158188531856)) (node (lf 15637979273) (lf 139649520484382) (lf 15637979273) (lf 15637979273)) (node (lf 15638257831) (lf 1117024661869101168) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 720654015100207116) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 11007164452) (lf 92919001325703)) (node (lf 128654337392778) (lf 7822176171160722800656) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027448465) (lf 918839888374759464) (lf 14027448465) (lf 14027448465)) (node (lf 132507192058063) (lf 122606285062156) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9346855575561) (lf 11543273502) (lf 801731996895559718) (lf 9346855575561)) (node (lf 133602945179827) (lf 1135039057157292048) (lf 133602945179827) (lf 133602945179827)) (node (lf 5973385241) (lf 1008919577772163150) (lf 5973385241) (lf 5973385241)) (node (lf 139104664330421) (lf 950356289404665892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1677910035) (lf 139649520484387) (lf 114361960628286) (lf 1677910035)) (node (lf 139650863194294) (lf 1144019868669952024) (lf 139650863194294) (lf 139650863194294)) (node (lf 8302034753247350751392) (lf 1080969475899916342) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 140204310388927) (lf 1044951124778221630) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99517145063557) (lf 1117004870861127756) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 1116992771199516702) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 1135030265090670668) (lf 15638257833) (lf 15638257833)) (node (lf 3195205) (lf 93467883945996) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 1106053) (lf 3293511) (lf 936825693676175372) (lf 1106053)) (node (lf 8412490009117514285188) (lf 1008919579315667022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 116561118134302) (lf 1679437) (lf 1679437)) (node (lf 15638241449) (lf 1144052857508446284) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731907717) (lf 3408255) (lf 936839992696242214) (lf 9731907717)) (node (lf 130303739125925) (lf 9371702673355143708688) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948557) (lf 1116998271979421736) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788374758) (lf 116007872430092) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44533509398543) (lf 100066497314846) (lf 1044926379994841126) (lf 44533509398543)) (node (lf 1089971177395601554) (lf 756688302966554648) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777877) (lf 1080980470345105492) (lf 1777877) (lf 1777877)) (node (lf 9150688575524852891828) (lf 1071979317867429924) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3691175955) (lf 12886376611) (lf 130855843250256) (lf 3691175955)) (node (lf 106115624206496) (lf 9371864807339775852568) (lf 106115624206496) (lf 106115624206496)) (node (lf 942115) (lf 8265060179407863906358) (lf 942115) (lf 942115)) (node (lf 9408965512754617893054) (lf 1044951125180874820) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3473749) (lf 87970460139534) (lf 872488965)) (node (lf 26940786663461) (lf 138553499082848) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323533) (lf 138552290164766) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 9150666041026793046100) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 130852622024760) (lf 11476787339)) (node (lf 3288653839) (lf 1116991673299042320) (lf 3288653839) (lf 3288653839)) (node (lf 1728659) (lf 8855446054063609479208) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992432) (lf 1004392886386851854) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 97317584773263) (lf 16911720478) (lf 1044928579018096682) (lf 97317584773263)) (node (lf 93696104730989123407855638) (lf 864783497632743448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 954863188640956470) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 1004407181917274154) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028832560988168) (lf 139650057355299) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11953940565910645915652) (lf 1135039057694162968) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 1135039059707428918) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 1071986468652433516) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 8781451897892126474254) (lf 13221666949)) (node (lf 57728186064937) (lf 864774701002719248) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644899552838074382) (lf 139654889193502) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091597) (lf 1826899) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552835717) (lf 1143993478645309456) (lf 747687701855387684) (lf 112711552835717)) (node (lf 11142328850567661961254) (lf 1080969473349779472) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 680007) (lf 131953476337776) (lf 680007) (lf 680007)) (node (lf 1085497268139327664) (lf 950350790772703252) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7674638256168252850312) (lf 918841537642201128) (lf 7674701315354766327856) (lf 7674638256168252850312)) (node (lf 66524279136297) (lf 1144008873553674264) (lf 66524279136297) (lf 66524279136297)) (node (lf 794717) (lf 1008918478797406284) (lf 794717) (lf 794717)) (node (lf 136905574121688) (lf 1044951123838697520) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1288081172555022350) (lf 138551552819254) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1630343) (lf 1144006672784883742) (lf 1630343) (lf 1630343)) (node (lf 15906676933) (lf 138552291098702) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 91268592222216) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 792714902036152340) (lf 7305658333200028598407)) (node (lf 1044928033423917192) (lf 1008885487810887696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843434513) (lf 1080962877890625576) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211047) (lf 1044957718224109576) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301723143) (lf 1008895936929988632) (lf 127554355527716) (lf 5301723143)) (node (lf 132504104607913) (lf 9371873810140984098832) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728663) (lf 123158188621920) (lf 1728663) (lf 1728663)) (node (lf 136905641320629) (lf 116011631378500) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117110136283283) (lf 112163273670732) (lf 8560226096787239862322) (lf 117110136283283)) (node (lf 4228309023) (lf 8855256894083166552088) (lf 4228309023) (lf 4228309023)) (node (lf 1827023) (lf 1144037462735044704) (lf 1827023) (lf 1827023)) (node (lf 139105000063196) (lf 122609505796152) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1368227) (lf 136352328081528) (lf 1368227) (lf 1368227)) (node (lf 972891882010476680) (lf 116560312827934) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15503777959) (lf 139654889734270) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 738678309214519308) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 104463000387596) (lf 1597573)) (node (lf 3691323431) (lf 1008922875703066708) (lf 3691323431) (lf 3691323431)) (node (lf 59928820162629) (lf 16913006622) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712016041) (lf 1135023668155023438) (lf 16712016041) (lf 16712016041))) (node (node (lf 10268844169) (lf 3539327) (lf 1071950180540858410) (lf 10268844169)) (node (lf 130304007577741) (lf 927836090902626320) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579089) (lf 8855355982071061905448) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144045712696983758) (lf 950373879980359692) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44533509398537) (lf 112155286593566) (lf 114360350015526) (lf 44533509398537)) (node (lf 134702322458773) (lf 105563317059608) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950553) (lf 1080987067414872160) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 1004399485067329574) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893319) (lf 112163273736268) (lf 10268893319) (lf 10268893319)) (node (lf 106115624206496) (lf 1135020365996212248) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990885) (lf 7822347328837284118582) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 1044957723055947856) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 1098966279539032078) (lf 4630618117)) (node (lf 26940786663433) (lf 138554572824688) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 1117009263874179102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 9372062998708729348180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 918841536031588368) (lf 13154648132) (lf 7453250302387237781643)) (node (lf 7449485327) (lf 7527091316375616405520) (lf 7449485327) (lf 7449485327)) (node (lf 102762089264516544363790356) (lf 9150666016837537234984) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 950357387439915022) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 114908697043081) (lf 139646432993310) (lf 8781505956480817807402) (lf 114908697043081)) (node (lf 105015642841255) (lf 1134999475274973208) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056415) (lf 138550680387638) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164312) (lf 1099000916034355242) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88520954912905) (lf 105565331415094) (lf 88520954912905) (lf 88520954912905)) (node (lf 15369674949) (lf 1144052854018785304) (lf 15369674949) (lf 15369674949)) (node (lf 7047258149) (lf 1144052856032051254) (lf 7047258149) (lf 7047258149)) (node (lf 3391763) (lf 720652915320127496) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 9529917454) (lf 1543577607)) (node (lf 92919941079177) (lf 8264825971336519286800) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532717199) (lf 918828893258481704) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 950340894362599432) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 107212584501272) (lf 93469494558756) (lf 918828891447050372)) (node (lf 3288670225) (lf 7600977371862391160848) (lf 3288670225) (lf 3288670225)) (node (lf 778263) (lf 105565331488822) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 1098994317488193556) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 1116999921246863400) (lf 104465416306736) (lf 10134659219)) (node (lf 1405189058262908968) (lf 927840489486008344) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 15101305045) (lf 1144026467618766924) (lf 15101305045) (lf 15101305045)) (node (lf 1007723) (lf 1071979318672736304) (lf 1007723) (lf 1007723))) (node (node (lf 106113677861009) (lf 113262583201827) (lf 106113677861009) (lf 106113677861009)) (node (lf 13356277897) (lf 112161729380382) (lf 13356277897) (lf 13356277897)) (node (lf 15369543845) (lf 1117009268706312276) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 96766150443016) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 104463537258516) (lf 22541666230281)) (node (lf 352267) (lf 1143993478645268496) (lf 352267) (lf 352267)) (node (lf 62128917192721) (lf 864791195287994408) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438324303) (lf 1071979315988381704) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 79174434898054) (lf 138549405089816) (lf 6567833615037838524454) (lf 79174434898054)) (node (lf 1080969475564830864) (lf 1135023663994273808) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 2023623) (lf 139650863038590) (lf 2023623) (lf 2023623)) (node (lf 139104933028053) (lf 127558315409512) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136283269) (lf 123156846370912) (lf 12751192120) (lf 117110136283269)) (node (lf 8523341855) (lf 918839887301017624) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 138555109572728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 130856044576824) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1315073083908046852) (lf 139650862964862) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1044953874766004360) (lf 16912908318) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 66528037642281) (lf 8265096220299510841420) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227961) (lf 1044923083876270092) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 134149814779916) (lf 1597575)) (node (lf 127005875314855) (lf 1117009268907638868) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947140) (lf 1080976068271767582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742795) (lf 1135030265224888398) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 89619861585936) (lf 936845490254381104) (lf 1138699)) (node (lf 1062946280693907596) (lf 1116987275252531216) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353681) (lf 8855364989270316662824) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946225) (lf 1071933684510777356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035389090457605750792) (lf 116561319460894) (lf 96768432144426) (lf 10035389090457605750792)) (node (lf 1098977826827436180) (lf 1008889885857398808) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711884953) (lf 1117024660526923888) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 1004407181648838694) (lf 17114800375) (lf 17114800375))) (node (node (lf 819738705199775878) (lf 123157383241824) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 614467) (lf 9150539907251877609496) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 9150539923744552026166) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 1071979320820219984) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 747675607227482126) (lf 9463472261)) (node (lf 57727112241161) (lf 1144050657881211000) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 1117015860944044062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639370194860933196) (lf 9372026976508780085344) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1140957189) (lf 1008895936393117712) (lf 1098992669026058320) (lf 1140957189)) (node (lf 4228210703) (lf 8855256889685120040976) (lf 4228210703) (lf 4228210703)) (node (lf 8117540287063797563540) (lf 9372062974519473537064) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 1004407180038225934) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 97317584773257) (lf 98967321116707) (lf 130853293113386) (lf 97317584773257)) (node (lf 105015642742935) (lf 105564660236312) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 116561118920788) (lf 1728667) (lf 1728667)) (node (lf 13872496542763149099064) (lf 1004400585250062384) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7969714099905612644488) (lf 954870335600754742) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 117111747289221) (lf 105564390883358) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 1080976073640771660) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 78074452492296) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 114358739402766) (lf 10134560903)) (node (lf 128104447402121) (lf 9371630615761105649680) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 1116987276863143976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167084) (lf 1004393985495842824) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1140973579) (lf 107214464548888) (lf 801730897383931940) (lf 1140973579)) (node (lf 1369155862660448272) (lf 9150503874056812068880) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 103367511432038938879508502) (lf 1008906383632629814) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9224480056519836713138) (lf 122606687879206) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 12081004707) (lf 129754184122416) (lf 7748434236364146507923)) (node (lf 1007679) (lf 1116991673835913240) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 1008922876843917396) (lf 16980353237) (lf 16980353237)) (node (lf 17114816755) (lf 116010422566962) (lf 17114816755) (lf 17114816755))) (node (node (lf 105563922038928) (lf 116561118781524) (lf 105563922038928) (lf 105563922038928)) (node (lf 14027366537) (lf 131952938975262) (lf 14027366537) (lf 14027366537)) (node (lf 16040927463) (lf 1117015865776078944) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 104462731952136) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061028098951421956) (lf 3449251) (lf 90170691354660) (lf 9740061028098951421956)) (node (lf 128654404575394) (lf 864783497095872528) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912858316945) (lf 9150404808059149271080) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735787) (lf 1004380791624548364) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113259362508934) (lf 92363473354782) (lf 8560081975002093977638) (lf 113259362508934)) (node (lf 7717969971) (lf 1135030261064138768) (lf 7717969971) (lf 7717969971)) (node (lf 1777753) (lf 138552156717132) (lf 1777753) (lf 1777753)) (node (lf 136905641074869) (lf 1728672) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954862087049461892) (lf 16912842787) (lf 1062977062656868408) (lf 954862087049461892)) (node (lf 8523341855) (lf 1080969473886650392) (lf 8523341855) (lf 8523341855)) (node (lf 123709890896033) (lf 927847088569040950) (lf 123709890896033) (lf 123709890896033)) (node (lf 115457101795695841518534718) (lf 1826872) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413531813) (lf 954875284275494988) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302214667) (lf 954863182198259742) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 9371900864724097204300) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 8560036924712169029644) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335443) (lf 3539279) (lf 747685508603494414) (lf 1335443)) (node (lf 1035920284480454790) (lf 1144030866671910996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114897932) (lf 954876376337989662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 8855446078252865290324) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 94568939913232) (lf 1071954578587369522) (lf 10403029131)) (node (lf 4228259883) (lf 105565197041680) (lf 4228259883) (lf 4228259883)) (node (lf 679955) (lf 8265096200508301541416) (lf 679955) (lf 679955)) (node (lf 62129722695729) (lf 14161117196) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97316511015053) (lf 136347495194654) (lf 8560090984400371990570) (lf 97316511015053)) (node (lf 31339772796967) (lf 1143997876691779608) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007691) (lf 1144050656337707128) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 1071979318001647654) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 136351522775160) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 9150593950447406153752) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 9150593966940080570422) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 1071984269629177960) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 792711603501269006) (lf 10000375941)) (node (lf 31338833158153) (lf 6198790635077291409424) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465414) (lf 138554572144670) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 1135043461646319728) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112709673787531) (lf 1116982327450206224) (lf 15973220462) (lf 112709673787531)) (node (lf 7449600039) (lf 918839886764146704) (lf 7449600039) (lf 7449600039)) (node (lf 729171) (lf 112162267037772) (lf 729171) (lf 729171)) (node (lf 132507057856689) (lf 1071979316391034894) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6493974569610265067656) (lf 819747502097350696) (lf 936845484885475376) (lf 6493974569610265067656)) (node (lf 1107989974220161174) (lf 1008900884732313624) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956932425629850) (lf 16913006772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905708437736) (lf 1004407182319927344) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 972865490711117960) (lf 1080963977066709046) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5302181895) (lf 1008898681950502942) (lf 5302181895) (lf 5302181895)) (node (lf 16443580645) (lf 954876383585796174) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 90169080578056) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 1071944682177413140) (lf 11208351879)) (node (lf 128104984289417) (lf 819734300642754576) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843434573) (lf 105565197238312) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574827) (lf 950357387037261832) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 43432789811215) (lf 918841536568459288) (lf 1044925280483213348) (lf 43432789811215)) (node (lf 106114751766673) (lf 8265069165716397735952) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023641) (lf 1144014372453990454) (lf 2023641) (lf 2023641)) (node (lf 1675405039932162148) (lf 116010423418930) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5704458261) (lf 12886310947) (lf 7674701316454277955634) (lf 5704458261)) (node (lf 4228276267) (lf 7527091320773662916632) (lf 4228276267) (lf 4228276267)) (node (lf 778319) (lf 1144030865665278036) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 1062965522482430002) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008911880453030032) (lf 131954281152547) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15638143185) (lf 100067638165534) (lf 15638143185) (lf 15638143185)) (node (lf 16577847527) (lf 138554572800112) (lf 16577847527) (lf 16577847527)) (node (lf 3522863) (lf 639588116658765836) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10268778631) (lf 3219847) (lf 792724804620124198) (lf 10268778631)) (node (lf 97318390292645) (lf 8264898028930557345808) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 927847087629516840) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 1004393985764278284) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 26939175854093) (lf 13087637534) (lf 7010564480006927826982) (lf 26939175854093)) (node (lf 819754100241744018) (lf 9372026932528314974224) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120967257) (lf 1117005968829251662) (lf 8120967257) (lf 8120967257)) (node (lf 134705544077493) (lf 1004399484933111844) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080579607) (lf 139649520787582) (lf 127556100358206) (lf 2080579607)) (node (lf 139650863194294) (lf 7822338305145354944536) (lf 139650863194294) (lf 139650863194294)) (node (lf 1013431976714764448) (lf 1116998272918945846) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555360443678942) (lf 1071979319612260414) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 125906229469349) (lf 138552156905548) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 138550679355422) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 9371954907919625748556) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227973) (lf 792710503989641228) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1138821) (lf 3162443) (lf 1044912086343680012) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1117005970372755534) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921925) (lf 123158187999262) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081641) (lf 8265096221399022469198) (lf 16712081641) (lf 16712081641))) (node (node (lf 92919001325701) (lf 3441023) (lf 1044926383753330726) (lf 92919001325701)) (node (lf 130303739125901) (lf 98967590404112) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027432081) (lf 138551351377960) (lf 14027432081) (lf 14027432081)) (node (lf 1080995317913796814) (lf 122604942196748) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 26939175837705) (lf 107214597963806) (lf 11140530214) (lf 26939175837705)) (node (lf 99517816152213) (lf 94568200781848) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885013) (lf 1117009267364134996) (lf 16711885013) (lf 16711885013)) (node (lf 9298262528114529304756) (lf 14966620196) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2080563207) (lf 12886376515) (lf 129757942218856) (lf 2080563207)) (node (lf 12953567408) (lf 7822347312344609701912) (lf 12953567408) (lf 12953567408)) (node (lf 106994141370981130044981282) (lf 8855355989767643299894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 1062965523690389572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 855771899660582926) (lf 2483101701)) (node (lf 31338833174565) (lf 1144037461594194016) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 1144027563506122782) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 1135039061720694868) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 878301992559493136) (lf 1310776) (lf 13624270987)) (node (lf 7449485351) (lf 138550545874960) (lf 7449485351) (lf 7449485351)) (node (lf 1744981) (lf 9150593959243499175976) (lf 1744981) (lf 1744981)) (node (lf 111225344864161882050265136) (lf 1004393985898496014) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 114910844559503) (lf 16912769054) (lf 11408965674) (lf 114910844559503)) (node (lf 93696104703966975552176150) (lf 7527028270378879615000) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056413) (lf 1008906384169500726) (lf 2056413) (lf 2056413)) (node (lf 66528440393785) (lf 1004410480452206634) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330573028832560971784) (lf 139650057658494) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 14295867589) (lf 9372026936926361485336) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 9372026953419035902006) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 15839518828) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 97866064740366) (lf 13221798021)) (node (lf 57727649128457) (lf 7526956208386795044880) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967755) (lf 98967590600744) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091565) (lf 950336496316022792) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 774698310208405636) (lf 1143993478645571600) (lf 8560036937906308562980) (lf 774698310208405636)) (node (lf 11142328850567661961230) (lf 1116998270368808976) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 974931) (lf 136351522848888) (lf 974931) (lf 974931)) (node (lf 1990771) (lf 1004396185324437524) (lf 1990771) (lf 1990771))) (node (node (lf 7674638256168252833928) (lf 1008898686447255592) (lf 8560145030894435418160) (lf 7674638256168252833928)) (node (lf 66524279136281) (lf 819754098428919832) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241820749) (lf 1080976072835465292) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 1044957720908464176) (lf 2056315) (lf 2056315))) (node (node (lf 1288081174635470870) (lf 1144021519950659638) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 15503843527) (lf 12081004574) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 1144027567935701070) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 93467615510536) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3195253) (lf 8560081965106489327636) (lf 1122313)) (node (lf 1044931881915957384) (lf 1080943082922557456) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192781) (lf 1116991674909655080) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 1062965519663857672) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5301854223) (lf 1008913529116033048) (lf 134151425392676) (lf 5301854223)) (node (lf 132503030800529) (lf 8265096187314162008080) (lf 132503030800529) (lf 132503030800529)) (node (lf 1827015) (lf 131954281644144) (lf 1827015) (lf 1827015)) (node (lf 139104664576213) (lf 116012436684880) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516071190661) (lf 113262785298510) (lf 114361155321906) (lf 99516071190661)) (node (lf 8523341879) (lf 9150404799263056248856) (lf 8523341879) (lf 8523341879)) (node (lf 2089183) (lf 1117024661063794800) (lf 2089183) (lf 2089183)) (node (lf 1139548161054703836) (lf 127558314950712) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1400995) (lf 136352529645688) (lf 1400995) (lf 1400995)) (node (lf 1044949476048404616) (lf 123157382692894) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266164902) (lf 7822347340931912024140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 792721504743063564) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 114358605185036) (lf 1138823)) (node (lf 3691307015) (lf 1008922877850550356) (lf 3691307015) (lf 3691307015)) (node (lf 44535388872717) (lf 139650862661662) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063144) (lf 9371900865823608832078) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11342585993) (lf 16913031203) (lf 11409817642) (lf 11342585993)) (node (lf 130303739076749) (lf 954857688666898448) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 1135019267558309928) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 1044951121422778380) (lf 1974385) (lf 1974385))) (node (node (lf 10035244958226898321416) (lf 112163272884254) (lf 127554489745446) (lf 10035244958226898321416)) (node (lf 99517749035156) (lf 918817891967811608) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101272217) (lf 1117015864433901664) (lf 15101272217) (lf 15101272217)) (node (lf 8121147447) (lf 950357389050527782) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 113262785364046) (lf 12282175639) (lf 12282175639)) (node (lf 12953452704) (lf 9371873814539030609944) (lf 12953452704) (lf 12953452704)) (node (lf 1876163) (lf 8855364996966898057270) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 1062965524495695952) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 10738581518) (lf 2483200005)) (node (lf 57727649128487) (lf 1144046259834699888) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 138552692867102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1144052858045317204) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 954852740864573456) (lf 1044949473497514064) (lf 1155085)) (node (lf 4228210727) (lf 7600878292670588829712) (lf 4228210727) (lf 4228210727)) (node (lf 102762974726248130400632852) (lf 1135039058767904808) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 78070896066574) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 97317584773261) (lf 139651063988254) (lf 104465013653546) (lf 97317584773261)) (node (lf 105015642841239) (lf 9371702677753190219800) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826971) (lf 1144014372990861366) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466033208) (lf 14161362986) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 119307817394325) (lf 107215270101046) (lf 119307817394325) (lf 119307817394325)) (node (lf 14295801989) (lf 94569274605598) (lf 14295801989) (lf 14295801989)) (node (lf 7852630117) (lf 927853686309896268) (lf 7852630117) (lf 7852630117)) (node (lf 3424531) (lf 76974940848136) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 7674701296663068655630) (lf 4764803079)) (node (lf 128104447402149) (lf 8855121781696298680336) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297862) (lf 954857690277511208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 116009215262728) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401540) (lf 94568939978776) (lf 792723698129174564) (lf 918828891648401540)) (node (lf 7583703081) (lf 7822338300747308433424) (lf 7583703081) (lf 7583703081)) (node (lf 974919) (lf 918834391085056054) (lf 974919) (lf 974919)) (node (lf 16846348531) (lf 14161182740) (lf 16846348531) (lf 16846348531))) (node (node (lf 10403094675) (lf 138549740724264) (lf 8781587024572645507120) (lf 10403094675)) (node (lf 1405189058262794264) (lf 954862087250280472) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101305037) (lf 954876382780489806) (lf 15101305037) (lf 15101305037)) (node (lf 17114833147) (lf 1098994319367241776) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863905425) (lf 113262583898190) (lf 123705863905425) (lf 123705863905425)) (node (lf 15638077639) (lf 113261241024542) (lf 15638077639) (lf 15638077639)) (node (lf 1892455) (lf 138552693751892) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 855758700152291336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 130851816718356) (lf 9740061023700435124228)) (node (lf 876587) (lf 774711504548462608) (lf 876587) (lf 876587)) (node (lf 14027448525) (lf 7822239234749645635624) (lf 14027448525) (lf 14027448525)) (node (lf 7449960527) (lf 1098994316682887176) (lf 7449960527) (lf 7449960527))) (node (node (lf 927820697673220230) (lf 138551552573464) (lf 792724797640802342) (lf 927820697673220230)) (node (lf 8855301943827363070096) (lf 9371900831738748370960) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1630359) (lf 1008918478260535372) (lf 1630359) (lf 1630359)) (node (lf 139104933028021) (lf 130856044986478) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 810731505810817156) (lf 123158389948512) (lf 1044949469739221048) (lf 810731505810817156)) (node (lf 4228309023) (lf 927847086555775000) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 1144050656874578040) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902398014) (lf 130856849883192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1315106069458231330) (lf 139651064529022) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1663051) (lf 139650057355294) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 8855392030659290234956) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277113) (lf 1071944681640542220) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 720657313769357326) (lf 1204363)) (node (lf 127005875298439) (lf 138552693514324) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344237589254090412032012) (lf 1117004865827602462) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 9150666037728258162766) (lf 7315742763) (lf 7315742763))) (node (node (lf 1006739467) (lf 107212047630352) (lf 1044931881311469616) (lf 1006739467)) (node (lf 1062944631225090188) (lf 138550009004048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906966672) (lf 9150512894450206359592) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913457) (lf 1071972719187050508) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10035389090457605734408) (lf 123156241842206) (lf 801734195918815274) (lf 10035389090457605734408)) (node (lf 134152566636692) (lf 1080947480969068568) (lf 134152566636692) (lf 134152566636692)) (node (lf 761931) (lf 138554572636272) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 950367284655325222) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 123158390014048) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 1135023664531144728) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1135023666544410678) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 14966980688) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 8781397854696597929998) (lf 10000343173)) (node (lf 31339370061861) (lf 139654889496702) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 138553498271774) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1135043460572577888) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5167521805) (lf 1008885487811190800) (lf 13959954512) (lf 5167521805)) (node (lf 7449600043) (lf 9150404794865009737744) (lf 7449600043) (lf 7449600043)) (node (lf 9003002018649834406036) (lf 1144052855092527144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074417) (lf 950367283044712462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 114909770817673) (lf 98967322124328) (lf 7010564485504485965872) (lf 114909770817673)) (node (lf 135802505322663) (lf 918828892184739864) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 123158188687456) (lf 2056395) (lf 2056395)) (node (lf 136905775554793) (lf 116010288349232) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972865490711134356) (lf 1008906383028650038) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8412670172895966150788) (lf 918826688060915742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 1117004870659801164) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 792721504474628104) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 129751902421006) (lf 11208302727)) (node (lf 97318121808009) (lf 756683904920043536) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092016033906830) (lf 138550009200680) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 1004396184519131144) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 17043571204103) (lf 819744752580083736) (lf 7010564478907416199204) (lf 17043571204103)) (node (lf 106114751766697) (lf 1135019265947697168) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777875) (lf 1080963977670688822) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 122606956314666) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 13087703212) (lf 130853695766576) (lf 1220629)) (node (lf 417835) (lf 138550545940504) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 1080980470881976404) (lf 16980353229) (lf 16980353229)) (node (lf 17114816747) (lf 950367285460631602) (lf 17114816747) (lf 17114816747))) (node (node (lf 123156108083344) (lf 116561320345684) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638143173) (lf 136350985551902) (lf 15638143173) (lf 15638143173)) (node (lf 16577798375) (lf 138553499058272) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 114358336749576) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 936838893184614436) (lf 92918464454791)) (node (lf 1053936882281627786) (lf 7527028265980833103888) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101206735) (lf 1135007172930224168) (lf 15101206735) (lf 15101206735)) (node (lf 132507192090831) (lf 950340894631034892) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113259295359110) (lf 11543011358) (lf 8781442903887011250214) (lf 113259295359110)) (node (lf 11289920813158002606098) (lf 9371954874934276915216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288981) (lf 1144026467081896012) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 1826976) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087250813060) (lf 16912842915) (lf 15570108472) (lf 954862087250813060)) (node (lf 140200686117047) (lf 1116998270905679896) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709622460577) (lf 954868686333313078) (lf 123709622460577) (lf 123709622460577)) (node (lf 140204578889967) (lf 950373883335802942) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 95119098552453) (lf 1008918479804039244) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291179273090748661770) (lf 1008906378532012062) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 8855446073854818779212) (lf 16712016103) (lf 16712016103)) (node (lf 3547567) (lf 91268860657676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 765699907113009166) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1080987068958376032) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871693) (lf 1008919572671741982) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 9150593983432754987092) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 107213927612432) (lf 11946688562) (lf 11476770955)) (node (lf 3288686607) (lf 954862086713409552) (lf 3288686607) (lf 3288686607)) (node (lf 1745107) (lf 8855392010868080934952) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 14966423564) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114908697059469) (lf 136350381572126) (lf 8707664936990316838954) (lf 114908697059469)) (node (lf 34638441930791) (lf 774711505085333528) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696389844770111562) (lf 139654889570430) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 17114783975) (lf 14966636582) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330428896601853558792) (lf 136352529547384) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 55531042086981) (lf 1135030261601009688) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 1135030263614275638) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 15570985064) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 7010555459613533536270) (lf 11074117765)) (node (lf 57728185999397) (lf 774702708455309328) (lf 57728185999397) (lf 57728185999397)) (node (lf 100948774286038799349235726) (lf 1144046255204073502) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 9372063014101892137072) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552835723) (lf 1116999919636250640) (lf 16375873652) (lf 112711552835723)) (node (lf 7449403407) (lf 927847086018904080) (lf 7449403407) (lf 7449403407)) (node (lf 729159) (lf 113261778665550) (lf 729159) (lf 729159)) (node (lf 1085498367919587504) (lf 1098994317085540366) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7674566190327676371080) (lf 878301994170105896) (lf 1044931877552980016) (lf 7674566190327676371080)) (node (lf 1107986125593821334) (lf 1080958478770372632) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 139650863104126) (lf 1810525) (lf 1810525)) (node (lf 136905708437720) (lf 950367285326413872) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10403070090) (lf 1080963973643788342) (lf 10403070090) (lf 10403070090)) (node (lf 12027736546106338197510) (lf 1080956277062172702) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241477) (lf 1008919579114340430) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 6494001586253917896712) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 10738630676) (lf 13355835527)) (node (lf 792726454291169416) (lf 105562780188688) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535523155985) (lf 918833291304992808) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211051) (lf 122604673761288) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 927848735823216664) (lf 11006312484) (lf 5301739535)) (node (lf 132504104607917) (lf 8855364976076177129488) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777815) (lf 112163072344140) (lf 1777815) (lf 1777815)) (node (lf 1675403390463279188) (lf 14161281080) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 5704425477) (lf 12886311075) (lf 8560145031993947045938) (lf 5704425477)) (node (lf 1414197357364789290) (lf 7600878297068635340824) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1040479) (lf 1080987067951743072) (lf 1040479) (lf 1040479)) (node (lf 1139548161054703836) (lf 1071972721737187378) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 303139) (lf 131954281570416) (lf 303139) (lf 303139)) (node (lf 14564335753) (lf 12886376478) (lf 14564335753) (lf 14564335753)) (node (lf 16040911047) (lf 1144046259633373296) (lf 16040911047) (lf 16040911047)) (node (lf 3211569) (lf 78074720927756) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11342520455) (lf 3416479) (lf 801732003874881574) (lf 11342520455)) (node (lf 97318390292621) (lf 8855193839290336739344) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573265) (lf 954868685393788968) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773485263) (lf 950356287794053132) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44531361898509) (lf 12079882270) (lf 7674647266661679644710) (lf 44531361898509)) (node (lf 1089971177462849698) (lf 1135043455203868688) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 6510288921) (lf 138552290934862) (lf 6510288921) (lf 6510288921)) (node (lf 9298276040563618513108) (lf 122606552809508) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1677910023) (lf 139651064365182) (lf 129755123646526) (lf 1677910023)) (node (lf 17047224511) (lf 8265060162915189489688) (lf 17047224511) (lf 17047224511)) (node (lf 1013431976714698912) (lf 138551351492662) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148555360443547838) (lf 14161526846) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 99517413499013) (lf 1144026463994478627) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772278987) (lf 1144014369366392862) (lf 15772278987) (lf 15772278987)) (node (lf 16175145189) (lf 1135039061183823948) (lf 16175145189) (lf 16175145189)) (node (lf 3260741) (lf 8781442889593360089100) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p40291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a563448ef0a5231d443b1445589021152941c54f091215e2498d2c518b2157c94a893118a2143439f871918922ebc1b991970f962114445874b250929be2fe8a6f0b49314e3e187c5110621fc3dc881f1066070c94884ac989b157c38892da926324c458f8545258a31642af92831076220c44092c3258a31642af870b0e3231243a592da94df18dc3a9875e92671704101493198ae2ebc94a85150e7e1c6462492c518b20dcc39e8c4b0abe465c3e18883107624c40e881cd18a229bc2a2860718a611b42b84931a58a31642af8baf252a145439f871918920dcc27491970f86220c42d87130e7a175c2f48c4b126224cc9388c51071e1d84165862f234e1af46268c5325961ab292bc49f24ad4b962aa84b6a5c7151494152e18cd21aaa917c49f245d4b7e941817d108e071c3e6c7f70f994b762a7848b0af54b6e1b8876ea5b314ec3b152d790ea1f9a96ac54509fe4a0c0d192d3907e4b4643a87b4a59f1c5c38985a490d321b443452cd8cfa113a94dc55b0ada20ec441817d06d24a6a965c4670c0e314a94ed29d0f854b263ab87550b494b1e25187550da94b1638a92c3a52a4aba960c49f0aa612da95fc49f096d4af61d384b2a577127c25952b9908a210a91ec5570c361abc91e52b782a20bf295ac74f0ec546c68d881a2a5670f1427952b18aa21d8a936c5fd24d94abe288873ea55b158406d81caa557196c35552a98dca1bcc2d252a38e2a159c37086eb0e9e4a8a953c56106d2071a952c7430b7a1c1a951c77d254319d433c85a4a53f14540db52998abe4a6294ec883107549d62af9274a5371f0c0e352998ade20ec44192758f86220493a52978a2a49aa94ad295188d4a062b19280a52b1bbc62b527789f6126493b52938a22181c3a152918816147a947c83b251b220c440528b8c0e1b12944c0fb03854a1e2ab86450ec94a162af871106e61dba941c4ff0add4a06283854d0af949fe3348770a4fb158c938527b87820faa411c875104549e624c84f7095e475c8cc5277895e068c410c82110fe1eca93ac1c709a61dba939c82110fe1f12938c50d24c549be2ea877ca4db1c542b385f10b4a1d5c33a877ca4d7063c0db52698dc21bac2d25267908a1f2a932c7190e7d1eee43f87baa4c715442be526189e21cfa92fc843108a21da92ec18f0e420cf292dc5670e2a1dfa92cc7c311061ee28fbc56323ed495e2aa8507096d495638a92538dea4946283873e83e300cc0f8524f8aa60e9c25a524d880246ea8fcc09f23f1492e2f285e309e549263138684a3bf07942f291dea48f167c2c980570439491643b88450f6d490e27783e4a48316ec307523f8b7a183a91ec5bb0cad09e6310809f050e09e290ec5db243948ee054853c819f0ba4065c0cb000e033a91cc51109e548de3108274a46307a491852358c360a5a8f2c4db09ba4792919c5d50d0948c60a8830b23f548be2a684b6a45b14443068740a2eb07a4196830522ea165400782209003184c31a44299072200220fc41f085214f2915c3c307d548a630b8634a44f175c2d245d18d221742912c3c50041488e0f485930b3608840088304a4431414279521f808a12c40ba51df80c6087a3a2c04523bd1cf639e84dd0e89487602e8220a437155c3b152198b361a123c3c78700051e263c48002a42f18a429e521590da214a1dbc397084e0eda909c505096d174630985d10c62161c428887b10911d863b085270ed148460cb81d4a41f0e5c1db520d80c613ca905c5d50c1d21ae42c886aa413017410e48578432086c007859304f5212e0f1884a8f271e4c42b520783c6011c2e68206a40b194c30fc61d0c3e14f221ac5a50042085c2d280210e46064c1a0442f886a1494217520390da1ff2900c1e3008e173410251ff90a61f4e43687d2a3fb16cc01781f2a3f71b34181484b8b961b34181800904111e363c6884b0b0d47e63138276a3ef1534281857aa3eb1e8c8f9c8830f8503d62e2875e81e703cc00780f4a3e31b341848704a3df0d141a48b5aa3db02ac29e51eb8d9a16f437f51e9814a188413d51e78bc2186c34651e58ac615dc3be8537089d478e2b1850b092215ea8dec5630a1a15f21ebc56523790f2e1eb83cb09e5478631386869e833d0479f84f2a2eb0c142cd827aa2834504350869f22e9450689f869b22810fb68ee868287cf0fb426d83e6a3bf0e5c25885c9076d477631286230a79476e28981b8a3b3144c0dd44cd899a132426185410ada12b48ebc83d23ab21fc41051d38a9212b48e8c1c3239f208c8e6c8750f79472e2a281c30ada47263dd887f1079471e1f884169037100422b47958f2a206a8e2c50b0ac611dc8dd85250af1470e0b581b8a38315941e083f908de11428dfc56308ee46f61e08454a3770f048dcc56308ee11428dbc5630906153c2bc51b587f210aa7dfcfbf1f9208cc7e5468b8c4e09ea344c68b0b261a228d9c1a523631f0c44187b0a35f1c841bf51ad8a2a06ea8d5c5610e9607248d4c76f037b1f2c422888a836706f426f81b2a34f18e48d2c64b0b49468e31d864d0b49468627684dd233f02441f4519d933e26742d249838df61bdc4c189810b49466e28083470e5d46662ad84f70a8215ba8cbc189038d46562ad846d09fe15ca2b5c5430ab611a427f856aa3270274050853ca3230544180518f83be07c28c6c03d0191) (ReplayFast.packedGroup 6 0x20ec9c0c883110249fe3a5927e8fcb1f9467685110e2a258c4af92a30e7d1f963f28ccd0a224e029c7c71926e71bbc39f47e5966a0d0c3f25271a4e21e9438a8515268949c69b68ce70f4a145419d8ced271e33942b1855124e215e40e78bcb15160b4c9b9527f86d6157c93f4c4d8e9631329c7cbcb270b151494cc74b06da4a6426184c123514db69b687a4a7031c649a2d3450e7d4db630393558f6e32ea9a1c7190e851ede377873c8f6b4d5454547a5867633a43d28b350a020d243da8ce526864db4676874f0f6e2f2a9b6cce92643157c3a5870d0e664c8443748438aa24a123dacb350f6a2f2a3d2cbcb19d20cec4218ce50ac61544287857d0af2073c22c8a8b250a339c169936d19da1d3c23b8ce101ba46dc66f854b26721e9443f880f27094db6674836d0e1a4db48d54843979615842a284fd271633b42b3874f2702339c2f6856f1076210c44188450f8621dc4329389199a1c843bf877d06c2196c0e480d1059e4d84355538197964e2c67684fd0e9e2f2c2b0938d19c24e3c3e18883107615b422d9380a71f1d3c2b3856125de3334390877f06c2039c0e4538d8ace19f43be87810e420de29c5c4fd0e960db494c5389868a4e1e3878732a70b02dc1f8841b0c5e1d9283ec2cd041a41f27dfc5091f7d4e0e057841aa7034a1c66f531b8e96157c98d537f8226090c08844ad893212b2991c74b0abe4c8a259c4b3257a0eb432b537d8ac615f42bc937b892a07529bcc54902ba49da9bbc53109e54dd62698732a6a3196c1eb47e78f8e21d43f38c4aa5eb186c97d47b7966a05f42b0850126a21ec43db8883108a1f0c43b81c706c22cd41a485010aa2158c9ba84dd0efe4bd467653758ac615f42bc849103a91f6e43187db05914dce22c8561236e11dc66f8ce10cce03741f8933908824dc640a87a2a6930b4c9a453158a964c529b7c1cf23c54db628785630afa15e40e78a8b01ba4dae23b8ce0a5b7141c96d523da47a1d829b4c6ef0dda33029b3c1e306214d963a185d909e54d8e38a873ea5ff1bb497f536188ce118466f91c119c14d4e188935306251e3e00188390f1d4d7e2a292df8ac24b7a7dfc6fb1f7d12de24f8555096d4d763578760a6b701b40d25359953202dc67b4ccf951202dc66751978ac20dcc8cb53578932055c257535599be032c05b84691fd54be697c8cdea6a7010c102535182fa0d24996534f8e161c3c279818f19991ed627e856102fa0d243da52ef8ac24bba966c3c125994d36289808d028e051404d80cd008200f41f2934b89de06d29a4c0b720011ea63fb87a8902b220c40a53478dde1d8a99fc0370125069e2af870d267d067e0d384c3033d4d163778cbaa68715442f6928519cd4d061b88c4aa5eb1c342a892f4a67f19a43558773251a216a67cca8f08c633e296dc49f25b54cf623185450ab60fc499c87a30f4e220c4318815108210fc25f856ca677130c2608328a57b127c95e5339816e117c089524f893e493a430c86310c1498626f9260a66f155c322875ea66b1c5c2f8873aa667060496a53318bda1cca997c3ad09651ed699687b510ea20fc971532d83464cae0ab815d19764bf66719213893e155437d9212a5cb1bbc62bc76118ae1cfa96dc6ed25c9495e27d92fc9f7f127c2aa92da98b343d41248fbe98af18fc31b92ce8fcb1c441b8820d0fc9315616690f08fcb060427f83290fca220c3d881a302ae057465d8ce30dde495a628c5570ec91f763fb87dc989708341944c4788f20f5a5d7c889163f218c3ed4931893e4b6a19dcc470676316462b8c4a8677314419d893118aa1c3462581d1163e2ebc994c17d264f1d2c1b691a98abe46a23e5c5010f9547362a580b70f6a47340e15309a6121cba992c6d70ec54c8e2b7883b2643220c440931aa63f05b40b28020a63b13f42ad85450ade20ec44188810e1a1d2c98dc36b0edd4c6627784ed06794c5e2aa8766a62b02dc0e153138dae1d82973c16700411f2e0d192450e5d0cee625838918a2158c6258c47126231541b0837718b22ebc2af870d0e961dbc44588450f96071c0be8b1f0a1e4b9a19cc33909e20cea8d4d1a9038d49d63908c4e98a3312c628893118aa13f42ad8c470a8a15bc41d8883175e49d462c8c578e420ddc6278c56a623063c28481b6989f159c62752758e9649d2986c56326194c3e22580f2a61b143c2be530b811a4762974c56325d14c268ea8870a60f0ba41c747f390fe1fca982c8830fc94c0e946886e9053220c41484d4a5f71c6c38f85a4896f142425b52f58ec64bc636b872ea50b158c247850b0af13126444881990c62062623cc4925f6312c5d792f518a2074458f8c57126231541a38501031215849428c590e9e311c9785285926231541a38501031215841b991970f861f2c44188450f62222c0d192850e8e311a627c74f0efd311e0ae8c47189e4c0637d92ff8aaa1d8a97dcc49126231545d7856103124bec27a92ff18a2143c2818b1f189e0d1c0ae92f183464bc43d852ff89ea4bce2b092f2a5fb05740d152fba5ea31442b192e6a5f3032c97bc0b71fe14bd62b0893118aa13f4979c5450ade20ec978c8830f864bbe1b79196a5db13f42a2856ea5d7156c387874b06ce1dbc947856ea5d312542bf52e7a4c6315a96dc16b096d4b2e2af837524fd49d61b69274a58b464c01052c38cce)) (q (ReplayFast.packedGroup 6 0x1554282847b090e4aec6708cdf073a0fc420a862f0ec1507e24c84af0e4e201c027847b090e507c6708cdf0f560fc4a11c3590fe90136a0c8491009950863a78780a65b055c95f81998df632ea026d419166a4b346748501273e088c6728ceb265a0664026817b10da507e01280f912c22574243806f19be1e5c0598786a65b4fd441f92d10a024cb2a0ec78f1059506e3a5876ea5fb2cd465d8ceb02ae057497e541999d650440ec5417a736499c44594158cd21dca1dfc65d077e20b2a09c7210efd50462a8940f8a1615e2a06c6fb2817141495f5375a5a2203c280937524ad50262f483e6904320840d054078a9a140c2bc54058dae466aa01c0470b9a0822a00d1f310760bda9ffc50105ed4ff633e93fb8e9e1df29fcc3f108794fde183824f067d4fd62a293e8a59b4b348e5d39f23964fce306873ca7e313b43a153efa5b633aa96ac66906e21dca966cb3519c613ec2a492d5026e04ec966848725ab338c9cf808f25a94b36966856d09223392966cb3519c605742a484fb273e20f48ea84af259a1b5c9f6c5110c1a4d061f484ed0e814b5659a815d0a9213ec9cf92d5095a207c8f98bcb25db05f495352eb8a9e15e296ac39d0c1a0f9a966d39f19764a6c3068268a53707f40fd920ea4f31e243cc523787820f8a8fec54d0af9474e96992e2a3971bd465d51ab806e00ec25a4a6f8326016602c84f293070ecc95d488387820f9243fc191004121f62f88a6e838b15740e244b3893e12ca43dc515275d21d62ad92d490e712648e9486d8ab6472a433c6e71305218e388934090b313fc94d48578a8249e2426c4fd25d521261b691aa908b11e496644558aca11520f8c5b903e120e62ad92ec906f079c42b483583ce48da419c1df23f915ce28491c2839315840e442f78ab615ca0f0c1e105ed0e8e1c983a2874b0e4c1d241ef83be07ba0f9c1df03e510fe2ae843e895f126425744ab893212aa2b8c55b0ae11dbe2af876e906315840e241cb8ac2072a3b8c55f0ee11db62af876c8eeb157c3ba44458aba1112221c55d088510f62ae843c8883157422041ed83be07b2415c8451055201642288048f1721b43c547ed90da1fb23c4c87d0f1120be43e88668ff721f43fd47d190fa1f42409c86310251e9e43187a6900f21d4403414b90ea052a407c87510e5202643f88088f2321fc3c8480b90fe203a3fac88310151eae44187aa8fe3220c3f847ad8fea1eb2401c7f510050efe41c83be8f3720e43cd47ef90b21fba2c3c87b0b0d0fde43d83f68f0f21ec3c345879092161a416c84d0b0d147e41b851e905720d428f480b9062147a404c8330a3d135641784d4900f20ac26a4805905a13521fbc80707ed1ebe40483f68f5b202c1fb43bf900a0efa0a5c7af02951eae3d5814a8f231eb40a540038f22000a3c5c78b00054c9e3869326a7d706240e3c561038d4fa627f856d8ab615b29f3c01706054af6282855325791dce2af8772a3371c3c8cd532f8aaa4cba937c56724dd4b762b192dca68714549a152e983a64ba295bc1e9256d498e2b39262a43b079490e520983ca48228fcc1e723f147a60f391e8a3e3172c8f851fb83d247ea425c30910954f962f091e09037159440d468b83ce1a2a104c1e30411081e0f182068dab128c36a4155894a0552101c1e3040508160f18204843f079410f422183ca0882139c1e704e515fe2b1857e8afb158c2be457b8ac615ea2bcc5630af108760f2821c8437079410d421983ca086225dc49f097512d624f84b48973127c25c44038736100a228c56508a116062b1858084f7079c13d427583ce09d213bc1e704ed114e2b28452889f159422744578aca115a3c2c5670f091df62b3877c8f03159c3c0430383d20c0a182c1e906090c060f4830085fb07a417e42ff83d20bfa8c8c1e9232146b60c791ac8eff159c3bf47838ace1e0a9dcc50b27714f8e3a7925aa7c30ddc93a52c78e364b1a13cc1e704f146de28591b6a66b1cfc39e93350e2629ba9efc51127994f763ab87550cf249b4954873ca7b713fc94d8bcaa7b30d849cd53d785f616929eac3c309e54f4e1e0847b07d54f461f88414a79f0fe421853cd8c0e1cea9e5c48707c94f262de86ff0b2a183a9e3c18106514cbe24f86f7265d49be38f926ea78b1bdc37392a0a78718dc97d47698c7e1be43b453c18aca0f0427953bf87a213ca9dec3ef015e10c29ddc4a91e9d4ee62b1854f090615ea9dbc5630cb6199c67083c108ee113c292857aa667156c1a19332a76b0dbc666521585a61aaa3fed2150ff94ece36b873ca507158c94153b180ce0b4c08b53af8e2a1cfc3a186e524d94b8e2ad92e2a75b028c0df53ab87ce0f942de85d90c1d4ea643787c391061f0c97753a7811a0f922b7c55b0add4e969778bcaa7470d14387872ea7430fe42a7847108554e7e1778ceaa73b05ac988539b8ac205f40e3493383c624ca9ccc157257d4e5e3a987510b494e56294853b0ecd4d769ae873ca6db18fc9b647f78e9e4a1a3e0c7f70f81043e0e0810ea6db18dc2d253498dd21be495053458e6621bc440c8830abe22043b747e58ac6498a3d2d25f0e650bbe19d87a50fca33942b185510a1a15e49b68ce7236e124466f80cb15160bbc9a452719106220462647e58f4a144419d87a524e21f94673939519da1c549a25395966a4e4e2ad92e32723) (q (ReplayFast.packedGroup 6 0x1e766728ce30a8213dc3ce939f0c164d84a1f815719d64d54a048ce919be1ed422c84930ada2a2c065883d016e3fb48ea84af0e563fa23dad4410f6950fe02693b5812206ca9b0c79d273e182c026809119ca338c27b9361276a055ca048cdf287e2a2ca23c0b708d221b2a1fc60b09260b9c1f38269008a50c62e6920ea813182c02680910a8213dc24283e7073a4bf29dac04d274b02448ed53618a2613bc1f5849303b54d563059354a3d70c3c8f58316a02b13c40dd4fd790322102666c4d1087d258e22d93f892bf0e741f4479d809a144c6728ce30a8213dc9cf80910ade20ec8f9879d274a06ea3cecce519d61e7407c81da8f3b339c80a8ce909ee15042b78cbb107e203c02680910a26257c4b18a8b17961e7422c846126c2119c67080d10236337c1e093d307f250bc2ab844f0bd217ec21884d303121cb431c91a7199a1b5c34282fb258d1e760268a8b1796405467484f70a8215bc41e91d51082218441d88150122088c2898197276a055c25784ad10da1b6c1ce80af005a1e7466f84131fae11ec670940907d217a4a16c66b0d45502640a80e7288d3f5e026851307ca5024a2386ad01a20b2c0a0479d880a121c1d18fd710061e7403a53b5809a2f2c27b85410ade20ec8f9809123b605e40c793b5038d405602680910a8213dc306856f107a475480a815728594e960c793a519994cb6317932ca76f0f0424b532d8bd2183435682d306754be61f291fd873a12b280ad32d23b5066630d8656809b0664a1f804c9fdf140c8fe4ced8a16123c2c0404da02a0664675855119ce013454593b90a16337c06592630af602dc6768477276e1a247f74b358a9e46f20ccc04d1516405497c8ceb166a338c0cc92bca7b702dca3a4b3599ca40540268a8b19d650c459a845908c61ed467086450aae47041fc84310856026c1d580c6966b2cd42a293daa91706041a39256a8632cd40268a8b19ca339c23693f5107e4b440ae84ff286233946738b3502ba0134545846d17964fd441d91f309fe05f441880fb10d952261ce8416a90f1754343548581ba2122984d309095d515e1b6939aa8871b5c2575419887a31243b653b388f251329b5c6090e79208641084aea65b144427784f107d2510c3a052f18a6e10ca80ad0152832013424781dca02b506422c804d1516515c2ba857719d6521466f901519c6152c05b932d03861efc409936b238e0e740cc92baa56b4bc495f5015966a4ecc6748501290a337c0268a8b0a8e02dc0ae81c30f7a208c25786d7290a337ca0c945708ee013454580b701964ecc6748ceb0aea4ad46738ced19c2199c809939f12be258c80a86050bf64e5c341861b0ebd405680a90110e5640229d9cceb273e4ecc67186ed27e54ece0268a8b290a337c05b854b166a0574a4393b30f7a070a9d9cb3509f6208c9d984aea90f18349cf5485a832120ca2b54798e1a51e2a41c17d038b03740e25481802205baa3fc77f0efa0d8432d81cb08824ace40c87c880b7016c959547da72e14f2a3dc6d726ad51e6333876ca8ef15442bc54758a9651ce3dd81c2a8e3469c1fd842aa8df1c7417d86d4a8db14743b6546b875e0f92a34d1f3232d519e2d2946587fe19dc22754638e1a1db2a30c0db06ea072c0de876ea8bf005c0b7545d8b2a1bfaa13c191284d516e40a8442a8b31f1c0e25245a89249148cd5457809a0772a2ad2fb0ef9514e3a594518e1a1dbaa27c6730ee54e6636b9398889b47742268402a70f0d1c9c3544d87821142a23c3b90782511aa21c6d72885512e1fe842ca89306041a381a4a88f198c670544585a20452a21c39d09555106173808f0c16051c0a283e70082026c066543f908633aa026c04d19d521fe0c9887ea86f499c0e55433a72e4a1aa08c50d0af10136a19804d08b25042a19c04d08b24e7c672943305ce50dc66f845b19c2023c30593d307ce14140ec81470082483c2e68268a87b0dd49af543b82fa20c2a1cd1f3107615baa1bd39f286633940268459166a023c30583e7073a0e9c671854109fe466441e91d5286b05742565433966a339427f804d19ce4d840688bcb02fa50be2a2856f283f20ec8f98830a7ff070c92cd25910614fbe04785110c1a4f4a97ec4ad2397475441e856e809b013424891ca90cb20ac44547958f2a21928e5cb35285e4bf459a8ce5009a472c9ff883f25a220f48ea880b107613fc2ad939f044606840d18cbb0a8a33aca0f886ca3972cd467284ff27de4fd441f92d12396019ca18c1a1285f05f45e551cb99ca4fbca178ce3239633a2a17cce90a8a2cd427f93f5107a47549cf942d895e12b436b839d27d94fbe9f78ce8a85702b401053ef82ae2cd40ae93ef19c550a61b281c6a84f0be40aa5425815e034409f532b87f2113a384c5510afd1c0e384858d0e054b362868580a3af1d2c1b291a88cc70fc421f404d809a42da266c56d23ae12ba0cdc5e104410136a0c8491166a4b346748cbb009a50642808ce50a8a4fd441d883d107e1eec40591d525a233ac99581a1038605ec0bf942509a2132440a85450ab625844ae84cd095e00b42da86d9092611ec2438ce719c2337c1f880b30fea10f43c7874d0cc620b2026d41909222cd49668ce9009a32ec0cd819d283214049cf822319ca156c2a293f5107620f441f87bb101647540e18ceb283f507ca12cce30df6) (ReplayFast.packedGroup 6 0xefe2af928d10521db43338661077d20063a585490932070c05b8109020e200c1d1842910aa200442d928d0f560d443b747af8e96157c2a484990f621ecc94687f50f761db43d781c290031ab440086aa809f01344ba94d127c2510c65d81d7009e2f4c6878d131fdb05f499343f38dae12bc40f91f328ad013e07c815d009a4f842a484990ab6466441d883d107e1eec8ea92d1095e12b42da951b0db20fcc3938349009e05ec0bf817d11ee2f6c3fdc393251a152424c874b03861fd43b6802d0132102c7f6404f8ab601349f081a1105200a4027806f0f321fec1d1855b26ea19763a5865ca6eb156c5ed935f06aa19760e1840b0fe90fce1ce8393233220fc968883b102a03e40ae8875033e4dd4268817b02fe05f403380290bd217b42f588f717b601bc1f3879708b211ec24387870b0e2f3c5e683f30cba10f2a8dcbd725323472a68d44329a154662f492e185a24b823d7c0b70162199c3c6c6610cba1e343d75517a51a152424c874b03861fd43b680b701623fb6333865d1fd9544e5448347152953460eb9513167a2f4c66a8d0f29a2522aa89d199107647cca898b0725de2ccaa89d199107647cc026815d199a21d4a898cd917920d249af833b2a2b0d84a7e5513868e4bbc5eb550da33205742a488751076543494c8bc8aa1b47cc1a3919717ad174e68e948b19b901461b3874b0e22157c0c0815d0a9212640d187b10f664c1494688290f76475419283290eea070c25682f305ea01442e9865d016a02c42da941caa0f16ec3b041998e7a1d842dd87610e9e1c543b1877d0aae0662a21c04d12ea32eca2187192a1a4664a8392aeaa1b5434a8886ef1661543641e91d50e3215240ae950d095d544638c92aeaa1f1c64a86c6d7255d542e9c28b44aa1349fc5ed55078dde330aa58c5e905961ab2a21c54929622cf45e98cd502ba05f49778ce98f8a1f1c8ea92d1034606841a1833b288633a2a58c549233220f441f91d525a252c45838bc902ba333499984af10ea0684a82c33b0dae33a2a81d21b179952c68cc883d23aa20ec2a494b102ba510ca8154b1a3e62ccc8cb94b10e2a2d12a81d1991082218441d91f302fa4d7c41883610e7a0e1c3b085e9059618bc952c2c10d4925d64ba8bd8900702dc058800310060e8a4baccbb03ae4a944ba95019676340ca7fc36926bd53f6171838692eb03e45a18d1102fa05742a4849926be4b8c43a883b107a20fc8f987bb23aa4b4441881c3095a068404b83930052012c4ba8d1b069201bc3cb878706a2052a952cb43009a53f49528d1126be0dd468f52a58e320ddc3bf875512ee25e428892a4a9fb336ca7dcd1129f34bbc8f9883b25c553de3d891f3297153d69598442a9e714942bc46bd8d7a1d82a78c74f25461c549ae877ca6b70d249ad54efa33253b6a34883aa9d711cc22946bd8d7a1cf2a74c03b241d539e1cd853ca9cb0da482954e385ca0e1aa70c0e71061537ea5a856ea9bb0d841c354db908e1ea408a54d986ea4ab2a6bc5410ad9535633e844ea9a74a748cc54d18f861ec2a67c70d109153360de8772a9971c448eb54c98e9e1c543be93630e861d9437586e10baa4d3aa63c541298b50fc97752a58e4253049529362a9870b4406d8114a9831c649b183770e861dfc3c186f3297f175496454bd8efe1e0c9b187430eae1d54a5dc5d50b7a1692a14d1f3285152e61b792aca96f4b243be54b586ca20ec8f993eaa9670b448a154b1a32e2d14627836127d552be1b481c8a9471c3498d46058bf618142d2532d8e7a4cb43b054598b861c129ffc5c3269f186c2d2482d905a10a41d151fd8c0a0ea41f14735869217b439a4fe38c1a1d0a675c0dd1a0133a6033819d23fa4fb2193c83f25a220ec9828181034606940ab80670626099c178820b064d339e41d8ce3a3e64bb2670c37725921dfa66fc239228533360c0817d179132ee65d8b3b09fe340a65dc4fb09ee2cf24b0c8030fb11e76340867f0b4902563be877f0cb60d844b08442809b0254026879d0a1e1f946754bcb81ba4ffa545c18923ad258640e87cd039121de4028876812b0134a51809492bb333441840958f3a33ac421804d0f3a338c2a48ceb0aa22f2c0e78a8b0a1e339c2bc8459012a055ca2c8cdf016e070c3dc87bf102a1e9c409847719c203741f8844105df4ce434a841a812b338c24c804d0f3a073c545945919be032c05b8fe302be056c65d8ce909f21e746758551009a143c2bc82ef04462f2c0e78a8b032e25844ae809123b611dc7d7818d19c203749a78fdf009e03bc038809524f132ee67582ef197618343db5459a36e1e729a7c04d0f3a2f2c0e78a8b01ba1584287856303724d3c0bc9458a95b036c0e454ab8c16123c1f554a981b6410a43cc7cd10f147268e4856ea94f21dc95c856ea94b1b2c380479d809a1e74a51cceb1f7e32eaa50c18f0375527e1e0844ea93b4ae42b853c38c7e4f0aa4dc3f10fe9526626e84f10369525e322848d0d89525627881b6a92703740e454918a2a18243a1548f81d600828e5d1cb095d523602e8220a5e34bc43b351b588e646d29a7c04d255606e40bc84e5269e201aa3ac7150e8551068ea81c1095d50fe94e856ca813022c0d9539f8e9e4d8638a877ca6ab022c0dd52ab89b613bc0dc4fed8f5a000a7f4c0d102024aac22b4ce582f220c23dac5150371)))) (q (q (ReplayFast.packedGroup 6 0x15240eb82e9070e314c1b086d7095e33ac40f8bd7251a514a629c1d705d2475c1c3876106c21914629870d233220ec946941a98a7157c0ae854909322f5c679874b18a6515a666cccd19aa49dc687948b0f6247cc8cb8bd2a4ef060493b834319860cec996c6ef26d549de0ae854924ee1b5c68a4ccd809a4cb4666950ca6b3057443a532d83ae0ba468a86d70dde33ac5e34d158c0e1cf2674c19900a232ec0278d0d19d24c9468a4ce99a1a33a466b932d2a2133a60ae818119d234541a3887499d333a48cb8bd4a65b1bbc6624ce9830205742a48ce88333014465d804f009a0664996935927c2344c0eb8bdb00d70ba4035535982ba15249ac896f12da33546878d1303020d1c387948b0e9e49dc3d886d7260a1d8431f93c3189e1df41b092a1064a0bc496353699fae110a9acc15d0a92075c1748ccd00d62f6c5eb8bc90ace1d3c1a3948b24ee4b4436b883f266e15b45e6845b0ec62f3c2928844a65b01340278cbb00a20664996896f12da53c4689532d809a32ec028804f0332075c174806b17b623e447e94f0875312b41d4856c833305742a48d0d1a324f843a78cd70302066468a8347291649dc3d992d10dae1eec8ea883f095a15b43b1855719e20ea620781c283334f8c0cc838317aa1b5c6754051809e01341d48b431976345c688805119b6475c68d93258e1a4664984c83b251a4c6a8ebc719252520a6174838680a334442af87111052014468d4829830205742a4882924ae0d0c19d82e50c121cf436b8ceb17b120a624c87b10f664b4441491d5107e0ee4256856d073a11644bbc5110c0e0f8a1d4c3a916850fce38a877f27ba1e0a1d4ccbb0a92013c026815d07e6345c688897712f2347c2ad872106ee1dfc3c185270e8e14dc3aa867d254233fc984856d08b2116c67a83a923ad4c262a48499107620f43fa87bb23aa0fc40e184ad19ea02bc1ce86410865475e320842a87e732ec02783f2a3a3176c1104ceb82ba1524257881f23e625d69ec838687e70fcc68d805119b50fce68b8d1102ba15248cc883d23aa12bc36b8cdb26664dac19d406ba9ba4d7a028c181068e057443a8d10809f0134027805116762f44684806b19a64f846858b3b07e6341c386885d86ea505a1f9d369251101ae2a88bd102fa01ac683870f07e6475c68543f38e9e4bbc3e3880f280a1d8a035cbd102fa25a44b5889d2996342a028c04d009e074c028897519d60fcc03587fb947e2c1c3d7c70d077f036c424406b99d6074c02883f309f215442a4815d1fda296403584af236e2f3405b91d080d723ec47b815d0e1a13e436b87610ec618bc29b806b02f605fc1df87fb0f5e0e0c168866922861cac35247af870e0b2c3d786a50d5a196c3338459293e2f3a3fdc55f10b621743dd87fa8f5f1cac1b5916c80d7057436d870d0db21ebc27c806b0e56068a1f9c3f317972d04286938f16610fce1f98bd70a1a4e3c5e343f382ba15442a4817d07e6496436b928917950fce27d815d0a922a541f9928899d701449f081d30d1e2d1454c8bdb24b233ac68e85510dae1d8c3a9876127c2074c34791b726b2032c32b90090b761cac808497596860134027805103a625d45ec817d264e01440e98a9724b21b5c68d92898a1a499292cc17d09f605742a48821095e207c41391f30f824a24418497597b201342b0815d152e347c39083770efe149c3a385490932142c8db857919ea11dc05b8cff03860fc43dec7f50f7101463de805116662c1c4ba8b4519a3465c933888b06e61c44a0a49758f7a01440e98b310e9e15443b187650df228fc347850b236e15e459b80cb0cae11dc05b861b167219ac809405189f605742a481d30d1e174c4ba88f711f62f2452c871119a22f5c1a380512611334627d815d0aa21524a088459189a221444491d510c212bc36b932c92eb05742a8854902fa33444ba817d09f605742a48711232e0dcc3e291a923aa1d1c99284ae99a3532c54445d38aa2174c47c88fd17922f6c3a7889d29ee2f5a44ec5512991174e0ae85510a92074c0be889d0e4a5344668874f19ba174ca1487b099a305742a8854929ee25d60be850b0af225d423b81c324b23342a7bc4fb02ba15241a3870f264a4c22a68c72509f62a24a898a990e1e4c243a79324913b05f40ae85510a9222746758bcb8a1646dc2bc8cf308ee02dc5e58cfca4b3037492c4ceb82fa13ec0ae85510a92074ca0894d1236e4d640e187b923e611dc6758830a9a34f8c0cc83610dae071c93984ae913b15440e9889d113e2a5454c94c98a1a53223dec7bd1685200627d815d0a9220023dec1d30f7a510e54b8bd902fa336ca7b948a8f7b074c68d8bd909f605742a4817d152e510c0e187bd25a2208c0d181a1095e01b4a825443952e4dd605b91b719e925d68db8cce9003200425786d726c5200640f91f317b24bbc66d404f809a32ec4ba804f1a0615142b7883b251a200466993e124fe342a400ccbb1a0615144008d070ade20fc4078b3b068e466c38793870dae17a42f6833b19820c9c1c1880386c645b2400cd030a8a32ec347856f10764a3440088030e324da495748039a1631346694801a6d20662027c04d12ea53449f0804f167a2d14330d39123310efe2af8549095a21cc40f8827016a1f04a8b406b82ba1ebc3a58549093206840358069077e1ee440f88010959) (q (ReplayFast.packedGroup 6 0x560a4c5c2c517d62fa45f382c717610b1697783630f922c7c1624867816e045a163c3450f490b1616382c501b60834538438b8e9e1e043b2838b070e0a04ae7438b989e1d3c3c087650c3613749f1945901ea5724271856707164bd400d839b037e14f21c5c38b189e1d3c3c087650c3613749f1945901ea570c3b1871f27c200640f1886712aa267445086470ca22664064898b052202dc16b9241126e17b41b1900a87170e2c9d6c2dd070d0e2e627874f0f021d9430d84dd27c6516407a95c90e3e13b42718567275a1d3c3c087650c364f8ca2c8c4f071607344aa915aa75b1acc32b868708ea0fe429e93ad08a157662388578abaf07443f255d58b96080aae9d4d10c1d4bd662784dd0e9e1e049f194590eca03d497a55d1989e138c26e874f27c6159c065855722d65162ae0d43f1061456e26e874f0aaa456c07ac5550dee03d495d515ba2b6006cae0435d86ba423aae7c62704e957361069106ab9701ec010515b8aaa1d3c97d86f72b961d7a3d2c4fd0bda1e942b751378e0a44dc35b915aa26f1c14307915aa1db44dc14e82af21d944de89b829b21f9570626e95c32b924bec00a95c0a2d7464cac080c6a2b7456c8b5872b22d1572e26e92b525761714ae4441f837e107aae4c01d003e4beaae3c5c70405571601e8174ab87002c00692faa91b1784a4655c182de00841cb84b4ab7f011401055bd89fa15ba938d2710add56ee2aa863f0dee1d7aadcc4412b6f145c2b655b58c163452ad9c5430ad956c62a184670ad956be02095ad81360322ad5c09f019156a6362844b0d7d569e3ce8d52ab4b010c25d55a397d61c3c5ee55a18086011c25a559f8b2e1674343559d8b161a1aacdc2210e3e17843c25599a4e24b8aacbc3a72a454f760c4870f09fa0dcc93893dd0add49c6938883aa9db53b42b75595890a1914362539988ce21629bac80f25a24e62927c505257a493c36b815726e9564e43086a8a7534ea48cd53998a02466c9cc81a2a6eb1c3c9ba52b5a5764ad495f5591a3461d92369c2ff0da61b443bf558fa57e4aec0a892b5808a05ba8d8c70f0a024bbc3e391b1101e055c95a54cd86e653348cb558d8926182c1f5558ba72e5292ac4c3c108960faaac3c00501915616282924eab0702dc806508d853e0ab48465581807a010425a557fa72e1d92abed2fb0f05532e01f94ca81e3026c078557b88f219f4361557989fe15baabbc58d05fd55d60c09358aae731346b85571811e0512a5ad4b5233155be30586c2aadb1d2c440556b814a1a2aa69c4df09de0fa292fd4d327d51d268cd925f25c50f261e480eb08a119b63a4866d0ed955a604783e4a39705742a084ff2395559e2e483e8aacb166c3825523811e548aab1cc4d186155862a091caaabf25841d1555d8926051aaadc2ff0da61b343b143a989ee15143e291f30f76475441d83a8a34b186c8d255598aae19443b2555789ee511aaaac83d25c5554e0c08874aaa300d4064554f88b655361f88440aa970a4caa4c2992a8f027c13d55458a8a21323e5c6d70f95550e3238764a957142ca5555418aa25162a9fc0db05a2044aa2ccc4f0e9e1c6c3b194590ec954be2a7952eaa7b057427d91b0aa7711fc2bf487790ee1ccaa9cc65b0ef954de3ef82d48913153c24455358a1612442c0553382ba417aa98c6470ec154be245857eaa5b166c32b552b880614f2a94d2670fd153d6a7a81caa36306248d893eaaa4f0a448f48298aa4b205422055238c16124c1f355218c8e0a62a8fc14d032954762e58208aa3719a48c0551786c60dac6d5550589fa5412a89c647052554460be91b127355436022920eaa0f14642b7550589f214045c843dd8a8e12ba1e7c3dd079e13caa80c5d90bae13caa7bc541095d53965ca84ff1c3d53462de9506910322042b654cb8b8e0a3c10454c98ace0e02a5cc70d0e1e2aeaa21c72f2853497c2b6541b8e1a1c3c5b5541788fa15faa02c0e71d454f7628c91a8a7b30b5c14c537583021f2a244c4890afd15f6285857ca64b466c981d303189949de7ed8fb1020e408268ac3c108f20faa678c46d0ae133a627e886c99770244598c18f23b101460278051166234244218d0498a753a41f14b31aa022f42549c6f90ec120063778d148333116c42c4051809e01440cc8b3f10862d0a32ec6452369174e0c494b88333013402881d3009e0664421804d0ba62f640ae8549152e0dd49cd87c50f764dd40e145d397b2174c54b8d1f0e420ddc3c1867d01e6036ca7245d3a886346c28688011a3d06660ae81d30a922a4c5ea819928ae1f143dd81c3016e46dc67841999a2e34649f085d280a3013c026805103322cfc65d8b3d18a62ccc32e8b3127c22d14377932516812206440883a8cbb152465d8b3d18a62ccc9f08b450ec218fc31b8645166e466441e91d50f7620ec2ad8499160e33a432e84ac99d32cf446888cf0a92055c598831305f64e2c2d28b410be21cf2629cc53168a466441d91f3232e2c1a629c8cf11a21d3c9438b3718a61c6c9e1876119d24a8437c8b3099d31e041c18b070d821164a634ccda53a535a629c74f0efa19f45838b390312116c1f880e728fd06660288cbb009a06646748c53199933ce1a4806d033d314e62991d71a1e1c349948bd298a732ec6294ceb8aae1914215417782ba41aa0b9c177001205ca629d1d702ba) (ReplayFast.packedGroup 6 0x3fd48c881c120c51cc62a8853f0e62083469447318e6208346954731841a349c69184670e62089c87246d3816e08347fb431f816e43ac7fb831f20190b16135874f05960c6c3c0865b27c64f84369898b17620b14805498b931643ec861498b845208cc86a41fd8e9e1844667898b03f9333e2ab864b0ec9262e308874f189e137407a8fcf07110e2e88e9101055e457a0fec611004604cc627871b27c207f49f0898a83fb1be43b085c703fa0baa099c74f189e1374a6884ed0f021acc35c94290ec1033e87e835321d1008e3a78023250e0b7c06740238e9e313c30894d10b4e162c4cc871f0e3613b43c081330eca1d8429286f90b960e2c16b82dd04fe1a1c011844b27c21b4c18d912127c21b4c18d91030562411a011c31b27c21d3c3b286d30aae149462784ed27c61144667809b20b6008c86c8ff903e643fc1a987d90c2e457c3c990029ff3445c88c90e9223a0c7c80541338b1619348d285c301961d8c08e81330a4a114434341fd83fa351e18b862582a20c121c5cc4f0e3e13b43a787812ba20ba41c586868c23266418d8c4f0e3e1c6c27684dd0e9e1e049f193e125f61e7495086110c36189c3b287610aaa15442ab87050c4a183c6a38ff9060a0e2400b80091f9e416e17580c9052d3fe63828d471ff202bc14b82eb21fe447c2d9802b03e61f643c9863503821044667813902760fa4a86905a9ff31c146a38ff9199e45a487f85a92006214c3e9911f03de446c87dc23f21f5447e86b83532195446e11481eea1ff45841a9911ea00716a434d86309ff3125c099900306a63fe26a3c3891a8e3f3e16e81cd00a1351e175849703fe483c1f14ccfa2ba43fc157911a8c4b313c38d93e30e9e1e0497d861b0eca15543b087050aae1544294879d133213b427884dd05ae0b8c1c48625061a095c0dc80508c4b0e2406586270c4a333c7e7830f1a8e059c0284fcf8616075c04881b89a8f0c3c028816101e650aa667c05100f603cc0324999989e13b426e874f0f024f844cc86750cfe186c6a387652b3615442ab805729fa0e1c24b825307d5266662792fb0e9e313c26e80f527c21c7c38d83870436566c1718251000a00444cc830503f926661c48c4f09e213749f1954102ea06e40eb438b823a04cc228431b8e9e1e048d0861b199e0e2c62793e10636560c4cc959b1f9d0c6e8d0831b05e21be42e38310a98f001c00b8170a88700140088170a3430c6c1c5874f26020e1c3b2855727c2313c3c08ccf0ec20bc437c89991f9e351c1258253061e0e24a8691a100a143ae27e846728853f3e1ab90ea9a8f1c7c10d4ccf86a23f3c6a38ccea2471abc9204d478e9e1e041c583872b9e448ca688d46a247313c3a787810c36560c1c5871f09c64f8c2b386b30cae155c895924105c61a1c1fc91c10a7a028c0764ccf9f9e0e2c18d8c4f0e3e1d3c3c093e30ec21be44cc8387199e0b8c17495d32255436e00d800d019926660f38627133209da667c38b0e9e1d942ab80cb0f024f8480695cf199d3f3e1c5874f0f024f8486d87650aae573c7e780cb201a333e667831d06ae448a7e7c38b070e436c18d87610df20b8c19d8233046a08a4870820500723f3a86dc3870716313c3a787810c36531c17190daa98f0bc43a7878107160e1c30d86b30636313c38f871b09c6159c34382eb03fa195cae4855707f214f40df801900361e7286dd4c7067608cc11490da83fb07f437c8310abbb564c3e455db884a125aae1c1ad0125560e009801525f5531e2e395c304090e2e3a7838b0eca531c1408386a1d70d44875554785ae0e1a1c5c38b070e09f4a63c35106ae44ba4dac28b070d0e2e18d82f107161d74188438b85e20c6c627874f0f021d8437c838b2b86189c14b803d061d0e2e3a7878107160a4c14c899d8c4e551a4cac9b525de24521c5c31b0ec21be4178838b0e9e1e0462782d705be0b744ca82970c4e1a2c4ccc01b25f52656627871f27c6574c18d87610df2155c2aa920f0aa21c6c27684dd0e9e1e04064801b0f3a125c1f144cd89ee13321c5c5570032002c0f181e726ce1d74149829705ba032218dcc4f0e361c2c9f193e1071614fc2aa855106361644382876112aa191c1c382d7133a26044ca8937058e266218dc38b0aaa313c38d84ed09ba1d3c3c093e306360e1c35986b70d721d8438294298b920f8a97ac2cd26790c6e1c5855727c20c6c1c382d705c657444c5ccb9150e32f41b195828637262c627871f27c6574c18d912b86a2351e1ab912a86374f8c627871f2ba6262c1c585570aa2155429f871b09da137418d8d671ac235646638d49133e13dc23391a30ec21c142e485cb07d20f8c14b829300ce04e405782cb154a15b408b899b8f52211a18dd3e127c6402c627871f2ba6262c1c585570aa2155438d84ed09ba0c6c662899b23461d8438285c90b960fa41f182930272351a18dc38b0aae15442aa853f189e1c7c38d870b09da13743a793e327c217b419d8c6118be318c49d84f908ce468c2b68761107e1b5c38285c9101e1d241f4872f164201f418d831d2b36442a4c5c98b070d333627b8ccc9a8f359c5518d5f1a8e355c5f4846909fa531a4c5c26b0716155c2a8853f0e9e1e0432d8c4f0e164f8c9f082cb2b9e0b7416b827f05be262a398c4fd28521cc2805cd2b18b617b4694498b9316348c54d8bdd06d2))) (q (ReplayFast.packedGroup 6 0x2f149ec8c0e9d030474740809f0d163d3415ec2bd1e1a34ac1608eaa823b3d4c08e82b71e613e2673483db1f11047608e8f31056a15942b3868905c2430e0798ec0823b159474c8f2b056a3af408e80f2a0c715942b386af0d11416e64b8f06a02318f42d2500b8aca159c7fc50079df20a9477e4ff98c4e3fe279ac5650ace189c2ea868c992f325c1418e9e9dab15140e14c979d3e0a3c1448c971e623b540fa85650a5a14848058f350612401c3b3812917862a0c06e8c989e6b0d5c79a50079cb614b4275852109b20c1c1848ecb0ece3ce40dc9006a0170a2464b8ed50aca3aac08d80f2a00f067459650039076403264bced5200e325c80181f520164e14808500b8aca159c64d8a850262030c08d900b192140462b28bb914ae04c4061811b176e402e22d8eb8a007325c8038ed503ea159427385670ac613646558c9314fa04a409880c30236322c75c845d194a0fac3038ca70e1a158c5de8567109232aa64bd0071e620a3c0fa81e30aca14b42958563200640441b6874b03921f344468c971292324c424870d194e1dc432d86670c5a329427484d90e861cfc2f892a8992f0db40e491f310761594274884909821c348058c9705ee11b49498c94a02315942b385631956326c231901118f2416c41d91f306a6072282dc5670ac632ac8068ca305ee13f427f8cb5165e0c7e37a831ea023159c2b18cab0aca326c23184eb09b20d9497787c923e61e9c41d811100ce4034651901109fe470c59750118ace158c655856512e2326a806c4f729ad402e260846305ed400e79881f50ace2f143a58563177a15945dc84630a8a15c441d829d0542400a803c29f1e61400e94687709ff317843464ff7854a3c227fac05301dd3b560fa8e7b05060a2476b8edb05423bc476d829f05363a8c76a8ff38bc24822780c02b03d934ae2b280a51a47017407b49f993f23d9c79c823b1dfd333e28a874293f327e47a3823f1df927e611b82451e010c8e79e8f21056e3d32190c32309a60c824dac31109620c3a4cfc027231d2666031805d08a1262e015918e92e7143c0e792dc92e303742319401039125ae339877092cb27d44f9802092b7143c0e881b6866b13c43be877f0bc20cd41104959806a0464ad6494d8c36194a4a5c5070aaa1bb495d467b8cf60f1c22746418aa60fe42398641076610aa4a2c55728f90c7e28a816b063e12e249ec51126811cc625791cf262917462dd85c30e7516a62d485d08da712fc26886b38ada4a740e3443d88c2199c308876d0982133c2b68fd708791846444888b10324ae421e84bf0ad90e2eaa48274863f1c640c7874107b606e218dd171227a1a748b742778c42171c1428656819f113c07b8140809f0a0c01f80cc80474f849f1874f189e1c6c06780230b1e007c006804f0eca1d842aa85510aae1c1418d94e3070e0b7c1748205060a09dc187431b989e4f8c0278761019e008c3a787650dae155c2a880150e3e1c2c9f0831b043e574c29f800d00360e1c1c582dd0192184418f89c313f6253436988be863f006c00680c90d6624fc4a58945063e226a359c01b001a032435989c1114e26c42f68d228d67006c00680c9058e0d144fc87311175184650f8a21137225242f68345041a44121c5c53f12e225cc4ad833b058e25ba18dc04f0e9e1d942aa9547071201440678023189e1d3c02787650aaa551c2ab94fd0aa213c404891db04ef055c4b2896b12de555c44f404f819e008c2ce858f009e155c30886572a8e4f8c3a78781189e1c7c891804f0aae033c011858f0b3a184432b838b0eba15541cb831b0e3613b426e93e1070e0fa41c481ad04ed0e2e0278555071201440278555019e008c00f800d02e21d7418d8c4f0e3e1c6c3a7878127c64f841c38277803e163c16b828b062e0c1489b899e809f313c26e82772bae013c067802307361d3c317800d0b3a006c2c780150f02196c38f84ed27c64f841c48387039a0b2c35980c90cae551c10f91230d0e03b422884590716270451589f9129622ec1a28731816e08347f9438b803600340648731071626e44fb8949117202dc2f68345200d1cc64e189232bba4bba13bc04f019e008c627800d0b3a007c2c7871b27c64f84182827728b2184432b89b502e20c3a308c74f0f021acc1c3441f84f60a4213bc0cf0046313c3a7859d2602456a027c0cf0046167400d865104ee19443a78567019e008c62784e30c5e007c00d841f0e9e4a1c067802307360e5c2168459009d0e2e27e861105ed0c064308840809f033c0118c4f0e9e007c3c0865b0e3613749f193e112e225cc1c5830107120e1c98082cb009e25acaeb84f90a9225bc2b68611ab2621021c5c31b22420d4c8b140cf819e0e2a162c5550aae483a067c2c5189e1c7c9f182d705be574c06742c58c22079c0f1800b00320b12308c31b05ba079c0f281e921da446487482a322210e2e0f4831b22c64f841b18958858b0a4c14886510191033e18d81e703d2078c0f282c5019e432c86b82af21850b169f0893d06c607a418d9162819f0b140f381e503d208a406742c583ce07a40f2838a83fb17142e487608047008c1c3413380120322011c9990636313c38f871b0e161d3c9f193e10c2253440118133199e07f48d182d705ba1d943b086d70df2172c14b82c513161cc462f8a711a4702dc808498ba202) (q (ReplayFast.packedGroup 6 0x3aa415b8eaa8f27047472f81f305820ae479283831dad07ae08e81f30aca159c16f868903d6392c3c987d91cae08fc15c8f288fb304742b2856705be1a243c982230bb6087402b87d9047a395e15c8f228fb30ae472b479384461e4c7b741f38aca159c16f868905ba088c13e828104fe07cc7b78f050f2708fc11e8f9d0d6239b20f9cf070aca158c7318f6b1d0e184c2d9802b03e61f643c98635080a104424b8f649cc7088c2b28563047e08f47318057043a176c7488f9b0056184c2d981f30fb21e4c31a84050822125c7c64e638aca158c7248e690056184c2d981f30fb21e4c31a84050822125c7314e4b84463acc752823f047a3aec3588e4a9cbf396c08e85650ace397c16f86891d4d3aae75183831d693a9e7558ea71d7a3c741588f2a9d4f3a9c15f82b31d513a9e75382b91e113aae13e8eab1e3e0afc75982271d493aae78e8f6f044e3c1272fce5b023a3aac79c8f0d04663d1c15f82b11e9a3cd47904e5b823a159406880f305ba3ce472f8f0d0462396a776c0a505213b8602e82189ccb14b42b3946f0701397e11185651cbe3aac07992090bb63d1c79c82491cb7396c0908eda9cbf088c72f8e651d76176c10e80571d66090c7254e65848a3aca72fc2230aca03cc90485db1cbe048477682451dc1397e7938e5f1cc93c9e12382431ecd18ce30986329cbf09141238e5e9ca3176c82d49f993f239447968f39044e08f47934e5193f2088c77e8eff0456090c77c86b11ca13cb61118225046e08e478986b11cbd3c9e11189f91e1a1ac472d4f1580ae087275cc0570431324e1118f531eea090c122822b1ce63e8478f86b180ae169e2ed821c853b14b42909542823b0a743588c930a5a159c2b18521023a0c343b18bc319524e1465b411d823a0c8e0e08ed0853b324c14e85a70aca0b7416f838301e63ae41918ea29d7315942b3868901e62a1452b8a7914fe19a40738ebc8d6304740578299052247a408e80af05220a6464985650ace1ac475c8fa90d12402c34790071e021f443ef8f5301fa0b5275cc0af05321ac41568f528d633a947558f010fa21f7c78a810b1e7a3ae475d86b11e4e3af2358c5650ace1ac43444f158aca159c16a868f0d123af433590ca9927169c08e80af03ea4f6416b82911e5a324c78a8ec09e7b041c0858e4b07c23ae2793c69705aa03e47934f159e2a0ab47d44f159e0e3c043eb879b00563c5472d80fb009601ba78ac1c11db63b2c0d690629a5704dc3614c939a5602947c8825e853b169c08e80af053a07d49ec82d705220e147968fa5014a3fd25dcd3ad03ad0af60de8774853b169c14e90c30aca159c15e8eb519260c8c5dc8bc514ae19cc16e8f7d1e7a402c78a4c9381ce324a15ec56501e6029416e868b057a3df2861c3690ace26761b58bc486471594151c0df01b62ee214ec5a70aca159c14e82dd05be03cc34482a3056e3aa41608f2a856f0adc15a8ebc854715940798f251d6a0ae47be429d823a02bc14a8323053a2674792429d8aca159c14e82a305563c248f38f2a864715942b38f3d1e420abc19191e71e192a2e3888a8a993713a4275833d05f20bec21a4c938aca159c2b18c9317724e1464d4ff58aca34ac12f81211fe9418e2b1808f03ad3e9615e8fa49e5b418c8058260857b3cb415582bc9e5b3cb479e4fa59d7a3df41548f4c8b4f169c7d24ff78c221dc22d3cff7023a15942b385631dee430c07c82d921ae37646df8f531e0e3c043e887df05aa1a3c33385a6a1af159c2b290d71b8e04747fb8ef721860b6407c8f531e0e3c043e887df05aa1a3c33585a6a1af4e1408e80af1fee3bdc86182d9053218bc2b284e70ace158c26c8c0f180e300c60695210ca23024600866708c2150c1f88571107a21044058861082a1a8c1ce85e9011e0fa278ac2a51e29432e3348c9aa187158c0ed505b843a00542d242178042085c19f4ff783ea3e962b18c810ace32249c28bb49f2b039c0e44f8986fe0cf2796c2ad054e3ad46958f149d331a3435f4e7d86d20dac6074e5584a2015c64bc5e10439267615085650ace3df414d91e71e29169e3448fa8823b04744ce85650b4e03e408090c28b4f04744ce905b004e07b43e887df0aca159c2d386890d1e0b522d3c5a71f5126762d3811d0596325c2b2899d05260a4473e809b1cea03dc72b805d0536395273ec5650ace39f48f38e991d520a6c7534e99853e3fda73ecf2b053e3af273ac565219526762d3811d133a0a1c74c8e490aca159c8f38e7d054a39d40528f88933b169c08e82cb20b6325c14c809f1e5a1f443ef899d1cda3e947c88ebd21ae1a7434f8f9d07c23e5286bc2a51e3a0b2c2b282d501b6037c5dc82550d7e30827c8c5651f13014c07b4ec78aca159c34445a7823a416c86b85a71d8d3cb60ef81f103de16b42d98f888b4f0a1c2d38565055a3b0407980f9023e0b5434c86951f213c9e2b290c29d8f047486b856505420a9c1568f091d52017404d80f68b4f077c3f087d303e207b40f78027005e169c2d685b70b663e2414382a11e4e3b1c7968427096254327c4cf891f35435e08e82cb192e0a4415382ad1cfa34ac73a411d9ea6047413f8e9e823b3d4c08e8f810aca159c86a82dd05be0e0c07992951e620ae476050d58ace0dfa865c11901e53a0602b8020823b325c08e8e81050209fc1b5856706d2) (ReplayFast.packedGroup 6 0x1e421fbc49d0f550e561ca83f68f5b0e543d650fd8baa448a87dc54f2bb10cd60308334809f027c02750ed8a1a4d8a422c567108907c60ef81f0a1d70a0441a4d198a063462874c50f2bad43662a89410a1af1414997495b831e256a3c0c71f0e364b249508780a1ab127c910444d8a7a029c22650cb831e02442b950c3862e0c3c36686fe887b1d2c21e4f9d872e0e642cb858f0a0a3e72831c6ef0ec1402e2cb858f1e9a183a803c27b05293fd6281854d25753dae1cd859d0732165c23f8f6a9f4f0e5c1cd854f091610aa7d2c3970732165c2c7850b09223e761f183e51f37023c3074f918e2a333a7c6c4871e413df61cb85a10b1e142425a92bb02d61c023acc7590a793dd60488f469edf1c34ab64f6b8d0a113a7b3c68508ad3d9612b82048a7714ec3b24f4d89263c827a3c3970732144c1f44f3d86da1dbc79cc4d3038d3cd616e838e818f003400d80c7019a3cb62468cea9e57144c1cb83990c16467a794c56709420e64769c7211da53c9e1b694929e4b11cc6754f2388b225da675c397073633aa790c3970732023428983e49e1312047844f13872e0e6c2ab864508653c261cd839929a925de1cb839912ed3c0628a938e9dff09649a94e6984b239a276dc50709693b5e28a84a107321c64769c18f09e5333666681c69d8307d416b82689d7b1bbc753c51526c53a8e14587609cf707d41884e7581d21004228461d929a194c30e877c9a4711e491b4d198a9a12d2680c0b71799188e2ea86230b49326e286871529792a562879262951b0d941a391b092e30624418489f83823a7a3efc56303ad10967538f1d071e1f7c07c84250ac6075c7a98e9f020e070473981ad1da11f7e08e85670fbe2f6c44f8b450ac6344c76b935e8fbf1f7c7538f528fbf109408e889f0fbe014479085650a5a159c98089710ce63c1c74f8fa91e021a243e8868f2a6d25c62b28cfe8fbf227c2128f211e3a3a9c08e8567070a0d844b887df17b525c64b8811d0ace1f7c9af8b448fbf15942b38e7b1da63b6c78087d10fbe0b543478669252925c608e85650ace158c6898cfb1cf63b4c76d8f010fa21f7c16a868f2585227e08e8f2106763c742b1889f15220734754489f884a0474790833b1e3a3a9c274856709d613644b881bb037209a412f81cd02ce058454c8a59113e2a249ee8a9526e62a5a44fca59113e1594546856715320794297852b0426008407980ad0ce6039c79a8ebc92e30474790833b011629642b38427a70a2a62212c11d1e420cec27584d912e2109c2128ea9037639d454b856519fe326c5ec4425884e25c47908f1d1d4e04740e68f531e0e032c2128f97152e04140868ec11cea39ca212c40503be10942118fa71f1616cc019955f03e133f62b88cf9a53a0722213c971023a3c8419d8f1d1d4e159429685670a423a8c67e84271a0234642308d23039a1d947848f96884f14b408e8ea71e3a25c47518cfd1f7e065c0578f210aca14841c78f071eea1d940e681df0c5e032c77f842719f23e2c2a081f10faa1fbc1a7884d06953a8e943838f039a032a67ec971023a3c8419d8f1d0a5a158c2908d0d19fa348c0e68f129a4713ac26c8091037533f608e89711e3a3a9c2b1856519f60e3c7cb81cd08ca2a424b8cf231a463a8c08e85650ac633f46888b4306c213fc67f8971152d33f608e83611d463c9427484d926e633f2792c5650ace158c5a28a991a2634040be84ff01ba118ca0081ca99fb0d8408e85650ac633f459e8d0f19f62a440be870d01ba072c778c7cd111a513a67ec361023a15947788a8d19fa2ce4386817d1d4a5182778d35f168228fc27e89709d4b146496f4ea386c204742b284e90ace158c26c8bdb160e2f4c5e78a5909fe118c5ec937317ae1c3417b883b251a513a748c50126064e1a691c11d1e420cec75385651d2239d404d8d2304bd3a467528ea7023a3a448fc8edb1d460ab47784e919d4e3a44752cf23023a3c8419d8ea700a204a408d813104be3a94187832d29913a9626c85212b020474791852b02ca3a9404f917504f203344da842a9d4b3a9c7a98ea51e613c8e75383871e393c8675389f8876f01042e283b69e3b04740264f139e121d92786c36515753c262b285632bb53c1603381169dff15942b18f971f4e576c74f4efd8aca3be6002800701ed3bde12c82049d4f3b5c7538f809daf04742b38ebb86d20dac5ed4eab9bc619cc6e14ea989d613649aa4ea78ace3bdc1c1837e9d4b0a7c760462d8c5a1692748cedb1d460a7c76b4e8791a223f49af896e9cdb015c0494273813e09ca734c5c11ccb00fc1024e63824a03ca72fc5db04351f5e2e087d69cb74e1465247d784b600e410241eb84aa07aa3cdc79b0fad395e2c986569c970d0ca9e4c9b81ba3a8a649c365181d087e10f8f391dfa089c786421f843e3be411b8f12843f08ac1128efe83d7176c02b821e823b04740f582cb192507ae0f590d503d60adc7c047939bca19cc6e242b78ace39f20f9c5e1043507ae7a98e5f03ca396c08e82230aca14bc295856705ba0b7c34481f303d60adc7b78f0503fe0a243c980ad1f3a0924736805704320874049859700421f660b094268f27047411185db043a00540078005043615942b3868903ca14b429582010516183c31692a920b6399464d42b79cb6397c08e81f30aca159c16f86890f26))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc6e28db92d5f0da4b144143a9fe375c6dc817d092a47dc6e7815d1a7a050c92b834923ce321a0a1c54b0f621ecc8f987bb1062070c06880af02860b8402656ad83ea0b6414c562389da13743059622ad574bbc6bf435d86ba427ab54c347214d5a9e24983eaad4b2dd423390b708f658bc5b756a388b6039caa6548987e25222b50c13d05b20132b4fd2ef1ae55a76277918eab5b0ddcad6569b910e203c396569981160b9c0a351b382fa46cc41851e7811e182ca9182e723cd5a5e22d8b6ead2b0b741c2569399ce55e2029c05300415a46289848707d55a3e0be818916d15a3604582d9037609a412f818d23a15a2e043816703655a2605e813eac87590c0e45687abe6083484443b38dfa0ecc25d568587f211d421856778a1e59dab41c0f3205d5a06ac080c880930ebc8d595812b4201228f2d1e50cfa11f42928527089e13b43be567f874e0f9ab3ec0c3028d447e2a78471223e4caab3dc4710af5529624891f68e071c0c29b8527294a0ecc2e1842a88931124279567989261b124afc3b912bd59de24a8580816702cca0e466388b6198ab28c3f12ca159d627c8547095559ce3058268878b06341e25671a0023f3407d9042acdf0244ada53d58e464f52ab3ce231f7e3592955c513012207d495590c3062e47acab3566da35606e2b35c18f037159a63a7966786f21dfab32c3c108f6463ab31c18f2749598637c86e90b49597e23e9406acbb039c04a565b8bd21b5c39656598a16595e23b8578a7070a4c148862f2705595622f91c681af035c3c35653873a019cb26565188be10fa917c503245d593e26793f8ac9b142c1e0847707c948961cc9224ac970d1c690479588d60b443ca54ab877252aab13d3972c4d592636b93a8ac8f20743e6883098a711dc1e0850b18a649eab22c5c50b760f8ab21d1f50225479633e847d282e47942bc56418f3a1df294dc561253558fe2628808ac7b4a843be563b8cd64162b1cc7210ef94a6e1f880dd08be4a6c41884c52c6f20243e243c988fe0f22b1ac215067d01de0fa82d900ed58ce18b85c321850f5e23d83d6ac631d3caa1562f88ba039c96e562d8e8a1d9ab15c26b052158a622e80e703964acc96e56278eca1d8c37391a2ac4b4c9c6ec5623811e0faab10c3f1102a1fd4b0fc4c527f158761b68dd8ac3700fcacd561984420f1c2f08456ac2f163c2cb860e8eb316842ce839b0eb1487612f921d04d13d9e2cb83990b3a0e6c7b3561587020e22b09c5910b32183ab08cf150375583e04d960d80a603b2aaec08d2ab9582e16b838eac130f541e982692863011ca185607a4de574ab02c043040d580e0478266ac03010ca4755ff83ea0c5a6a3cd47062157f604d80ecabf717b485155f982a20c0aafbcfed16a157d6391871d234557ce10c821b00c2492a8b8c45d06ea45c2af8c86f2a5b4a3488040ab815609ea1e2c3c521a916362c6952c80ef01dc109825e883b078c0f382908833106428b841cabdf0d946d055ed83ea4f62af5c5c7040d57a63108652abcf188413d55e585be0e3aaf1c0dd087d3c361b68f0cabc3014c049541386ee504aaefc58b0b361bfaa24c70f289139962e582891cc9577619c834103220c0aa13c261284e09a2abdd5d12af5576e198832f09e557663908782abaf450c8bc869722ed57462c6859b0ca518461f8845b0ce618443b955cf841a4432ae4c3c507d554961f880df2a49570e22d95b2a91f171c10440eb81d60512074c0e9291d56b6174838c8edf1c341ba876e9a2b03b40298d14a55b47cc956559b8b96081aac9c17d264e38eaabdc5c30dfd55c61a3870f101e4b5c8cd83250dae0bc418954558cfa5152ab2c74f0ec94d2e105934aaa930a4c3a9838aaa8315941e090d4aa734c9c6555455908a55ec29b83ff0bfe5152a9bc381070953f616f8386a9cb0ddc1c354d786d62202a6ac5e90e161cb2a5ec36d28a552561bb8388a8fb07d413054618cfa1d3c3be93c30ec9516622d8dc0a8931c346d353b787d24edc1f3542b878239d2a14c3c1231d509e02b8220a83311a4ad954018b1655929c3c1e3061d4d6e2f483eaa69714040d2873300ce17a413344b38a0a12ca9a0d2ef1b4d1dbe752876ea65f150cabc52df8c5e1b5c3b347958cd64b743ca86a8a5bb19acaa652d5800a001c076527b8a1611dc93d52c38e1654e294dc3f101ba20c4959843ea52b47cc0e452638e1e1c346c0524583ea097a910c399094213ca8fcc567093e15543a79192a3d302ec0608020a3cf4a6c13451c389ba52528d8cfd522fa090487051a583d2079419f51a189c6128c181833ea33f136c9a55191878a0192805c08d20163d1a8c7c3eb07ca16fc90751678a2606da759d13306ae459a758ceb31d6213ca8bac46b08ce117456e40758932151c4044073aa9a1e54355400180e6000403a51718e1a45be3338c498ee63124aa65169831e4d528b0c1f5120f0c5c18786cd0609241648289070041457649389290041456e0c6807d0369450623d944ca26f1c343a586672831448e28584770af5447e26d857aa23b124cab8511b8a36514282dc1e520b539460f28e50a2331514a7642c78e1e0b1a18dd1410635445e280935aa223140492247358a021cd2881c0372b85440638892d4899b150426650ffaa0a53923d5c501270d12762809448829712740a54791893a) (q (ReplayFast.packedGroup 6 0x584c1d580d12d12008243bcea926161394277818d07d647f401085fb07fa02f44a280a3027d21c61a2962510ee21c41dc92f3a3aa4be2173d24300b63bb424682e70fd3144c04681b3261613bc0c583e5075605d2173ceed0a260234a2c814300b6123492189730ac250943fb93c513b237646bc8dc906e6062427c87e919025a2c17352439dda016c0a187251f7e1424921808d1f1a121c95e83a727562614a3852c589fa4bca921ceed0a12016c246808d074e490c985405b828656ec02d52a789ca063496241a7859e069a1e3c3c709e5016e953805b1a6d220ea80860e80b7016c4415499808a0f92441d459278918462a1861080b74a9c69b8eed011a4a9c69892a700b6150c27e81430e9e3bb4a2c81b3202a5264289930b02f2062c0ba856f007a011441d884129a6220c8f988610bd2071c418836101a21e1409e865b05961aacb5854999dda51640d98157202a016c2a184fd02861d3c2aa8509037605e42b7883b107a21048f987bb10c2071c4188ed506c203440578785027a04fc32d82cb08b25ac435586a90bd218bcb1694d2a8b32cc4776488388b2220c9c4c46728b1016e776814300b6050c3a78eed0e4a06cc80a877d0a26124c98584ef07d60f942ff90fd0e8a0114162875ea58f4b1c950535b8e964d1280ac4dd20294a9e77681431f7e4a9c0468513294252623f4c34510c64c143f4886f07724d6c9c454998ac24f146d9961d1b9237646bc874b189a0624442888b00ea499cb5a53c589fa15142b7883b23e64bbc9c28d80a54f3bb4046851329424f149538d7903120d940a18fbf1b9213e46d98dd3293221bcb128c812d165994b148dbeac4b17b49c454999dda023428994a11af2050c7df8db3260a20546258c812d165994b178dbe98971c3c1a28c4aa84b062c0b081b4a54f15149534ce599ca4c2a953c4fd0ade20ec8f98eed261605e495353c59dda023428994a102863efc24996690a2613b4a4c8167231d3e561b48f949ddb4f145a48eed2a5e4f14776968516e213e42a48b730ade20ec8f98369039203448e080e716dd4d263a7933726921df29e2ceed2a5e50940be93c52c495096a1292e2aabb05742575425907e4b44aae93c50a0205f477696bf02ba121c0d08067284955769e296851a6e4b8c41d955d1a7d5a1677681430df64af2a52c65101865ab29e2ceed278a5294026542582ba15240be883b107a47cc3dd8831284a070aa53c15d1a694f16a538eed02861c949e284872b0a4af47ce86fb2b2e51c4b425597801600740b753c59dda565c9e24eed82863bb4addc55123c53bb677695bb16e64e145bd55bb9dda2dcc27e8b6d0a9615bc0a1883b102a56ecb5256978d564d4623d9350ab77124c9c69697216d5236a468266a71b1d3c9c64eedab763bb4b6296a11bb21c3469b91e710ba374ab50d5bb1dda5b140be92e3107647cc41880d1107e4b4441e87bb0a025a840ae96bead8b05f4b12935f2d8a050c0be92e3107647cc41880d1107e4b4441e87bb0aaa1404b50940d82ae5032b62c3751a7d5b0e0ab9212ad4305f40d080672d413bb6add85012d8653fc6d98dc91a6e152c047815d06d24e6ca8887c5068e1eec6bc804d03860b6403b81f5015e051c776813cad433b5405796a0ad87050c3a785010aaa53fc4ed89d91a6e023c37d921302ae0da4a8883471af21d9c026946f05b207d431d860504d15b069c28c88ab77050cadd94a786d2529ab11c40b00e956ee28094ff190234dc1a496232425529e0be939b26be1f1c6408dc925a20d2492b53c582864f14a5390a6a78b1d3cadd87210efe1df41b0935f13b6276469b93c528de4a82a52c08f05b25292a38c557090e023c95e83a70dce0f9c2fd94710c091e063c0877ead7f4c9c6e856afac5e36f2b4cc5c5241d5a16ada90a6ac47055cb5755b596920d2462e555da51a1dbaa53d1ef164a0d1c636511b808605d2402c45923ed1fa638687e925ae2014443911aa7ef099c9fb825e86fb063c1be47338e1a4d143998519294d4d163869344a23b155c06186512d090b9e289808d223a0b9caae958d0136489202dc05b2b69051e09e814708f603daadac4932a46182c1738147076e1b12024c51302d2012202dc493093e159c289808d223a588cada969900b647e407b56bda53a20e2b5dc3010d555ade37d922ead57057ca0e569d83fe0a4288ec2e7223946461099190acfb07f490754a5890e59f298bc6fb262d4cde3a79336828752940a18b79011a144cb5e8973092234f4b55969d190d5aaeb5d8ddd2d5635fc38794a51b9e13e41a285ed2d6d5af6a528dcf1bae5aaca5a8d7ead77050c5bc96bb2cee375ab5dd6ab1afe5294a5a8dcead57050c5bc8b31811a2cc2a52d4a51bae151427e856f107647ccb55814316f24e7469e56b986ea0722b4ed68b2d3a4c2ab5bd38910de4c1462556b583960fbc1f880d1228236fa625c18906de312ab59c5c50b864aeab58d2ef1af51f9e0c4836f0fce4bba672c0d119c9050ea7f8dd72a5e050ab57c3692a21051601e817082875acc1a48c87068e35fca7f8dd72d5e34f40a18ddd02fa5ac402682d900ee142c0478145028e026c060966501ed5acea7f8dd71b725abc6e781431bba05f492b87b123e620548f188310a4a03448dd962f1b895abe0a18ddd29fe375c6dc817d23ee11fcb578dc4ad63) (ReplayFast.packedGroup 6 0x15149c2856f15de20ec9f091f325de2ac2951cac121d22b9c951976515dd5d9e7bf95f322155d969c28a629fef19cc1f88ff6a5cb1454972552daa5a20eabb1c64720c55d863e287c9101220642628444aebf1b5cb92575d80c60872951c515116222bc7c88ea70b7a4a8c55893e1298233842ca8706a5472bb45318f911d4e16f445888af0e2a4fec95186e121d2196c3ce8ae915ce2b6c23080e710e225c2923d1ad252e063c28a87150e9e4d8c9b093430dc21bac91885d50b4a0cfc12a9246aeb719a479c45d78ec61cf439f85d7272d5d660c6807d23b1068e0c0834703455d5ea288aeaaeab1bccba9c5bb0e795d4605f80c500415d3e22d95b3293620ea416c39310595d3638a87828c5b128425185310a6618b2ba5c50f0b0110be324842ea96f003c00380928c671a54319544bab5e25641f2540f8cfa4beca5b534d85d20734b9e934ca61b1244a0752258a264894010807d07c902f60e8930c809302342898553074e5614243804907ca058c91280bd289545be22e916e86bb0d74855574987860fa28c5c6970d3a462aba3d5e705315d160e6838eae87507c2b857418d161b02075c47b01d5570627e85452b815cfe27e942eae7b073479a573b839a06d2b93d71f1337266c0895097a12e5c9ab9cc20d22155cde01c97358b82081ab99cd27041a318ab98c357058545668a9872b22b11b3636682feac0b0c34b0240258096009407d806eae5f029413d49318a1224c2774cee71dd214f2b96c4fd05ed5cae40a928d28d95ca610682c8ad971c5c38985a524d25b2ab27c67d273d1db694688150ce6593c3b64edb8a2a1cfa380c7071db61c024c5c23b1315437604b80b8a19f433c86e822f21895c9e8399075048a41e284bd097047608dc8515097a12e08fc84857258e9e4ac2b91c62904e95c8640a91f310ed48de2379236ae3f150c2348570a93715742a1949aa6e30fc422f80df08824dc499c414f829e05bab8ec49f09461c1ab8dc60d2e33024493d571788d250fc2e94439898a10e440457158e421e12a36c4430882133ca36451788c6509441d851685df0fc422f80dd0a9602dc41896470f8a1f2440587a705dd5c4e17e82ff002216541105711a93a440212ec515031e46b494b871926864994918825d0d620cfaa48c71529215c3e0ae9510ae1b07348b4570b8a8a15bab84c19306795c1e0c7871923495c161bc93e2addf4a8c99b46038c0617dc9645425902a47cca1248718f9221c440c84bf0885145e2b882f70a2e5bba9d5c0dd23e62054b64836127561e0ab81d6c91076578ab34c013003203b24c1c6f10a0e260a96ec45d25b953de27b94f68c5713dcb3440ab8c5602aa9bac34726e93fa60818fe88e631524398516b893e45aa927c347249d33863908ce0904313ec410524386da03742319242ae0317dc39d52439e4e1b4c9214775899e1dd2b7fc6ed25795bce28396f2adfb18341f456fb86125be63668706adef20ecb7ac3752de1035e06980d6ade71bb493253f189b64fc279ed28d23e61d2c79e56e586ea19a4b72500388c65b2480156f1a3e652b2af1c0dd08c65bac17b8517097e072495995e2addf130cb23c0dd2c8e1102a7ac0dd08c65bac2b8836110761e148f988152757196c9d547db81b60b3410687db0f9147263bf836101ba118c8e484c3097e53d2b76c20d207151a6a3496e0add7118c2b896c910755ba61e183e2adcf039c8e456e590763ce68f9928d1e721dcaaf5c2952bd60a42b71c7170e855b8641d8570adbf4a742b856dd8bee1d0ab6dd2d303415b662e18706adaf0e6c1cb8432adab039c6c7543792d6222c0739436a7db019c9f655b98ce6118cadc48638686218ab69c46101ce19ac43881caada3039c63e41a580da0692752c6691d4a1dc4445926727354b0628392c0a93b527444541a586860692b67c37512d55b3600a801b073203b422856cb8bfa1cf2b64d1f32925593e22d964ead8f0244a69564bac962d22b3ad1f30fd14b7e1f783f122822e3a20ad67525be1052b62c0910c16534aa15c47b28555ac62ff96b0a9a7144ca6981b8ad7f150cb5ad4390fd15ac62f985a4ace707d40489672a9cf1284a7354718cfa51c2b56c1ad04cd3c160578f049f13063c7c456a58b1e168438256a18c8a1214215568b89461c129c3c1e9270d5a2603e91daad0b19443b356698a8212aab16c4a509460c12b0ec46d08c6363aadbc0e7149153ae30583e2a8e30fe4a75495d902a47cc28e895c876b0ed425a4ae381ce2b8a3e5d585257a055c3e554598cb61aa2a12c0dd275550261a487a4a78b019c76053ab838a134422152f987f211bca4f52438f9247cc40c883b2b6e10fa8fec2e52add47263be877f0cb60d8443881c8a33f118c2a1856d1076456e8f9881519c93aa639083770f0533961f8887781ba2572438c7c923e6206441d95b88fd3036ca5742e787f221120a1c131025e1b1209fc54523923b5202dc13f00b6121c77692430fd104fe02d84871dda3e34289808d05ce490c4b981430ac25284a12813f13b235e46e98dc903121524672815702ce21c443b8c8090e313e424c870f0bda21c2672ceed036b02340d9413f9dda023402d848705ce1c9427e85450ade20ec41e91f30f7606d40ab8ed5015e339409f41b5811a144ca1284871f1a50248ad81b5233e05e41f583e51062))) (q (ReplayFast.packedGroup 6 0x5552337c65b1b4a26fc4dd86710cde507436c8da3273e2ad2960c04b02fe068291bc1d3237948beb6a8bf8a1fb47249718b64956b19cc6d347b38a925572081c7b308b248bc08192c11b35040e8e48b651b4614043d9845902062ad44de89c10a8a5124234961d25c6361c1fc83c125f220f48ea955d1b2614142a983a72b0a5a6c91b83e5085a43f403f809b263e34a2917c7b302062ad48e48b65245e366c2a284ff08d24b8c6c3883d23aa55746c996ff1b4948be3d9845921b236923d9c7b3236e48ba960c103156a47245b294071b2649645fc522f8f66040c8e48b65156a361c3988d93245e1ee48f992ed17f148be98a81571a525adc6d2473182ba13ec39848138a9a140cb2b47b39a52040c8e48b651b36151427f93f5107a4754aae8d930f66361c95e810323922d946cd854509fe4fd441e91d52aba364c37d8da48f7f1bd496047b3820647245b28d9b0a8a13fc9fa883d23aa55746c9940d1569042600780c8820747245b28ab50dae2fe40be810302121ecc6cd854527ea20ec41e91f30f7620c407d95550386364c0ab85052f324afa3d9cab50212019c0818bf90dae1ecc8db8d868f6747245b280b70f66364c0ae84fb10e655541ce87b92c9a456c6c747b3816e152c8e48b6502fa1efa084c10317f247245b2817d0dae2ad40848d930f66361c2a580b72f021efe7fa922f073a055c9ed93150f8a1efcb2a88311026363c068841723730f041f791b8af032ad43d98d8702062fe48e48b651b36075c9fa883b108e47cc3d4939b10ce0d8416583851af51ece55a8bf902060424bcd8d92821347245b2817d0a92057427d81a10f621ecc96891f30f76475441f81c52aaa4c5425693f51b1e02bc6c3839d1b360fe42a784710859040e5fc91c916ca05f436b8ab5020604246c9815d09f606843d887b323e61eec41880ff2aa9042655a86d708b25e5ca038d9a820747245b2817d0212040c41887c50f7655546c99797257a366c6c39781245d55562a4815d038551ce0ae94732aa95e7e3069776a8e71524a39579d8e2a48b2bcbc4692f2d5e6e36b92bcacab1efc40997970a9602dcb2a540daf3247245b2854509fe15b441e87bb1a524c54a068da4af3315546d25797a57a361abcad31f257d5e4e2aa853caf23073c93e578fa346418abc6c06723b55dee0e7974aa39335ec8e4977aaf1706cc8e183e1199d47264de89c11b4a34a466b91c91b4614549b990632f131c5c38991a2af0f021c0dc578581b65ae2498c6f512615126234961d2382361a8e4c54523924c8e6d384fd28924c8abc1d0d715d31bb4574578182ae4c52bbfc715153d47268e48d7aaefb456c3dc51c9a3925dee6cd90e91b4947265fc89bd13821514bbe8d7b1a525dfcbc08da527f6196cbbd8ab5239250fc6c78d870cfe1a042ab96610ec55dee0e6977aa87f1fa4234943eaf0313f427b8da31b261bd4753577f8e9e3692bbed77d1b2634a47df8da4aefb3694276856917f25df4bc080f903b6008c3bd977eaf035df455a81cd1af55dfe3f491f31076403422c84692c3a4cac6c3577d8e2a368c27e970b107647ccbbe87e9156952b61b094acaefb016cbbdcf3519ad5906288871526c61d0c37986e50c065902bbcc51127813fde2a1845b1fed513e1b5944ea5e3155c32892f0aeef14441f5577588961a224cec3691339220e2e08882ac0b172cb02577389e60f440dd576583d2079419c57578b76194ab4dc553074e10aab3dc375259606f40e35607859a5ca294fc18b02c24a7aa58cb072cf62f4c5e392e3296220ec94693010e8e1d3c5ed960717925bcc5eb9765071159ee2e28bc6a96352c45ed80512d362f24b798bd70e1a2c1c28085c517a6151499145c58df61554a038ff50ec21d8c2e284210ea659eab4dcb0700a252c4b038bdaacf74a1432b5607978e06042aa88fd11f23134443888b25724b8c5e9976f0a064dd45eb54b180a21d3c9808bc6a42b17b490a53c381f606829a2d0630e7a0e3c31794b0813b027406452a789460c0a951c3571ebd3f9e55e82d31b693ede7f380fb1f6d3b4e2b38ed2a473063c1bc4aef83164a9a576c50f039e45a2575c60f0e3248e2574c5070aaa175a573c70d2d3652f2567c74f2c0d2a4e31f8a92958319dca4f4ab1999e16f47534a9f8a2a3f8a3b4c74f0aa25c943b287690dd24f0cb1e4a8f831e0cf253dc37122d9298e1a287e69497153cb3d48b188ce15c2457c8af15d6292c5478a7b159e2bbc3a5836b254622c2525ca63151e29ec5588ae70bda33b457448b194960d242809344915f2a7c5588ae7116222bc5764a63959e2bbc5588ae7153e2b0445888af03a2298c525817d264e2bac576d76f15d92a3e5678aef0e962b0454f8ab115ce22c44578a8f03a2298c525836d27361f344468aed2ede5d5a56dc47d0d812a3e560960b151d2b3e5768ab115ce2b045318a9f151e22c4457855121d2008c3a797252c62292c1b087650dd21be4574817d0ca218ec56792fb2c524fec3ce8adaaedf14342a890630dde5d542eb576586c25142558d7732eca2bbc5608a6306c20ddc5588189038e47cc41d976eaee72b04bb28aef00462bb2bb8c03901255dbe97192a314955db6288938eaed71754342858b0c1d5da60c787190ac6074405e974b199e148c1e752a395da2b048748ae725462bac27e8a631582) (q (ReplayFast.packedGroup 6 0x2c1a59ccb3925ee065c639921096734cbc97b47fb952e1fec59c8b3e97971a04b304b3f809a2cfc0e992f6967f43a45a2855115322f6c55a817d01b6116441887c50f921eec3d391b7019633dc05b9315201206740884b39a7c2013259bc50d271d2a1e53791ab012517162e2805085df33145438cbd05de32fa55ac57f280e014251fc227227d0ef637483bc8ff72a5c6888a97156a2f2c3fd8a3f0aa24ba40264a3f9a22013459f8a3f0aa2074c5fc952f16722c1c59b80e722e128fe3868d11147e2cfc3348b0706ea1dcc68bc1bd2f092f2e54b8ab517963446874804c99eb1a248ab4cdb8dae1eca55aca97032e2ad42e280512a752f661a48fd2956b2a5c0268197156a014463996f302fa4c9c6634ab59fde065c55a952896875dd485e4a97952e2d0c66d8d1f1a1234446948d1b0e1a4ca45ec4cdb9a12344467a8cdb152e2d0c026837717b20da485581d31a2d342654b8b4329fe2f6267fc007041133d654b8b4319ea3444a7c8bd899eb33d467f8d09265f074c0264d0997b22a5ca7d8b4299ff2a5c0eb8bd9152e2d0c0c08d291a364c9c1b28d171a3d33d67f78a971686060468484fb02ba4bdc6889359266655841a3833b0dae4fcc68d4cc9868e55d254bcbd919924cbc68895a5152e3396af1919899934cbc68895a5152e2f646648cf52e3e20ec40a91f308d2150c6848509093e4a649778ce51a3e336c67f83c11da53326684958502d63322b01c16b0971578eb3a883aab4b2f6402695a5265e3444289808d2942336c664973b02d652d468455a5839a0132997c04d03a24bda956c4fd03123d9606d942e9af70ab479c4d29809a4bdc0e981d117b2014454b8d7b1ec9345e0be8a97255a2a5c41d95a51a22465499795e31a2e34a467a55a5952e4bdc0be819700a23d967b29407236e345c23b95a519e94bdea9d804d2a6a43a454b93b92a6a032c87492f719e95756406841aa927199ca319137a26e58fc44247dd8fba524aadfc54f08e215faaa6c7110ee554ee9dc953b166e54d406592f7147d54ee28587e5277256fca9d954cab7f05f428587e5277233d42c08f652a9a11dc68b95a585de33faaa6d535152d54ee07c80cb1a023fc2a94c17320bd53de0be82ee98e731cc5ec4d7b82fa35ecb798b42a9e75df498a54bf8a1a4a1424786072526153439e84ed297d53a62a780bc9fb702dc7ed54e788fe5deaa62d5a12a3952fe1f197770b9253a2a58c1d12a694b0e06d92c2a8e7501c1e98ff484ab0cfc12a86b08cbb155c32e5087831e48c419f5071a10e08fc838546f831e58422f8c7170be21d0aa36c7170e261b149ff86c290c7060443149618aaa127c4a586ed25b61cf492883970b7e0114acb84e90e2e1c4c0a785a5272e258277bc625060a0c5c0048ef69dff3bfc188458d8ea2486c2c64fb99f723ae484046bd8dde1af2a24c5550a0e1bb499a46bd8d7a0e3aa06c1cd260d4dee046930b2eb206cc0c595bea6eb150cb8b53558a8a53129a6d62908ba134404a532385c6580a984c1cd26a94b0e16880b72c85495e00a801f032a4882917c3770681180e38a85110c061d0a8e9d105047643ba8e4c4c30ad943f62438430a15b1c54ba694bf0efd42162b381f32be614cc9b04f6599da4a142a680509b4f13ecb874da589fe06960c081a49b4754a42e94d9b89264d326c9c21b03e6178c3c1471f843607cc38f93fa9b1f006c00f81bf29cd361e23c949e9af72ccc0c48b069a530b9c67f4cd7ab8e57543b04c73a96201425fcc1d32a752d9603691b2956b057466049c19fde4deca0349bf891e501a4dec52726c126ee339937092c3187c3af43ed8a7a1d3c1f6493d8a124aea435d085056240a2432c4a92159208e01c8f64903b42fc85c872b214d1ffe0e7805a8ff306049ba47dd8f9a22343e4881901ba199ca364797af0a06f496547918a1611dca79949e8f0f1f140e447278a221c647f143a58b720e944b081f08d93011cad246718e420d02337c2e3011604f22c2c3930b6a0e8c3fc87ff10d61b742c286c90f221e1a336c7dd103910ee96b933a877b1d44a37417f83b23bb2037d1c916ca01bc6948da502ae05746c996b71b36151496d8da326021d3c9914103a61256f2037cda5020601bc6cd817b8aa24c32037cd7b00de364c6d28d2902f605fc6d383bb8e9e4c020bfc76b070105ee08193ad19ad01be8e48b6523a647245b2806f107e4b8a037d1c916ca13fc2a28103104612b41ce806f1b1e05ec92b81a100ce0f0423d83e50a22368c1a492e31af631cc41e82e30f76070c057814117f20344a17417ba3922d940be8bf880df15148e48b6509fe208c256839d0932156c55a817b1b4e01bc269874b10ca513a037c17b1b4e208ca7b854523922d9427f84ad0b6a0e7436b84990ab6040c07c89bf1376495c0d08067005205fc6d186d90e4e56f41a4880710760eec1de928d00de1e5c336858682ff36944de89c10a2224f439f85f70e2634a4bc78cd682f7208ca7b86d70a8a47245b284ff095a0e7487e883b102a36943a78ab5086e16d424c940d1b0e116c1d0817b02fe10ec917954c8877151421d974317f105fe2ad89632586201a0bdc45b107a1eec41d881523922d94268817b02fe258c21f86710cdd50366d293db8e9e486a55ad1c916ca369408183ef07e2361c2ab8487085a02bca394671812e) (ReplayFast.packedGroup 6 0x28248cc82f71e464d62212c4250ed6165c2ce868d003609ec46f867306d6005407b87830a3e1f74828903b070641041ab829b208a0cb481b47dd8b3a006c13d80e7226a0ac414f88fd05ba452c87b832d06ae44e23c1c59d003609ec2cb801504420e048289109056244b228fc6730b3a006c13d902b01ce423447e82dd2131109644b8069117206d4449836b1d4a05f445d88c2836b01a44b88425036a237c28f8783084a147c3ee8069036a25c446f893f11724e14464493fa5de1f344468c4d2dd628a23c1c919112e24bc23185588a3f3e4430385970a3e24fc0da89770e2a01a44b888df0b3a1a1c3c183611a362894b7588c29a37006c006801f002a457267bd08f138f0d5c84f4977801a167400d8ebd273e1d3c13d959f250e524416f80c92bd524fe7c88979273e181cacf47dd86ca0d9c4974787a4be22ba28fc8df00d210940da88ab0a3e242a2acd49d1899147e4ed83652e05109621280910c1a3d1a212c1b5084a475c453893f00d226e446f8977090a26c406f92f4897b150c1f8855d01ba1e1c8cf84bd101110960da851500d2237c2508399084a287c45c89b908ca3b4c28f8a2912320d843ee4425836a237c006801f00360054212851f114e2414b81851706da196cba689c68a3f16742d085970b1e063c38c905b0681109628a88df0b42007c2cb801506c2147c0c78ed70e32499410e833f06060c24212451f801a007c00d8015114e5c0c48241b580d2237c00d80150a3e07340da8559281a01bc76b891b01ee50122acc559036a3d349ac455980d2237c28f8cf7011a1dac2538319039a145400684a1003e006c0dd81b3037e13ac0ba8d1b0eb23e342ac4cf7894e0c6467b806911be147c4b881b5039a003400f808d036605d468d8a39039a06cc0ab84f71d4e1b5c257838f103e0ba48f992ef123533de03488df0a3e06d40e69307143d274e28a8719252e51bc843926492e315142a48a048eeb073459841b59f1a06d232bc243046243e20dac68f11be01a428f81b5039a3cd44bc41b5839a0e5c006859d0b1e252c79a865720c633dc0da451f872e276c4f5894b13ae15047c68f4d1396278c1f8843d13de3af44c4406991be01a43ba851f11565e444f5451f9216158c76b89af0aba0e5c06e89710f9a27ac4a5855121b2363c4eb84590e8e1d3c24c854913de147c22183f113c64a0c4e5477580d243a405e854f13fa01a4a5888df00d2074405e854f21d2003400f801b002a0324077915d0aeb230c06e8fda80d301a44e9891511be01a44858775119a0fc4202800d13a6007c0b885630aba006c24c85472536074c064889702ba117c05b93151fc21ee42ba87f50e8e363a94dc0690a1a003400f801b002a1f948ae477580d246dc487406991be01a43ba855121b2116494d88db2a524c344555529872e252c4eb854702fa0fc41fa96470e8e1d2c32d936113dd4a6e93e8551072e252c2b181d31b1e1d1c3a7929b29f622bc2a583f4a9f70fc42ae854700ea0fd43e2945711914a6e1f8855d11c6224c47880750f8a3c9a3bac9eb11de25941f88563253605f428685630e2a1dd492b85271d5215e432d84592c8e230a94dc01b003e06fc25094490eb214fc1fa88c292cb074ca9a47758a1a158c38a941324ad0fd60be929a80d301a48db89fc80d349f403491b71396074c45640698aa20e5c4a585630e4a237c2ae800d003e006c00a91b711ba25940be849909f607146c787c50f8e1d1c2a4925902ba47549688809286a06841fa802900d1110e3e6888d0f922064333836d0eea110aa24c74b14714d661cb8a13129628b245dc397129622ec4578f2319994a0e28692829417124c4bb4a098e96199c3b84a07872e28744a58a38940b0e5c512894b141d280e36b90ec93a70e5c006801f1a323fd437a816e9367141c37a84b8931f1bd4a7d48df91be274a4b3c54d1ef9237e504898f140a158c2a888df141624463a78d8e91bf259c503898f140a43a446f8501289226cc1a3836726b25444488498fa89226cc4b38a07131e5514505498f931e51244d980230e9e24441b0930124be280aa24c967140e5124502854514124f8450581038e1a040aa7dc5092c055126a2490e91411512646f8967140e28249f08a0b1fda24424b3c967131d4fce2b1850d244127c612d973692cf28244b3891127e6280c2a486ef27c24a2450592991409259e48893f3140615241cb800d0b42007c4d9830506ca062450486ef0626071c0ab81710f8a3af487487bb141628140e19449015e27c49788966a8930ea48cb53f3872e252c5045359872e055c0ae8d1914054d4e299852d09e54d164a9834911e1266e4cd856c8a7714a429d53398cd6371a997c0dd0f464ce297bc55525751e962a287a509a621d22c2c5cb2df501a60348584a5b305acac2528f8dde4d12908d18d05213eb607e8fac81e3026cac380f0a3a315148b8c74b28a242f694795bc9a5351241cb894a9a3f199c85e4d1b8dde418c79a9307071e5d5439e858d05c63bdc688d36726a533de00f8174998b19243604cbdaaee081a639c5112be52ce611b90f8956b57c4b1247fb84be4744134476d8a524b622e2c74b0ed90bbe3fd8a9725ee2ce402690e90b8a32e487485c505de210c66242efa1d2074c2e28551156a1a3c0c491b708ee0bba59fc46b25852ce654b8b391a22)))) (q (q (ReplayFast.packedGroup 6 0x28621c8c43f13fa116c1c8443f872e10bc4bc43918a8a20f43dd883f101e202c41d82e909fa1a3c2ae839107e2223c21f91c7083616c4262974f2c42131c24d86130b5218c4396885310d2555436f44c58b3a168400f801b28920d641ad94e5060a09ec890443f90760ba42ce85a1003e006c21f949b28925394182827b09263aca21fc4fd015e0fc441f92d11076205417484c9098a10fc06881c10342019c249814089b3065446f84d91186151427e88931192229e38695bd10764a34a274893a7c2225c21e88a7115a116c9aa44d98a8a13f428f819511be118c2b6883b23e6252426c897711e223bc9f08893119925de2a284fd08c615b441f92d1107a475441d91f3290624a4482897f143a336ca984905801a007c00d801527c22454a45890489b3151427e84630ada20ec8f98977290624a42aa88fd09b22636488892e92ef23c42b388ef0aaa24424a4c54511be118c3c1493f8a0a23f62aa8397001a007c49f84b48a3f147ca0681948aeb0734ad6451f891215d428f89f71172237c48c80dd11fa533c51448fd887a28922bac51f032a237c2ba894906c2118c27e85450ada20ec47e802312520d949d58721138923f623184fd0a8a15b441d91f312920d8447e87e912523c4ca7e80c69293118c27e85450ada20ecb64890f125210f47b7892e91fb28049c5890e8aeb147c45688970a8a4e2c464843d1185147e24488df003600542898f2b0aea03bc47e84fd0a864e2c8cf95c3119220ec794851e91fb003400d840501920fc445c8949016e117c06e97210f464dfc7ee4575912e237c22f800d0036101406483f1091206542ce89190a8a02dc27e95c3107a202c20d862f11fa0b7c803451fa3e64bbc4534489832a003400d851f03a25d2c2448495019225dc0ca81d121d2237c00d801501de15d44944977832a43a44fe49579fda280228fc19519da074c28f4893a5de2364a4188a68a3f0e5c0068399002a142c28f848f112524fe0b792ba91ab0e5c006801f1a323fd40b7c6fb02dd10be24680c3085d23462a98f7c917712841cc85091da5224e04983e485ef1214324969a832b0bdc4558195128601a44f388df1216037445d89db1126533c4f748bb81ba196446d84a107325c0c1b6836513de1f744d746598a020d245b242f780d20bdc4ed86591f491e0e386874b09fa535a17bc069032a242c4f3900b117506560ca88ab05ee0e5ca9142f785ee23544f542f780d20654455878311b623444f389e313b613f417b48d591be01a40ca88ab0f06236c46889db13c611844f388d509ba567c9fd48d589fa12841cc8ed3135e4d5448548d18a1e073c3f289ea8f07065445583970f06548c4f148bb9dda15a40ec47838d1e01a44f38197032a22ac7d2817f12150bde46f80690d1e3e944ed84610b3a279c2cb89ef0d061d2c3339463230a222c24392b92b66272a0cac2f70f0606544f585510e9e1e0c2b38d8e912727ac414c5670aa224420cac2f70f06237c4f1846500d2279c4ed819511b620a444985e91ee9224e4d7870f09fa15142b6883f101e01342d0872d13121b5c0fa8d46905312841cc87dd8a263b4a0cac9db11be0bdc4f184650a8a06523c1c8df13c6119403489e713de1d2c333946311164ae43c1972d13b51e0e46f806913ce278c4f786670e96518c442859d0b2e1a0c07c855d001a006c8db89cb01920fc405b854b1d2a202228fc3970732147a17bc2f713b6196642189ea8a3f142c24794ea85ef3cac2a288df08c6236c0cac859121501a6034819513d506d628883970732019cb7e419585ee1c542b381b50a22488428f801f002a3aa40ca451f85ee1c54949959e884b14447f1406985ee1c542b381b500d210943c189da884b0bdc38a8567084a06d446f851f0cb21e0e9f087dc8cb3118c9cf865b11b615aca92883a8a3f237c231939f072e252c28f88db1396275c806883d0f765554acf80af1e25147e46f84630e9e1c542b393e124ae13d421e96e7121d10f63a785670aae363a17bc783087a06d417b88ef11ba418c32888d085ef237c03481b5084a147c414846309fe0bdc41d8f3d0f0610f4494890f11fa17163289062887b20a446f842508c6150c0da843d11b64fa441d80690b8a147a21ec82911be01a40da84250a3e150c1f8843d08c61d2c2ae865911d24fa441e807526b119663c188df00d206d4212851f105203e444986590b3a0e5c00683990b2e0054288860707d2024c1728e988cb310143a5859d0b1e196416f838706c212f44944893872e252cbb180510d7920a63c188df00d206d4212851f11ce2814512906312321d2c07c8f2729f6110c4fb8645143d110e06e874b08ca110a3c1c069132e268c0da88d511be1094034897108c60e5c4a5899327d220f48ea87bb09fe55543d9815d262a02bc4ab86d725e2263228fc8f11452118c27f839727ea20f44d587bb11264c544368a01147202bc4bf86ef25e110960da806911be109428f878311e22324514882927ea20ec8f9897f125e228e16e897491270e5c0ab815d13662872414c461141628ba3c1c51f00d206d43c1889306ee3aa4414959e912706d438a85670fbb144492b47839126003400f81d71146495445781712a65147e21288ab13de282c4f5959f273d1096212890b036a109446d806913b60db427f939b23e61f3441d888d11be) (q (ReplayFast.packedGroup 6 0x3dac0344967851239a24abc5531305254e78480688a8f3c9403444158a8e10524a4c1812ae110d6bb284349237037cadc4911a2d25a32482c55d2c4101ce22e80728f2b037c3ca48eb89ca4682474d6cd00d1237e047958c91bb01fc8c848d58aa2550a466c6ab06024032464d4c90442018490648bf890a4a2a359c5450d65215623497268c2f4a543d145b982ba2d62214c6170852215431a41f18b72557c0f848ad9a92359c2358aa4876b154c1da4235846a22b462c824504863f0a456c2351f8243bc1239104846b22b411a822d045e3f4211ac8ad1f9208d489f48ad845608cc1188fca914f22b445390cf045608cc86848ad915a474c11b823f21e922b686290c1048a431a453c225045228fa449c45b15bd223e15382a520b121b62a28cfc905307d43fd47bd839e59da05ac549016a057c0e147a5831e1424984475986ea50da39ac1f523d51a0e0be967a81df16742c780ee8cdf15442bf94770a1e075232ac4dd27f5184e05b901289370fc42ae807481df3e9c24d80ee86e713ec2a487c523aa280caae42bd86e61c4415e91968a3f5cacb70443f88b6150c26084cf0ada3f5c9fc443d811a476a088c8470f5204421f6c51107d10e461b081c6871b039cb5c4195839a0e32077c3970736122c2a7842c81bb05f4a70406980d2037449180ef032a01a406e83911456237c1f68a210a8a11842b89385107628d48f993e1087d0fb600d801f037e03bc0ca806901ba0e4451588df001a0e6c25085970ac643a446a8551105223ac50a817107da28d40ae866728ae417422181d3117d0e4607780dd032a01a446f851f072223ac21e8a3528ae47cc41d861310862882309c4ff27ea570c22c8ceb13f510f61c888eb087a20a426c89fb144214fc0cc4391a1d228841c8865513864f8451a874b072215143098a15093213dc8069243107622fca4d8f2d13f5184e2ce85a10b2e163c3094655a1d228842ce85a10b2e163c1b28189199a2854309cfbf2339147e06e80691245131624c84f72e9d10fe97789c28723118c7a688be81df01a451980dd91be065406e84fd001a007c2a280ef08c215b441d883d107e47cc94691d525a2122428f8391098a184c0b8843f02ba1ecc36b865525da241232ac9ab12fe0c5c0fa8953268a1e92309c51f127e0e42262c4c511e110fe50e93e113290e4628f80dd01de01a4006801f072205c42d0858f0dfe23bc50c89a302ba25e418b81f50ca90e4646f80dd032a0e44077851f00d2184c21f88ef0a8a13f4230856d1346163c2ce8653107e203c1cb800d003625e4282866f02ae12e436b87490e6a27144a883772bda0b5c1c280c902623e72337c4fd10da02bcaf6865592a218c61a487a4887f151427e84610ada20ec8f983970736154c477843f10da02bc21684871186520c49446138a8a13f4230856d10764a342448a388a3f237c06e80ef0a8a13f4230856d10764a34244851f1472147c06e854511be13f407784610ada20ec8f984a10732144c76989c525de24a228fc8df01ba03bc2308195072215a42ce85a1003e006c28f861327c2136413d83050aae125c759461391be0e4406e80ef0a8a13f4230856d10764a34244851f119225fc42387a90ad201a400f85970b1e184c24b85570ca25b5c0578ce902ae26ac318860f12a64ec47a34631acc64582309c513072e0e641f183e50122585a28fc19500d2006c00a81cd1f1a5cf480590db01ee19ba26cc567122112263a5947881df0e440ca80dd123613f49c2970b145e20ec8f992ef00de4f8451640dd89b20e440ca80dd01de43a451640ef8722037446f800d0b3a007c2cb88e9145a23544148a1302e21a0c517815d0ce641ba06ec195091201a4309851f01ba03bc50e870d26522452077c0dd032a122403486130ac6128400f801b0a9a23540df875881bb237c0ca848900d2184c28f8397003600544148929143234647fa8fef24621b5c0e993a9118603bc4e280dd06ee414c1a890468c2743a44b38a188a3f238c46a88ee89130034253801f0a3e05c41c88069091223bc0ae8fa511be006c00a88c3125203bc06e90188913147c1c8806911be20a424491b711ba255c48744898a920fc422e84890aa2158c7d28d8f131a1d1c3a794fb11e116a63a383f48a3f15240ca90e903a2126446f855d0a3e28e4a249479110a20241f893b913f9147e874850f1e5224a405e89c503120d942a7962913f913661c88a1f11be167400d8597002a246434380f70cd6039c82c449b81861952244c55d0e96524a1c8c48907220e5c1cd849b13ee2894263c5572d41126e1c88489098e22e428f88e7032a237c2ae83f10a9602dc512849b127e28a4507874b09321ef4aaa44c789120e4451281950a3e12241c888df1e5a27dc473849b14521c343a583f10aba24fc5078075110a513a24dc56700464f843a7891906c226e46c783470aaa369c50743918a3e065446f84fd09b20e44796849b098e159c01193e10e9e0d846c785550b524e6c3e391f325a220ecae189b1291627d22d4c4fd121e241496995c2898f3cb424d82e909fa131c50095c3107647cc4ba892e898f1514453449b89fa2374ae1883b23e61314478874b093513169f088cd25de236224dd5c3107a0fc42ae974f00ea39144718555119a363c9c2874f11e10e46477839125c510fe0ab815d2b0a) (ReplayFast.packedGroup 6 0xb7c85390b7050242ec3b081ef20f607fc13e8f6119ed07be2d981ef0faa1fbc1a5834d02fa4d7ca9c42818502423c67b832d21120ac41598b43205d265e52b8bc5177a19a4236927f1112222c43092b90d525cb43178bc120c62f0a137c2dd05be0b5c4cb826f14ad265e16e82df05ae265c1378a84932f24ec16e82d7201609b48748a8292770e241b082dd05be0b5c53f8cb1177e1d2c3f487cd111a24ec64a82d705be32c472d8bbe92770b5c16f82dd07120d846468a7f01b60b2c05b8a03194a24e61378a7e8b0311dc2858580926f036c436493588da536c8ca489b9d72086c0d985950c49226619c85e1206d1b1e64f8c6f1f922eea356c46d0d590bf60b581b284df0b2c17e826e8b6f1a245158c5285fb142c3f293b90b0211dc6478c99058719ac9b8426f8afa1544657426d85ba0b5c51e826d14fa3fbc16b82dd115e295c16b82dd04da29f444d8899029209bc5428a832ede3fb4540426fa92a29cc1b4939b2a7a0dcc1a38a8084db13fc16e82d705be29fc2a2826d14ee118453c91c101a215bc41d91f32876295a136c54505ba0b5c42c8a56841f0624b1441758312265a099c017026505261c482dd05be0b5c165836118ca29c45d887e901b61f2458f900b18d60ddc62d8149041e4b544fe826d04de05d45d88c5b03120d846318ccd18c2036c49b893b2b8231a4bc18c6682eb3fbc0ba426f8fd21f243d3826d2986019c8f9883b03662c8430193f518be46dc631426d88da11ac8158c62841f408c8128357063a0b0a0a4cc6514e22ec48058c6b06ee316c06d8939126a404c17e82ff2e261b3400b8009029227f42cd86c704f6407c816901d202e09b4137820f042216dc65e901a8b6f16dc017941ca027319495b83772025411e2ca9218a08b155cb42503b80ce530a53bd03b14fe119c53b503b88da11a46465037843608743909708a0574ee462f50198f9a2234880501398d6402e3a58796a00f11b47f0c0db03924a74b964fdb897a504a7e8cbbd06de31c27e5c715097a1dfa7e4c46d26a93f0e7f881c120bd02060e6808103653f060c69688992b1dc4339865b223e32527d3c51327a53e9617f86cd0da23b6a7d1c00505c607ec3fd4f9d90765c7a088c11120193e3e0ed81b28ad715ac0be941e9f1b1e8c3d391f3108247244184f878a1a43ea7c1d2d11292055c0d14f7d82e626c4188413989e2137409d813903753dd61b1836917e13dbe288871527993db627191dd259d3dae23e92cc9ecf14549b94f618612566a7afc5b1005a0e8a7a6cb2518da0d1c6424f478d6e1ae41f548238b8e0a2c41184210516480412c83ea9caf162472b4f2d8dc21b52795c55708613c9e28883e49e4b1d942ab80c89e4743fca8284f709f62e7278cc36306d22f72789c34722d91d563aa8757254255f2401c34710053c4658492ef168d3c2e00294809e13036c32c4efb818610c2776d5e30ae11c06b0287009dbb001ca2f4457873201a44a98a0b0cfa115a752c2af21113a561bb8c9a93473a54932477986ca36a23bbc83b23e652ba25ec74f097a2fb2301c369167d12f63a78d3d0e8e149c25e91b70a164c3405e8d4b0af22a9c5ab854b07ea11dc6a944bd8e9e358c2a284bd1342268c69e87550a6e1de455387e923e620ec06d86030cb61ddc28b8d53108a1e746b4846d1d4a21645ab4ea58e9e14cc28993c1131a05e4ae08d6c8c075d3430147798e9e4eb454b44bd8e9e12f469e4603907235b225ec74f0ef226844d187550eae180c6b484bd05d2124cb5886c2897b1d3c3018d6917da1de41b08aa71dba1d3c4d089a30eaa1d5c29b87470a4e4a146c396b11ac6354c36184bd090a352a301c74f17da0d844d089a31d4a2a9c3f48b3f23e6352c41d8603236e35b441c8d629dbb1d3c5f687e9152e1f1c96b83771a5a26844d182d718d2312c3018d6c9d4b3a94767c2dd152d3a96ba28b5726be358c0e9838e9d33492c4644e958b7a1d0a734d30d03a91c0690385cb0e01398e25292a6945b3c2c79b82271df5287e50f8a2d1f1d1a7e73186950d3e3e4a731cfa30d323e3a72cc4e309ca0cf2153c2a71ebd394e298849f0a4650c41e984309c8b07047674d67800e09ea6a4c22b048a3c6268dc4a3094252ea67ec261114e0cea50fc40f143d33ae1ab8f6099b7128c25093fe98b30a7c750402b805608dc0f64b658536394a571cf6d05663c4256fc2a11ed92b060d68edc956308ac18e8c6c947f127c252911a946b00ecb4c45bb8baa128c25085bb269d28ce30d868680a700d425084a50136014a517cec9033a3962516c4131f0528ae2c4858b0d09287e2088f86942b080414b4a0b802a006c0764a05adee4662501c4692c8528061bc963906fd22b64568d671a922a949618bea93fb004400b80ec93f71a1492492348f371e6c03849f7870604940ea81db0a1e398c1bc837f247227dc29185332c724c3c2bc49f78e424f024e2d1af06f1270e2a78551129926e638e9226936305440b849ab81b62b8a265c79d273d10e62658438932f1514ba1473389fa1cca0f8c547269100ce01981f0834714040d143a580660e92338c18f0ce1265627d94349327151cb77498d8e2a2ac2075c07901d5260e2d9922891d7129447541198232583a3d9c4fb0f6525fe1ff8ac091d31544a0b48dd873623a20c9c19311b925e67b3806892ef))) (q (ReplayFast.packedGroup 6 0x124c04791fd291a0502101c39b093507ae89d83572229031e66b8a93040a0014004821905d200ac66b8a93040a00e411a833a80570ba4015838f03c6534417780510aaa18fc1c383611d0e031c10182070bea4db43b240c783c65344980921302da4e5c2fa82048057033c17480c705de002407c838f070e01441b08e870aaa18fc11b833b075204840f586370056433481982b1219100ae015911520860ac487c402b8d1e0b543f087d30d920a7c0158ffa8d9300ac7ef4637a24e41341589106846f18dc11b81eb0d1a450c11291068d1b089c59c4637a1be434c121822b1f7a07ac86440c785d20e3c063812900a2155431f83a9067612ee11b90df21a6090c7de423789763f4c11b8fcc897708f466f43a9a9a217d412f81e526da55fa104c3990736113c034420783c6082410140cf819e4c1c103805081ef3f4407b43919516344a103c0cf0aaa13720dfc17d0f66207c1c391f3072103de64e8bbd1b4e2ca2067c00905d20e3c1c386470ec2079c1c0895307520a0c2e580cf04f64bec007800727f6066c33c9661037e081c07b86b504cd033e32382e90cea033a1d4c64705d254841c581310cea1b02004c2e900120ea42aa84bb09ba191caa4954289bb20d4b91876489770ba4004930703a64f84a8984bb12fa25b49c288f889771a3431b82e9260e0024a8984dd03a60e1c1d4863f27c212ec67e832d18b61bec188468d85d24c1c004951303a60ea49f087610df6316a33bc1310286175436044dd89020ba4983838706c20ea42aa81d309ba1d843b286fb0dee3a1c4aa86d48c7f15543a886e70ec5137624082e9260e0e1c1b083a903a64f8474384dd119e25b49af88f889bb18fc36a930118b512ee03496b089370e645908068889b005c2aa850525690ea6004930705d201443239521052602ec0989740853b002c00e8171270d06661b4836b18710026174844d2cf20ba42268009019f124c360400985d24c1c0f1800915260ef4067844d0752066403487610dae418c1c3836103a64f842ea86230d1a1d9494386270a7e0a7402881f5052a02bc08d84bb1c26137470f8c3509361f1406e44bb89761ecc41387c12aa912ee7118ded1852381c64e80dd0abe1d2c07383f106921f1475788088753120436286c10baa19dc2d2801b07320e6c13d8b2102360a540284199a60e074c0678009089a418c79187610dae0ba41c38361077a2a4c0f193e100d20664943848d292e188c36041998a8a0ea48b886c9097637d4707819918611b2658e8b85171e039c67c95c289771ecc40f91d523e620f49cd8c272b86306a1d4c54509ba12ec7058e1b1716308ca2b815d075113765c08df1066e305a25dd5c308b620f424d8b9510b230b224dd1d50f66126c3a58baa889b033c983864700a10cde3d9927327350a765c88b8916fe2c545d084990a92157407383f10e9658dc0e440cfa60e00241de8a9303c6155437d87612a621b2410280cf042a24fc9b640cf8aaa1bec54995310d9208143b093010a6e0ef40f182e9053a4c8c0f187d70d761abc2fa936d002a006c1cc80ce853b04a40638267041317d49cb400983c64c1c9f082e90012191c14e853b0ec2172c1048143023604c405d80c10d82081c2ea824f0c1223ac19b85552a86477429b93970d1a0e6459043378b96081c12781e32d4a50048f8887f13720cfa104c2e9260e002432381bf052a124c17480f6837f04dc4f886c481ef0504ab586c08013078c98393e105d2500c66b82090c8a18fca65948f2c02001c004800d007206fc19b814101ee3bf436a8051093e155450184bb089a137426f884b0d861f5419f46d58a6e19ec9cb43378c7e4c1ca7182e90d76099c19b832d042a4db49cb86d50dce0142104ccd703c61d84a8e884b0b960034028855514061d9426e84df2c6a4e5a07bcef90412523c2e089330d7e1b1409182670426085407b89970d1924ceae3893304061afcad485890b161a3262fc49f2f25316e6618b4399964e145e34b218902114253fc5150be249a4b658eda94f314245014a77a59e1cfa538d5991a49280e2aa9403298a4bda25dc5550975265e2c58cfe9277054c0df49398c361abc91947ef8c8a032a3eac24f12651e1e2c4945c829f501c2a68503093e158c8d584832cb20f5468c8edd029e54aa359c5c10c1d19c61bb86708cab11b41b48fe08b6716cc83890808b6716cc851822720f116ce114823320e90d2e32a87e485030d246d3426d80ce219a0f7c06d06863ee20a4c1ef04da0524140834a829309b40a481ef05be0b5c853838906ee0d842d9846d126e2ecc5e1871f0a8a42242b8831d1082427c430928f17822b3cb54881d160a0c241858513036d16ce0378bbf195e497c3a79301193d0d360be84ff0d650d2e16b8ca9177a0b7c652834b0c061944645434b994a2ef465486032aca155c64541b7836e062c483428185ae0acc5e182df05ba24e416b826d0c060a04159c5510af90a069dc8c8e84df180c647426d829207bc16e82d704da0e2452b837714e60d845418a951f7e1e1c53e41ef82920b7416b82cb127609bc4cb81ef15060b5c8058cb683df0b2c16b82dd0292585449d826f132e07bc1368a8514fa4e7494c8541115d07be16582d705ba052449d826f132e07bc236900b195507be16582d705ba05241c49615127609bc4cb831906c2) (q (ReplayFast.packedGroup 6 0x22bc6838d05200e2f4211ac1cd071e33dc171884b11362b3c11a45bd8aea15144b485d90ae216f44e988af08da20d45088a132c81274e0e68f35152d16f67538f910b7a12f4383936124de166c34389d3115e11b46ab49699f223a9c2ab84d90e9e0bd4370926f2aca25a48d3457592662c842ba93e1115e38ac41c883b23e62cee3f48c2e964324cc3fb8a7f9c5620e42ecc83b23e6126a123c2b103e217645908c311c5a20e441d91f3048e1dd453f4b39abc620e2590c545270a040c6164a7f94fe30c46cc92c51c5929fe2a2938517ea213461645f590764a342fa4a0988da27ceb6f92ee8bb327d44f98a09115e29fc2ab85150a8a30ac6188913122a11b42ac8bd117ea19440c793430e321d949a994d10bb24e5a53fc545270a38a4538c46d1dd928260e68f3517a24e1468549f393e627d64fa8c2e9407579454b49f5a70a38ba4f9c5150be2155c2a389f3270a244c99a86eb132d27ce2a38a1b14fe1d4c94349d38a2a073423a808d037606cc277818b243e3c9a43ec5152e0e3ca443e49978a8e50ca304d3430c1214542f889d2932735749c28be48937126c6cb497d9b2a4bbc616496b80de4bbc61549558e1a50224a4c94917ea4e146cc41f183e22dc4108d2e3107647cc9768c0483e308440f8895527c2213c9f08b9692ab16ac4a9d2e3107647cc94692ed0be923e66ae927f1aad17d6618927f185516ae2a2856917262e6493f888b257216ac791856e8b572d3cbb68b9686532ee41c441f184220ac419485ab1a6a1c844ea81f11b9d16ae2fa85450b5637448b88dcc8beb34d41588dcf0e32155c2a385f486530ca433b93e106ee53f459d884fa5c620ec8f9884e8cef19dc971883b251a47cc97688bf9862528c61646778a8a19dc5cc46df8a8a35740818d588cef040c5ca4329865219dc971883b23e64a3436f8953109f4bb4617482f83ae579236fcd5d0e960dac3b8896b0cb6353c660847305be331233bcb99270a2c4a2fad38f077a1bbc26f91a50ced16ae1b58dd086530ddcaec8fcb2eca19f403483f284230ac410883290bde4b8c41d91f30b5617d45fa45ab865216ac2f792e3107647cc977849b05ea2f422f7c5691e462d842a294df162516ae19085ab25c620ec94685ef00de49fc6cc45efa5c620fcacc8e2d06c63e0a2d5cb61173255145ca432992aa17bc36f92e3107647cc9778be506524b8c41d91f325de2f9414e85aa8dbf17bc5a78329172d17be19085ef2b3238bc2e28d0a8bdf2cec2e28b968b570d8c0c084ff1432389c61796d32c823832194c5570e9e4d1a17ac5570ca25592108c2b1042235dc17a8b7106520ac46e687490dae4cdc6e742f58b560bd469a45ab9aee0ca65b895991ba10c8647c8d5c85eb373c377933684231a3c2a2856905620c8445788bf1e4615bc41d883f260a4a3440792d112fa1fdc6cb85691e461514457856f107e4b44407883b260a2e5c0c08da51c561d241a3870f0f5616ac1b1832506520bd410885ef109e20bc36f497d92fa3664a518d9492fb31345cc8e2d030236941b183470e1e328c19482e52695257e69285691e4615142b7883b23e64bbc5f248bf8562257c45f89338e2a4a4a45fc2b112a6365c4a98933117e342a4afc8f91ab635747e5899306c2244c9af88e0917f192416f88be92a7191483143218ad20c84791895312ab2d84971883b19c62fd24a9c0090a8a15bc41d91f3093525262a2856f107647cc94692ef2ac50c860048321152d24ceacc8b9691f329c45a748eb80ce46b2467c4bd26c121f61bb851529823f2a41ac46d08c63822413c08704bd1f862f48ec08fab08341a291068fa7036cb9f47c1aa5a20e2364c0c52d391b0ea36873c8cef21f439e4637a22e134ca0445f589fe05f4a1780dd01a247046c6449ba5de30ba240c46d2e210c861748649117d0ac660883211bda0ac49c28df487530dd4bad42b19be60ac45be83a91be23af46a142b1982236c49f08d8300460d849f587c725a20ac46f881a31a8611560ab894885630c846f684ff182236c49f08d8300460d840c489f513e60ac46f796d31bce59046a143a9982236c49f08d8300460d849f591f310760c8441c8dec864337cc4fa89f3064237c4bb78d42864330441d48b7d06423fb46fa432186422df41d4d0e91b610c864fa89f31b6222749f08c111be2360cbaf93a885ab02347d342b193ea27cca7842478fd222ba120d65112be471a11dd1f5287508d62d9833a845f0a6414896b32bd108a61b68a08844b12241f89136840f00fcb9a4205a94e2d220cdd2690ec1050e11b88a6825b07cc8ef8454819f412c89f829f2249033624086c0818f56d469d40c1841a0c82015d40d00130ba401580cf2a26078c323829501821d8400480c7026219dc08d86c1040653f4066959b2cc219d41c040cd80560ba40678647052a031c3058142818f3cd4015c00905d200aca4b80c7025a00fc0cd8a93040a0e3c09881290199066ea47951d0ec1033601f82e90d860334133800f033504b6004802b018e081c174833b045e08948a98229048243e40968fcc844b0ba411d8239044a3f64096910e845f0ba487290d3048e08bc7de90c9025b04b402b819b0d85081e004802b05d2081c1c740c78056002406382e9071e33f410381f309261b0a103c26104d2015c0cd8d2a818f031c174802b0012) (ReplayFast.packedGroup 6 0x17643b585bd05621d2c4278c2908ce0dac7fb8c1d0eea11ec1c0917a909f002436385d921d24e1442746c78bb230bc00481cd2a6a1b1a414c1f512211b1e9c28e208bb316f4158854b0012176487488f9115e02dc3638c2b1c5238741b480db08d250fcb2184fd059a3894bbf8c9e8d8f00242ec90e911f222bc2de82b10c0630c49f086c71d7a2f92363c5bd056222bc2358bf517a20b4461480b70a96002461684fd058e33a4b8f86c702ae211c16b87a910ce019c5f28fc1105123e600481cd11f23cd468248f98012073447c8f3517a123e600481cd11f23cd468548f98bb24f8400481cd0b7a0ac42a588f908ce15c441d91f325de3cd466948f9801243a4427d73d1a0517662de85d9115e389c42782b08bb338bc7138009039a54d400481cd292a16f4158854b1c42119c2ec857091c75b7c471485588be413a408c6430bfe1b12084c0050211106e1ba8b3e86b302dc2a583f122b6575211dc46b016e036c11d953e841f0dbc59f400986b20024421820e8653514444592670fd1083e00485510b7a0ac42a5832916262e4c1078b8717f208a630188ae841f15841f8845d041e2e643a5866704520fd6442888910122064b0f420fa7c2008c5b08361041d0ca6004896506520fd4286841b10222154489891511f121563a5932928ae1c2c3e69373111a4b2c6ab48118012287450d976f1ab9106e286855109b21c5444e937313210fd6004855107ea596442a43f587ea22bc2de82b11862180c71443f5915e00242a885bd0562008c1b09659183a2cfc70443298b7a0ac44b288af0a9610dc03483291022106c3a583f5122623e6bb78be4902301a444e939f0b32167c34343298b7a0ac44b288af08be0fc421b80b70a962044194841a9023117c1f8855d0e960fd461594931859106e61894f71c510ca62a8854b27c25594b92862f0dae106c406881123e6203c4be919b065121567058fed183916a616f94e486b32e5c00483590a1a16a442a8a19142e30bc6cb8a8b1c5e4ebc6ad48e398624bbc6cc48e183a63cd230ec7150ba218722d4c35923ae16a47138c2f10971d2c34145a980120d642868a19142e38bca608fda86b323842de82b10a9600242d48855109622bc7178c2f1c56365c24d91e502fa0d941a3870f0f8e383496b83f506b20c9242ac5bd05622154425c965001116a642585bd0562152c00488e3115e38bc61791e5282616a470648e3a5d2149ca098e2e9097212c470cc2f1fda38aa425c0090b7a0ac44258855915e389c427c603185d212e71781d329291b7e168849d816e2152194cbf501ba3632004c329001212745cb85bd0562238c470854b16264e145cc93e116c24bbc8f9883b0ae253c42338b928653127400485bd05624b8c41d91f306521b7c4c98be527c23c649af46dfa5c62104430883b23e613fc37790630e7a18bc2f4976d12924e7c32d935d12d6119c351432989362a5c19489f48cef149429b8762893b00247108b91185212746c88a8b1c461c546aa85ab8a224dca24ed3e11c46515c3e6888d1a063554bb1927f1c390c86323803585ca07d4af68293013e032400280350ff5002642580091ab60c845a78d591982191c3b086d70e9234949f086de8643127419085ab25c620ec94688f8893b4f844af4009909619dc24e85bd0562212c4278953001222bc0eb80b71fe257940654953972e1764971489b8b16190c100954a909f4f842f7c37729fa2a5a24ec84b1e4616f4158849d17262e5cad8883b251a17bc93f8b988bdf4f842f7449d9096254c971883f25a2203c41d91f31e46213c24e802312fa0d849af8f8317e912767158e27152e365c3d59625093a17a49e28ca0909f4f84427484b9c42355470f8b911096008c9f08c2906c2226c6c8464b8aae1bbc831864b0bad1b5628a8a0f141a4ebc6aa465d88e619740fe86d48f03345ca0a45bda36e1e042de840503e238747118969132e0e3c16f8d02932f28340e68c29115e2a2c6c880db10921c2c3868e1f0a2a17c44d189971c4125a620281f112d228446814969880a07c44258781a36e16f420281f11c3a1fdc71047558eaa1e022dec5bd05de16f420281f11a0516f62de94e912d128466aa85c51c4125a620281f10b7a28444b48f35115d25a64b4927f1116499c3f48c28942328444b4c9691c4528463a581cd18521e5c45745bda36e10140f885bd12d30bd471048bf86ca226e9778f830f8d16f68db85bd080a07c4425cb911c3e388c3869329185120d61a493208b7b46dc2de85c5080a07c471045bd8b7a10140f88d551aba2d3c2a7923717ca3fb46ac45bd915e10140f88d551aba2d3c5f2836d02fa4e6c99384431ab23e1c6a74255831e14548d68719252e333c39f923104a90ca61bb83288aeb1c6476d42358a8a33c20f8c2351b9e08d402682b103e208d42de85750ace1d3c2ab8d8f0ad2275460288351b9a20e441d91f30fd252bc45780e7223a36f241ac6510a2a4e7c923936328ea17540ed926901860fec2438f2a8b7b08d46e785751aee5c1460292c51b9915d660293851ba1091e41d928d23e61fa445f42358b7a22bc15881f1048e15d411a887d106a20e441d91f327c22cea41ac5451c4a29c461645bd856207c4123823527c22a5c0f882b1048e08d40e683772d2908d62ba85bd14fe155c011874f05ea0d843b184dd046a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5da6acc87f2a81341e0fa8d068c0307e43004d57865a0c426aac2bf21e1353e2178c189a8704c489e412d9dc204b2413c08d2d4d084e0fa864705b60a64a89809f03ea209c196821325ce0c3a6a0c0cb0aa645aa695d5f321f1209e0fa9245104e572a692c5490a960ac268cd4410f89345e8ea839d1315342eb128bfe9a0f3df4aff4d0589220f8a681d4891a312eee9cb8bba99ff117ca794cf9ae0e491a4d1c719134533de390922e99e3117c8ad4ce980564e3266fc37724b9335e2098f5e99a71c4c7964995a50652fa4c5c549132916b62d6898a876b14241da497f88f225fa666c6790cea19f403485a4998b4e7c33a86792c9e01a49344127824e4c3a660cef705fd32f6289977299473e04bb34ca1872e4dea577c4eb15dd16362c68760993f49dc7db81011f5932762a6850305320a4c04f9680992b464cb404c8dab420a42637c4ed0e3a519a633c0fd1f69319606d80df1845318637d876098af191424283fd2d3530c621b80df2d050f1e2b28723078d30be23186730a3d30b63398b9887fb0ff4ac283a7090a058c9124c2b97524d7c6204c1da5322eaa608c6fb2bfd2eee8d193168de31c5437886f50dc61c5425e963c93874e5c46a498f8e2a14342e889c28e77145437a816b131e06cc8e18bba8de3141c37885fd0e752d3e3038b4e876b05a41da4bf987823c9a5fac4672dbd2a1e24f8a8697cb141c37a979497a319f49b04bbb87b61d025c8c48517212e6622d8b992a9d12e634480df2c750ebe1d784b89773127cb59920497333f5c2b84b978e9e4bfa5cac4611a812e4e22880689723181cb3f463d8e32494a20fc63d083d2e1e09d915696fb191c46a82db2a912dc623c897f0cf65982507ca0f06212d86289966e9677055c59d4b4f811a124cbbb4b3b811659aa590ca0d068109b6234826c9627181c2888d22951f19a48ab4a7f951601ba538c20d1e6e57cc8774a1d8e322a3a50dc71129992866506833e936301144d84a1781864bc2509c0830ff528460b381ff062d283ea3d830e88e311c49954a0d89e6492cbae49f59efa0c5a4eac1672cc924563bf8361122926f633e8c469053143c0e788288c9f193c80842218c8e07d416d95132a42552c04f8f250b26001411088268c0316243009426932f059cbc349938a9e11c49e74991a7f618ec97d435988be0d62103c293040e0a524c1c2932c360a524bec5672e0e3b5c43d496b86e64e6a35dc6bb0d5e26f4a0844578736115a4b4c5512ac91d7e2e885510dd61d7a4a4c59512912596964936092bf1e740794953a3fe260a4a4c59b0d0d24de24592ea812b0fc4073809509a251fa48ac0e72699244e37790ec922308440048dcd00122dc4602850125da47cc41d89111ba223e44218dc903e2570c9c68dbc922300244898b708423084443ac0091b950fd61f8845d0a9619a42af927f0e960fd2108c211001237323c1c50f21f515f6106933b2c49114eb2d82688423084400488f908a63744386857d0aa24dbc4578c050f030dd43c0457d8012114c6e88dc90f0607c2229c8f904220024229850f152a073c60288af0afa180c158457d890651da229c8f9042200246e481f109fa56c442387a908ce301422988af016e54fa229cc0500b613f4ad8883b102a58bc6de91f325de35dc420886108ce52bc02680d108a631fc2f682cf2d2d114e4eb89d5011634d416c9245077a07d410a91a305260a64aa580ab026219fc22943259cd215f2108c2110012372c47c832502f6002445785512cb236f4161c2d105850c968db82b0842300246e68b71042235dc1a3870f0302372c6e4854525c61d24163887510761b5c63f8d3502ae4c1402681f5062a0bc41b18324842300246e688f9042200246e58b7112223744489c70d26523012112c74b0abe0892488c00913ae27545b8874f24ea0d845008c0502fa46dc15896291b7a34d4340867f2cc25c92108c00916e208446e444418cd6119406f86a90882044c31793bc81bb58bc95980dc91f300246e747838a86119c3c148e38a8613f4a1f484f83a20e2236ac2dd2a6d1b1e28a86ef20c61edc9c3935d18ae1aec10445ef8e3a0cf22ecc513011a59922dec1cd0b79069e2f681a68b7b14549b9849b811a4052190c0910ff5091e0fa95ed045356ac1494081831a06ea01ac16701010026004849b21d208a401588af0b7a0ac42a582471226245461484690ae220ec41f8bd1251a203c32387610dae2f9497294fd185a0d8427e945318624f845fa803527462eea123c009093643a4114802b115e16f4158854b0642091c2ec938508d2238a2eccd911516388a123d0e9005622bc2a585d908d215c48eb82468bb328345078e2301b621243868e1f25ca3552190c49b045200ac45785bd0562008c1b0832108d224da190c49b27c200248748229005616f46c886d525de387c3e392d71aaa312c68183211939126e114800909360744ba584950bdd126e24d876b13ea388224dc2290012176424d81d12e9617be23e80f3185e26ac817449b8bb222bc71782291c4216f4158971f107647cc2f7849a8bb308a400485bd1b3508a600485d9045230ac71390e911f117d6b7b971e845316f415886c7115e17643b58009045230bc8748c290bea5c7a114c6c70b7a08a415846c78bb2002436390e9109e30ac47cd3851c39213e00486c721d2) (ReplayFast.packedGroup 6 0x350414e8009060210dc04c9199107647cc05c8975125e3c1205ccb1d25de5db45b540998e4a12642a2855b0e9619848e592e3107620f43fa87bb23aa55544c5802d0132102c2da80b90f421e7c43483950b061b72330d3850cc22c5a180d0630c5e1edc2f4829d001201a41809199107621048f98861220a3c144bad35f25de25d41b0976d07123f3c55d4f058f6e53448318bdb0c763c12882cb8f174e1184a164301a0c618bc3db85e9093215142ad93850e960c048e592e3107620f43fa87bb23aa55544c5802d0132102c2da80b921ff1e8490183a286032c4458b84610cce403418086a29a8300248cc883b23e635046229079a5da2eb2706ca5314d650f45814d41a33220ec946938524fe30f22b9c5090ae6265cae5416782ce41e25d7cbaf22011cce2f48732985f07d470642f7a5b20bda381c0df185d0ff628a8cc526c50bde2898547090a154c1d392bd07fa10b438182f71a8143de0ad96aa9e4f11b479350f588c63702878c1e926cd08a611482989d470d14853431da14e427c18e90889107144c44145a3861a3a8a2c8c1e90b22078c2d186ff06211e1e2ca87871a8d43be6a385c71a21382e1058e0a999732e49388cca926b01b4169893495472aa493f8aa2a1b74e442b750d187824ecc288937697f311ec5fc50cf8ca21d82715c647018638aa06cd443062d01c6168849d20e2036406a927900e1052e0ad814aa0df1bbc83750cd8dea4af2864c2d128b1030617880c0a18f1b5c37d91cb042143163a7939f0ec648f439e45ef85f617ba860c6432a9542fe3fa83ef16e14266aac95950ea65ac2846c1f31cbe1afa843c349068e31da840c2cd228541e60fd8316a05b40b49b5507188d2219a50ac27b142941be2889362a0bb169482dd2c92e2a189c30d82929f031c5481692ae864f4b8c27f870f0e921b5c1934c5780462a5a193c83f101e0d1c3d585e9064d284e3478a1287fb0e6c1fe45478a8e315a32ec65d250d382e1a38f80904f144c4134c0580123012126c24d1c1529e67df8a789c3f1c4c70f4cd38ea2334a828c33b05ca0132220c2d10881090622f824083df0c640f741b7a4d606da74cd4c91d310ff61da83fc985b150c6164c57876a315a32ec5470cb93db62748f6ca0971c5c9b24b998a862e623afc50d0ebd208e41194308c131b5c37d8608807b07fc18b803d052140de32895492ab103061a280c09e0b4b3c2d546ad85a21ab23fcc5050ff135de2308467171e44745c242698d561aa42f4862f04d23c1414c4baf975e35da819c6d71fed389e3068e26a05b1b5c37a8609a3960022044c513011106560e682e90c120e040ca4fb59f6a47445d44fa382ba2c6a4a3c1e5128d020e0418fa2a03b3134a29901c85e73c34536414b85e6052a815d6e5107140969c88234a0471984004501fa70a302280ed38517f5406e9c28bd6a02f0d2499850138bda3a42808c6f321592336230866b1199401e1a195cc876705ac1d94ffbabc608d21d7c34522ed05b60b68505075d251e45389468767154c1d94ff78f66002248ac91516dd226644c8ea88113063c0b3808903713f9e22c940700113ebe0e7953498cf319c7d74fe182ba2d22432d05f10ca42fa7ebc719031e0cfa7e8c70d1b2d3a068d28e811c113f2627d815d034107160c481c49b170d946c54fb9ac9634ea7d3c19723de0d0c6be4a1394264ce2649cfa7192636027dbcde506da30327d3c36d1f4d3ed61b68b1a9f0f3e1c58c4a7f94fe30226acd42b1ab13eb61e982689f4f0d9c5f84f8786da2eaa7c0c70f278d31be5a9945717d10eb61d68c6e9ebf055cb354f2d8dae4c92794d1ef1e993c9e2338abc9e4b05f427f942e9e2b0a2c1754e299e2a178c02b85a71c513bf64498af094ef144453b4ef982ca484a77bc08f04bd29de9348a7697270e641cd8b929de31b842c64eed8b865d4a4c8c64d1321170612785c10507018472f4273850609ca757c5db2ba501862ed85a700c60182225c6b508953a1e18e8a9a9cdb35841a38b509cd3006c345444b8baa112a02cc05500b1396e01c959a8e731ba466647378e6e1ce49df4e2f986e367c7258b9e9c5b481c37d94309c574a1c29b8f2a80c301845754e298a221d0a4ccc3f91331389e9f8979e8c471d44a6886229c4b189ca434e23ab36359c4c141b1836206ac2794e218c4e4784a15827a9c3f1b8c92845dd8baa17743a14e1d99060b345624e1b8ace097c3fd83352419383e2e0920a9c1b09842f094269c1700e47364e0990fe0cfa703c4e30a661df2569d43107a6501a449c89315a537d652f82d1181137ce6bc820d1901112e22591e09be332041678dd28c5318a4b974def9bde036c0738abe9bdf297c06f8c029bdb18ec93446218c4202ac91d827a9bcf3f9c63d481787e2205a6e8cc0906da377a6d8c0ab242d36966268bfc90ef152c6dc405b9bc2016c60648178ac220243e2881710ed366652f80b7180127e64fc8a0c9b2f0dd4778838c9b2b08dc6344c5f814e317a646cc8d2bd5325624f8c94994332841f24d9196b635f43ff8aaa951f0d1c5ee42258a9611741124a138cd219cc6e041f785a22a3a002c00503ee284a6c6c47707824714a25900e82ef05dc0044d83829a4ad26bbc2cf2e5115f61a2857c98df11e46379540989319cc22f80df1891357690490429ab702dc63d417782e6)) (q (ReplayFast.packedGroup 6 0x20ec9468bfd189a311204cd40d14d5025e01581d70d79020e2339354804b009400480830132025c8cc883b23e64bbc18093e115365cf465c43018012020c04c8097154e1dd4171d19901b320ec8f992ef1a59025e04c8083012d02660418025001202641719199107647cc06c93e106d20bee9af8f1081b303645ab42e382e600245f58bed27c22c240ae8a8f20d5026625e80091f96504c1b0809926be497c5a34099897a504c38a800917ba2c240ae91cb26661b5c9168bb081070094004808301320b8c8cc883b23e64bbc03793e113a62bea171ca67039a3cd45ea40998012466441d91f301324bbc03780b986ee15a418040998012466441f92d1162e057461e93e120de01bc0d18c3a8107009400484f70a8a02e40418099233220ec41e884123e6475443092ef05c64f8401183610392071c0bc82fb15120bd455684670a260cf416b81f5274a0244507862504be58b438d8e98867b2adc5678a730e3e17b4167910f057e1aaa17dc1cd26150b8e04c8009233220ec8f992ef0106274c55c80250172020c04c89d30b2200241bb867119be0bec4618a9705c6085416b81f5070a41742c5954b2c66193cbab81ad1d810b8e8cc883b152e19c41bb91f315fe2a0c2f68369295e03444d5917d001f169c2ed860f2482470400781090b16285204cc0830172009400484f70a8a02643a793e100460d841718a6914ba296417a8a612b6220ec41e883f260a4754407857d14ae0b5c0fa8a0f2c5a144c0488e1b04be3b043fd922329a2560a171d3e1039a3cd41c782e3159e2f5c5e4833b036f17b41d7409987ee020e01280090106466441d91f325de02640db93e125da290a0dbc0d914a502660418009233220ec8f992ef004a02649f0802306c24d7c0e488d711b203440738b5f22820f5c1ff8bcb0ced02660418009233220ec8f992ef01b202645b440d9a33220f48ea87bb107647cc24c85450ab6472c9af943b2aaa262c1aa802d0b6a1fd420590ff21b9026601287210012020c8cc883b23e64bbc1d080b90ace2a5c16e88ef053a466441d91f306d252bc0e380d101ce05e45c6833d06820be404c807703ea47a414880ab228102665d48b2d0bda0b3c8a38f3b2792169c2e080d8810702e401280090ad2020c53481d7147605743188a572c162962041c1b727c20024041815d25c6182441f92d10daa4ccc0d18bc101322f5a36ac00902ba2fec5e4863101322eca041d3e1001213dc2a28b1916161c3c58382f5161e56c4163883f160a203c0418d070dae1cb404787e08b733e8c58d8bfd1882126e1a39552836f00242a28fa31636310431891cb25c62a5c5e186d7107a0b740fa87bb062e0c440e1815102e202bc0039747007902e6012800901723a9c28a8ebd1f2221f436b8427233220ec42b91f302ae4bbc55c81cd2e7a06cc3eb81b6884f3af41fbc9d314d502e6004856920de02e48cc883b23e64bbc1d0830187120c040eb43a186c20ddc9af8b6886030e247e7838681733e0458d409983ea020c4fa40258132002405c8025060246649c2883b155247cc97787751a5d0c06012809794b65cf45e3402589ee15140709199270a20ec41e883f0b722d646b589a5135247cc8ea92d11ade04fc31884ad26be05f4a1d8351005a06841fb92c1012e49e401240e18a8a2fbc0818bea8173026400480b9060246649c2883b23e64bbc24d8b0115fa2aec21380890daa0382071c1571f8103868cc884110c220fc407883d23aa20ec8f9938509ee1514a57836901c2039c07180d1038e2b94269818323821cb456c86db08ce0e8236ac5e90bda2a140488ec087432b6446388c50e5a1b641d086ab0d460b3c3178a850596091a1d0c6650cbe0e82213c0b90602109c24dc009233220ec8f992ef270a1dd4b9e8cdc860302e41808a6d039a1dd436a8bda860302e404c80090602126a330d27114b9126e98e8a68860313dc3ba83010e1a07342a2836b203a55b4289808d26165cec442845909de055c9794301ae7a2f5a05cc009017246649c2883b23e60c049768a54860302e400483010936466441f92d1107a47543dd883b23e64e1427b84990a8a156c0ae935f02fa50ecaaa898b0c120d541a883f7258200b404b8393073a1fd420590dd0f421e2c4ff8a1712f5126e0048301270a2e9c24d950a874343dca0e83a10959126e9c28d77233220ec8f9883d093215142ad94af01a2039c5c7911d170a450423d92df015620241ad9132873f03448a0847b0156451414f9128872b0e7c36d862a8603466441d91f3270a2eb44518a968173026400480b918862c745368c3f233205748e5883d188a18c436b87bb178a2f6caaa82d903ea02bc9ec82911a0e18ec6b340b9813200248cc883b251a49fca518c3a8133026400480b9060246649c2883b23e62aa497781cd04aa34ba180c0b90132296c5f781cd04aa2fa43a581cd0a2a002427b854517ba1c441b3888108b224042308be3011a0f04a158ca08173026400480b923324e1441d8ce316b102e65f4902317dd026604c8515001213dc05c8f671e021c2c180839514da2aec786925e872b1bbc8788545270a225c52e8a670c960d9c53084672ad90c060e6849a8173026405c8b03001231148cc883b23e64bbc3ba8dac817302640049385233220ec94680b924fe299a05cc1cd0eea0e0476783848133) (q (ReplayFast.packedGroup 6 0x25c00484f70a8a15bc41d91f30132071432394fd0ec20d841c08cc527d626020e2c00909ee1514012856f013220ec8f985690bde0c0404b83fd2c9e07121fec545199502662b485ef0602026404b890107fa2f1ca7e91d7070102662b485ef0602025c0128009114615a401280f9060217bc04b8098914713dc0ae8b0911a60da4b5f9003169619745a647d79db65e243b046d597d21b545f7478b9e021bbc7b387131a8e1c5c93090f106261ed418287d7003e5e3a180c0090f160c022d1c6ef0f6e418c18b838f04b23c52180c5ef004a03e400485690602168c0cb815d20de02622d1c5ef06024e7c32d8025001213dc2a285a31f223af42f48be908da0b4444dd6bb0add168e8378b088603226c2f7802501f215144638381001213dc2b4856f10ae20ec36b928d119a065c76d88a30e262314312873d0602351c1c394d10b463bfa466c1d70711231e44d85ef001213dc2a2815702ba228e1c0856f10764a3443488a3118b2fbc6268bdc9147145437787b720c64dcc18b8313070e5344389828b1981226e2f7800909ee15149f0889b02ba0024a878856913715bc41d928d10d23c045f48881a4fe2fba434cb1d24fe2c5a3f0c0db0ba64d541b793750f92118c6a58b1f1aa62d8497c87e118d1071665c81c5197d20b6b7a8d6a8fcf30f45fe8c412c4a2f0a25cc0f901e612e461347e18cb6581a36dc11d0a2659cc5e18345059a29c22f7c025001213dc2a2856f107647cc2f787e917d91b1e0ab978c8bdf00240128ce50bdd1ab62a296b48cbf197c1c1825c8cbf063c38c8a1d0682197c91885748cbf063c71487b48bdf151400484f7004a15bc41e91d50d8e0b8c41d928d12522a5c2f782df0cbe31043568bfd1b4a3114af2889b0db62f0c0fa8787141e430c964962d0c4a06bc0d6871b1c351b6e1a290808d5b310400484f70a8a15bc54b82df10764a34a7294a31889197e494887b188a475c6d245ef804a002427b85450ade20f454b91d50d8e2104430883f101e30f43f08c410bde2ff4b128bc303ea283c0fa878705ae509c2f491eb0d5a1894317859b2a9517be363818f001213dc2a280250ade20ec9468a97187a1f843ea83770bde19c466f8c4108da2104430865f05ae2f0c90a865b2bb1197e61e82d1188211b427b85450ade20f43dd8a97023a02d4494892523aa0b8c42088610fce215c256944703861b6436d8c19015e21a418382990c5e193c35485cf0cbe20b2434c6d71d92419418b872b0b82419a3f3c2d108da13dc2a2856f108e1ea40ab81c12f1a045a3eac7d518791f8601289290a8a002427b856f107a4754171883b251a1f846d28c451f2217a416888cd2c8230923f0c00909ee15142b7883b251a21f43ead27f18891e86a848bd48f3f00243c5cce500491b1e004802519ca1b1a385c83f25a220f43dd883b23e605740be943b2786555236ac48117b91b1e5f68025001213dc2a2856f107e4b443638fa30daa15a407c81d7152e1b760a4838e8dab31046798b1a8d8f00942b480f903ae280c36a8009004a15a407c81d7187a2a5c236811d0d8e311438a8ef5216e3e8c42b905f0dae510ca8f83cf0e791b56012856901f2075c50180250ad203e40eb9495188a1b1e8118c3c8d8735dc9aa466197d62c246648bdc88a72da43f38b2c83f74bbc5b5408783f6021c22981668b7b497c6d54591858e2f1224dcbfb16162ecc0ae8630884f47042ec43afa526181c36143a180de53b457e433d8b7a30f2180c9270dde43c2171c1e903c6283a04cc17303ae417a04bc661012d0096012800901320c04171802b0daa4f84011836124be2a6a171c301013200242c884bd28260b8a180c099067a009204cc025001202641d7830100460d8422b93e10056466492f883b114a47cc0e48a8901ce0b7ca2a8aae860300941d783a101320c04004802b09ee46649c2883b107a20fc58091f323aa203c1b494af038e039c2698ae5153254c436b862b0e5a0e742f485131a450ebe1d08099004a00241d7940d233220ec8f992ef15723aa433e89ab295d0ebe1d08099084e00240e6838906c2466441d91f3038e05e498543a18132009400483a100560ebc9f0802306c24d7c92f8a42875f00ac9c28a5515321824a9843a18132009400483af093615a40eb83a10711126e00482e907420e1a1d7c369075d02661808025001202640158a6909364c74536874f27c200ac52e8a590c8e0b7c110908d0faa295a24dc02b0a8a15a40eb8a3b02ba16e453693e1093629722dcd17107e70d841c440998602009400483f3013229ac17494e50b710fce012800907e629ac0e683890eea0e021f9ce0d093215142ad9199107620f43dd91d5188a2c6c3a58a972aaa262c3fa839d0816353a180c02512660fcc18080250d8e1b56015938515511b1e1f983010b234e146b843f3860200941f9940d0cc2164422b88c110f5198636386ef1e02418c7b39763265a0584389830521dd1646a068427a70a2c0a1f9c301004a00242b4829d012e109c22b83f307430d8492f83a0884f15a40128097060238342b4809705d20fde1c38361075f4e149af8bac86030094180833c86ab581472d81b2867b296c0158bec86030094004830108ae15a4213829d07e60ddc04b8bfd1f462c6c999902d17850c0627b854523ae0c04a06866114d90c062b480972332) (ReplayFast.packedGroup 6 0x2d5c27e970b107647cc9778b6906ee1c9401285052b0a0e9c95e84870dfa0c2c98c833907c60f942ed8f9a869f0b8c035802516362fb4535834f0727493c5fe434f987a00941bb85052b0a0e9c95e848702ae0c2c31893192ad22f0a171c06b09fa0b8c9c2970b107647cc83c42e380d615141718b1b187a31144aa91712a2a2f0a171c5450ad229b40eb85b880e3495422b84bd119e504c03883b51d4e3e44a48959b0d6e3652038c9570aa601c4acb958480e3233c28386f12b1e4b1a035c06b00e20b8c0128aff14620122180c567031e19c4390970d14190b8e035807105c50b963bc8c2a85c7310415fc369185501c6012849f24aa3f2c25e94130e2a141c0388f9124de23247d28aa7032b073418e8d2c80e3009492a8fcb06c201c49af8b5680e3009492a8bec80d701c403581951c850a8e62194ff1755065603881b300d70a8c0358195160501ae1518c45160601ac5d642a3854606549c28a6a85474e140128b1b17da566410cc63d17f901c60388e4300e206ce9c28c4080e3009403881b30aa624c46b841b380e23114070d4ff175901c69c280250aa601c44988bec80e32c6c9c98c3c804b00240128ce5001206cc04b82190cc213dc2a280250ade20fc407883d23aa17bc0388beb01c22f74ad18bc70c8e0bd43b08be10dae555c315872d2746055c1ce85e92d8e2ec210cc1b30bde025c9f080e08367002427b80250d5a08640a5800909ee15142b7883f101e20f48ea85ef00e206cca9886e90dae0b7c3238a9305c653f41c08ccd27f6535435f41b3801213dc2f780710a8a00942b7883f101e052c10c81b3057e03e42b48d0101963fc40eb9009179a11a4aab900f02ae11e40798bc91fbe0d1415182e52c125b1215fc7f70c8a2ffc1c0876129c61b5c9d18bc484db0d148b64219801213dc2a280250ade578c0d98545001213dc012856f107a475417185ef077a4f8403888470f5203e42b4892f17b654c432394fd05be579436b853b03ae215c3ec818f02ae084c5e282cd2132476c1368c1a83674c740a541858ade20ec79e927117f5052e00484f70a8a00942b7883b23e617bc04b81850366052c45195170b79052e04b814b0bde01c4549800909ee009448f8c4317ae305ca98864705be511c374860902ae333458c93fb0d7e1b0428984f107c206e20d9c4f70a8a15bc41d928d06d640720c2c14b001213dc2a280250ade20f48ea85ef00e2025c9f082e3030a310cb5f8e02830b13dc2a2856f107647ccbc284f70a8a15bc41d84990ab6248c5eb87030e9654c485f8c228297025c2f780710a8a002427b80250ade20f432292870a6e155c8ea87610dae18ac1ce8433015e10ac22c91b50c1220ec2ad84990e8e1fd420288470f5203e40798c6520ae16c430a863510a641343f6937f069d02c69c28d6e80e302c42f78025001206cc0118361029601c45f4414b89ee15142b796f1107501c600484f70a8a00942b7883d043217bc011836127c2211c3d4883f101e1eec41d9305012e240c47f866117ba065c2be80b5178e0bd45f08071030a052a10cc5ef001213dc2a280250ade20ec8f9809711462faa0d9c00909ee1514012856f107602c40d9882d17d106ce0048025016213dc2a2856f10764a348f987e91101057e66c94ed1a3902e60fa82d701710356621848117f502e67e0832081631e7c2a2800909ee00942b7883d23aa0b8c4208861012e17bc18080b92aae215c36b87610c5e194460a890f016211b486489908173055c18080b9012e17bc2a280d51876040c61f93e100de056c24d8bbe82b7088c1a2820d0e3e441a06ac0b906020354012800902b6057c0ab854509ee15bc42387a9032e025c2f781b3204608649f082bf0726126e0fa8489920e062c9d24393976e23d44798070857f0b4423685450ade2104430883f101e088c90a96250bda1c7c5678bf3221e0afc24e42198a8a15bc42387a9107e203c0cb892d1256306c168907100ce144c038966b1a1506ce18085ef004a002427b854505ea436c25c858d178a0b5c0fa903681ab00240ad815f02ae13dc2a280250ade211c3d48197012e17bc07c891d1242126c9f0802305ea305c16880b720e21274033804b01aa06cc3c483830fd640048a18109069e195c11182188163151441e91d509ee12b42da839d07261b5c3dd883b251a12642ad81c3288e02bc05892f1182e305460d890d0db21d2c24487f50f1a518a2c6c46d0a8a15bc4208861242a196c97c449b8a8a002427b856f10764a3404b927f18850c0600480250172065c2f7830127c2008c3a783610936555c42b86d72a05126e5ea809717ae00240ad815f004a11b427b85450ade211c3d4883f101e20ec98288f711f62f24168857d038201c44cd8bcd01a2037c8e08bce8173009400484f70d5a15a401280f903ae1634b0580970bde002405c84f70a8a15bc41f92d102ba431caab87610ca21e8460b40b98ad2009407c81d70b1a582c00484f70a8a15bc41f880f10764a3404b8b17163221a458280b92c4a126a2c6c00909ee0094356858c914752b4011458d801200942b480f903ae025c2f78b0702ba431c82f87610b1a0e3c875908f06024f8431289c68f43305431b8bb687fb45c45ed4301801213dc2a2856f10764a343d041c596824e2c5a2409997ba49c45f740978602475c2b485ef0602)))) (q (q (ReplayFast.packedGroup 6 0x3a8c5fe47d3ac26251a05ec6dd0fa61f846d4850f0ac602f43f3c5232d0d1f863e995e5017a213c2a783611d461e223e9c7d30fab01ac71b47d380d61e846cf47bfa74621e49f547a18e1e298a3cfd08920f6089c853478da49a55423c4c06f1b122cfc55c47798c76468c96797008dfb162c0fc90c08573088c585820d05711b6e6d18c4a8d5b3594afb8be68cc34e145b58655ad8618c2058c0b117d519161b1836917ed18ae8678c908c1301ac65445ef965e4e1458245e580d6358a0a6c49f0a0e155437692db0c7e23f43b18761256a565c8d1852d029a412a2dec6470afa33143b045b985ea1d3c2b3849f0aaa142464a95650c4232322c6cb0315fe294c7f68a6a88a7369c5b48ba90e1e114a2bec0190016078c0f3841d019219241494553988238f43018e0085730b3487c883703e63b8488a91570572410a24dc3631b3d120657c8a6915c2037456a4455841e38c21fbccb51782286c63a43b595f62ad455c43b38a16463a1cfc50123650e4e5958b051646083c593434f859a0b3c578433d86ea297219cca6f2ee10c0606d893485d3009465342e599a22eaa10ed681045d08665058978836702745dc4165841a0dbc88540e19c7e36ac5048b0081b313fc0be96db2af101ae06c806b17d903660b2806b01c22ff40ca8c4101b250345358a9705be1b6a0b2c06b01c22ff40ca8c4106c62c6c1a392e32aa6115441f40e1832a01ac62080250a8a038410e834e81c306540358c410a8a15a407081d7292a0d3a070c06b032a310406c854505d20ed2035c0d900d603840b281b3060213f46a582e504321f8455342e580d603846cd80d8836705942a28fdb03664e2c6b841b382ca3f6c0ca93851c8505960b280e100d606cc27e8839067220ec8f992ef1b120866b5f8ab88367059407080d9032a01ac7008da925de50348f98f9d15fd05960708025273a073410e819500d64e147218e0511c62c0a070c0e102ca13f4b85883b23e64bbc9768b6881c315a407081d7072503862a281652716036417494e501c105960ca82e5032a2ea40358e010ad205940eb8aff292a11a4721836d069905960ca80d905d253940d98e4281b303645f6819501b2310427e8219187a01ac60c95b1107e203c3f38165004a05ac24d8a9682cb065406c8c4109fa086461e806b183256c441f880f0fce2ff45f68b1b064e0b5c54b40d98432059418080d910710c060ca8d6c82cb01ac0b283010672086441c883b23e64bbc6c4806f0c062ae219cc02502d65cea180c219032a01ac2a28e011c7a36a423389f282cb0864035836902c908661808bed004a0c040ca8c4109fa01ac60c8c3d2b6220ec9468219043a1f5210cc301032a310427e806b183230f4ad8883f25a215142b48b1b152e086453581d7067108661808195188213f40358c19187a56c441d928d152e1f541bb8b1b08ce24a449382dd071e0cf45e181f50432552cbab808f1d810cf61a48631059e07046a18ffc86030c042a2938b067a3f6c6b8433d867a1514180938b00d600949ce821d039a3814720860316050cf6180806b073e20e441d91f3067a4bb45d2860314a50e7e1808839107647cc40a83b3152e0b741fb837709022e942338369295e58bc1cf8b8c89030c04673883887670c0441c883b23e601ac19ed2ed17050c060ca8025270a390c180821d1ad90c060ca8e3d00d63804233854510b22ea210ec16b0a1259ac0c7849f0ace1c843388a6f2496432c10e42bfa5de01ba10cc58b0b26416a0cac02500e249545f680710e2a4a4c012807124aa3f2c1b084bd28264d8438a850700d6127c2a281651f223e942f4926f1192065410c8d690cb615142338571107621048f9886125de1aac1688ab884332b5c6c48a091bfd05969af85452d1e2e945c18bf5038d01c6035854500e24e147028a37147205946d692ef23e620ecb8f8571152e2c0c22c846705ba0ebc720416580e24e1401294ff175a0c7c6b8407180d600942a28c19188a01c453584690ab208645f64071988a01ac60c854500e22fb45fe95990ab22c6c233940d067901c6012863d17d901ae15f816500d601c418083b3097a504c6b68d2d09fa4d5417384631aa50ece03882bf00d64e1459c8e42860301c415f816500d635a432a8d6c80e3009415f8165270a0c040388d70860300944ab82bf02ca01ac2a985450602159c25e871526c2363ca7a8e1f1342569a180d3851ff6390215fcbed02cb009496c8569004a01ac07c82bf02ca0c042b480f903ae0e4cb4787d305c90e4e9c2949501c10c062b4802500d603e415f81651636310454b82df072505962a98165126220ba15fc02525b201ac18083b316720afa1d9c56901f2075c2a28b1b188230f4971883f152e4b4419cc6370db90c06866802485c713fc0be8f6482cb255c31e86f50f7e4dac6888e1f02ca0c12035c02500d61c9417184fd06724e14b85883b23e64bbc1808b0311822ae455386710a12127c76985e511a20ecc670430189fa5c2c41d91f325de00942849385093e120469683011ae1120696c8024867300941718a6b124e0122171c33925c620ec8f992ed06720b8c035802514d60ba41c9c3930a8a0ed6a72834f8206311219cc2e300d61c9458d8fb510722eb441d91f3295e0344073947117190b8e03584fd069e5c2c41d91f325da0d3c03582e314a6) (q (ReplayFast.packedGroup 6 0x26aa093c2df2285018e0b28039017a003c0e880630a1a2c6c47788ed1d2a2eb4136878880c7059401c80bd001e074458d8ba906d2036c3f487cd111a52f45d685a906ee504c754806320a60e1c29384df024e15e2180c7371c790abe0368c45073e390a0f9c70d0f01059653580bd001e07440b28a53007207cc94486d716063cf440f8aa70f660ab60a1800883e70744529817d16064c9c57f4165807202f400781d10b520ddca098ea900c65d9444c852709be0ccc2bc930f02ca07cc4618c9a83e7294c1a48afe82cb45b488382bb2099050e37a94730e7900e605e800f03a2158c01c82df070607cc0b2850d028505960f98039070607440b2843b076a3ae40368fd31faa0d24a8b41f380720e0c0e885631b260594286871521da495c180874282cb00e41c181d102ca07cc03782ad00da1cdc5fe42ad8aa60c1452e41f383a200e41c1900702cb05945b4403983a200e40f9822787020e1a0f9c1d1044e0db42a99143059e2bec8f280f3209a2ae410682ad220e07cc8bc422794a62da41669143068a2ea20a1c1430ce219b416f806f00da0e0c0e885630e6e2ffc33487e70c2639c47ea82272be63f12113c227055e3ef413e8fc68c2752dcb0691b7238a55445f986890c251f9e0e88fd322f21f6ea5b960d238a1a2239bc17d01b650ec3e387c925a21e9c7e48fe7298519b62b1866c8ce32ae4336c3431ee657ccae6414396d20834651837106de2c7201cc50d132a050c01c8ab915f60d0c16791428287294c01cc2cd0ac6450c7a895f30cda050c32b82331f9a454ca5b960d00720f848db90430192454407f90008b4f01b41a18fd31d7257321dac3b508750596ae6834502ca2c621b6c2cd00da07441b691431f9a0d24a5b960d29522fea2a9c34906862ada1dacaff160614041da453f8692450a21dcba508762da21b6c343228506ae38b85112db9003e00780bd03ae145403581ab10fa2bd471d8c370e961e5c719826d85be09b20d5c06b001e02f40eb85150c8a06ac1c18ca3041a367a0d5c51506da159c7538f91210a06ac11b834f03c6115c9d78d6286db2bd471d8c371b3e0db43348e3304db17c429f400f80d6169c16f800f15ea154c71d400f84da02f42d383832eca0b7c03581d70ce23f6c75494131caa3fcc64b85e10eae005467086870402003c8d88369186d169e03585a70fda38da2d3c06b04da02f40eb85a91c6e0d3c39083770ce2159c0c78e330bda30dc7198af50c06036c1b491471bf640fc79d83cf0b4e2664079465fa3e60dd46bd96b884db197c1c0806b1c6e367c203826c81ab035461d466d9ea634aa32fc65f017a01ac32282cd0cda367c1c18d932e7119b60358e3700d6367c1a291428cbf01ac5598a650f422bca29fc2cd01b6357429f4577aed645f229fc2cd228643e4119860722a5018ea0987570a6e14cc75487210ace33dc7f98c970bc2283403186870aee1142182c36922d90c067e5901124aa0a720d5d1431ea2195c7e681ab0e6d02f605e86dc83df05f429f87c6817b07bc18095e5060a02f432f866d0f12045461e927f0cd222148ea87db250240cc94447db987a1a0c6204789974a402c58d4683869217b4852976b214519b66228bad022b05f403682cd01b650ec3e387c925a21e9c7e487eb0229197eaf28305017a2c0c5298a6b10962bea2c6c17d06ea1a0c8d4870d15f10c06af283008b032bdc5268a651fda2bca180c0bd060a01ac57a83010aa738cc8058c368603390471d8bad0602311229fd2d11f910c16a4a81ef83de1b7211ec85d178507be182858103de2ae4036853f214e0d246d441ef8b0208f418280bd03de154c2c64581817a2da411e83052bca02f42a9843b1749154e2b191bd0a1a1f9a21dc43b175114fe2b192cd0a1a429c77a8fbb2be642241f082332171126e0368bff1b560e7e06d8349073d110e58e8ba7167e2e1221dcbad063b0d14106910106e22ad421d8886847b0c1405e8fef00120c7411e815d157201b482f8fbb28864cfa18ecb69214e0d145ab8ba90a1a43b4842831d06121e7a182c3050c11101e1b895ef18710e161b88669175d0c1618280bd00d6429c1a18b9e83df08340f7430580d6367a11ec343214d02f636e80bd060a5da418280bd07120e048de85230ac61454af9838906c24b342938b352bca4d8c7c893610cb64c3c2c0978b07c2581411e8c1917fa30945358c3d01be0e14b03423d8f1226ac1069035206208f47d943858cda4b72182c0bd060a57940358d63069e047432f8ed9252e1c640c78515141a286465e8307114d0c1605e806b1b3e2bd4af28e3305a6358c1828e3b0cd230dc1b6c3710fb6465a182d29f1b3e14549b1908509361b9461b83050fd2083406d87c920fe2c7cb9843558a2a0d5439e873f13e2405205ec36d029202f41c283772bca2f0c65b8caf20162a0a1b6c0bd100a5794287836d109e0ddc7218c4115fe38f42a987e91496110c70c436d817a20144ad81572bca213c1b083770a7e0db4535840718790db6287836c8a7f20b46224407834e11ac9dc8c1886db1584416874b06da52f4442888b24ce1fa48ea8afb034e11648fb857b001214fc2a7849909f22024256840715ad20b67208b030c064ee470248058faa02f41c4837700d61fb661b8af50fc31ebc71d40bd8dba02f43f08c408fd7201400447e1817a) (ReplayFast.packedGroup 6 0x22b2157c25d0072003caf282af071e1b7416b85ed159e42e2157c00f2bca2ffc0128545058e0b440a49091068e1b547df8b1c84bb097401c8305001e57945348a6514ce0fcc1a7425d84ba00e45348545055d0c1612e803914d9097601c800f27c229a436e815b14b900e62a9800f067a00e41c4838f022a0b5c36e927d2bca160418280db0702097481789fd25aa57840b88fbb0b4601b45a84581871204541b0927d2bca009471a8b3f1bfa17146b24553801e0cf401c8389071e045493e95e50742154c578838104ba212c5264553867a003c01c83890977045401243a1804a2bda08ad6f3070100e6007833d2bca12ec01c83a10aa6402c71890e9022a2e8a2a9ce3921d204545d543a1807212ec00782b315e500e625d83a1067a57942a980250a8a5a4c60e85092942019c9c28e3f06d200e22a9c4bb067a4e1458044bb801e0cf425d85530b021ebcaf28e3521d22e9c08ac1150db916062a984bb03e6003c159833d0b020b4406d800f06d22e843568b3f0cb237f40a48cab0ca240840fa95ed01e60a4c05f868b25f1160600795e5067a0e8410c90e906d2289c59f8d651bfa160465d8caa8b03003c328811d031e17b477a95590ec242e43a986f9137232f22a9c4bb001e0cf4af285530b022bc48748fed149d160600783a109760cf42a9870d2bca08642b0866906ea1dcc1a788850b022a843a593271f7e130c26480090a9220241888cbb14f90d3e3848459034e1b72188c3ef116a22dc45983750e1a19a43b9888910c222148ea800f069e17b40d386a515ce1164204862f0c2a1b5c2d786d915a218d42ab9045085621443a9839d0b0e12b42e781570621154e0078af70fca43a47f7836909ea295436e800902ba0d24a8844bb9672003c19e9385004a0da49af8a551f7e2aa2244ca8b1c69114e0c481c723e61f3441d888d046a440471c443ba032174a212ca8b27d65af457b43a1867a58521cfc4fd0741020e212839f0876114c9ee84fd01062b6221dc43b08a7334457b443b83124f7427e973f2da603448e08ae4884b2c046688ab6873f2acc8158aba867b003c9f0838f0dba0b5c38f833d0aa20e7a19ec00f071e0b5c36e95e506790e7eab2828b0f3d0cf69f0833d073e14449cf93630dc21bac1da80db205d0ed6b348a0b12bd0e7e9f0833d0a221c549b193730dda0db60128aa0867b1c7c56790b9214e08cc844433181b60dd4829431788b25132188c317062608049eb403981b6185c01c42af820629b2156c3711891091e068838483a303ccb7641b3848a3f620b2d67118ce04040838fde828b181476040bd9612466c5ee400f801e02f439380bd001e07440fa82d70c1a06aca1340bd83a2003c16b82ad048e0594aa380bd137e1bf40fa82ff236e430caef8144817b003c12381d12a8e059415681f505ae06cc05e82fe848f0ab40e882af137e091a157c1d1055a091c15682af03a105960b282ad855a003c0358af51c6e551c61b83770fc10ab600782d7055a075c1c742ad801e07440fa82d7071e551c1b0806b1c6e367c61b818925de1f143e391d525ae0ab40b58488855b1c3c0fa82d70012152427c8a0f05e20cac105947d248a06b439a41d1801e0b5c2f28311071e07441c382ad0e4e2fb41b08b57273634b43e6888d2ae50ab6156831186220cc45ab8d6d17da3f6c7f68d7086630c442f28b571a5a35b45f6834706ca369c00485030a9a2a32188c1650bc90c165028008860336c413d4145a98e09ec90840bd801e0b5c0fa95df2a9646dcabd403d83ea0b5c18b80bd298e3df40a2803d2bce57b217fc31706223df4198832f065a00dc9fb42af801e0b5c0d9c1f5236e06ca123c00f03ea1e1c16b838f03a2509c39a94430ff600dc30591b7001e07d416b82472ba255ec6a342ad801e09be38a8424843b0bfc36686d10e7d06ce2a685030366001c10e426d8bf25b8a117cd6b17de2cfc6a641b38a9a158c64e81b3045d08f61cc839707c5020603f95c880f701ec0404165801e0b5c0e8838e824f0dc419e410f8bc2177c0d88266817b0c5c0a88310807311b4a22400f817a003c01c8a83021e07445968bc3024e16a465b8fed132a32ca093ccaf236e09ba087c00f0c11018e51e8a8515023fb452b4039801e02f40318c7700d632a40e88b2d178600e465b87111436196c6cb8791193100e65e18951129e0b7c8f280f3135600e48269087196500e638a850d21da00e43a14063801e31dc5418caf017a018c65b8711021e32a40e8823d1659043e2a2846d28d22f0a031c00f150602f4031806b195207448768b2d17861b5c63492590559018e0078c77150632bc05e8cb30e1e018c0e88b2d17860604843836f041e114c64787cb0011018e0078c77150632bc654846d09fa4d545e14039a4da1aec9d7859b1c46552a007c0bd001e00e40b2806300da043c94487190dae049c004854902ba49643d98821103e05e4269928d27e6469474a931b1889049e28689a30e321d0c94481d10ac6127c2a6863d1c3e2a1c38084bb05be0e0c03095dc821f0594031806d007202f400781d1021e31041a4850104da311416693210bda049c61e426d86ee504c8b68fd30eae0d4ca5b827b224d043e0b2806304da05f403682af2dea4ca43d187b1059a036c260810f034109b60b2806300da00e400785a92826149c18086592cb2))) (q (ReplayFast.packedGroup 6 0x38636b86fb1fed035606a8083007200cc05c82af021e2c645348c43187603841a18bc10702551a087c00f0aa20abc0a78347021e06c41b8838122d906c661f96590971043e5368a6706e244040878886829f003c2a882af163a28ec58b82d10cd20c7458282d7022b596467a410f9f06296a070d4b3070629ea06ac083007200cc00780230e9e0bd41c180b90aa25c9446a84d92aca1b5c317864d01aa043c08a8c3b123e305c4c887950e62308c0708008822b0d1c8889143020e0404804904d02130424afe410f830229a41a3937900124c0452d40d58c5e1d3c2b38a3b11962c5c58782b905a2264405b846b0f2a2c147a8915120022c44987810923260a3c22396192aa2097a05cc0330072075a041c083007203541c094fd00de0e1c16b810f017204544258daa822b3fb424d8c78817302e455b410f94862d9ca0d878116d5035604180390066003c2b380230e9e0bd41b0838303ae1544b9288d509b2559436b806f0c9a18ec06a810f24b20024281863f2602325420e8991076a053c0b2410f801e193417a88a5155a06fc4c880dd00122abc070c63f0f3903565218b3f16b902e655d94b910b9020e01c808301720e04a8b94fd070e45b416b80d5068632b465a866907ed03561728ba28173003c011874f05ea0d8406a85512e4a235426c95650dae02e4070925900124c0445640e19746083c5c040b98c9a294445e848113221e743748aa4810700e4041838129fa0e1c16b80b910062a2c36d8b2e81730e047868f13017103560eb8032817329546688a4e810700e4019800f00461d3c17a83610706020c0eb85512e4a235426c95650dae193431d93a901724c043748009053a169427c899124de1efc617839281732d4c1078b4a810700cc007802306c20bd43a7818903ae1544b9288d509b2559436b864d275229045278891148e1ba4b1489910f3a292201cc039001e43a40418c3517ee02e4203838122da551c1a28bbc817300cc00790e914ca2fdc011874f05ea056c1c18c13177a02dc5f3822103ea30cc168900102120c82041c039001e43a404180b9156636743d78da08173020c01c800f21d2101c06a8af3055e02e206ac0d50e1e020c01c800f21d2101c0c481c70f8e4b5c1c094fd2a8e312c2448781195503560418039001e43a420384248173114c7184083807200cc00790e900461d3c17a86450706021c0418ab3136e361406d8b3f016e01bc32387611a4e088454986e918e2333416686c108b2590a043c00f00460e0c17a874f0ace043a041c561031200e4019800f21d219149f587cd0f8a47543e3880f25ae020c011838305ea1d3c0048d25010e191cb18857d08ae1d8429185250dae02e406d8d6104422dc438f81d1194d02e624c85670e1e13e426a872d095612bc1dc85e9073a055c35f94d30ef606c2043c561031200e400790e90c8a4fac3e687c523aa1f1c40792d701060bd404384551bf1021e0198009001e43a432293eb0f8a1eec011838305ea021c06a8df70db64c5465281570171035627c93eb0f8e203cb128b3f1916036c16881f52086549c4ac921c810f357c1078d44810700cc0078023070600e4874864505ea159c57988b9116a2b44387815b0a9629f45508fbf03ea002424c84f909aa283c04383b905e258b4114832b0c9a18ec10592fb0362491201cc00f007209540128545055e038406a8839022a20ec037938117fd00e600790e904aa0abc0418038855f0e04a7e42558066003c2b380230e9e0bd41c18025021f127c2aa8fbf0a1218fc07a876509b216e464a863b083a4bec2d2899124de043a08ac1151876551461f41158a8a045423682550ab2310a12acfbf0a8a13f404c411594d229744268a6c81c329a45338a5d0f8229b2041cffb00de4ab42a2929901c100e62a28f0d01060e7c57c4033801e00e4019811504aa49f4bb68be684ab003c019838f24fa045412a82d70dba00e45328b150b4e2fda134cd470b2a168453b4115801e00cc08a96f30049045612a800f00660e3c16b86dd00720e24853826917ba00941dd811484d30d0c1068b092112397c3db4255801e00cc01c825524fa246448b87d70dde2f9a12ac00f006609541c782d707121b7425d8ebd0e3e0d543cf425d801e225c44a87d70dda00920dbc501202d05261118acf036d00ce1578039001e154c1578039001e57941a7800f056600e4157830507e61dac12e95e5162a066433482d117ce514c442888923aa1e9c4308581177a05240fa826920e611ac0198c131316424c1d380088b03088c34143f3801e5794182876b07e608642af82af04ba00e487489170cd20b440cc874b17ce514c7df8885111230a44308cbb0a265d6404484990a922ef493588090bda069c0b083ef0d4a116423580210c5e304c05f8f2a87e70c143b59614860b0abc01c800f07e60c142a9c2b318690fce1578039001e57941a7c2b318650c16af2830527c20e3c36e82d70bda2b3c8bb81b706922fdc8748b0a860b0acc61c42af807257941578305263a30ea182c2af204a0972157c039001e57941578c3b187e4f84037815b0db90abe12e8039001e579423682af27c2310c0128545046a0b4441f92d1060a2c745f78637218e14145e2814925ee07d484a833d87aa3eb2182cfbf17dd0abe01c800f2bca0abc621802517f61d3c17a930106c6) (q (ReplayFast.packedGroup 6 0xcc9f080230e9e0bd49cf871503ae0e0c7b38fa51db6333c4c685bd19a649bc00c80830eba038c24b8a9f099639a44c140e3a73e1d3c93787151ece237426591e1153e260a041c74f0eca13648d140198032002c064841c80c7003c01c806321d2020cb798b37251222bc36b8a4114b6038c16f81be81c700cc031800f0072020c59b96f3115e4a2436b90e91482296c370850d0e321d0c4d18563010e0e0c0df4087870e577416b80611cc63962041c063001e43a401c8083055e0e0410c838705ae038c04381430299021e28680d5010d038e09382f2810f021c65140d5a1d20a74bb74087a2da08747439162810714342a8871509b24dcc450889c80c7003c01c803300c65bcc0eb8f0106d9018e01c803303ae018c12e8a6480c700cc0eb800f0072020c1c094fd0432018c3768fbf11421f5a041c00f007200cc75e808706d9018e1d080251566334457840398066003c01c93e1010643a403180e301aa042416f82d70706040c6218c3b17820dac334806d23021f6c7ea4103821e040c71f4109801e00e49f0808300c6038c08488431886154408a8c3a8213003c041803927c2018c07180d50212210c087c17d0aa253643e6888d24fe1d2c3ac96591c2d0426007838706c24f849cd87c523aa040c71f86470ec203846b741038c0646dc70140d5a1d22c645d58f8701b65e143a588490f9a1e5c269888d17461d643b882df0c8e03545c540e380c6003c01c808321d24f845288b0114d20dd40be939b0f9a22343a5858d0eb21dc416f864715c2035632d8ada80c7003c01c80830066154487493e101aa0b7c16b838300c6038c08481b1020645b41a48bbf03a2546a081c99d00da040c1a487e7296e5834160904c8213003c019803927c2020c87480d505be0b5c1c1806301c63c244ce81c281c71544071810f1639038e3d78ba70c0646dc5c240638aa243a403180e3069245b41b481f281c728ec52a8a4f06d2546c2f6857681ab003c01c808327c2210c06a80e3021215441c383610e1a46dcb2c868903ee30846248c148213003c01c8083108615449f081b081c7003c01c93e1010643a41c38361108603540848fed001e00e49f08083070e0d8487480e3108603540848551236e59640798689070e0d849cd87c523aa4f8406d9043045e223c0fa80e11aae40e2084c55102121ebc087c10f162d04268db844281ab0354041800f21d200e49f080e3070e0d840f58a6d28a622148ea810914b507ce5368a670cd207448bc41eb81aa020c00790e900724f84071838706c24e6c3e287cd23aa2234551810983ea038417f9407067a3fd206ac00f0072020c2a890e927c20352071c00f0106210c071410380da2f62071c103001e00e49f0808321d2038c1c383610aa204240e18bbf178a045633482d102290746b2c868883874e6c3e291d503863fb465841c383e631ac30180e10c5504261a490808207003c01c93e1010643a407180630692450c4218103059e3fb45334103859e2bf2071c0e31086040c5828b2b03e62cba081c2cd2286040c8a985ed0e522c5c1df8ba682073d442b195d31d5e1c8c34686570a16434c19c8fcc81c7154406aca3b14aa1c3442496592b6d00f60fa82d71452468caf6954b015e162c5dd8009007a55548e780e081734e5cac840b18a12481cad0959b1279020e01981d7001e00e49f080830162066461a8e3915e6036cbc2874b10921f343cb84d3111a38c43ac877105be191c709865b08f21b02058c00f00724f840128fbf0161020e01981d7001e00e49f08083033202e438680d501c60b7c323857d29fa14ec3b086d70f5e2464a298be7110a221c7df87d923aa203c00482130a9213e45de84af0e5a1cbc166823302ae17a487c8fc1192e1afa071c0d50e1a157c00793e1033200cc0eb818f0f5e30cca0a82d10cd21d2c5f388851112222c7df87bb0f4e002424c854910560fbc0718c1308d64c54363886681c700cc61982d1122e08640078651020604248e0846f13fa3cac057975101c6070a084c0f30d12414c1c190408207034406f91c1183d0356386855f001e4f840cc803303ae29945508fbf297a4c9c3a588491b2e002444584c901a22b742a4882b07de4ecc2af874b297a222c99384c910560fbc44287f30e1a365c56e884901a2130c79e885b103e22e457883110cd229f416b81f5141e0bc41af826b053e0a4c31783170d5102e6007803927c200cc0eb8083031e28a45138af71872359406d87e90f8a559c8ea854909f202e416f864729fa54c429d86d70fb212bc1098cab059a410c0e080f32002197408440b9801e00e49f08c3915ee1fa43e48b1f01b635940cc80331c6a180c1688dfd0ca202e41c19559208640dc3b08629061207aa05cc00f0ca200e49f08af71c6a0ef461c80db144e28a482980f301720b5c65595590ec217b43a986f922fa39444dc834081730fe416880db017211bc8a240b98ca245242ab84590d361a4c795842b228e0b248a581190b7e082c922920a810700e4007854527c2040c012800f1f7e2fbc00780251f7e20e441d91f30fd22aa201cc0390106035405c8bfb161607445ff838106d60e1c8b682d706922eca0e8c03314ba003c2a8856300461d3c17a96312e4a0e0c5f9806f0dae02dc39882d1200200242818c94829f4a446a3410fa36e596458782251621) (ReplayFast.packedGroup 6 0x369c63183431a4d004600b80d5004600449f08127007a38c45ce8e39109630d201ec063024e005c00893e1010e03540118199007a020c007801705ba03540118b15122e24643a59453110a1fcc8ea807701c239ea041c063007a003c00b82dd0022035401193e10332021c0fa94a5024e3fb43a581911e7a23944738b7f110a207c2a587f300ee39ec18786d70df6055c79184af001101de0fa8077010500f604381f50022003c00b8127077a0b749f080d50046289c5d0803d042a3bda031c127002e00449f080d5004602640318b9b1fda30ca031c023002e035400782dd0022049c9f08099021e038c03180f6821f2ca47f68bbc80c7005c00880d500464f840cc81270bda018c58a850106924d6a031c5ed010e005c37d8555001e0b7400880d500464f840cc8127077a3fb479e88e710b619a416781a70d4a116431793170a6e1d4caa5820117761c8c77d8b7f07ea018c5c440f7802e00449f0800f024e0354011819901321c34791800901ee2ca442e8bbc81ef17b407b8835162903de2f685490932157c140874b03223cf433482cf034e221442d845910121a941f7862f08122dfc0618f2a81330354011800f05ba2e8471a8cab059e14fa008c0d50046049c04c8d9d173a004471c8c4d06ce222c933939b18690046011801701aa2e746ce80870776004461a86450012392c1744099813202f600782dd044d02660938087002e035401183bb0c8a002400880bd013230ca008c087002e0eec00782dd03ea004404787fa80230044a218906817b002405e8bf716c60a0463840bd82922ca41a380f681332e6c1408ca4810f03540118d61024e005c04393e101aa008c356408781aa008c6b0812701aa008c007808701322d446b28d271abe313480983671d22221c63185e925ae382c9914099802e155406a80230e9e1d8c6938b512c922f9a043c12701aa008c6938b511cda05da011c023002e026404380252de63efc05e810f18764e4c58c410f802e008c04c8087270a02f60128fbf2de64f841514087802e008c04340998046005c0128545010e3efc04c80bd030a4a6427f8b18817b1bec878855520c6252c283864d072e175a04cc02507763efc05e8099188502f61dd86fb21e2129c8318a070c9a2ba204ccdab29f22eaa043c025001e0b74b9e8387029a0d845aa935f17d5008e05e91d1001e0b7400b802327c2009409380990df643c408e8555093e20e441d87f1017a021c61f892f163a19545e2807703ea304473d931f05e202ecaf6829104d60d7c3a38620810f02f4007801700464f840938839107647cc01280990df643c41de935f039223c45d380d101ce2e3c08780870bdd043e27e85ed1aee03442a282cf01ce226c9a88b8e817b003c16e94dc8133151441c883b23e602646379171107220ec9468375110102665ac92ed17dd008e00782dd002e008c0938099004a4c740878839107647cc9a08839107647cc08785450e4a051c0fd80bd294a4e646c540bd907220fc40784fd133a589433040998046005c3a793010049008e27e8017004a155409380230a8a026441c9385035620fa011c127002e00942aa80230e9e0d843b186d7107220ec41f91f3101e0bec05e410f8a8a15a461f8bff163a043c2c841ab96b21fe46974147a6be2eac5d38b6b09fa1b0a071c1e30fa500e68ea87bb2aaa588c4c5401780d6005c00780e303a6073401c8c371bf638cc5cf8147144a288c06e8e152c82358a00bc00f01c6074c0e68039036201ac0a3800f01860b7492a838700120d841bb801703ea38bc65440178356005ca6389068363003c07181d3007206546b14147986e051c71d41ab883e0a620c8d27f1735051e719884b173d0516252819105f228620a1c1ef273504560478146807300e408a8127188238f4721884b1751049eb9e800e822b035401c800f2e7a01ac5cf9593186d043e61c832717fd00e601c80d50fa900e601c800f05ba539201cc03901aa01ac0878d9f117e30da087c06b01aa003c081c0e3039a2e7a071cf35001d021e007808707fe450206ac8e1001d021e007808f0289020e17882f906be47a4b15406382da356201cc00f05ba0e3c0e985e48067152406d87e91a32590a00cc5552c4d003e00780390066020c2b1850d00321c6459b928913461d0c370806305be0e0c04340638072020c286800f0032268c2a8941100c615f42f8847d00d2270a031c00f0072020c00c92890dc21b5cb7990e9166e143400489a327c215440318219020500660198083001e00e400c82df0706008c10c80e302860352071c039010600cc00c82df001e0e0c01182190aa214348748063029a08740048cd301c61b5c3758103820606ac05c410391a6496448040e385be00cc00783830046086401c850d00c61cf43b0873f29a218ec08192ce803314340078551070e0e0417a939f2e4a559426c9475003217546f640838072038c041803303ae475c01c800f043214540c797072686268c08485750dc23c040d5872723461d9429185150e32063c29084f326862864afc83d123b50426299852d2a024e5a071c00f0072038c08486ef20c643c4326863b051609a2084c03301c60e0c16b8083001e00e40eb851502121bb401281992e66328a084c2df043200cc1c18063001e00e43eb8103acd2240419889a681c7089c041c00f0072))))) (q (q (q (ReplayFast.packedGroup 6 0x262200ac015001a006c01e8093009a250c036802a807b0134034856509420e6401e80670a22183411e845908ee276c4b884ff0ada20fc96881a102f206042798719135d00f602681b5005700ac4ed897101b2242a015c069072e593200dc04d13d6006c93e8397129601a42b28ed712e2276c48589af13ae00f4034871527fa00aa00dc01b009b003c004401b8036076a01ed4ef13dd006e034839b0036005407691ba806b0a54004402b9156278c4ed890b141226ba011c29700130bbc0118009005625b401a8a97072e07f4574403585de00ac661896d0012008c0268a9703fa418c3db86ef076e00d4028838f1f8626c477f40358f6e0e5c28a878b0c965432015c04d004600ac0128507093e00241cb80710dda155401a937320c607f43b690f109d2187c9674035809a008c01582ef18b500ae0128b9703290026011804d001200ac04b894b032900ae0118035152e1bbc862400985de0134015802519860bbc026802b004a344c004805117a600f401185150e324dcc54b400980460024bb68a96801300ac004804d004a0bbc011896d152e418c3db86ef0d7a0e3c77888651dda189477f403d95163352015c02312962a5a011c02b004600d61778cc28057008c5e3804d007a008c65c92c5198e008e02680bd05de008c687814b0a8a2f5c6848fbf07762d0427f815e80470bbc05e80230056335459e88bf17a500ae011804d005601ac026802507764b14583959917b500ae011883910764a340268025017a2ccc5e48d0907761dbc66e402385de02f4026802301c23352011c2ef009a03845e98391017a0bbc02680e101822a5c071804d01c22f4c06a8223012200d4686905100561fdc30580611522032c01140358a2606241b2804d01c203d4ab2855719de2cfcb148a9119f600d4b3240f583120d9400484f90a9203d41ce84ab0f86207a07ac74f12da25bc07a8cfb2c5233bc2ab86390ec65984937974881eb0f041f2847b08de2a443018cee81c70bbc05e804d152e1d3c0708bd303120d9406080d50dae059c3b087630aae33bc289809100c2343459f96291522599467d4061812201341119051005601845b08a9101e60592070c06b1f7e0092060c0c1001203567df8a9681830cec27c8a97018234340a496252606344a060c33b152e03040ad8d1281830cec54b8a9309f231341b38887101e4b5c9d186d70182344205ec2ef009a00f45e9804d007a035459e8d0f1fda02f206ac04d007a343c06a81cd17a62a4407080e318ae344a071c04d007a1ebc54840e186ee1ebc68940d581aa013401e8d0f273a2f4c07083771a26533c07380db19f6026454840e18712013206ac04d007a2f4c0688d0f009a533c05ecd1306ee315a04cc089084d021eb6781bd03910026004804c80231c840c791a5002101de1b48c0680231d3c39093fb1176142400080f50aaa1d9431f934e800300043918595031e3efc03b800f0eea004404395f9067e085417540878eea003cb3182ea802301dc3ba803d001e127c284818f27aa14bc29585670ac600041e385990b2600447df85550a8e09d40798199019602b404384b503724c441ea83831ef22a8475a80ff1d11021e39185990b2e16540c781632bf2085a03bc077078616542cb85930b325ac4413849f0a12063c9ea83c70ace0dfc07982b71bde3ad203bc077093e14240c793d50ace000439185951f7e021cafc8f88810f127c284818f27aa56147688e57051a227a000c18f0a12127c0008a79010e0264a808cfc8133063c24f8509010e087c19d85fb19f9021e391821513f20cea000c00100ef155403b852d0ec9020e04180fd020a4012041d04902163f72000c509093e063c7df85550c8e194400080b104ee08549ea8f531e620a6c78f40018002191c0c78509093e4f541438f531e623b1c1508fa88003191c03b8ec70ca2021c03b85630c8e003c284849f031e0f1c0cb84a70106125c07c808d1e0e3a7c7a98e73047200041d287991f161f441e985ad1f41021e0c785090aaa127c9ea852d0ec5020e03b84e71ea63ea47cb8e9f0d32042c191850909624e9c56240778a12127c0c793d48023063c2aa801080c7164c1e3840280c3003c01587ee807b003c03093e11d7600f401296f300c62f6c68e935f10722d1441d87a523e61fa454c406380c20094b798545001e4f8475d917100ed00f603093e1001e00942a296f30aaa018c26e833b010600f4043834906a6449a043c545010600f49af83fc810707145834077a0363472031c02500c23efc00793e1168501860078a96807b2d045eb943d1a390046284801080471b1435f930f02c9005e0799058802305a4b36400f81aa003c008802b0046288c512803d0046035400780110056005c2d48e3b186e38dc7f68102802f008c06a800f002200ac61b8023001e004401580d51b3e38dc00b8127117e2e7a01ec011001e0b7424983ae802f008c06a80168047003c008802b00d5005e00780110056358a008c01700221c9c00b80bd04de004200bc017002200f4bb680d500462f9c00b8011007a5bcc004800f2e7a008c06a82dd16a205740b9838706c206fc6d381431abe318c36b8067059e08c439e8a2f1d964184a688060807b02f406a802300c600f45f3406380221c542d58016807b003c16e801700220e1c1b0973d01aa008c4b0800916a2) (q (ReplayFast.packedGroup 6 0xe86046969083cf01343ff415b817a056a02ec1e500b904260f38108873f43c405e439b88be205a1ccc45f20a9021e0738086872f5404915439381be37121c7cf29071e3d3218ac17106290e466438b79069237821c7cfa716ed0e260268c0c870f01346e24383809a07521c0c04d06ef210c6f0437190860db60268ac886d701345bc43678a9e4a1207fc04d1a79020e0418ffd207a03fc89e405fa38a11f405280ed00be0d9a109c0c1052e084c3604367a8ca5cba02ec09b00ba00821b2ce471c9214f2084c5d502110d7e0fd8f6e86ab47cc41d87c91032570c25f866281c30384847434f809a12a41a1c1f11b910cf62b2844886630cc419dc33b158611ac11e433b88d2119c562433186620ce497c8f271b690ce619190f515890cc611e8db325f20c8a193c55d2ec10c66347831886470c8c6df846515850c8e2368461157d0c8637192bc86334e242308dae862f08f49c48db48623058c01042278ace1454b8e96f9044e3b4a182c8450a6e2f420f5c0bd03d50bfe08d812500690bee2d8922885f302d43b042f5816a030c15c87610a6e155c3ad90fc85e701345ba42f18e261c5c16cc14701fa1d9a12ec04d1a72000e6ef901f05b2376c6ef823d04ba000c6ee96b70df6055c386931b110a1eec98a92bd1b690b666ef89df181237749c2823d03fa000a112c2f105b10026112800885df3bec0044005800a002200cc01900110bae37e800885d3180400442e5aa4e0022110c221001108a6114800885c338ac00442df85ea0022101c20300110b765be800883ef07dc00442db9422002216cce7b0011081e103800885af260c00442c990220022160c82900110ae6aac8008856f1b2400442b3a23a0022157d5ff00110ab64fd800885471cd400442a1885e002214ed38300110a6e9788008853357ac004429791aa002214ad63100110a4e9558008832306440044291a48a00220c2c185001103f607e8008851f18ec004428d851e0022145c28b001107fe0ff800885130a2400440c5818a0022142c285001109f613e800884ff09fc004427184e2002205fc0bf001107d60fa8008850f0b84004427785b6002213ac649001109be14c800884d3193400441f983f2002212fc64300110806100800883c30a4400440d385b2002205dc0bb0011000e02680031bb902d632880088007013412f8dcb047a09746ef806914fe0c642028ddf166e376c604870d0a9227844ee84990abe37443a59327290a3cf4a6794bd030e060c3dc80d3110a02d43f988090f1e000c3f187ad0b0618640f0835e84bf01346e5823d04ba377c2af8ddd1b6a01a412f8ddb0e1a30243a59485299e52f46e080d1110a46e403a425f93be08e63778014844b1d443ad823883fb153428186ed0c7e07f495887610ea6089425940b9817200220fec1fd0dee3fd212ec25d009a08f46ef80691bba2cdc53f425d809a2b1412a804d047a09740e78b751bb630247f68dde84bb56ec11e40c38186002212ac04d1bb908f60268dd284731934112423383de1d02118c5510ecd08be2ed86b2844f136c27784ed1431042631380f6801b00340844019801a006205cc00d01710896006877884430034ba8421f801a15ca10ec00d1d0108660068d58842f00341d64213801a188a105c00d1c1108260068964840700345dd41fb801a1bc20fbc00d0c9d07ce0068be4833700340cd41ef801a4b3a0f5c00d29e1075e0068f6c83a300343aa41cd801a132a0e2c00d215903a600680e883870034b3041bf801a2bba0dec00d19f106d600692e4836300343b441ab801a2ba20d0c00d281d066600696b0832b0034a304191801a57d20c2c00d23d105de006887e82cb003464d415f801a25120adc00d2b1505360068604829700343ce4149801a21ea0a3c00d272d049e00692a8823b0034934410f801a4c7a085c00d25f5041600692c88207003421a40fd801a468a07bc00d0b490086006802081eb13bc26f93ca801f2a5c0078dd681df14543a040e39e7e4eec76440e19d4a42aa06ac0e101aa038c22f84631bed038e77e80e1a2ea0384230846515a103868ba8acd08da37a206ace11112611a46f54037806e5262065c7610183191c00440bd809a261204bc04d13b101c6149800880d71c441564069809a34e2030c5892b3900960128051809a34da012c55126dd005600687611dda154428685d6801b013400a800d004a3efc4c44025801a24fc00a400d801a005602689ea801b0054028800d144200944f3400d80a2003402689db121627bc41c883b23e60ea4b7a96b913c622ac068820280a3003442189770431007e1b0877f0e423dd2006c04d0e9e00344e5855700d215946c7400d93ae115c4f18549002a279c27c8069072e0034250801f0732006c4ed84670ada242c41d91f313124bbc4d787dd02e2236c0ec90c710c9006e2a89658802b013400d801500d2014423a806121b203ba030c01500d2014423a8b9301a23c840304051872e27ac4a5805113b6006c4f189cb13ae119c806890b107647cc03583a913dd01ae48583971296275c27b80690aca4f8c1b09355273626bc76b88da80c3276c4858f2511b5014600d801500d216742c7847f21b22e4c1048653259a046c092803daad600d2015c0390f89006e034839716250056026801b11b60134455801502ae0e5c0ae89d71366) (ReplayFast.packedGroup 6 0xf847ac40e38c5e36e464382450486038c7458f851cc20f8450f40e3881a104c7468e8f07c2391a04dc04d1ec63d541ab8f2f04e63a142098db880cb07e40188307061a14cc2918767050a3cbc08f81f900620c3429985230ece0a14797805d060e019429981f900620c1c18685230ece0a14797828d03c6030402e81f5008600a404d80e3045606ea071c4e309ca0cfc7978213009a138427184d707d20f8c3a08123071e06b453a8de7190a02dc775872b1d35026e29981f900620c1c18685230ece0a14797828d03c6128c07e80c103ea013402184e109ae176c2f083e907c6048c12681ad1dd6091464186972545015e02e81f903ea0134018830709c6139404d833f00ae3cbc1428f491ed2321c12282431f321ac4733405789c613940fc8031060e026c19f805d03ea010c0f1826b1ea2038c7b4828d00ae16ec56f40e383f200c4183809b03ea01341ab80e308063d6a071c4e309ca0cfc2ed920901c5026e0fc8031060e0a9c797829f051a026a153c05d03f207d40268031060e0a147a48f691eba0a9c5588f1a854f138426b8e5f1d720fa214fc05d03f207d401883070086078c135829f054e397c02bc4e109ae0fa41f1812300ae440c76f42a783c607e4018830703ea017414f804d054e397c20342a783f20174018830700c90a7e026829f023e01946a48c86853f09ac01a82138b76024a0ddc3571e1d024e1ab8f33054e3c3a02ec1f900620c1c144827d05160174797404f9bc2321c1a28d7e806307e40fa809300620c240dd804f1cca019479741bb806206ec13e83fa837707e4049803106123cbc032828b00b904c6142810186ae3cba032c3571e650176032805d06ae3d5a02ec05d01370d5c7ae405d8b62104c2148cd6806307e4049830900ba00c4797809b03c6014c1ab80e3853e3ab204dc1f901260c240188f2f1c8a0192018c05d1c8a024c2e5804f1d0a39dc01882851d2500c6745803103f2128c27084d70b6207d404d83e31d1a04242068e9707461ff4319409b809a0f84747869d048a320c249848f03b639e202ec1f91c8a14d4299853109ca148c8ed805d009e3a1473b83650486067402681f5164901760fc809306123cbc722805d00cb0d5c741405d83f23cbc0ff81f5009a024c18484e523b6135c27083e507d2172c0f184a509c60a34109806501c6026c02e820b16ca040408fc3571ea90406121838f19061bbc11640e383f23cbc14681f50a66148c3b28e71009a138427184e509ae0a7c17d8eb080cb07d402681e3094a13842728185023e04c403285db0d66393c76f86ef05f5024e07180931e9e07e40fa804d1d9a13940808e6f23b63dc4121819d164904060718093056e013c7978f4f03c6014c0dd40e385120ada049c2b70126038c1a74093856e013c797803f03f2078c29985230126013414681f50ece0a7c0808eb6845b2b241698c8682031294029805d1cc208b478b4093856e013c797803f03f2078c2998523009a0a340fa841d0ece12a4049810100a63162080c4a51c9a2b240808ea100ba3b14116c22d190d024e25284e109ae0ff41f281310125013e014804e883b0adc1a7c5330a460a343b3834e87fb01e40c2434f809a127c6e742b7809a127c15b834f1b9e148c2998762869f391473b84a91d15048e29a8531094a01e409180ad004107e651f81f907ed0ade76681c11d35084e35a85f30c5907e602694cb0a66148c15b81f904261d94b8e42b7a996586c109c5330a461d9c69e41bb853e3afa014c1bb147e14c42918029086602d424f84a303765b641fe82130906101424f8ee51de60d3c76141bb87fa14c4291802908660a2c14280b5009a084c15b81f507ee127c25284e509ae05c40dd83e11ea23dcc203cf9f0807091464343fd8426121c026848303b50fee76481c11cfd0fde7228e9c805310140f184a509ca08841fb807d23b601341398f2f05120a34299849f094a138427184e50a46135cae2830d060e07d43b383fb00523d0473082fb1ec500a62d8802887f73d247b48e6705f7090c643402985f6214c90183a300520d5c72e43f7809a084c24184870653077477a42138a62148c215828d085907ee86f90e70e564392081c3bd020507ae18395f881273b9476184a91de5016602c809281ab03547744111809a2f7c1948d3702222d2427f81fb017a05f40f58d3f29b21f248f988191076506448d8d311a7a197469941eb842607ac69e4111822234c419481fb01f202f45ef81db01b634f43fb8d3f0cba0dfc1ba80f3204d044610980bd022234d46948d3c82230ca469b84f703f611a410980f9016e2f7c0ed80db26ea04444758d208427084c69b8329908634f2109cd3b17be07ec1098d3f044f0dd4194421389fa084c69887f71a79084eb5f81fa805700ac9cd41fb87a201340fd8d37092a02f469e82870182084c36241fb809a0f445ef8369270a4d7c69f8b4903f634ec41c883b23e652bc0738d3319d234f20fdc4bd017a07ac38a94912cce4d0c2ba85fd03f6089a1f9c45b27a10f460268a9c86535bd441d95bd0a320ca21dfd39f26c6177433f811c842f25fc24f85052a820f1c38e82170332348a1ddc3a7257a131c86b86e707f603da1d7c543116108ce1cf823280c714c4031400581a60012175c27705d50ba613b82e8875b159486842e1891a0b821c5c38b00e1))) (q (ReplayFast.packedGroup 6 0x18c03a899323824e840578119073a3d7c43940759592210c562806302be2b1c09788af014e2afc1e0847714be02242858acb157a463c0488a750bda13e4386855f06ea0ea43349415034e0b3c437885b110a1a9439684090dae01d43a3823082bf029c55f818f0e325de42919658814f029c59b8ac8814f297c5658fd1158d018e2a88acb00c61bbc56396590e1a297c0538abe80c7210c562850b159622a400a91b7158e01743868fbf14be055455580892d32029c55f847707825934031964507c6024490540a79b2e2b2a031c18f0a1611dc1e091bf293e5934b2283e3014e018c048860e82ab3344565412f80ba2b247df8a9c810f0dd4043405d80ba2b1a091c49f08e60fe4320867b02bd017652f805d1fda2b2a083cac300ba53fc52f4105877a03f207bc11100d2204c699854d26de2a7423291b717be34c4064c54b016e33fc6788157101a340a04fc30f0221024e365815b00021c12036c719024500fe0488264800f01340838007126604bc1764007820e43b404989330e2a14342b3804d020a25a404f85230a4e153c2a6925b26c2001c37286f3029604342c28ac90e8638942e08035007e03c406481f506f23f5c0ea94b7190e0e4c5bc806d1f61001e04f852726c2041487680f7025e566c16b80070d1504c66ee8c0d1afe36e41078ac8825f143438a8fe281ef041404f8527021a4d8204fc10501ee043408280f700e209bc04f93610eae09ea07bc50d0e2a03dc3a141278ace12f464a40f78c1a03dc87685cb012614342bc810512d224cc38082070b2a0824712844b238903de87680930b961b942868107009a04148de8579024e0c3409780f7038a159c098412f8b261d5c10483e1021200d401f81d5037e06e2093d0ed0126381c0938d1b0052026a093c715024714343a14105820a143438a85d121da024c49990fb0c3a1b840e641058246143409391bd0e2a174402681070126159c3a18165025e0414098d50124720752097c50d0e2a1d0c499936124de28ca093c9330a4e263c9b041238a1a43b40498e070bba336a083c11f009a041a08fc54d2619043604d838a820f14344998937021a187408390ed0126047c09194e708fe15e429285270a520f249b086810cfe049c0b98379071616147108035007e02ec010817702a9048e7d781230a4e0c92091c10d181a047c1b0850d126e43b436b812f02460ac419b8b6c825f24cc179896b1b95048e08f83610e2a24549cd87c906e62064b57411f81260592086c50d21da024c38a874f0aa21d7c9cf86e10bba02e2083c50d126e24cc083861d24fa04ec86c410792d243b404989330e2a14342b38491280e4b342bc81d3026a049409785230a4a149c294925b26c245044a480610e0e1d0c7138283021202b4011858503fe082c1bc410190321112071cc0905e6369c6e5409b8c4e186c0384093817a244c040c04d13d1019641d83ae80bb01345224057a70a297a029c04d1b7100c656482d11bb900a624f8029286217340f185310946139429184d70062014c1ed83d3009a015c38386ff061a17dc3da92eb03ee0bbc19440578052127ca1885330571014e0188029008e127ca1881e30a62129427084e309ca135c02983eb00ae013405a8f2b04e6088405f8f2f010201f4b0d8f610dde08741c7811e80af135c0188029093e173425184e300ad014e018849f0052173425184e309ae014c02bc7430dfd014e24f8029286210842998c50806301740328057006214cc2918767009a127c014943103c614c425283d50862014c1448221032601f404986c51bb9024e29985230ece138c26b874107220c6a02ec05709c6135c3a080310a66148c3b38f731ce23e7c7d582490e5632cc0fa8d6c806300c402e81f51cc5017624f8029076e00c4903830707ed015e0328031093e00a4a1881e30a66128c25284d707b607ac181966b00ba16ec026921b03ea015c0fb8f2f0bb617dc1c88ae280bb00a472989670a66148c3b384d7094a00c425180650606127c1ed81eb2cd60f4ca18853109c601340fa82ef01264f7c02e8f37145e2de2049c0291ca6259c02684d7094a00c425180650606127c1ed81eb2cd650c429183d30a620bbc0fa85330ece024c2f985d51bba1a7c1c88f36812707d4026849f28621acc1b3832880cb58b4018405784e60a14729404f9afe0d1c5bc403180ae0a14797811f09c2135c014849f2862015c21080310596019404983eb09c61d04299921b009a013c02681f501223ee2049c2851e5e127c014943103c6128c0fb85bb0bb6024a032c49f005250c402b827503c6128c0fb8533243601340188047094a138427184e5067e176c10a9207062601741d0817080bb08b470e4057893e00a4a1885332436013401885310a46015c87e843107aa39c474e81071591015e24f8029286214cc90d804d0062011c252842304e6030c7978ac906ae34f47ac8313021a05c45608e5c806300a401880571e6604c47a44057893e138426b882304fa04047ae40319ee618bc02685330a461d9c01480311e66015c0718e5280af3d3c27184d70e823d143958de0806309f46758f2e805300a40fc8031060e013402e806500ae026c79f8f331b72104c73f80e384e6040204dc02903f200c418381f500ca015c04d804d01c609cc7978c87009a09141218db906ae3d5c7ad8e5d081a) (q (ReplayFast.packedGroup 6 0x3aac6f1826d010f039c043838d1b2e14743e484cf0201044e02681d302262b1c0bd804d03a6064c136826b1816039c0ea8d7d25de0d5413287f70462376a0eac04d032609b460580e704d6074c0ea82650fee376c230866b04263c946e6801116ed084e27b9199285e20ec268945a83ab064c13680e706aa52ba0e9c04d1bc1064e0268113158e064c23f821318161584bbd8b7703a64bb413287c523aa00e43d987470dae4ac46f041d388fe153c1fc95bf25d6136c22880d1023650ec2168d170f89064e0268c0b0326013413581d51816084c27b93551afa403441d8ddb0752378c0898ac706d201341e0834d10da2ddc06881d30fb9084e02681d51816044c56389e51b9a064c6ed822f04d608c42a285711afa20ec10983a91bc508c60268113158e0dbc122422f809a044c563847b280e3732109c47b078202143908218810b1414042946a83ab013422c8c0b02262b1c4f283c10326376c0ea826b0a8a119c13291c125f203447928b770462144c04682d5009220ec41e83e50baa37348f991d5073a16fc27b92ef095a183c59d8d7c83430684090966483ab013422c8c0b02262b1ca038dcd0a920754b2c85250a9e450413285d901a22ddc27d821283ab013422c94071b9a142c60581931bb60f040898ac7010a4f4c1f285e9073a0eac13281a126de2ddc0be815d09f6262c439881f104a10448f988612876071c15492a48343142c1e0808507ca011c02083ab07624f4c2928551293e482c4a6822e832701340c9837704d5064e026897f02262b1c4f28193137a03447928b7705aa17fc2f981a0832701349c28de2822701344f281d504d6302c139811308b211b42348ddb04ca0b9c6f197851bc247cc0c9883b23323732089c04d04e6075407c81db0226099423790b6822701340ea8c0b04d6151406d8f8d04e615ac05b8b772a7e044c6ed82cd16c203c2139c04d03aa302c06d80f903b609ac13680f308c6145c814866b1bb61214132933d06aa0aac0e441d5809a0e046ed81d504da0b0c13a41d5809a0e046ed8c0b03aa180c13241d5809a03e4139878303a909d68db826484e709d4139826c84eb09d4676804d016e101407c8ddb08d6142c8918477078214947f5944b08a109ce1398275a7720992139c04d058633b46ed426d809a370a118c04d13ca08d41d79199158e08c4132426b809a3752132c04d1b6d0936678932e8493229c0784245809a27949f591f310760ebc9af925f1b6e2ddc118c0491b9906c602691e5139e04440d88dc4845f034c137422d8b8e194a0f4c04d06f506be27085311dce3ddc0d78f4283bb154414a4149809a0772027c04d009d04be0a4811081e30134116812f164a03c46408bb5045e07a41188c85107220ec8f987e9295e29d406896d1190e004404c8c5c846301345da8369009a03c4640823118fe466441d91f3025e2c9428a822d176a25040e496d1077e321a118c04d025e2c9411781e9063e3172117c04d045a04bc59280f1176a32042a2894125de0dbc92f91f318fe20ec2b88839190a0d7c64183af08da31ec0248a74845b01340788bb52d823202097c04d01e22ed4a7f8c8081e30134643801b009a210c641822d14ea31f4232822f0cce1dac0788c7b0906013417682d10d12453a078c405009a08bc63e8667045a04bc3478a750ed60bb4168868901be3ffc0789040845b05ec116422f809a08bc63d8c89190e15444b488432cb24c343178c8318fa1e5453a422f809a322402682df190d08b60268c8683d301346364161809a1e4a03bc04d00ed00760c581610371002e026874f03d2002c00e81e3017a279475e86ef26020c52110c04d271237042b684c501ce257441d421d8cfe1a040e14213a8761f143dd91d52aaa07fe20781c1095907960268378835f27dc2284171815e09ba07bc1af2d5a06a492540c58a2217dc91540c383160082009c0b501ee004c01180c3080a03148db8353009a07fa0b7c04d1425031683690e1225e03148bf40f785be03b6026837e818b254c41940bf809a03da009c0b50ec202d401180c5042605bc0098221009a030c8db81db2eb1004e05a8023018646dc10981e90026116405f804d13b202f40ab80ed02d60be436b86ef099a0842076c0c5016a05bc3b0401383d202d401180c3236e004c05fc7f702e1004e009804d0046030c0ed80bf13be03b40f291c1064507960f2886b2115084e8db82df02a202d401180c302e301340ed837f06b905be0b7817084131ae4bba42079a662f7c369965c837f1424ac081be83ff076c847406d8d7e09740369189230e1a548a941f9999a052c9f2406da3164554348869d22ad005603694d1002907de2a7857e83d75de40e9c5312281073685c869d2135071619c8323047906ee93f825c834f1a248c241938a0a0eec1d385f32dd105a624f968a82cb05a4188415f980e119c6004155849e08ba034c11100d104be6ad8a748193117c0644119861e01a2085c021015302a48f640098ec200243b140b98dae0aba00ac5510a1a09b400a86e10171029e1b097151ee9009e013879b133d01d6169805680c70bcc5b7845d16d9017630d810a80af0174561805715950176564807500ba2aac52f884302aa2b1202ec05d00c62a7203ac07515562cdc54e407594be2a2c56540638a16029c55f815f158e04bc45784f91592) (ReplayFast.packedGroup 6 0x50942a784830f46216c22092b31f2909161c481b104aa180c121d1b700a5029e05383ea845b01a42338b948417098412441ef8a824bf20d9c14d0d9e0f2a0d7c3190612117414141a183ca0de4105413d848606ca098c13d193e015a095c1ef045a06441c740b9a61a12448db850b007a0682015d1b700a60e441c480f9070600ac1c381b10782596429187dd026100ae07c8cff0192055c47c80570056076c0078469201a13dc41d870b23e60dac977851324d60ca2015c8f901fe00ac09580f105260dac05c8730825704ac01e8387059a0932095c60304a900ae2b08499000e0ec407d874b073600ac1c3836b132a11dcb8d825501e211ac54582d3065206bc0c787192ef1041e3a3921a80af0db402b812b0e420bdc19f810700ba5c944b4874f06c2170cb1c837708b20f441de814b054e0914268965c8257041c02b833f02560db20a2c5e92e31041e02b810703b60bdc17d814505020c0c1e8873b296a22ba140c14503b606f41b6414585f60cfc17b81db0ace040441c883b23e60a04390836d07a20ef4a5780d1071a05140a586f929a220720a2c51319760224bac83c1028a206c010428185f620e441d91f305ee4bbc181426383ea098a122c37105de58a48db82f884430cec18482f908da0c320eec22301f20bb462a41d380be0bba0bdc05f02f606c40e98387057e0e220e9c05f02f61c849fd93fd069e074c034417b80be05ec0ee805f02f6088419c82448443017c0bd87f70542025c122417b80be0e241b4822100a60d9c0bd422187121c9420282210f7a03fc1b9836b1222479c14080f08443152c00784fd044105ee0bd800e8543017c2b482bf0a8a13f4150831501ce50e4a5742a180be15a415f854509fa088415042bf8cfa361c1e085310fba05fa150c05f069e0e1c122c493050e0b2406c80688443570c41d883d0327205422d80e72d46198c4ae843882f705ec2b4817f00be1fdc2b380810e4a144c046819311f2151402f84fd0ade20f48ea966b02ae12b41ce82a082f7017c3fb838881b3030412286c080bf097412a817b047a077c10380d9061a150c02f8151107220ec8f98221189e1c8415f422182f608f406c830d04aa150c0ef825d040e017c0a88839107647cc27e82f306c24fac0e4806f01a2004443a8221013201a202fc2f304ba1d3c97f851500be21d2103c19726be05fc1b093e3020105ee0bd82548257079402ec9692e4a170c627805d2841038e07186fb00d1017e12e8007047a13dc02f822081b3097416f825480bf0fdc12e83bf04a9016e0438388807b036401e820700be0dc4143826f02523dac474805a80e301c4095802280bf03e4103803d01b211f41b383b300be008a1d9c50b0782512c3c64207840e597c01e80d908fa0d9c1e0850b2c9a463c7a3804104dd081e103897f2e5e311a103c47d280e00f406c802308fa0d9cb26804107820eca01ec20706ce4a142a694310a4a036423e83c10a164ecc6c383e30d6e00f2103c367250a1534a18852527662564b26404d809a081a0afc04d02bd0fe60268f8e86fb01341be4343809a0d0a03ac04d00e9029e02680a68263013409840e3809a038a102c04d0409018e0268062806301340184107809a041a1c7c04d071d031e02680c68007013400143f7809a277a18bc04d062d0cee026833a8633013418c41c5809a0712198c04d06610fae0268e7c803f013400f43e1809a35e21e4c04d181d05fe026817e87770134b4f43b7809a324a1d8c04d1f6d0eae0268fb8874f01344e4405b809a016a1d1c04d1be90e860268d98872701346f84391809a21da1c6c04d1bdd0e2e0268df2870301346c84325809a0c921bfc04d1ee90dee0268a0086f301344e24377809a19ba1b9c04d13810d96026926286bf013478e435d809a4df21a9c04d13a10d4602689cc83b701340ed434f809a273a1a6c04d19010cfe02688a88673013448442ed809a0bb20ecc04d03b10cde0268d80865301346bf4323809a26b218dc04d1b750c560268dae862701346984311809a3002187c04d1ae50c360268db4861301346d94303809a2aaa17dc04d15850be60268abc85ef013452f42ef809a2b12173c04d1b790b5e0268d32857301346e042b7809a371a157c04d16dd0aae0268c02854f013455f429f809a35d2141c04d1b7d09d60268dc884e701345b6426d809a2dca135c04d16b509960268b7a84bf0134690425b809a2d2210fc04d13d907b60268c0683bf013460441cd809a2fc20cec04d17bd06360268b0c82b3013469f4151809a376a09fc04d1bb1036606c86af0f21036612f80d881f701346f240d988fa501c1b38c5280af013402b40d7831a087a021c801022100be02690a7169200bc82f81731fde34dc5ef84ff0a8a04fc79280d9015e034407d8067153a034c09e402f809a010c83d89871692077c111802f1fc206740ac8d351f763fbc69b8bdf1e4a023c54e80d70f9e07b2021c04d0086055c0348b491f860674a658fbb2176095c12d81cc8087013405e905f02e63c2c76e80431fde00840a8909f169234dc5ef835126bd091639c80ca8463149429b8764834306848e2422f83ea1c1210ec74f25f2087490d42138ee61dc4260950683ab153c98641d38cf219d40e180ca8327012417b41138a8a21c441884c309a24da42b64101809a302c02681930226)))) (q (q (ReplayFast.packedGroup 6 0x51a01dc03b05161d8201dc10122b2450a017d4311f7e011c2e682c50162141403d81e3286205943a28fbf008e173416280b100464764275802f00761d9c14581310146317a01dd015245a04040f187530ea2053440e402fa862008c8ec81e302ca3efc02385cd058a02c465d8289017656bc05081bf23f21d4c3a8837d07d605341339619071a409a011c03b005e008c2e69431058a3efc04880b0804700bc1ed803b00b21d142e482c5241e023404883d501e2018c01180c1280e088402a90e280c74b6c0808fbf01e2024caad9407013e046411085ed2305008e04682291f7e02f403e806300e2459c24f84eb037e062c085802280e302340ed40638122023442182ec80b300bc1ed8761051e09a40608a35096e1424046809107aa06b407880cf23ee040411081fb00ab45cc11f9182805f00ecb3e802f00b20f6c02a80f100ea01c4031812904fe425a031c059005e01d402a806307b609bc143813500be1d8407886ed0202031cafd407580aa018c0178059007608a408882ec80ab00bc01d8059011e08a413b855507aa020c03f83cd07b2094402b806300ea008c64a812712b204cc29b825d08a24ad48fd80551d6501d62aa8083093e02f405580810e8a0294010827b0d160c040a98753014e0e0c0d08075215102963738057014a4f9c228811900aa501c08440818aaa127c9ca92bf1dba0c02031c03b2cfa3184017ca350a0a00bc37d8ef906be0f341ea849f007609a416280c1051e01641ed839f136a033c08080630322576c86a81030666082c04080d5070642d4857872b21410356105808f026a16cc078408180ea017c09a91e301f501d61c1857b0441018e37d814e805f0f341ea803b04d20b1451a83db00c61bb4a03802f075645cc8bb80690d42429c8a18135029100bea0380bd0a0a03040c8802f011e08640638074805f501c041802f150d018e2828269051e019c06780630756020402b92bf02ae096c0cf91cd062502061348505051e033c95f81570182023c02f80f10202096c318930d00a1018e1348505051e033c05e819100c6023c10c80c7261a01d68b98075045a02040344063817a0644060808321aa11340bb405980761734014943107aa141408f828f05160304146828500c6016414c802f070647da017c149005d033e37682328107158c295852d0a5e15943ef80d480f3360ca05405980ae0a3414581e306be07d402c95e10256020a031c11f050a0a34060828b051e50c4282803b0b9a0b141ea81e307b6023c03c8e2d0532502c183810f0466017c078942b020217b40a8812102c2033c080834900c50586898835722c90546a1591e3035e42ba08fc11f04ae050a08fc11f011e050e7168760823f0f54a1883db280e1b141108109829242da07fc06f05e60d1c0a840fba85606ba05cc0430201022618b8461010311741844075845a354202ac46508d60c52020c5550aae0104b3e40538e2a04440979491199e25f40f1823701e100c60768b20805701540078389005603eca1e836b00a60ca40c780310e320dd403a970b107647cc1d48f392d7209740b080d1075901d602a800f071200ac07d943d06d6014c194818f00621c6426084f71b2e022447c405380aa003c1c4802b01f650f41b5805300ae00c450d81610cd20b54303825c80a701541c4800f0a8a00ac07d87030bea0dd4b7a9785070e014c41d87cd25f2223432d821280b70b0c02b4055817200ac02a825500b60e1a02ac79108ee01d405c80310a1a00ac0408a2b021249348dd85250a6214e41ff81d70d0a5de42fb922b00aa16dc0f980fe821300ac05c9047145611dc03a805304aa03ec08485b724f647dc090805708360e22084c0d1017201d44a68477078209542b18031005603ec30685f7021203c41c283290286448c8fb852311f22bac0c7838906d60dd408f414380ea014c05c8255005603ec1c4841b05fe015a03ac389005602e412a80fb00ea0e1c333808680eb120c01581f702860e0c05c82550062143407d971b25f24704078865b1fe601d450d83290e32063c9e082ed005228b20a1c483005607dc018850d02860e1c97c91c102360484ac489391325050e05c82550056016e07d866700b502e64ca8031805603ec080870d0172003c018825d007a0e1c6cb8388806300ac07d868f028600c402b80b9001e05ec1c391b700a611ac05b850b1b1905ee4dd8242828700ac05c800f020203ec1c4870d03ce21741b540b9805603ec080870d0a8a0e24ade883b017247cc1ba83a92f0a197c12e8057050e453205cd28d23e600ac07d838906c21dcc0e4865b02c2034406d83d700ad0226aa08386805703fc0158389001e0224a7f836a811302e4194872100560e2400780810112050c0808839107647cc3f48f95295e015c1c380d10432109a0a1c0b90652063c390802b0712003c18f88f9233220ec8f987e91f2a52bc02b838701a207aa05cc02b0712003c040836f25de4d7c92f91f306d623e441d816b107256140808053025e0ebc12a404f82f60402015c02b00ae07540298007020200ac02b838903ce0dac05c804e823f4e6c3e291d50286594c4c540b9823e54d405c80dd070d013e01580570922001c080808100be05ec14387bd137e0dac027838911f2369c1b082c903a100ae1c48245049209540158cec84930b0c232866b00a6) (q (ReplayFast.packedGroup 6 0x1240028545141200649af925f00ae4bbc8f9883b075e20e42b8970b04e60c5415883a70202116407d84f50782127c042871509e60f1406140058092008c006836f031200ec34780970612083cb148057050600141a6839307161e84080802b273e1c7c87c867f0d02047433b9089024a4502002c023001a06241b78049061258a4141820f00ae00140bf93ef02010016011800d03120dbc02483092c520a0c107805700560094289808b1f7e0014b32404b880a024402583430a9213e402a84af0956055c1ce91db01ea0fe202ac6d727b600aa025d58502d60142024c0410075003601d800d00830b7c015400d83da151401d856700461a3c006805703b60e8c02080f105da0b1c83e8ed918e60402020c1ed0d1e00341d18311075e211c3d4805720e2019c1d081db107a202c0af803b00920404288860d276e0e7420c862f071255940208ff08093003401181ed0d1e0e8c18883af108e1ea402b9071093a0e340ce83c103da088c02580670742076c18883af1082218441f92d1107a4754024818d276a0bf40ab8c0510ae0e5401381f500ae3f9483a918d08021cac7f440498346522c0ab8c0524260e22006c1ed0622057c01d8023001a06340ec802b0a8a012407882c7266604040ae8b97180901263a783af107e4b440ce880f107a202c41d88150a8a034c0fa808f00920aac1f892dd053a03440988279262e30148e5948b0dae5e74080404981a6088c9f7942b08f603ac0808115212a41dca4587ab015e1a741d28418803b14541df400d83da0c441d7884110c220fc407883d101620ec40a930502be151401d80230a26023400e82ab0cd6258c96e843f0772134425f802102020b1c07880d3001a0fa42f486ab0e5a0aa415286d7065608940ce400d873a471c1f980af0c5e0e24006826e804319ac18881ed075e20ec40a8963097e0ee441e91d51016057c2a280210bd20fb41ce91c707e618bc1c48b970ec2301436b81c107b9008638a83af1082218435582cf153e03c200ec08d004650ac16a847b0bd2007408093ef018a03c410d95ce803b144c18883af107e203c2a2833909fa1c3c163872d01e21b5c0ce8167003a50a406b80208077008c01d81ed0792440444592b900920ebc188404983da440444592b925c6063411a8057067210140249199068500ee011803b19a210141b7813f043e151492f8a0926be0d0c02b804904c900ee668813f06364bbc94e83ae8047008c19b805507c200ec0e6830f0752019202ac02300b201540e64059a36e015c015830f0586006c14f40238056008c2a882df061e4c3400d805705860a7a011c02b07c215140e68019053e0f0401d830f075e119c41e88411016218402c8057040e11ec1358513011a0b541f285e9073a003401180d107ae450432d83ef0d561a8c20b82cb0c5e05c2011c02b039a0f8401d830f00b2015c103826b08ce21b41b093e30045016606d86de80770f840e68019053e00ac15991c100ae0344236803a8047008c080405581f20cdc1ba8055091611fc187829f2c52039c269916e80ab00ac19b90d902020e041b2885c808f17a416a817e807721b41ba8009066d008e00c829f004600be2f482d48047006414f802304bd0066230866b0031008e41c883b075247cc97783371f7e13f42a282b30776119c01780f100460b3c32d889a805f00142ec40239d7a04047df868f042200bc1bf8022805f1d3cb1c402389f25c2c92f883b23e6072406880db01ce015c1eb829e8033039c089400986c2313c390837e800750c400180231c5a17340f180088007008c2e6943103c6000c90380098bf60062001c1f528621414078802307a600bc02385cd058a078c0048ad30ec619dc06581551c1e1d3c001949f035e45448b9822b2219008e017800d2862141402385cd058a078c011803b003201543b08763018214b43a7805903ea000c08080f10bda45dc09e915280b350c42828029240e099c03c924a80ab1734a1881e30032011c1628505007600bc00680231c5a1bec13382150bc617841d593fb00aa0304aeb825c80ab4fec036403b8dda0bc43a0402fa86217340f181ab0516050c0069431008e173416280290046034c13b8259049607d413e82890516078c017403582de0972017c5050a761d94ab28231003214b401793d5075607a478c916c805f141491583c309e2179c1048689015a49ec0bb814903d20382006d431008e173416280231f7e02c4006802f01a60152017c023008e00a4a1885cd058a0034017940b0dce4b6c7df80b10a0a078c0dc8fc109d6062c010803b006a061402ac0bf07f100ee05482710e9e056c0a682670bc201b2017c28d051600bc83481c1200100bea0586e703c603f42828fbf01620a3c0a6875b01820a2cb3581b904ce0cd42f081e9076e09748be869723010036a188fbf008e173416280b10052078c3a2802f001a0b2c02a803b0ecd01560d4852d0ea606cc02a403b801a0b2c01781a90e8a50c47df80470b9a0b1405885050052078c01d83d32d5a00643b1852d249500eea1881e30b9a00ec060828d001a0b2c01781a902c6011c014802300b2015c0e9814101d206bc7cb8505072e006202cc0f903b500eea188fbf017d003601781a928621d1402385cd058a14140f1803b001a1d8a01dc745008e173416281e300760bc4077405581ee) (ReplayFast.packedGroup 6 0x1438c8023005610dc024813f05be1d3c18480890129008e0028023005600ee3478043009d008e015803f0046000401d40238056010c080803f0e1a124c14380230a8a19cc21b845b0c22147c15482b50576453c8898ff921e5008e1708022807f00040218101027e0f242a284fd2e1620ec41e819305c20c6a01dc04903d90006015804b020200ec21b8551000203c402d8969007e18bc335845d059e17b4353885b102a4b74986838c80b7210c00080f10aa2012c080803b086e097401a845d059e17b4355807310be0e34073880f07921c340db936f0319000601d8001007e0166421825c807f154414a896903a618bc1ac81de800315440258437000a1a3c02c874f2e4a25a493a85c3051e0dec4a4868724de1784000870503ea00fc19240018002501c7f78383026e04ec133405980b200ec02d803b000a2bb413280dd079101661fa803a8097012c2488058802b005459b80bc80b34364015404b800e015c02c82c3007746dc01d830d005615440258311064a00ce3a780052e4a1b5c00f80070202143c00881e728ee084402b845909f20b44019404b8636008e0248310800b008c03584370aba001402583670f7a015c06f8063000e26fc247810101e60e641878311056206242e9870f0f42126427c87c701e2201c04894aa80c7008c0358437000a012c3de805706ce03cc031848f00d9018e011806b086e001402587bd01e607a402b836700de0dbc038831b0ce6018c15e407181be117c247904e80df008c035800500961ef402b80df06ce0c3c19b854b07e219cc03183272d7101b60f480df039a0c441b18854809701c403c804b00de03c40368005050e0ce4080807502220ba406c802a80f301b4249800480db01ac21b838d00d901be02581cd00de15140028071020213f42b7883f101e4e8c36b80cb071101d602581cd00de15140358363079242f403c407180a60012037c04b03d9014e021802a80970014035802301ce01bc02b828700e206241b781cb0f9a223403a8079027e014c08087a10096196c0788287092655ba025c071000a01bc02b8287004601d4035836f01ce06240e587cd111a01e409f805302021e8407887c910321f148ea85130096237c18483b907e2111203cc6732a9901d61b7806b01ce06240e58005050e008cb9f925f06aa012408081f1011a014c5c8831a80e300140378057050e01ac01183e10a8a012419b8053020220e441d883d03260c3c3fb802a80df01ac073843701f201b60ed9682800b01ac21b800503a6017c03780df00da08f40e2817503bd01b6002806f04ba001c080802300d6074c06f806d0ba61e843e287c901e2202c40c8071236e0c32038c09103a60974003850f0a9602dc064835919fe0904034862f02ae25a4151406d800a077a035c06d000a01ac01182b908ee144ca3b802a80db0014035806f00be074c12e823d03be076c06d818906de40bc92f973f10da21d408082210662255c19083b480d700ec035806d05060a7c15b82ab223213f405c802a80db008c5b0807103d201b41f083370a8a0dd401580430202089cade805710760a1c09692950cbe355479c406d96c203c43d0820d06de01b4080407180462d8407885650a26073410681ed03d20f241b1806d02020d14038873305a901c60ed90831dc657ca036cb61078211e43038b4f2eee076c75c908280d700ec03588450a4a01b419c8195005501b60118b6101e221142008531137a0344182810112fe144c3d0832307c25cfc0bc93c10e36066416a8d1480d700ec0118283053e0d3c155812f25de5af408040638e8e0a5c015405984ba00ee421802a80470014011803b000e143412e835d0aa200aa024c673010d00ee01180050056009602181d305e6077c171823c804704040158023004a05fc02b80db007609ac79283e0807704040bf805701b60624977973f0f8e09b4968803a804b008c0158101000a07340ef81ed031a03049898748804700ac08080050aa2008c0e681df031a030414a87611e5a0f22011c02b0aa20404002802300de09ac14b829502fa1d1c1db836523520cda011c02b02020014977836f0f8e4b5c62580f10046030414b82dd0ec21d441758373045d008e12e80ff01c65c92002c023000a012402c802b020215a402e81cf03ce009454a83c905820c74078405d8aa20c9202cc023000a079402b805906de2cfc015806300ba0b7c1d3405980b200ac031c55100c5016619c805880cb0514078405980ba00aa024c049000a01647d7805680b3008c002800703d2012402c83630d1e2cfc977843b06361f242a7848310321e9c4308441056e5c6c8e080f11dc208340ee4059800e0f24880888910321e9c43080590622153c241897300ae1104155971b2382091c07840599f5e001c1e4805700d60aac00d802a80930014003805900460194602818d0792126427d81810abe1c44880888725ae201c43183b901e222148ea898b073a152428680490c1a341402b406580460014003806519a20992032c00706c64e6c3e6888d2202056410f82390055016601580050a9a0164031c68f261a5964079838d02de1a2482c40598a9a5c9419286fb017d01260ae84fb0302221444391d525a21ecc25681a51f921b5c1ce93ed01e100ee0d1948b02ae09d49098050801b034c1314005804600ec2b3800d06de))) (q (ReplayFast.packedGroup 6 0xe0038009002e04fc002800b000600440154003800e002402880070006015c0048005002e04fc3908097001a01dc01593fd047a2cfc00a4003800a002c0c7930b000e002402880070012005c09f8097001a000c23d85310946138422784512ad6052c092811b04020782001c0070012005c09f80050e42003400193fd001d000e00380090016001400d818f001a159400782b3003a004c092812102360b9400181f511060f9a009c18f0025007623d800c8037001c0048017027e025c005800d0a2a0efc00740178012001c028801700a61dac12e802b002e0dd400480070dde006c02b8b3f0f2e041c184401b802e001400586ef05b60c7c00682b30bb1005e1ba876b001a001c080870d002e09741d494150f0221bc445805724ce011cb5c81c701a2130c39686d7005619dc8a040178056040400b87af00ad005e79e886f01820014003800d0016063c0048101002e1c3400d93130e59006e005802f0019005e04b84f9042e09d2004c00d00121dac1ba802b002e040441c82271076015c1d48f3904ba196c06082870199005e004802b0ed60014005818f001a1c64021825d075220ecaa09199075e07c2004c02b0012002c0068005002e040400d8057003a03440ac8fbf013100763bb88388037005c59c8100802f00242a2800b000e0014021825d002e015c0ed80db08da46b47c6903a802f0024005800d0566005c7df8158802f0014005818f001a10f404685d9008a2fe2004c00b001a0014004970700390026006800900ae00140058011031e040441c883b23e652bc06880138782109c21e851308f600da004c0050016001c07c80db03b606f40808839107647cc00481c88017001c005810102fe015c59c8007001604040bf805704da0144009813f001e00143908007012e00349fe823d0476005610e83088027002c08080071fda09b2005c02b000e002c009813f06ea09b40be81c70f9a223493f80248027002c1f5935f270a0992005c007001a002c0078007012e00149cf867f0d02066c082805080171c94006800500564f8c9cf800b06c219fc340935f0336041412d400d805600040038283001a4e1415b400d8002003415780070506001400882e7233220ec8f994af071a001c0008283000a0034157801105ce466441d91f3107a0da40e381870f760b5c75e81010306210443084f70932063c2a2835106a6158401d805f00263b540f78857005a16d402a86d9035e0c5420584130fea1d3405985eb0cca1a8a009c15708790036000800705063c94a1e838d040e0ada003c001000e007c006802b00360aac15b884b055d00360028013020200540158b37001900560008005002a0b5a009c007003e1a3c000801300420aac01a81e7002d0086009802b0e4a001c00f868f07d600840068fbf0046084427684990a9211c401383c90636079c59f8056804f157c3a5927f110a2224404886107de113c22c847f25c2015a006c02b000e0564006819c804700140c780230a1e4f02011c00701da0fac7bf40138e4a00140c7801f0d1e001c07683eb0d1228ac010801309c63dec1a085d52416093c129809b0d09004e00f80070d1e1a240109047145600ac2a887250a1e00140c783eb078e1a142cf82d9002602fca0040138d1e411c2a88689031e143c1e38a2b0d0a167c16c856323ba4924076801301e200c491f82cf09da44ac8a3915f05da04e473a893a8027158c2a88689031e143c1e3868523ba4924576899703ea004c04e82ac803f00ac02c80078002007c0118007003e001401e83f700be0e0c034802b12d20d2c3408104800f007c0028721000e063c2878027007a0fdc015874f2e4a25a4a3b877d04d20a3c340833d038605a2013c01f0002008e0d882b8803f007c01540218bda019200fc01b00ba1a3c00080330555005e1c68016801b001401e825d003e015c16896f50f02216c3868101001a43649a184592a31007e23f90d902021c340f3885d04b50066aaa802b015e0a6a00acb370055003605e800503fa0054102817305da41a2000c00d003200040ed4019801a30c402b400d80560084011805f007e118400c8027062219ac1d7883f101e20f4405843f07e210dc006894900c2001402587210a8a1d3c0208511271e007c026404180be151419c8101166206340db80f1033a023c069829103ea07e414e40218046017c01f84610032009c188866b00020ebc41d881527f20ee441e91d510160fc4006800500961c842b3833903b2063c04685130fba435401093530a4600a41088101005610541ce83e907ca16ec09d810c804f0104025400d801a008c02f803f08c219ac024400d807e0014025802300be0064390856708c2151433580010aba0c441f8843f17320ebc01580e5107620f441f874f273e205448291d5101e1e1408093f90a360ee40138eef21661f74a11818d213a06740db832f2bb60cb407883cf07be0032013d39f0202017c00281d9032e00443ee808d04223e4c73580291e060e5409d8027059e3d2a025c03f0046017c00c84610cd610dc34483c900920c44616843f0c220aa40d38b871a3d01262439184807f008c02f8001005600fc09f83f505ea0c2201fc001005600fc080802300be00140f6807701ce05fc0e480110f8a1f2404685130422475440c854909f258bc184966b00aa4d5a01fc00103da) (q (ReplayFast.packedGroup 3 0x48c0dd40058016001401583bd000e000c0f68009031a4b8c41e87bb06720004155831121ae484c0b6820302ae1c8c98a821900ad002e0158007000607b4004818d25c620f48ea86d70df61ecc60240098056001c0018009180a07b48cc883d23aa0014005872109ee063c2a2800105561594289800d0022003ca50966b13aa076a008d3db05660c2c0ed926a801f019c002800100060aac00381ed00123014005872123324ff40ef88470f52057c046805707460e8408b400d941e07d40148a188017002c080802b000e000c0048c0503da466441d928d07920ce40da81ba8017001c00181ed263a0f22004cfbf0055) (ReplayFast.packedGroup 2 0x1819d000e000c0f685450ab60004155800903b2063497184ff107a1eec8ea800b000a30144c59555073a006418883a10072104c0ff942b08f60d6c85895e721150016001800b0056001c0f68009031a4b8c41d928d00020aac2b28339000a02d49ed93950792)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40291 : (runProg 6 (evenMask 217) (s40291,get4 s40291 0) p40291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h78 h79 h87 h92 h93 h100 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u32 := (R u30 (R u29 (R u14 Z1522 14) 29) 30)
  have u26 := (R u30 (R u29 (R u14 Z1525 14) 29) 30)
  have u22 := (R u30 (R u29 (R u14 Z1527 14) 29) 30)
  have u62 := (R u30 (R u29 (R u14 Z1529 14) 29) 30)
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R (R Z6981 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z927,Z4648,Z927,Z927⟩,⟨(R u109 Z1931 109),(R (R Z5269 u32 32) u79 79),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2667,(R Z5835 u62 62),Z2667,Z2667⟩⟩,⟨⟨Z178,Z3880,(R (R Z7310 u16 16) u92 92),Z178⟩,⟨Z1125,Z4796,Z1125,Z1125⟩,⟨Z2085,(R Z5377 u32 32),Z2085,Z2085⟩,⟨Z2830,Z6056,Z2830,Z2830⟩⟩,⟨⟨Z359,(R (R Z4202 u26 26) u79 79),Z7517,Z359⟩,⟨Z1304,Z4902,Z1304,Z1304⟩,⟨(R u43 Z2252 43),(R Z5493 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2994,Z6332,Z2994,Z2994⟩⟩,⟨⟨(R u43 Z522 43),(R Z4422 u26 26),(R (R Z7816 u64 64) u128 128),(R u43 Z522 43)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z5033,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R Z2486 u128 128),(R Z5671 u32 32),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3261 u128 128),(R (R Z6628 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R Z7056 u16 16),(R u65 Z34 65)⟩,⟨(R Z988 u87 87),Z4700,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1981,(R Z5294 u79 79),Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z5855 u62 62),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3998 u26 26),(R (R Z7356 u16 16) u92 92),(R u65 Z227 65)⟩,⟨(R u23 Z1152 23),(R Z4833 u26 26),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5406 u62 62),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,Z6102,Z2859,Z2859⟩⟩,⟨⟨Z384,(R Z4243 u79 79),(R (R Z7587 u64 64) u128 128),Z384⟩,⟨Z1381,(R Z4939 u26 26),Z1381,Z1381⟩,⟨(R u109 Z2313 109),(R (R Z5588 u26 26) u32 32),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3044 107),Z6404,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4462 u26 26) u62 62),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1749,Z5050,Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z5701,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3375,(R (R Z6688 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,Z7115,(R u65 Z68 65)⟩,⟨Z1005,(R Z4738 u26 26),Z1005,Z1005⟩,⟨Z2020,(R (R Z5310 u62 62) u79 79),Z2020,Z2020⟩,⟨Z2772,(R Z5871 u62 62),Z2772,Z2772⟩⟩,⟨⟨Z285,(R Z4042 u62 62),Z7399,Z285⟩,⟨(R u23 Z1168 23),(R Z4862 u32 32),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2213 43),(R (R Z5437 u22 22) u26 26),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u128 128),(R (R Z6168 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z402,(R Z4274 u32 32),(R Z7648 u92 92),Z402⟩,⟨(R Z1411 u92 92),(R Z4963 u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2330 45),(R Z5625 u26 26),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3102 u92 92),Z6468,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z4500,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u107 (R u100 Z1815 100) 107),(R Z5205 u79 79),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,⟨(R u113 Z2552 113),(R Z5770 u32 32),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,(R Z6796 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7203,(R u65 Z128 65)⟩,⟨(R Z1037 u92 92),(R Z4776 u79 79),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2057,(R Z5346 u26 26),Z2057,Z2057⟩,⟨Z2792,Z6002,Z2792,Z2792⟩⟩,⟨⟨(R u23 Z314 23),Z4098,(R (R Z7467 u64 64) u128 128),(R u23 Z314 23)⟩,⟨Z1243,Z4886,Z1243,Z1243⟩,⟨(R u107 Z2232 107),(R (R Z5466 u22 22) u32 32),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2973,(R (R Z6256 u16 16) u92 92),Z2973,Z2973⟩⟩,⟨⟨Z488,(R (R Z4331 u22 22) u32 32),Z7708,Z488⟩,⟨Z1572,Z4996,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5644 u26 26),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z6530 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4575 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1882 100),(R (R Z5239 u26 26) u79 79),(R u100 Z1882 100),(R u100 Z1882 100)⟩,⟨(R u113 Z2614 113),(R (R Z5786 u32 32) u62 62),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3547,Z6911,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R (R (R Z7000 u64 64) u92 92) u128 128),(R u65 Z21 65)⟩,⟨Z934,(R Z4668 u62 62),Z934,Z934⟩,⟨Z1946,(R (R Z5273 u32 32) u79 79),Z1946,Z1946⟩,⟨Z2672,Z5839,Z2672,Z2672⟩⟩,⟨⟨(R u100 Z182 100),Z3884,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u100 Z182 100)⟩,⟨Z1133,(R Z4801 u22 22),Z1133,Z1133⟩,⟨Z2089,(R Z5381 u32 32),Z2089,Z2089⟩,⟨(R Z2837 u87 87),Z6072,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z366,(R (R Z4214 u32 32) u79 79),Z7543,Z366⟩,⟨Z1342,(R (R Z4924 u26 26) u79 79),Z1342,Z1342⟩,⟨(R u107 Z2272 107),(R (R Z5497 u22 22) u62 62),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2998,Z6352,Z2998,Z2998⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4432 u26 26) u32 32),(R (R Z7847 u64 64) u128 128),(R u43 Z531 43)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5037,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2506 113),(R Z5685 u62 62),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,Z6640,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R Z7062 u16 16),(R u1 Z39 1)⟩,⟨Z993,Z4708,Z993,Z993⟩,⟨Z1989,(R Z5298 u79 79),Z1989,Z1989⟩,⟨(R u113 Z2725 113),Z5859,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4010 u32 32),(R Z7371 u16 16),(R u65 Z237 65)⟩,⟨(R u23 Z1156 23),(R Z4837 u26 26),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2175,(R Z5410 u62 62),Z2175,Z2175⟩,⟨(R Z2864 u64 64),Z6120,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z390,(R (R Z4248 u62 62) u79 79),Z7606,Z390⟩,⟨Z1385,Z4947,Z1385,Z1385⟩,⟨(R u109 Z2317 109),(R Z5594 u26 26),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3061,Z6432,Z3061,Z3061⟩⟩,⟨⟨Z592,(R Z4467 u26 26),Z592,Z592⟩,⟨(R u100 Z1769 100),(R Z5054 u62 62),(R u100 Z1769 100),(R u100 Z1769 100)⟩,⟨(R u49 Z2523 49),(R Z5705 u62 62),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3399,(R (R Z6708 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z87,Z3765,(R Z7131 u92 92),Z87⟩,⟨Z1009,Z4744,Z1009,Z1009⟩,⟨Z2028,(R Z5315 u22 22),Z2028,Z2028⟩,⟨Z2776,Z5956,Z2776,Z2776⟩⟩,⟨⟨(R Z295 u78 78),Z4048,(R (R Z7410 u64 64) u128 128),(R Z295 u78 78)⟩,⟨(R u23 Z1173 23),(R (R Z4866 u32 32) u62 62),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2218 43),(R (R (R Z5441 u22 22) u26 26) u62 62),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u49 Z2902 49),Z6186,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z406,Z4296,Z7663,Z406⟩,⟨Z1433,(R (R Z4981 u26 26) u32 32),Z1433,Z1433⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5629 u26 26),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 Z3119 45),Z6478,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4558 u32 32),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u107 Z1828 107),(R (R Z5210 u22 22) u79 79),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z5774 u32 32),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3464,(R Z6819 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z146,Z3845,(R (R Z7237 u64 64) u128 128),Z146⟩,⟨(R Z1041 u92 92),(R Z4781 u79 79),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2064,(R (R Z5350 u26 26) u62 62),Z2064,Z2064⟩,⟨(R u23 Z2796 23),Z6016,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z330,Z4108,Z7490,Z330⟩,⟨Z1247,Z4890,Z1247,Z1247⟩,⟨(R u107 Z2236 107),(R (R Z5470 u22 22) u32 32),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2979,(R Z6272 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z500,(R Z4346 u22 22),(R (R Z7726 u64 64) u128 128),Z500⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z5000 u62 62),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨Z2435,(R (R Z5648 u26 26) u62 62),Z2435,Z2435⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z6554 u92 92),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4582 u32 32) u62 62),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1887 100),(R (R Z5243 u26 26) u79 79),(R u100 Z1887 100),(R u100 Z1887 100)⟩,⟨Z2628,Z5818,Z2628,Z2628⟩,⟨Z3578,(R (R Z6922 u16 16) u92 92),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R (R Z7030 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u23 Z954 23),Z4678,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1959,(R Z5286 u79 79),Z1959,Z1959⟩,⟨Z2681,Z5843,Z2681,Z2681⟩⟩,⟨⟨(R u100 Z187 100),Z3974,(R (R Z7333 u16 16) u92 92),(R u100 Z187 100)⟩,⟨(R Z1142 u94 94),(R Z4808 u22 22),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u100 Z2093 100),Z5396,(R u100 Z2093 100),(R u100 Z2093 100)⟩,⟨Z2841,Z6084,Z2841,Z2841⟩⟩,⟨⟨(R Z375 u16 16),(R Z4228 u79 79),Z7567,(R Z375 u16 16)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4930 u79 79),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R (R Z5501 u22 22) u62 62),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨(R u43 Z3018 43),(R Z6362 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4446 u26 26),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1678,Z5042,Z1678,Z1678⟩,⟨(R u113 Z2510 113),Z5693,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3327,Z6660,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7068,(R u1 Z44 1)⟩,⟨Z997,(R Z4722 u62 62),Z997,Z997⟩,⟨Z1993,(R Z5302 u79 79),Z1993,Z1993⟩,⟨(R (R Z2756 u22 22) u62 62),Z5863,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u14 Z249 14),Z4028,(R Z7384 u16 16),(R u14 Z249 14)⟩,⟨(R u23 Z1160 23),Z4843,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2201,Z5414,Z2201,Z2201⟩,⟨Z2869,(R Z6130 u92 92),Z2869,Z2869⟩⟩,⟨⟨Z394,(R Z4254 u22 22),Z7618,Z394⟩,⟨Z1399,(R (R Z4953 u22 22) u26 26),Z1399,Z1399⟩,⟨(R u109 Z2322 109),(R (R Z5609 u26 26) u32 32),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3076,(R (R Z6448 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z609,Z4484,Z609,Z609⟩,⟨(R u100 Z1773 100),(R (R Z5195 u26 26) u79 79),(R u100 Z1773 100),(R u100 Z1773 100)⟩,⟨(R u49 Z2528 49),(R Z5762 u32 32),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3432,(R Z6732 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,Z7149,(R u1 Z104 1)⟩,⟨Z1021,Z4748,Z1021,Z1021⟩,⟨Z2044,(R Z5322 u22 22),Z2044,Z2044⟩,⟨Z2780,Z5972,Z2780,Z2780⟩⟩,⟨⟨Z300,(R Z4064 u22 22),Z7429,Z300⟩,⟨(R u23 Z1211 23),Z4878,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u43 Z2223 43),(R Z5447 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2934 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4308 u62 62),(R (R Z7677 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u30 (R u29 Z1467 29) 30),(R Z4986 u26 26),(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u109 Z2358 109),(R Z5633 u26 26),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3137 109),(R (R Z6490 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z822,(R Z4563 u32 32),Z822,Z822⟩,⟨(R u100 Z1873 100),(R (R Z5216 u22 22) u79 79),(R u100 Z1873 100),(R u100 Z1873 100)⟩,⟨(R u49 Z2576 49),(R Z5778 u32 32),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R Z6843 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3859,(R Z7293 u16 16),(R Z165 u36 36)⟩,⟨Z1078,(R Z4786 u26 26),Z1078,Z1078⟩,⟨Z2077,Z5358,Z2077,Z2077⟩,⟨(R u23 Z2806 23),(R (R Z6026 u64 64) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R Z349 u87 87),Z4120,Z7504,(R Z349 u87 87)⟩,⟨Z1254,Z4894,Z1254,Z1254⟩,⟨(R u107 Z2240 107),(R Z5484 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2986,(R Z6284 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R Z507 u78 78),(R Z4356 u22 22),(R Z7755 u92 92),(R Z507 u78 78)⟩,⟨(R u23 Z1590 23),(R Z5015 u32 32),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5652 u26 26) u62 62),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z6562 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z906 u22 22),Z4624,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u45 Z1892 45),(R (R Z5248 u32 32) u79 79),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,Z5825,Z2659,Z2659⟩,⟨Z3589,(R (R (R Z6931 u16 16) u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R (R Z7052 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z983 u87 87),(R Z4688 u62 62),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1966,(R (R Z5290 u62 62) u79 79),Z1966,Z1966⟩,⟨(R u49 Z2700 49),(R Z5850 u62 62),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3986,(R Z7340 u16 16),(R u1 Z201 1)⟩,⟨(R Z1147 u94 94),(R Z4812 u22 22),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5401 u62 62),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,Z6092,Z2850,Z2850⟩⟩,⟨⟨Z380,(R Z4236 u79 79),Z7580,Z380⟩,⟨Z1360,(R Z4934 u79 79),Z1360,Z1360⟩,⟨(R u45 Z2300 45),(R Z5505 u22 22),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3035 107),Z6382,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z567,(R Z4454 u26 26),Z567,Z567⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5046,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),Z5697,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,Z6674,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R (R Z7094 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1001,(R Z4732 u62 62),Z1001,Z1001⟩,⟨Z2008,(R Z5306 u79 79),Z2008,Z2008⟩,⟨Z2768,Z5867,Z2768,Z2768⟩⟩,⟨⟨(R Z270 u22 22),Z4032,(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z270 u22 22)⟩,⟨(R u23 Z1164 23),(R Z4847 u62 62),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2205,(R (R Z5431 u22 22) u26 26),Z2205,Z2205⟩,⟨Z2876,Z6148,Z2876,Z2876⟩⟩,⟨⟨Z398,(R Z4263 u26 26),Z7640,Z398⟩,⟨(R Z1407 u92 92),(R Z4959 u22 22),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z5613 u26 26) u32 32),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3092,(R Z6456 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R Z615 u92 92),Z4496,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1784,(R Z5201 u79 79),Z1784,Z1784⟩,⟨(R u49 Z2532 49),(R (R Z5766 u32 32) u62 62),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3451,(R (R Z6769 u16 16) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R (R Z7171 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1028,(R (R Z4769 u22 22) u79 79),Z1028,Z1028⟩,⟨Z2049,(R Z5326 u22 22),Z2049,Z2049⟩,⟨Z2785,Z5982,Z2785,Z2785⟩⟩,⟨⟨(R u23 Z306 23),Z4076,(R (R Z7443 u64 64) u128 128),(R u23 Z306 23)⟩,⟨Z1239,Z4882,Z1239,Z1239⟩,⟨(R u107 Z2227 107),(R Z5451 u22 22),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2949,(R Z6246 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u14 Z460 14),(R Z4322 u22 22),(R (R Z7687 u64 64) u128 128),(R u14 Z460 14)⟩,⟨(R u30 (R u29 Z1473 29) 30),(R Z4990 u26 26),(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R Z2381 u78 78),(R Z5640 u26 26),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3153 u93 93),Z6510,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z826 u78 78) u79 79),(R Z4570 u32 32),(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨(R u100 Z1878 100),(R (R (R Z5220 u22 22) u62 62) u79 79),(R u100 Z1878 100),(R u100 Z1878 100)⟩,⟨(R u113 Z2604 113),(R Z5782 u32 32),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3496,(R (R Z6877 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3864,(R Z7302 u16 16),(R u100 Z174 100)⟩,⟨(R Z1093 u93 93),Z4792,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u100 Z2081 100),Z5362,(R u100 Z2081 100),(R u100 Z2081 100)⟩,⟨Z2818,(R Z6038 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z353,(R (R Z4194 u22 22) u79 79),(R (R Z7511 u64 64) u128 128),Z353⟩,⟨Z1283,Z4898,Z1283,Z1283⟩,⟨(R u43 Z2245 43),(R Z5488 u22 22),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2990,Z6296,Z2990,Z2990⟩⟩,⟨⟨Z512,(R (R Z4364 u22 22) u62 62),(R (R (R Z7767 u64 64) u92 92) u128 128),Z512⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R Z5019 u32 32) u62 62),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R Z2482 u128 128),(R Z5667 u32 32),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3252,Z6608,Z3252,Z3252⟩⟩,⟨⟨Z922,Z4636,Z922,Z922⟩,⟨(R u109 Z1918 109),(R Z5254 u79 79),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2663,Z5829,Z2663,Z2663⟩,⟨Z3632,Z6960,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z6984,(R u1 Z18 1)⟩,⟨Z931,Z4652,Z931,Z931⟩,⟨Z1939,(R (R Z5270 u32 32) u79 79),Z1939,Z1939⟩,⟨(R u100 Z2668 100),Z5836,(R u100 Z2668 100),(R u100 Z2668 100)⟩⟩,⟨⟨Z179,Z3881,(R Z7312 u16 16),Z179⟩,⟨Z1127,(R Z4797 u62 62),Z1127,Z1127⟩,⟨(R u100 Z2086 100),(R Z5378 u32 32),(R u100 Z2086 100),(R u100 Z2086 100)⟩,⟨Z2834,Z6058,Z2834,Z2834⟩⟩,⟨⟨Z360,(R (R Z4203 u26 26) u79 79),(R (R Z7521 u64 64) u128 128),Z360⟩,⟨(R Z1305 u93 93),(R Z4903 u62 62),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2269 107),(R Z5494 u22 22),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2995,Z6338,Z2995,Z2995⟩⟩,⟨⟨(R u43 Z525 43),(R Z4424 u26 26),(R (R Z7836 u64 64) u128 128),(R u43 Z525 43)⟩,⟨Z1659,(R Z5034 u62 62),Z1659,Z1659⟩,⟨(R u49 Z2499 49),Z5681,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3262 u128 128),Z6630,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R Z7057 u16 16),Z35⟩,⟨Z989,(R Z4702 u62 62),Z989,Z989⟩,⟨Z1982,(R Z5295 u79 79),Z1982,Z1982⟩,⟨(R u113 Z2718 113),Z5856,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4000 u26 26),(R (R Z7357 u16 16) u92 92),(R u65 Z231 65)⟩,⟨(R u23 Z1153 23),(R Z4834 u26 26),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5407,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),(R Z6108 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z386,(R Z4244 u79 79),(R Z7589 u92 92),Z386⟩,⟨Z1382,Z4940,Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R Z5590 u26 26),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),(R Z6412 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4464 u26 26) u62 62),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1754 u36 36),Z5051,(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u113 Z2519 113),Z5702,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3392,Z6690,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R (R Z7117 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1006,Z4739,Z1006,Z1006⟩,⟨Z2021,(R Z5311 u79 79),Z2021,Z2021⟩,⟨Z2773,(R Z5872 u62 62),Z2773,Z2773⟩⟩,⟨⟨Z289,(R Z4044 u62 62),Z7400,Z289⟩,⟨(R u23 Z1169 23),(R Z4863 u32 32),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u43 Z2214 43),(R (R Z5438 u22 22) u26 26),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u128 128),(R Z6170 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z403,(R Z4276 u32 32),(R (R (R Z7651 u64 64) u92 92) u128 128),Z403⟩,⟨Z1421,(R (R Z4964 u22 22) u62 62),Z1421,Z1421⟩,⟨(R u45 Z2331 45),(R Z5626 u26 26),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6470,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4504,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u107 (R u100 Z1818 100) 107),(R (R Z5206 u62 62) u79 79),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,⟨(R u113 Z2553 113),(R Z5771 u32 32),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,Z6801,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,Z7210,(R u65 Z130 65)⟩,⟨Z1038,(R Z4778 u79 79),Z1038,Z1038⟩,⟨Z2058,(R Z5347 u26 26),Z2058,Z2058⟩,⟨Z2793,Z6008,Z2793,Z2793⟩⟩,⟨⟨(R u23 Z317 23),Z4100,(R (R Z7478 u64 64) u128 128),(R u23 Z317 23)⟩,⟨Z1244,(R Z4887 u62 62),Z1244,Z1244⟩,⟨(R u107 Z2233 107),(R (R Z5467 u22 22) u32 32),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2975,(R Z6262 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z489,(R (R Z4332 u22 22) u32 32),(R (R Z7711 u64 64) u128 128),Z489⟩,⟨(R u29 (R u23 Z1583 23) 29),Z4997,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5645 u26 26) u62 62),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z6542 u92 92),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4576 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1884 100),(R (R Z5240 u26 26) u79 79),(R u100 Z1884 100),(R u100 Z1884 100)⟩,⟨(R u113 Z2616 113),(R Z5787 u32 32),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3560,(R (R Z6916 u64 64) u128 128),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,Z7011,(R u65 Z22 65)⟩,⟨Z936,Z4672,Z936,Z936⟩,⟨Z1950,(R (R Z5274 u32 32) u79 79),Z1950,Z1950⟩,⟨(R u100 Z2673 100),Z5840,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z184,Z3885,(R Z7326 u16 16),Z184⟩,⟨Z1134,(R (R Z4803 u22 22) u32 32),Z1134,Z1134⟩,⟨Z2090,Z5392,Z2090,Z2090⟩,⟨(R Z2838 u87 87),Z6074,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z369,(R (R Z4216 u32 32) u79 79),(R (R Z7545 u64 64) u128 128),Z369⟩,⟨Z1343,(R Z4925 u79 79),Z1343,Z1343⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z5498 u22 22),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z2999,Z6354,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),(R Z4438 u26 26),(R (R Z7850 u64 64) u128 128),(R u107 Z542 107)⟩,⟨(R (R Z1675 u94 94) u128 128),Z5039,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2507 113),Z5686,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3321,(R (R Z6652 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7065 u16 16),(R u1 Z41 1)⟩,⟨Z994,Z4712,Z994,Z994⟩,⟨Z1990,(R Z5299 u79 79),Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z5860 u62 62),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4012 u32 32),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u23 Z1157 23),(R Z4839 u32 32),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2176,Z5411,Z2176,Z2176⟩,⟨(R Z2865 u64 64),Z6124,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z391,(R Z4249 u79 79),Z7607,Z391⟩,⟨Z1386,Z4948,Z1386,Z1386⟩,⟨(R u109 Z2319 109),(R Z5595 u26 26),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,Z6440,Z3067,Z3067⟩⟩,⟨⟨Z596,(R Z4468 u26 26),Z596,Z596⟩,⟨(R u100 Z1770 100),Z5055,(R u100 Z1770 100),(R u100 Z1770 100)⟩,⟨(R u49 Z2524 49),Z5706,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3401,(R (R Z6710 u64 64) u128 128),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R Z7132 u92 92),(R u1 Z89 1)⟩,⟨Z1016,Z4745,Z1016,Z1016⟩,⟨Z2032,(R (R Z5317 u22 22) u32 32),Z2032,Z2032⟩,⟨Z2777,Z5960,Z2777,Z2777⟩⟩,⟨⟨(R Z297 u78 78),(R Z4054 u79 79),Z7412,(R Z297 u78 78)⟩,⟨Z1201,(R Z4867 u32 32),Z1201,Z1201⟩,⟨(R u43 Z2219 43),(R (R Z5442 u22 22) u26 26),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u113 Z2924 113),Z6188,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z429 u13 13),Z4300,Z7664,(R Z429 u13 13)⟩,⟨(R (R Z1434 u26 26) u32 32),(R Z4983 u26 26),(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5630 u26 26) u62 62),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6482,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4560 u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u100 Z1866 100),(R (R (R Z5212 u22 22) u32 32) u79 79),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2557 113),(R Z5775 u32 32),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,Z6824,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3847,(R (R (R Z7256 u64 64) u92 92) u128 128),Z152⟩,⟨Z1042,(R (R Z4782 u62 62) u79 79),Z1042,Z1042⟩,⟨Z2065,(R Z5351 u26 26),Z2065,Z2065⟩,⟨(R u23 Z2797 23),Z6018,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z333,Z4112,Z7493,Z333⟩,⟨(R Z1250 u87 87),Z4891,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2237 107),(R (R (R Z5471 u22 22) u32 32) u62 62),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2983,(R Z6274 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z501,(R Z4348 u22 22),(R (R Z7732 u64 64) u128 128),Z501⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5001,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R Z2456 u64 64),(R Z5649 u26 26),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,(R Z6556 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z883,(R (R Z4584 u32 32) u62 62),Z883,Z883⟩,⟨(R u100 Z1888 100),(R (R Z5244 u26 26) u79 79),(R u100 Z1888 100),(R u100 Z1888 100)⟩,⟨Z2633,Z5819,Z2633,Z2633⟩,⟨Z3582,(R Z6926 u16 16),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R (R Z7035 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z970,Z4680,Z970,Z970⟩,⟨Z1962,(R Z5287 u79 79),Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z5844,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z188,Z3976,(R Z7336 u16 16),Z188⟩,⟨(R Z1143 u94 94),(R Z4809 u22 22),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u100 Z2094 100),Z5398,(R u100 Z2094 100),(R u100 Z2094 100)⟩,⟨Z2843,Z6086,Z2843,Z2843⟩⟩,⟨⟨(R Z377 u16 16),(R Z4230 u79 79),Z7572,(R Z377 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z4931 u79 79),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z5502 u22 22),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨(R u107 Z3028 107),(R Z6364 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4448 u26 26),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5043,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z5694,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,Z6662,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R (R Z7081 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z998,(R Z4724 u62 62),Z998,Z998⟩,⟨Z1994,(R Z5303 u79 79),Z1994,Z1994⟩,⟨(R Z2757 u22 22),(R Z5864 u62 62),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u14 Z256 14),Z4029,(R Z7385 u16 16),(R u14 Z256 14)⟩,⟨(R u23 Z1161 23),Z4844,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2202,(R Z5415 u62 62),Z2202,Z2202⟩,⟨Z2870,(R Z6132 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z395,(R Z4256 u22 22),(R (R Z7622 u64 64) u128 128),Z395⟩,⟨Z1400,(R Z4954 u22 22),Z1400,Z1400⟩,⟨(R u109 Z2323 109),(R (R Z5610 u26 26) u32 32),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3077 u64 64),Z6450,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z612 u92 92),Z4488,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1774,(R Z5196 u79 79),Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R Z5763 u32 32),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3433,Z6734,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R (R Z7151 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1022,(R Z4749 u62 62),Z1022,Z1022⟩,⟨Z2046,(R Z5323 u22 22),Z2046,Z2046⟩,⟨Z2781,Z5974,Z2781,Z2781⟩⟩,⟨⟨Z302,(R Z4070 u26 26),(R (R Z7433 u64 64) u128 128),Z302⟩,⟨Z1220,Z4879,Z1220,Z1220⟩,⟨(R u43 Z2224 43),(R Z5448 u22 22),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),(R Z6236 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4312,(R (R Z7681 u64 64) u128 128),(R u65 Z449 65)⟩,⟨(R u30 (R u29 Z1468 29) 30),(R Z4987 u26 26),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u109 Z2360 109),(R (R Z5636 u26 26) u62 62),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3139 109),(R (R Z6492 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z823,(R Z4564 u32 32),Z823,Z823⟩,⟨(R u100 Z1875 100),(R (R Z5217 u22 22) u79 79),(R u100 Z1875 100),(R u100 Z1875 100)⟩,⟨(R u49 Z2591 49),(R Z5779 u32 32),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3491,(R (R (R Z6847 u64 64) u92 92) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3860,(R Z7295 u16 16),(R Z166 u36 36)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4787,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2078,Z5359,Z2078,Z2078⟩,⟨(R u23 Z2807 23),(R (R Z6028 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z4189 u79 79),Z7506,(R (R Z350 u79 79) u87 87)⟩,⟨(R u29 Z1266 29),Z4895,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u107 Z2241 107),(R Z5485 u22 22),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2987,(R Z6286 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R Z508 u78 78),(R Z4360 u22 22),(R (R (R Z7758 u64 64) u92 92) u128 128),(R Z508 u78 78)⟩,⟨Z1591,(R Z5016 u32 32),Z1591,Z1591⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5664 u32 32),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),(R (R (R Z6566 u64 64) u92 92) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4626,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u45 Z1899 45),(R Z5250 u79 79),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u100 Z2660 100),(R Z5826 u62 62),(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3591,(R Z6949 u92 92),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3686,(R Z7053 u16 16),(R u65 Z30 65)⟩,⟨(R Z984 u87 87),Z4690,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1967,(R Z5291 u79 79),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z5851,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3988,(R (R (R Z7342 u16 16) u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u23 Z1149 23),(R Z4826 u26 26),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5402,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2852,Z6094,Z2852,Z2852⟩⟩,⟨⟨Z381,(R Z4240 u79 79),Z7582,Z381⟩,⟨Z1361,(R (R Z4935 u62 62) u79 79),Z1361,Z1361⟩,⟨(R u45 Z2307 45),(R (R Z5506 u22 22) u62 62),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3037 107),Z6386,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z573,(R Z4456 u26 26),Z573,Z573⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5047,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z5698,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3357,Z6676,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7104,(R u65 Z65 65)⟩,⟨Z1002,(R Z4734 u79 79),Z1002,Z1002⟩,⟨Z2015,(R Z5307 u79 79),Z2015,Z2015⟩,⟨Z2769,(R Z5868 u62 62),Z2769,Z2769⟩⟩,⟨⟨Z276,Z4036,(R (R (R Z7394 u16 16) u64 64) u128 128),Z276⟩,⟨(R u23 Z1165 23),Z4848,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2206,(R (R (R Z5433 u22 22) u26 26) u32 32),Z2206,Z2206⟩,⟨Z2878,Z6152,Z2878,Z2878⟩⟩,⟨⟨Z399,(R Z4264 u26 26),(R (R Z7642 u64 64) u128 128),Z399⟩,⟨(R Z1408 u92 92),(R Z4960 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2327 109),(R (R Z5614 u26 26) u32 32),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3099 u128 128),Z6462,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),Z4497,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u43 Z1801 43),(R Z5202 u79 79),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2549 113),(R Z5767 u32 32),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,(R (R (R Z6778 u16 16) u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R Z7177 u16 16),(R u65 Z125 65)⟩,⟨Z1031,(R (R Z4771 u26 26) u79 79),Z1031,Z1031⟩,⟨Z2051,(R Z5340 u26 26),Z2051,Z2051⟩,⟨Z2787,Z5984,Z2787,Z2787⟩⟩,⟨⟨(R u23 Z308 23),(R Z4084 u32 32),(R Z7445 u92 92),(R u23 Z308 23)⟩,⟨Z1240,Z4883,Z1240,Z1240⟩,⟨(R u107 Z2228 107),(R (R Z5452 u22 22) u62 62),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2960,(R Z6248 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u14 Z466 14),(R Z4324 u22 22),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u14 Z466 14)⟩,⟨(R u30 (R u29 Z1475 29) 30),(R Z4992 u32 32),(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5641 u26 26) u62 62),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3189,Z6514,Z3189,Z3189⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R Z4572 u32 32),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨(R u100 Z1879 100),(R (R Z5221 u22 22) u79 79),(R u100 Z1879 100),(R u100 Z1879 100)⟩,⟨(R u113 Z2605 113),(R Z5783 u32 32),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3540,(R Z6885 u16 16),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z175,Z3866,(R (R (R Z7306 u16 16) u64 64) u128 128),Z175⟩,⟨(R (R Z1094 u87 87) u93 93),Z4793,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u100 Z2082 100),(R Z5374 u32 32),(R u100 Z2082 100),(R u100 Z2082 100)⟩,⟨Z2819,(R Z6040 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z354,(R (R Z4195 u22 22) u79 79),(R Z7512 u92 92),Z354⟩,⟨Z1284,(R Z4899 u62 62),Z1284,Z1284⟩,⟨(R u43 Z2246 43),(R Z5489 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2991,Z6302,Z2991,Z2991⟩⟩,⟨⟨(R u43 Z516 43),(R Z4365 u22 22),(R (R Z7807 u64 64) u128 128),(R u43 Z516 43)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5020 u32 32),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2483,(R Z5668 u32 32),Z2483,Z2483⟩,⟨Z3255,Z6610,Z3255,Z3255⟩⟩,⟨⟨Z923,Z4640,Z923,Z923⟩,⟨(R u109 Z1924 109),(R Z5255 u79 79),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u100 Z2664 100),(R Z5830 u62 62),(R u100 Z2664 100),(R u100 Z2664 100)⟩,⟨Z3633,(R (R Z6970 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z6995 u92 92),(R u65 Z19 65)⟩,⟨Z932,Z4656,Z932,Z932⟩,⟨Z1943,(R (R Z5271 u32 32) u79 79),Z1943,Z1943⟩,⟨(R u100 Z2670 100),(R Z5837 u62 62),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u100 Z180 100),Z3882,(R Z7314 u16 16),(R u100 Z180 100)⟩,⟨Z1128,Z4798,Z1128,Z1128⟩,⟨(R u100 Z2087 100),(R Z5379 u32 32),(R u100 Z2087 100),(R u100 Z2087 100)⟩,⟨(R Z2835 u87 87),(R Z6062 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z363,(R Z4206 u79 79),(R Z7526 u92 92),Z363⟩,⟨(R Z1306 u93 93),(R Z4921 u79 79),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z5495 u22 22),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z2996,Z6340,Z2996,Z2996⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4430 u26 26) u32 32),(R (R Z7841 u64 64) u128 128),(R u43 Z528 43)⟩,⟨(R (R Z1672 u92 92) u94 94),Z5035,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2503 49),Z5682,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3263,Z6634,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R (R Z7058 u16 16) u92 92),(R u1 Z36 1)⟩,⟨Z990,(R Z4704 u62 62),Z990,Z990⟩,⟨Z1985,(R (R Z5296 u62 62) u79 79),Z1985,Z1985⟩,⟨(R u113 Z2719 113),Z5857,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4002,(R (R Z7359 u16 16) u92 92),(R u65 Z232 65)⟩,⟨(R u23 Z1154 23),(R Z4835 u26 26),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5408,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2862 u64 64),Z6112,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4245 u62 62) u79 79),(R Z7592 u92 92),Z387⟩,⟨Z1383,(R Z4942 u32 32),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R Z5592 u26 26),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,Z6420,Z3052,Z3052⟩⟩,⟨⟨(R Z590 u16 16),(R Z4465 u26 26),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1755 u36 36),(R Z5052 u62 62),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u113 Z2521 113),(R Z5703 u62 62),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3393,Z6692,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7125,(R u65 Z70 65)⟩,⟨Z1007,(R Z4741 u32 32),Z1007,Z1007⟩,⟨Z2022,(R (R Z5312 u62 62) u79 79),Z2022,Z2022⟩,⟨Z2774,(R (R Z5950 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z292,Z4045,(R Z7401 u92 92),Z292⟩,⟨(R u23 Z1170 23),(R Z4864 u32 32),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u43 Z2216 43),(R (R Z5439 u22 22) u26 26),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2892 u128 128),Z6178,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z404,Z4284,Z7661,Z404⟩,⟨Z1422,(R Z4965 u22 22),Z1422,Z1422⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5627 u26 26),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6474,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4508 u62 62),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u107 (R u100 Z1819 100) 107),(R Z5207 u79 79),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,⟨(R u113 Z2554 113),(R (R Z5772 u32 32) u62 62),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,(R (R Z6805 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3831,(R Z7228 u92 92),Z139⟩,⟨(R Z1039 u92 92),(R Z4779 u79 79),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2059,(R Z5348 u26 26),Z2059,Z2059⟩,⟨(R u23 Z2794 23),Z6012,(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R u23 Z319 23),Z4102,(R (R Z7482 u64 64) u128 128),(R u23 Z319 23)⟩,⟨Z1245,Z4888,Z1245,Z1245⟩,⟨(R u107 Z2234 107),(R (R Z5468 u22 22) u32 32),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2976,(R Z6266 u16 16),Z2976,Z2976⟩⟩,⟨⟨Z495,(R Z4340 u22 22),Z7718,Z495⟩,⟨(R u29 Z1584 29),Z4998,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5646 u26 26),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6548 u92 92),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4578 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1885 100),(R (R Z5241 u26 26) u79 79),(R u100 Z1885 100),(R u100 Z1885 100)⟩,⟨(R u113 Z2617 113),(R (R Z5788 u32 32) u62 62),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3572,(R Z6917 u16 16),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R (R Z7015 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u23 Z941 23),Z4674,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1955,(R (R (R Z5275 u32 32) u62 62) u79 79),Z1955,Z1955⟩,⟨(R u100 Z2674 100),(R Z5841 u62 62),(R u100 Z2674 100),(R u100 Z2674 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3886,(R Z7329 u16 16),(R u100 Z185 100)⟩,⟨Z1137,(R Z4806 u22 22),Z1137,Z1137⟩,⟨Z2091,Z5393,Z2091,Z2091⟩,⟨(R Z2839 u87 87),Z6078,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z372,(R Z4221 u79 79),(R (R Z7556 u64 64) u128 128),Z372⟩,⟨Z1353,(R (R Z4927 u32 32) u79 79),Z1353,Z1353⟩,⟨(R u107 Z2274 107),(R Z5499 u22 22),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3005 43),Z6356,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4440 u26 26),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5040 u62 62),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2508 113),Z5687,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3322,Z6656,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R Z7066 u16 16),(R u1 Z42 1)⟩,⟨Z995,(R Z4716 u62 62),Z995,Z995⟩,⟨Z1991,(R Z5300 u79 79),Z1991,Z1991⟩,⟨Z2731,Z5861,Z2731,Z2731⟩⟩,⟨⟨Z244,Z4020,(R (R (R Z7382 u16 16) u64 64) u128 128),Z244⟩,⟨(R u23 Z1158 23),Z4841,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2177,Z5412,Z2177,Z2177⟩,⟨(R Z2866 u64 64),Z6126,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z392,(R Z4251 u79 79),Z7609,Z392⟩,⟨Z1397,(R Z4950 u62 62),Z1397,Z1397⟩,⟨(R u109 Z2320 109),(R (R Z5596 u26 26) u62 62),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3073 u64 64),Z6444,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z602,(R Z4474 u32 32),Z602,Z602⟩,⟨(R u100 Z1771 100),(R Z5056 u62 62),(R u100 Z1771 100),(R u100 Z1771 100)⟩,⟨(R u49 Z2526 49),(R Z5707 u62 62),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3403,(R Z6715 u16 16),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R (R (R Z7136 u64 64) u92 92) u128 128),(R u1 Z90 1)⟩,⟨Z1018,Z4746,Z1018,Z1018⟩,⟨Z2038,(R Z5319 u22 22),Z2038,Z2038⟩,⟨Z2778,Z5962,Z2778,Z2778⟩⟩,⟨⟨(R Z298 u78 78),(R Z4056 u79 79),(R (R Z7422 u64 64) u128 128),(R Z298 u78 78)⟩,⟨(R u23 Z1207 23),Z4876,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2221 43),(R (R Z5444 u22 22) u32 32),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),Z6226,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4304,(R (R Z7666 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R (R Z1435 u26 26) u32 32),(R Z4984 u26 26),(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨(R u109 Z2356 109),(R Z5631 u26 26),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6484,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z820,(R Z4561 u32 32),Z820,Z820⟩,⟨(R u100 Z1867 100),(R (R Z5214 u22 22) u79 79),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2558 113),(R Z5776 u32 32),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3467,(R (R Z6828 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3854,(R (R Z7271 u64 64) u128 128),Z158⟩,⟨(R u29 (R u23 Z1056 23) 29),(R Z4783 u79 79),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z2069,(R Z5353 u32 32),Z2069,Z2069⟩,⟨Z2801,Z6020,Z2801,Z2801⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z4114 u62 62),Z7501,(R (R Z347 u79 79) u87 87)⟩,⟨(R Z1252 u87 87),(R Z4892 u62 62),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2238 107),(R (R Z5472 u22 22) u32 32),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2984,(R Z6276 u16 16),Z2984,Z2984⟩⟩,⟨⟨Z505,(R Z4350 u22 22),(R (R (R Z7747 u64 64) u92 92) u128 128),Z505⟩,⟨(R u29 Z1588 29),(R Z5013 u32 32),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R Z2457 u16 16),(R (R Z5650 u26 26) u62 62),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3232 u64 64),(R Z6558 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4586 u32 32),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u100 Z1889 100),(R (R (R Z5245 u26 26) u62 62) u79 79),(R u100 Z1889 100),(R u100 Z1889 100)⟩,⟨Z2646,Z5823,Z2646,Z2646⟩,⟨Z3583,(R Z6927 u16 16),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R (R Z7036 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z971,Z4684,Z971,Z971⟩,⟨Z1964,(R Z5288 u79 79),Z1964,Z1964⟩,⟨(R u49 Z2687 49),(R Z5845 u62 62),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z194,(R Z3982 u79 79),(R Z7337 u16 16),Z194⟩,⟨(R Z1145 u94 94),(R Z4810 u22 22),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2095,Z5399,Z2095,Z2095⟩,⟨Z2844,Z6089,Z2844,Z2844⟩⟩,⟨⟨(R Z378 u16 16),(R Z4232 u79 79),(R (R Z7577 u64 64) u128 128),(R Z378 u16 16)⟩,⟨(R Z1358 u94 94),(R Z4932 u79 79),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2278 107),(R Z5503 u22 22),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3031 107),Z6372,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4450 u26 26),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5044,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),Z5695,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,Z6664,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R Z7085 u92 92),(R u65 Z62 65)⟩,⟨Z999,Z4728,Z999,Z999⟩,⟨Z1995,(R Z5304 u79 79),Z1995,Z1995⟩,⟨(R (R Z2759 u22 22) u62 62),Z5865,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u14 Z258 14),Z4030,(R Z7386 u16 16),(R u14 Z258 14)⟩,⟨(R u23 Z1162 23),Z4845,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2203,Z5416,Z2203,Z2203⟩,⟨Z2872,Z6140,Z2872,Z2872⟩⟩,⟨⟨Z396,(R Z4261 u26 26),(R (R Z7631 u64 64) u128 128),Z396⟩,⟨Z1403,(R (R Z4956 u22 22) u32 32),Z1403,Z1403⟩,⟨(R u109 Z2324 109),(R (R Z5611 u26 26) u32 32),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3078 u64 64),Z6452,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z613,Z4492,Z613,Z613⟩,⟨Z1775,(R (R Z5198 u32 32) u79 79),Z1775,Z1775⟩,⟨(R u49 Z2530 49),(R Z5764 u32 32),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3434,(R (R Z6747 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R (R Z7162 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1025,Z4750,Z1025,Z1025⟩,⟨Z2047,(R Z5324 u22 22),Z2047,Z2047⟩,⟨Z2782,Z5976,Z2782,Z2782⟩⟩,⟨⟨(R u23 Z303 23),(R Z4072 u26 26),(R Z7434 u92 92),(R u23 Z303 23)⟩,⟨(R (R Z1227 u22 22) u32 32),Z4880,(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u43 Z2225 43),(R Z5449 u22 22),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,(R Z6240 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z455,(R (R Z4318 u22 22) u26 26),(R (R Z7684 u64 64) u128 128),Z455⟩,⟨(R u30 (R u29 Z1470 29) 30),(R Z4988 u26 26),(R u30 (R u29 Z1470 29) 30),(R u30 (R u29 Z1470 29) 30)⟩,⟨(R u109 Z2361 109),(R Z5638 u26 26),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3143 109),(R Z6494 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z824 u78 78) u79 79),(R Z4566 u32 32),(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨(R u100 Z1876 100),(R (R Z5218 u22 22) u79 79),(R u100 Z1876 100),(R u100 Z1876 100)⟩,⟨(R u113 Z2602 113),(R Z5780 u32 32),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3493,(R (R Z6862 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3861,(R (R Z7297 u16 16) u92 92),(R Z167 u36 36)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4789 u32 32),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2079,Z5360,Z2079,Z2079⟩,⟨Z2815,Z6032,Z2815,Z2815⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z4191 u79 79),Z7507,(R (R Z351 u79 79) u87 87)⟩,⟨(R u29 Z1267 29),(R Z4896 u62 62),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2242,(R (R Z5486 u22 22) u62 62),Z2242,Z2242⟩,⟨Z2988,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4361 u22 22) u62 62),(R Z7759 u92 92),(R Z510 u78 78)⟩,⟨(R u23 Z1592 23),(R Z5017 u32 32),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2476,(R Z5665 u32 32),Z2476,Z2476⟩,⟨Z3237,(R (R (R Z6568 u64 64) u92 92) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z920,Z4628,Z920,Z920⟩,⟨(R u45 Z1905 45),(R Z5252 u79 79),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2661,Z5827,Z2661,Z2661⟩,⟨Z3613,Z6954,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3688,(R Z7054 u16 16),(R u65 Z31 65)⟩,⟨(R Z985 u87 87),Z4692,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1969,(R Z5292 u79 79),Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z5853,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3990 u22 22),(R Z7350 u16 16),(R u65 Z225 65)⟩,⟨(R u23 Z1150 23),(R (R Z4828 u26 26) u32 32),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5403,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2853,(R (R Z6098 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z382,(R Z4241 u79 79),Z7583,Z382⟩,⟨Z1362,(R Z4936 u79 79),Z1362,Z1362⟩,⟨(R u45 Z2309 45),(R Z5507 u22 22),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),Z6392,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z579,(R Z4458 u26 26),Z579,Z579⟩,⟨Z1731,Z5048,Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z5699,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,Z6680,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7108 u92 92),(R u65 Z66 65)⟩,⟨Z1003,Z4735,Z1003,Z1003⟩,⟨Z2017,(R (R Z5308 u62 62) u79 79),Z2017,Z2017⟩,⟨Z2770,(R Z5869 u62 62),Z2770,Z2770⟩⟩,⟨⟨Z277,Z4038,(R (R (R Z7396 u16 16) u64 64) u128 128),Z277⟩,⟨(R u23 Z1166 23),(R Z4860 u32 32),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2210 43),(R (R Z5435 u22 22) u26 26),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2879,Z6160,Z2879,Z2879⟩⟩,⟨⟨Z400,Z4266,(R Z7646 u92 92),Z400⟩,⟨(R Z1409 u92 92),(R Z4961 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2328 109),(R (R (R Z5615 u26 26) u32 32) u62 62),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6464,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z617 u92 92),Z4498,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u43 Z1802 43),(R Z5203 u79 79),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2550 113),(R Z5768 u32 32),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,(R (R Z6792 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R Z7185 u16 16),(R u65 Z126 65)⟩,⟨Z1034,(R Z4772 u79 79),Z1034,Z1034⟩,⟨Z2052,(R (R Z5342 u26 26) u32 32),Z2052,Z2052⟩,⟨Z2789,Z5986,Z2789,Z2789⟩⟩,⟨⟨Z309,Z4092,(R Z7448 u92 92),Z309⟩,⟨Z1241,Z4884,Z1241,Z1241⟩,⟨(R u107 Z2229 107),(R Z5453 u22 22),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z6250 u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4329 u22 22) u32 32),Z7706,(R u14 Z472 14)⟩,⟨(R u29 Z1477 29),Z4994,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5642 u26 26),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3201,Z6518,Z3201,Z3201⟩⟩,⟨⟨(R Z829 u78 78),(R Z4573 u32 32),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u100 Z1880 100),(R (R Z5235 u26 26) u79 79),(R u100 Z1880 100),(R u100 Z1880 100)⟩,⟨(R u113 Z2612 113),(R (R Z5784 u32 32) u62 62),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3543,(R Z6891 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3868,(R Z7308 u16 16),(R u100 Z176 100)⟩,⟨Z1122,Z4794,Z1122,Z1122⟩,⟨Z2083,(R Z5375 u32 32),Z2083,Z2083⟩,⟨Z2821,Z6048,Z2821,Z2821⟩⟩,⟨⟨Z356,(R (R Z4196 u22 22) u79 79),Z7514,Z356⟩,⟨(R Z1301 u93 93),Z4900,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2248 43),(R Z5491 u22 22),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2992,Z6304,Z2992,Z2992⟩⟩,⟨⟨(R u43 Z519 43),(R Z4366 u22 22),(R (R Z7811 u64 64) u128 128),(R u43 Z519 43)⟩,⟨(R (R Z1621 u79 79) u93 93),Z5030,(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R Z2484 u128 128),(R Z5669 u32 32),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3258 u128 128),Z6620,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z924,(R Z4644 u62 62),Z924,Z924⟩,⟨(R u109 Z1925 109),(R (R Z5256 u62 62) u79 79),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2665,Z5831,Z2665,Z2665⟩,⟨Z3635,(R Z6972 u92 92),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z6996 u92 92),(R u65 Z20 65)⟩,⟨Z933,Z4664,Z933,Z933⟩,⟨Z1944,(R (R Z5272 u32 32) u79 79),Z1944,Z1944⟩,⟨(R u100 Z2671 100),Z5838,(R u100 Z2671 100),(R u100 Z2671 100)⟩⟩,⟨⟨Z181,Z3883,(R Z7315 u16 16),Z181⟩,⟨Z1131,(R (R Z4800 u22 22) u26 26),Z1131,Z1131⟩,⟨(R u100 Z2088 100),(R (R Z5380 u32 32) u62 62),(R u100 Z2088 100),(R u100 Z2088 100)⟩,⟨(R Z2836 u87 87),(R Z6064 u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z365,(R Z4208 u79 79),(R (R (R Z7530 u64 64) u92 92) u128 128),Z365⟩,⟨Z1341,(R (R Z4922 u22 22) u79 79),Z1341,Z1341⟩,⟨(R u107 Z2271 107),(R Z5496 u22 22),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2997,(R (R Z6348 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4431 u26 26) u32 32),(R (R Z7845 u64 64) u128 128),(R u43 Z530 43)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5036,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2505 49),Z5683,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,Z6638,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R Z7060 u16 16),(R u1 Z38 1)⟩,⟨Z991,Z4706,Z991,Z991⟩,⟨Z1988,(R Z5297 u79 79),Z1988,Z1988⟩,⟨(R u113 Z2720 113),(R Z5858 u62 62),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4004,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u65 Z233 65)⟩,⟨(R u23 Z1155 23),(R (R Z4836 u26 26) u62 62),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2155,Z5409,Z2155,Z2155⟩,⟨Z2863,Z6116,Z2863,Z2863⟩⟩,⟨⟨Z389,(R (R Z4246 u62 62) u79 79),(R (R (R Z7596 u64 64) u92 92) u128 128),Z389⟩,⟨Z1384,Z4944,Z1384,Z1384⟩,⟨(R u109 Z2316 109),(R Z5593 u26 26),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3056,Z6424,Z3056,Z3056⟩⟩,⟨⟨(R Z591 u16 16),(R Z4466 u26 26),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u100 Z1768 100),Z5053,(R u100 Z1768 100),(R u100 Z1768 100)⟩,⟨Z2522,Z5704,Z2522,Z2522⟩,⟨Z3395,(R (R Z6700 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R (R Z7127 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1008,Z4743,Z1008,Z1008⟩,⟨Z2025,(R (R Z5314 u22 22) u26 26),Z2025,Z2025⟩,⟨Z2775,Z5954,Z2775,Z2775⟩⟩,⟨⟨(R Z294 u78 78),Z4047,Z7406,(R Z294 u78 78)⟩,⟨(R u23 Z1172 23),(R Z4865 u32 32),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2217 43),(R (R Z5440 u22 22) u26 26),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2893,Z6184,Z2893,Z2893⟩⟩,⟨⟨Z405,Z4294,Z7662,Z405⟩,⟨Z1423,(R Z4979 u26 26),Z1423,Z1423⟩,⟨(R u45 Z2334 45),(R Z5628 u26 26),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,Z6476,Z3105,Z3105⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4512,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u107 Z1827 107),(R (R (R Z5209 u22 22) u26 26) u79 79),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R Z5773 u32 32),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,(R (R Z6817 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3843,Z7233,Z141⟩,⟨(R Z1040 u92 92),(R Z4780 u79 79),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2063,(R Z5349 u26 26),Z2063,Z2063⟩,⟨Z2795,Z6014,Z2795,Z2795⟩⟩,⟨⟨(R u23 Z320 23),Z4104,(R (R Z7488 u64 64) u128 128),(R u23 Z320 23)⟩,⟨Z1246,Z4889,Z1246,Z1246⟩,⟨(R u107 Z2235 107),(R (R Z5469 u22 22) u32 32),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2978,(R Z6270 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z499,(R Z4344 u22 22),(R (R Z7722 u64 64) u128 128),Z499⟩,⟨(R u29 Z1585 29),Z4999,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5647 u26 26),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3209 u94 94),(R Z6552 u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4580 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1886 100),(R (R Z5242 u26 26) u79 79),(R u100 Z1886 100),(R u100 Z1886 100)⟩,⟨Z2626,Z5817,Z2626,Z2626⟩,⟨Z3575,(R Z6920 u16 16),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R (R Z7026 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u23 Z953 23),Z4676,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1956,(R (R Z5276 u32 32) u79 79),Z1956,Z1956⟩,⟨Z2676,Z5842,Z2676,Z2676⟩⟩,⟨⟨(R u100 Z186 100),(R Z3966 u62 62),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u100 Z186 100)⟩,⟨Z1140,(R Z4807 u22 22),Z1140,Z1140⟩,⟨(R u100 Z2092 100),(R Z5395 u62 62),(R u100 Z2092 100),(R u100 Z2092 100)⟩,⟨Z2840,Z6082,Z2840,Z2840⟩⟩,⟨⟨(R Z374 u16 16),(R Z4224 u79 79),(R (R Z7560 u64 64) u128 128),(R Z374 u16 16)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4929 u79 79),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2275 107),(R Z5500 u22 22),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3009 43),Z6358,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4444 u26 26),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5041,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2509 113),Z5689,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,Z6658,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R (R (R Z7067 u16 16) u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z996,Z4720,Z996,Z996⟩,⟨Z1992,(R (R Z5301 u62 62) u79 79),Z1992,Z1992⟩,⟨Z2734,(R Z5862 u62 62),Z2734,Z2734⟩⟩,⟨⟨Z247,Z4026,(R Z7383 u16 16),Z247⟩,⟨(R u23 Z1159 23),Z4842,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2178,(R Z5413 u62 62),Z2178,Z2178⟩,⟨Z2867,(R Z6129 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z393,(R Z4252 u79 79),(R (R Z7611 u64 64) u128 128),Z393⟩,⟨Z1398,Z4951,Z1398,Z1398⟩,⟨(R u109 Z2321 109),(R Z5597 u26 26),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3075 u64 64),(R (R Z6446 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z604,(R Z4476 u32 32),Z604,Z604⟩,⟨(R u100 Z1772 100),(R (R Z5193 u22 22) u79 79),(R u100 Z1772 100),(R u100 Z1772 100)⟩,⟨(R u49 Z2527 49),(R Z5761 u32 32),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3405,(R (R Z6730 u64 64) u128 128),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,Z7146,(R u1 Z92 1)⟩,⟨Z1019,Z4747,Z1019,Z1019⟩,⟨Z2043,(R Z5321 u22 22),Z2043,Z2043⟩,⟨Z2779,(R Z5966 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R Z299 u78 78),(R Z4062 u22 22),(R Z7424 u92 92),(R Z299 u78 78)⟩,⟨(R u23 Z1208 23),Z4877,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2222 43),(R Z5446 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2930 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4306 u62 62),Z7675,(R u65 Z437 65)⟩,⟨(R (R Z1439 u26 26) u32 32),(R Z4985 u26 26),(R (R Z1439 u26 26) u32 32),(R (R Z1439 u26 26) u32 32)⟩,⟨(R u109 Z2357 109),(R Z5632 u26 26),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3134 109),Z6486,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z821,(R Z4562 u32 32),Z821,Z821⟩,⟨(R u100 Z1869 100),(R (R Z5215 u22 22) u79 79),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2575,(R (R Z5777 u32 32) u62 62),Z2575,Z2575⟩,⟨Z3488,(R Z6840 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3858,(R (R Z7291 u64 64) u128 128),(R Z164 u36 36)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z4784 u22 22),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u100 Z2076 100),Z5357,(R u100 Z2076 100),(R u100 Z2076 100)⟩,⟨(R u23 Z2803 23),Z6022,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R Z348 u79 79),(R Z4116 u62 62),(R Z7502 u92 92),(R Z348 u79 79)⟩,⟨Z1253,Z4893,Z1253,Z1253⟩,⟨(R u107 Z2239 107),(R Z5483 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2985,(R Z6282 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R Z506 u78 78),(R Z4352 u22 22),(R Z7754 u92 92),(R Z506 u78 78)⟩,⟨(R u23 Z1589 23),(R Z5014 u32 32),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5651 u26 26),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R Z6560 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4588 u32 32),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1890,(R (R Z5246 u26 26) u79 79),Z1890,Z1890⟩,⟨(R Z2651 u36 36),Z5824,(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3585,(R Z6929 u16 16),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R Z7037 u16 16),(R u65 Z28 65)⟩,⟨Z982,(R Z4686 u62 62),Z982,Z982⟩,⟨Z1965,(R Z5289 u79 79),Z1965,Z1965⟩,⟨(R u49 Z2688 49),Z5847,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3984 u79 79),(R Z7338 u16 16),(R u1 Z195 1)⟩,⟨(R Z1146 u94 94),(R (R Z4811 u22 22) u62 62),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2099,Z5400,Z2099,Z2099⟩,⟨Z2847,Z6090,Z2847,Z2847⟩⟩,⟨⟨(R Z379 u16 16),(R Z4234 u79 79),(R Z7578 u92 92),(R Z379 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z4933 u79 79),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z5504 u22 22) u62 62),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),Z6374,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z565,(R Z4452 u26 26),Z565,Z565⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5045 u62 62),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5696 u62 62),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,(R (R Z6672 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,Z7092,(R u65 Z63 65)⟩,⟨Z1000,(R Z4730 u62 62),Z1000,Z1000⟩,⟨Z1996,(R (R Z5305 u62 62) u79 79),Z1996,Z1996⟩,⟨Z2762,(R Z5866 u62 62),Z2762,Z2762⟩⟩,⟨⟨(R u14 Z262 14),Z4031,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u14 Z262 14)⟩,⟨(R u23 Z1163 23),Z4846,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2204,(R Z5417 u62 62),Z2204,Z2204⟩,⟨Z2873,Z6142,Z2873,Z2873⟩⟩,⟨⟨Z397,(R Z4262 u26 26),Z7635,Z397⟩,⟨Z1404,(R Z4958 u22 22),Z1404,Z1404⟩,⟨(R u109 Z2325 109),(R (R Z5612 u26 26) u32 32),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3080,(R Z6454 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R Z614 u92 92),Z4494,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1782,(R Z5200 u79 79),Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R Z5765 u32 32),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3437,(R Z6767 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R (R Z7169 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1027,(R Z4768 u79 79),Z1027,Z1027⟩,⟨Z2048,(R (R Z5325 u22 22) u62 62),Z2048,Z2048⟩,⟨Z2783,Z5980,Z2783,Z2783⟩⟩,⟨⟨Z305,Z4074,Z7436,Z305⟩,⟨Z1238,(R Z4881 u62 62),Z1238,Z1238⟩,⟨(R u107 Z2226 107),(R Z5450 u22 22),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,(R Z6244 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z459,(R (R Z4320 u22 22) u26 26),(R (R Z7686 u64 64) u128 128),Z459⟩,⟨(R u30 (R u29 Z1471 29) 30),(R (R Z4989 u26 26) u62 62),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u109 Z2363 109),(R Z5639 u26 26),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3145 109),Z6506,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z825 u78 78) u79 79),(R Z4568 u32 32),(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨(R u100 Z1877 100),(R (R Z5219 u22 22) u79 79),(R u100 Z1877 100),(R u100 Z1877 100)⟩,⟨(R u113 Z2603 113),(R (R Z5781 u32 32) u62 62),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,(R (R Z6873 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z173,Z3863,(R Z7301 u16 16),Z173⟩,⟨(R Z1091 u87 87),Z4791,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u100 Z2080 100),(R Z5361 u62 62),(R u100 Z2080 100),(R u100 Z2080 100)⟩,⟨Z2816,Z6034,Z2816,Z2816⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4193 u22 22) u79 79),Z7509,(R (R Z352 u79 79) u87 87)⟩,⟨(R Z1278 u26 26),Z4897,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2243 43),(R Z5487 u22 22),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2989,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4362 u22 22) u62 62),(R (R (R Z7762 u64 64) u92 92) u128 128),(R Z511 u78 78)⟩,⟨Z1605,(R Z5018 u32 32),Z1605,Z1605⟩,⟨Z2479,(R Z5666 u32 32),Z2479,Z2479⟩,⟨Z3248,Z6606,Z3248,Z3248⟩⟩,⟨⟨Z921,Z4632,Z921,Z921⟩,⟨Z1913,(R Z5253 u79 79),Z1913,Z1913⟩,⟨(R u100 Z2662 100),Z5828,(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3620,(R (R Z6958 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R Z7055 u16 16),(R u65 Z32 65)⟩,⟨Z986,Z4696,Z986,Z986⟩,⟨Z1979,(R Z5293 u79 79),Z1979,Z1979⟩,⟨(R u113 Z2713 113),Z5854,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3992 u22 22),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u23 Z1151 23),(R Z4832 u26 26),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5404,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,(R (R Z6100 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z383,(R Z4242 u79 79),Z7584,Z383⟩,⟨Z1365,(R Z4937 u22 22),Z1365,Z1365⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5508 u22 22) u62 62),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u107 Z3042 107),(R (R Z6400 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4460 u26 26),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1748,(R Z5049 u62 62),Z1748,Z1748⟩,⟨(R u113 Z2517 113),(R Z5700 u62 62),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3372,(R (R Z6686 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7110,(R u65 Z67 65)⟩,⟨Z1004,(R Z4736 u22 22),Z1004,Z1004⟩,⟨Z2018,(R Z5309 u79 79),Z2018,Z2018⟩,⟨Z2771,Z5870,Z2771,Z2771⟩⟩,⟨⟨Z283,Z4040,(R (R (R Z7397 u16 16) u64 64) u128 128),Z283⟩,⟨(R u23 Z1167 23),(R Z4861 u32 32),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2212 43),(R (R Z5436 u22 22) u26 26),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2888 u128 128),Z6162,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z401,Z4268,(R Z7647 u92 92),Z401⟩,⟨(R Z1410 u92 92),(R Z4962 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,(R (R Z5616 u26 26) u32 32),Z2329,Z2329⟩,⟨(R (R Z3101 u92 92) u128 128),Z6466,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),Z4499,(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R Z1807 u36 36),(R Z5204 u79 79),(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R u113 Z2551 113),(R Z5769 u32 32),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,Z6794,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R (R (R Z7187 u16 16) u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R Z1036 u92 92),(R (R Z4774 u32 32) u79 79),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2053,(R Z5344 u26 26),Z2053,Z2053⟩,⟨(R u23 Z2791 23),(R Z5992 u92 92),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u23 Z310 23),Z4096,(R (R (R Z7452 u64 64) u92 92) u128 128),(R u23 Z310 23)⟩,⟨Z1242,Z4885,Z1242,Z1242⟩,⟨(R u107 Z2230 107),(R (R Z5465 u22 22) u32 32),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z6254 u16 16) u92 92),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4330 u22 22) u32 32),Z7707,(R u14 Z477 14)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z4995,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5643 u26 26),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3205 u128 128),Z6522,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4574 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1881 100),(R (R (R Z5237 u26 26) u32 32) u79 79),(R u100 Z1881 100),(R u100 Z1881 100)⟩,⟨(R u113 Z2613 113),(R Z5785 u32 32),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3546,(R (R Z6900 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3875,(R Z7309 u16 16),(R u100 Z177 100)⟩,⟨Z1124,Z4795,Z1124,Z1124⟩,⟨Z2084,(R Z5376 u32 32),Z2084,Z2084⟩,⟨Z2827,Z6054,Z2827,Z2827⟩⟩,⟨⟨Z357,(R (R Z4201 u26 26) u79 79),Z7516,Z357⟩,⟨(R Z1302 u93 93),(R Z4901 u62 62),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2249 43),(R (R Z5492 u22 22) u62 62),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2993,(R Z6312 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u43 Z521 43),(R Z4368 u22 22),(R (R Z7814 u64 64) u128 128),(R u43 Z521 43)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),Z5031,(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R Z2485 u128 128),(R (R Z5670 u32 32) u62 62),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3260 u128 128),(R (R Z6626 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z926,Z4645,Z926,Z926⟩,⟨(R u109 Z1930 109),(R Z5257 u79 79),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u100 Z2666 100),(R Z5833 u62 62),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3637,Z6979,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40291 ok40291)
