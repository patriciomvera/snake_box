import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s24477 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144030864524427348) (lf 90117) (lf 90117)) (node (lf 130853293572238) (lf 1135030259721961536) (lf 130853293572238) (lf 130853293572238)) (lf 761883) (lf 3285391)) (node (node (lf 1155085) (lf 918821190502694936) (lf 1155085) (lf 1155085)) (node (lf 1564859) (lf 936836692550746120) (lf 1564859) (lf 1564859)) (lf 1925349) (lf 3375433)) (node (node (lf 3422724115) (lf 1008900885134966814) (lf 3422724115) (lf 3422724115)) (node (lf 8560262138234951729288) (lf 855781796473192498) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68726792429645) (lf 3408255)) (node (node (lf 123156108132496) (lf 900822191598796858) (lf 123156108132496) (lf 123156108132496)) (lf 14027432137) (lf 2023543) (lf 4295295011))) (node (node (node (lf 1335435) (lf 1143993478645219344) (lf 1335435) (lf 1335435)) (node (lf 16308986035) (lf 9372081009808703979598) (lf 16308986035) (lf 16308986035)) (lf 1663131) (lf 3424537)) (node (node (lf 918828891648401546) (lf 112161729380376) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 614467) (lf 140750105935880) (lf 614467) (lf 614467)) (lf 7047258149) (lf 3391829)) (node (node (lf 2080579607) (lf 1134993975837982750) (lf 2080579607) (lf 2080579607)) (node (lf 59928820162629) (lf 103365099257892) (lf 59928820162629) (lf 59928820162629)) (lf 9298226494919463764140) (lf 1135014318145765392)) (node (node (lf 1026915284114751620) (lf 1144026467081896012) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 64327135043605) (lf 8389615675) (lf 102258876825635))) (node (node (node (lf 11074183301) (lf 837764098355052560) (lf 11074183301) (lf 11074183301)) (node (lf 16443220133) (lf 14161510560) (lf 16443220133) (lf 16443220133)) (lf 16980386013) (lf 3178789)) (node (node (lf 13892722831) (lf 116553870213144) (lf 13892722831) (lf 13892722831)) (node (lf 125908377182341) (lf 103363488645132) (lf 125908377182341) (lf 125908377182341)) (lf 16040927463) (lf 3490145)) (node (node (lf 253979) (lf 11543248936) (lf 253979) (lf 253979)) (node (lf 61028331806735) (lf 140753059151976) (lf 61028331806735) (lf 61028331806735)) (lf 17248936173) (lf 116559171977240)) (node (node (lf 1342104577679573002) (lf 9298059835337991585850) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 778311) (lf 14020088513050675347548) (lf 1144016570873266234))) (node (node (node (lf 79174032212100) (lf 1008885487811166224) (lf 79174032212100) (lf 79174032212100)) (node (lf 9224227824150620029098) (lf 720652915320127496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1585320401457348688) (lf 3227955)) (node (node (lf 44531361882121) (lf 1135030259721961496) (lf 44531361882121) (lf 44531361882121)) (node (lf 44535120437257) (lf 1153035863748902932) (lf 44535120437257) (lf 44535120437257)) (lf 7449976939) (lf 3424633)) (node (node (lf 1302559) (lf 113254932676648) (lf 1302559) (lf 1302559)) (lf 44535523123217) (lf 16846315699) (lf 86865915412510)) (node (node (lf 1062952877763674276) (lf 927851479636181056) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1777753) (lf 14093884496544365527102) (lf 918844288233209928)))) (node (node (node (node (lf 155659) (lf 1144037461594194016) (lf 155659) (lf 155659)) (node (lf 167130062790696) (lf 9371873840927309676616) (lf 167130062790696) (lf 167130062790696)) (lf 614427) (lf 3350935)) (node (node (lf 5167521805) (lf 1134993975837704216) (lf 5167521805) (lf 5167521805)) (node (lf 17114325179) (lf 140748226887688) (lf 17114325179) (lf 17114325179)) (lf 1925351) (lf 3539273)) (node (node (lf 1677893651) (lf 7379535385880762466334) (lf 1677893651) (lf 1677893651)) (node (lf 5302231115) (lf 107764757299268) (lf 5302231115) (lf 5302231115)) (lf 15906726093) (lf 3539327)) (node (node (lf 352291) (lf 1135009372222488634) (lf 352291) (lf 352291)) (lf 14027432081) (lf 17114783975) (lf 112163272884264))) (node (node (node (lf 1089541) (lf 711647910256951312) (lf 1089541) (lf 1089541)) (node (lf 1466533) (lf 630578720192692232) (lf 1466533) (lf 1466533)) (lf 6510321749) (lf 3375389)) (node (node (lf 43431850270731) (lf 139649520484376) (lf 43431850270731) (lf 43431850270731)) (node (lf 1613893) (lf 8707800026287440527368) (lf 1613893) (lf 1613893)) (lf 6778560549) (lf 3539285)) (node (node (lf 10671546515) (lf 9298059819944828796958) (lf 10671546515) (lf 10671546515)) (node (lf 100344237589254090412032012) (lf 1044938478783889446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114718443) (lf 102258473984024)) (node (node (lf 1368199) (lf 1135030262943416416) (lf 1368199) (lf 1368199)) (lf 134704470204565) (lf 17114833147) (lf 900827140340645946))) (node (node (node (lf 2617368583) (lf 1144008873016803344) (lf 2617368583) (lf 2617368583)) (node (lf 1466535) (lf 127554087092307) (lf 1466535) (lf 1466535)) (lf 794719) (lf 3326245)) (node (node (lf 10671480967) (lf 954873077803057176) (lf 10671480967) (lf 10671480967)) (node (lf 8412670170696942895236) (lf 1153035863212032012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927) (lf 3260771)) (node (node (lf 10671579283) (lf 138550008840232) (lf 10671579283) (lf 10671579283)) (lf 100949364644900102929465358) (lf 15906709713) (lf 138546787147800)) (node (node (lf 11611234443) (lf 9298077849736501100602) (lf 11611234443) (lf 11611234443)) (lf 974871) (lf 14020088513050675347548) (lf 112163272884288))) (node (node (node (lf 109960827576454) (lf 9371846788543219826704) (lf 109960827576454) (lf 109960827576454)) (node (lf 12685107373) (lf 1152998479547695112) (lf 12685107373) (lf 12685107373)) (lf 141302345441441) (lf 3391803)) (node (node (lf 10035389090457605750796) (lf 837756396002148382) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 99135164195684672269221896) (lf 855774099891798052) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7181262891) (lf 3539321)) (node (node (lf 10551960982613777367054) (lf 139646432968744) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 53331750395921) (lf 7852679253) (lf 927848736225869854)) (node (node (lf 12819194023) (lf 1144024264971190336) (lf 12819194023) (lf 12819194023)) (lf 5973385241) (lf 9445881521099197104318) (lf 1144024269602144328)))) (node (node (node (node (lf 1138821) (lf 1144052856904466556) (lf 1138821) (lf 1138821)) (node (lf 1378133375235407890) (lf 9372081006510169096264) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 1810643) (lf 3440913)) (node (node (lf 112709673787531) (lf 4295295000) (lf 112709673787531) (lf 112709673787531)) (node (lf 17114325151) (lf 7674593206973476683784) (lf 17114325151) (lf 17114325151)) (lf 1925315) (lf 3490125)) (node (node (lf 46730922074117) (lf 8264979101420431556638) (lf 46730922074117) (lf 46730922074117)) (node (lf 13758980235) (lf 882809991307231294) (lf 13758980235) (lf 13758980235)) (lf 15906676941) (lf 837759150552727568)) (node (node (lf 1400995) (lf 113261241024576) (lf 1400995) (lf 1400995)) (lf 15101206673) (lf 206716105818216) (lf 11544059968))) (node (node (node (lf 4630814725) (lf 8264852992934283558928) (lf 4630814725) (lf 4630814725)) (node (lf 16443138213) (lf 882782498349154316) (lf 16443138213) (lf 16443138213)) (lf 6241820749) (lf 3490077)) (node (node (lf 43432789794827) (lf 927843783054671896) (lf 43432789794827) (lf 43432789794827)) (node (lf 97926681079912863791333380) (lf 1153049057083326472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241445) (lf 3440987)) (node (node (lf 1237127) (lf 9371873817837565493278) (lf 1237127) (lf 1237127)) (node (lf 130305886822541) (lf 127555966140464) (lf 130305886822541) (lf 130305886822541)) (lf 16040911055) (lf 10939269144)) (node (node (lf 57727112241189) (lf 918836583665762362) (lf 57727112241189) (lf 57727112241189)) (lf 9002984002601856041108) (lf 17114816755) (lf 954865386523361338))) (node (node (node (lf 7305658333200028598407) (lf 7822257235954015617040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1107989973884518550) (lf 12617146416) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1843423) (lf 3195179)) (node (node (lf 1187857) (lf 954875276826345496) (lf 1187857) (lf 1187857)) (node (lf 13893181639) (lf 936836692953399310) (lf 13893181639) (lf 13893181639)) (lf 7047274537) (lf 3178861)) (node (node (lf 12550627467) (lf 918836583665713192) (lf 12550627467) (lf 12550627467)) (lf 8781650092566125297806) (lf 130857723298000) (lf 139646432993304)) (node (node (lf 15772115115) (lf 9298086856935755857978) (lf 15772115115) (lf 15772115115)) (lf 1777863) (lf 9445872513900345000124) (lf 116553870237760))) (node (node (node (lf 2885804043) (lf 9298113855443775946768) (lf 2885804043) (lf 2885804043)) (node (lf 138551150198956) (lf 720657313366704136) (lf 138551150198956) (lf 138551150198956)) (lf 9445746397716005191840) (lf 3375425)) (node (node (lf 88520417976457) (lf 1134993975837786142) (lf 88520417976457) (lf 88520417976457)) (node (lf 128106595147913) (lf 140748629737510) (lf 128106595147913) (lf 128106595147913)) (lf 16846282987) (lf 3391869)) (node (node (lf 8191075032088930599054) (lf 1144026463994478632) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 114912858316945) (lf 139104664576213) (lf 1134996726899245086)) (node (node (lf 16040583339) (lf 1144026463994478656) (lf 16040583339) (lf 16040583339)) (lf 729161) (lf 141304359002337) (lf 1144026468625399884)))) (node (node (node (node (lf 1138823) (lf 837748699420622864) (lf 1138823) (lf 1138823)) (node (lf 1532083) (lf 9371900864724097204300) (lf 1532083) (lf 1532083)) (lf 1728715) (lf 3227925)) (node (node (lf 112711552868493) (lf 139646432772120) (lf 112711552868493) (lf 112711552868493)) (node (lf 175926223028272) (lf 7674647250169005228040) (lf 175926223028272) (lf 175926223028272)) (lf 1597603) (lf 3440975)) (node (node (lf 14295408773) (lf 918821190502973470) (lf 14295408773) (lf 14295408773)) (node (lf 1679437) (lf 140751448309840) (lf 1679437) (lf 1679437)) (lf 15906480301) (lf 107212047908880)) (node (node (lf 10773348921001831055364) (lf 139649520484416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1745107) (lf 206715971502168) (lf 113262785298510))) (node (node (node (lf 13221568645) (lf 837748699420753936) (lf 13221568645) (lf 13221568645)) (node (lf 1351829) (lf 936830091924209684) (lf 1351829) (lf 1351829)) (lf 761933) (lf 3440927)) (node (node (lf 87420906365063) (lf 1144016568389681176) (lf 87420906365063) (lf 87420906365063)) (node (lf 125908377215173) (lf 87970325856268) (lf 125908377215173) (lf 125908377215173)) (lf 16443547845) (lf 3375457)) (node (node (lf 10330573011789929414664) (lf 9298167906335885885470) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8707854109071898132620) (lf 1044942878306795588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1958095) (lf 109964249595928)) (node (node (lf 57727649128485) (lf 1135009369000771642) (lf 57727649128485) (lf 57727649128485)) (lf 729111) (lf 16846250171) (lf 1008913531397734458))) (node (node (node (lf 40134926016521) (lf 900799095143661584) (lf 40134926016521) (lf 40134926016521)) (node (lf 11585104751532957843482) (lf 17181409363) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1843297) (lf 3211569)) (node (node (lf 26939175854089) (lf 1144027563506122776) (lf 26939175854089) (lf 26939175854089)) (node (lf 13893165191) (lf 855771900063236116) (lf 13893165191) (lf 13893165191)) (lf 15638257865) (lf 3482023)) (node (node (lf 1279072873453092876) (lf 1135009369000722472) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 44535523156041) (lf 7852679219) (lf 837759151492251678)) (node (node (lf 103915460059277) (lf 9298167921729048674362) (lf 103915460059277) (lf 103915460059277)) (lf 2023623) (lf 2089087) (lf 138549404860480))) (node (node (node (lf 11476787339) (lf 94568603435032) (lf 11476787339) (lf 11476787339)) (node (lf 69823350956063) (lf 765699906710355976) (lf 69823350956063) (lf 69823350956063)) (lf 876645) (lf 3506497)) (node (node (lf 936836693155233932) (lf 900814494077878302) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 128107668906121) (lf 127554087092272) (lf 128107668906121) (lf 128107668906121)) (lf 15772246187) (lf 3506557)) (node (node (lf 8191210140077751713934) (lf 1135030259721961512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15101206735) (lf 16980549861) (lf 1144021518340046878)) (node (node (lf 16040386703) (lf 1144027563506122816) (lf 16040386703) (lf 16040386703)) (lf 14564368585) (lf 3162371) (lf 1144027568137027662))))) (node (node (node (node (node (lf 155653) (lf 1144030862041055299) (lf 155653) (lf 155653)) (node (lf 130854635782286) (lf 1144037459110920256) (lf 130854635782286) (lf 130854635782286)) (lf 680011) (lf 3293443)) (node (node (lf 1140957195) (lf 927828389891653656) (lf 1140957195) (lf 1140957195)) (node (lf 12819325087) (lf 1044923083607834632) (lf 12819325087) (lf 12819325087)) (lf 1990885) (lf 3408201)) (node (node (lf 10403094675) (lf 1135001674701570078) (lf 10403094675) (lf 10403094675)) (node (lf 8560262142083443769480) (lf 936846589766008882) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1639378441399517284) (lf 3441023)) (node (node (lf 15033704592) (lf 918836590108311610) (lf 15033704592) (lf 15033704592)) (lf 114912724066449) (lf 1040503) (lf 10939269160))) (node (node (node (lf 1597579) (lf 711647908646338576) (lf 1597579) (lf 1597579)) (node (lf 16308920467) (lf 9371954912317672259668) (lf 16308920467) (lf 16308920467)) (lf 2056347) (lf 3473689)) (node (node (lf 918828891648401540) (lf 116559775957016) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1614019) (lf 7674701293364533772296) (lf 1614019) (lf 1614019)) (lf 7852630117) (lf 3424597)) (node (node (lf 1677910023) (lf 1144001175226941470) (lf 1677910023) (lf 1677910023)) (node (lf 59928820162573) (lf 1044938478649671716) (lf 59928820162573) (lf 59928820162573)) (lf 1957999) (lf 1144021517400522768)) (node (node (lf 1324080283297005574) (lf 954876382243618894) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 102762974726248130400632900) (lf 8523833459) (lf 102265520652346))) (node (node (node (lf 13221798021) (lf 94567664189456) (lf 13221798021) (lf 13221798021)) (node (lf 16443220117) (lf 12617777247) (lf 16443220117) (lf 16443220117)) (lf 14832804045) (lf 3195173)) (node (node (lf 10671480971) (lf 123151745286168) (lf 10671480971) (lf 10671480971)) (node (lf 8412670172896167502018) (lf 936852085981970444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577798375) (lf 3514795)) (node (node (lf 483355) (lf 109962706092072) (lf 483355) (lf 483355)) (node (lf 61028197556295) (lf 140753864458356) (lf 61028197556295) (lf 61028197556295)) (lf 17248936169) (lf 116561319460888)) (node (node (lf 1342130966965346338) (lf 9371846811632964010042) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 778263) (lf 1711436586065756268) (lf 1144021520219095098))) (node (node (node (lf 900799099506311300) (lf 1134986279256588304) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9224227824150620029082) (lf 630578717843881992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1585320401457315920) (lf 3277107)) (node (node (lf 44533509398541) (lf 1144037459110920216) (lf 44533509398541) (lf 44533509398541)) (node (lf 57729259970569) (lf 1153055654958497812) (lf 57729259970569) (lf 57729259970569)) (lf 7315742795) (lf 3449251)) (node (node (lf 10551960965571011592206) (lf 116553870213160) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 53331750412305) (lf 9224480056519836713138) (lf 107212987432990)) (node (node (lf 1062944631225090188) (lf 954873077803057216) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510288981) (lf 14093884494345342271550) (lf 954873085252239432)))) (node (node (node (node (lf 548883) (lf 1144037463741677664) (lf 548883) (lf 548883)) (node (lf 167129056083984) (lf 8265096218100487585864) (lf 167129056083984) (lf 167129056083984)) (lf 1007643) (lf 3547567)) (node (node (lf 5167489029) (lf 1144001175226662936) (lf 5167489029) (lf 5167489029)) (node (lf 140200551866527) (lf 846766899026231304) (lf 140200551866527) (lf 140200551866527)) (lf 1990887) (lf 3375437)) (node (node (lf 5704425491) (lf 7527109338470707314718) (lf 5704425491) (lf 5704425491)) (node (lf 7181295691) (lf 114361827065936) (lf 7181295691) (lf 7181295691)) (lf 15906726061) (lf 13086752803)) (node (node (lf 417827) (lf 1144016571477246010) (lf 417827) (lf 417827)) (lf 15101206729) (lf 2089207) (lf 123158389325864))) (node (node (node (lf 1409392645) (lf 7379409277394614468624) (lf 1409392645) (lf 1409392645)) (node (lf 2007219) (lf 103363220594696) (lf 2007219) (lf 2007219)) (lf 6510321741) (lf 3391773)) (node (node (lf 17043571204103) (lf 102258876825624) (lf 17043571204103) (lf 17043571204103)) (node (lf 46734412161093) (lf 8781587002582412951560) (lf 46734412161093) (lf 46734412161093)) (lf 15906709733) (lf 3424599)) (node (node (lf 1237139) (lf 9371846796239801221150) (lf 1237139) (lf 1237139)) (node (lf 100344827939109294114947084) (lf 140750106181670) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943823) (lf 102265520603160)) (node (node (lf 1892519) (lf 1144037462198173792) (lf 1892519) (lf 1892519)) (lf 9003002018649834406084) (lf 16980599027) (lf 918841538850160698))) (node (node (node (lf 9597689991) (lf 837748699823554576) (lf 9597689991) (lf 9597689991)) (node (lf 1564839) (lf 17181179987) (lf 1564839) (lf 1564839)) (lf 778319) (lf 3162407)) (node (node (lf 13892706439) (lf 1008916274136809496) (lf 13892706439) (lf 13892706439)) (node (lf 8412670172895966150788) (lf 1153055654421626892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 3309923)) (node (node (lf 10671579275) (lf 139649520484392) (lf 10671579275) (lf 10671579275)) (lf 100949364644900102929432590) (lf 17248919761) (lf 138551552344088)) (node (node (lf 15772000427) (lf 9371864826031473524794) (lf 15772000427) (lf 15772000427)) (lf 103367511432038938879508502) (lf 1711436585663037532) (lf 113262784528448))) (node (node (node (lf 109960827576452) (lf 9371864802941729341456) (lf 109960827576452) (lf 109960827576452)) (node (lf 16980091067) (lf 720654014831771656) (lf 16980091067) (lf 16980091067)) (lf 141302345375905) (lf 3211583)) (node (node (lf 10035389090457605734408) (lf 86865713889310) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 99135754527523827993837576) (lf 1044925284241702948) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16846266603) (lf 3187075)) (node (node (lf 88521357615247) (lf 954873077803057192) (lf 88521357615247) (lf 88521357615247)) (lf 53331750363153) (lf 8389566565) (lf 954852741804097566)) (node (node (lf 11476983951) (lf 954875276826345536) (lf 11476983951) (lf 11476983951)) (lf 6510288969) (lf 9445881518900173848766) (lf 954875284275494988)))) (node (node (node (node (lf 1204357) (lf 711647907975200784) (lf 1204357) (lf 1204357)) (node (lf 1378164162030886946) (lf 9371873843126332932172) (lf 1378164162030886946) (lf 1378164162030886946)) (lf 1810635) (lf 3457297)) (node (node (lf 112711552835723) (lf 116553870016536) (lf 112711552835723) (lf 112711552835723)) (node (lf 17114325151) (lf 7674611221371986198536) (lf 17114325151) (lf 17114325151)) (lf 1925283) (lf 3539277)) (node (node (lf 5704425477) (lf 9297996769550045495326) (lf 5704425477) (lf 5704425477)) (node (lf 15772278987) (lf 1098982773421408318) (lf 15772278987) (lf 15772278987)) (lf 15906676909) (lf 837748700024881168)) (node (node (lf 1466531) (lf 116559775957056) (lf 1466531) (lf 1466531)) (lf 696403) (lf 206716105818200) (lf 11543273536))) (node (node (node (lf 9463472261) (lf 9297870661063897497616) (lf 9463472261) (lf 9463472261)) (node (lf 1548453) (lf 140746884276236) (lf 1548453) (lf 1548453)) (lf 8389369941) (lf 3522845)) (node (node (lf 43432789794823) (lf 954865381221548056) (lf 43432789794823) (lf 43432789794823)) (node (lf 117111747322053) (lf 720654015100207116) (lf 117111747322053) (lf 117111747322053)) (lf 16443613413) (lf 3490139)) (node (node (lf 1261021641035644936) (lf 8265096195010743402526) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8707854109071898132676) (lf 17181409328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1958119) (lf 13086752792)) (node (node (lf 26940786663433) (lf 927843783054721082) (lf 26940786663433) (lf 26940786663433)) (lf 9003002017000365523092) (lf 17114816747) (lf 954865381221621818))) (node (node (node (lf 1122313) (lf 8264979093723850162192) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 114354779979824) (lf 1531963) (lf 1531963)) (lf 1827023) (lf 3244331)) (node (node (lf 9346855575561) (lf 1144026463994478616) (lf 9346855575561) (lf 9346855575561)) (node (lf 15503794375) (lf 140748226936846) (lf 15503794375) (lf 15503794375)) (lf 7047258153) (lf 3195245)) (node (node (lf 837756402512576650) (lf 927843783054671912) (lf 837756402512576650) (lf 837756402512576650)) (lf 8781650092566125265038) (lf 140753462198480) (lf 139651063988248)) (node (node (lf 8633913990596238000266) (lf 8265096210403906191418) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 2023641) (lf 9445872513899808129212) (lf 116561319460928))) (node (node (node (lf 5033287691) (lf 9371900831738748370960) (lf 5033287691) (lf 5033287691)) (node (lf 1564735) (lf 7674512142180183867400) (lf 1564735) (lf 1564735)) (lf 9445746397716005126304) (lf 3408193)) (node (node (lf 720655664502898824) (lf 1144001175226744862) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 114912455598217) (lf 103365502828586) (lf 114912455598217) (lf 114912455598217)) (lf 16040943819) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 1144027563506122792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 123709085573321) (lf 16980549875) (lf 1135014319085289502)) (node (node (lf 16040419471) (lf 954876376337989696) (lf 16040419471) (lf 16040419471)) (lf 5973286937) (lf 17249067233) (lf 954876383787122766)))) (node (node (node (node (lf 1204359) (lf 79169132363792) (lf 1204359) (lf 1204359)) (node (lf 1466515) (lf 9371954907919625748556) (lf 1466515) (lf 1466515)) (lf 2056403) (lf 3293461)) (node (node (lf 112711552835717) (lf 102266124582936) (lf 112711552835717) (lf 112711552835717)) (node (lf 21475369008) (lf 882808890184990728) (lf 21475369008) (lf 21475369008)) (lf 8929278100447367282850) (lf 3457359)) (node (node (lf 116558232961156) (lf 927828389891932190) (lf 116558232961156) (lf 116558232961156)) (node (lf 59928551710789) (lf 140753327358060) (lf 59928551710789) (lf 59928551710789)) (lf 139104127590573) (lf 900827137522073616)) (node (node (lf 1315106069256880132) (lf 1008916279237279816) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1728707) (lf 2056315) (lf 116559775957027))) (node (node (node (lf 10000375941) (lf 79169132494864) (lf 10000375941) (lf 10000375941)) (node (lf 2007205) (lf 90170691575844) (lf 2007205) (lf 2007205)) (lf 1024093) (lf 3473695)) (node (node (lf 9731956871) (lf 109955995140120) (lf 9731956871) (lf 9731956871)) (node (lf 117111478853765) (lf 103364831576076) (lf 117111478853765) (lf 117111478853765)) (lf 15369543845) (lf 3408225)) (node (node (lf 1261056275853262856) (lf 9371954882630858309662) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8707854107422429315212) (lf 140750643232836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718439) (lf 112155286593560)) (node (node (lf 57727112224777) (lf 1144016568389730362) (lf 57727112224777) (lf 57727112224777)) (lf 680007) (lf 9372081034555501134010) (lf 1135009369000722467))) (node (node (node (lf 40134926082057) (lf 918813493921579024) (lf 40134926082057) (lf 40134926082057)) (node (lf 11585104749883086422042) (lf 17181696188) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 12986944728738600517712) (lf 3244337)) (node (node (lf 44531361898505) (lf 1008922871206674456) (lf 44531361898505) (lf 44531361898505)) (node (lf 1646665) (lf 140748226986004) (lf 1646665) (lf 1646665)) (lf 15638241481) (lf 3252619)) (node (node (lf 156136825372692) (lf 1144016568389681192) (lf 156136825372692) (lf 156136825372692)) (lf 53331750412365) (lf 7986896947) (lf 878304192522305566)) (node (node (lf 130304812884139) (lf 9371954898024021098554) (lf 130304812884139) (lf 130304812884139)) (lf 1630359) (lf 69827243663423) (lf 138551552344128))) (node (node (node (lf 11476885643) (lf 837756396002066456) (lf 11476885643) (lf 11476885643)) (node (lf 69823216705567) (lf 87970057420808) (lf 69823216705567) (lf 69823216705567)) (lf 876647) (lf 3522881)) (node (node (lf 936836693155233928) (lf 918828892587393054) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8560262142083443769540) (lf 134151156957232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9224444023324234301610) (lf 3539325)) (node (node (lf 123705863954577) (lf 1144037459110920232) (lf 123705863954577) (lf 123705863954577)) (lf 123709085573265) (lf 16980549845) (lf 11544059944)) (node (node (lf 16040583311) (lf 1008922871206674496) (lf 16040583311) (lf 16040583311)) (lf 15101272265) (lf 3195139) (lf 1008922877850550356))))) (node (node (node (node (node (lf 90119) (lf 1144030866671910996) (lf 90119) (lf 90119)) (node (lf 130854635749518) (lf 1144052852273938496) (lf 130854635749518) (lf 130854635749518)) (lf 1007699) (lf 3318163)) (node (node (lf 5167489035) (lf 954849988058529816) (lf 5167489035) (lf 5167489035)) (node (lf 17114325179) (lf 1071944681372106760) (lf 17114325179) (lf 17114325179)) (lf 1876163) (lf 3424585)) (node (node (lf 7748434236364146507923) (lf 1144008873956327454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8560262142083443753096) (lf 140749435043890) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1639370194860933196) (lf 3473791)) (node (node (lf 303139) (lf 954865387127341114) (lf 303139) (lf 303139)) (lf 15101206733) (lf 974951) (lf 4496818216))) (node (node (node (lf 1597587) (lf 774706006990241808) (lf 1597587) (lf 1597587)) (node (lf 16308986035) (lf 9372081013107238862932) (lf 16308986035) (lf 16308986035)) (lf 9224371956932425629850) (lf 3490073)) (node (node (lf 1171471) (lf 123156845821976) (lf 1171471) (lf 1171471)) (node (lf 1630403) (lf 7674728314962298044424) (lf 1630403) (lf 1630403)) (lf 7315693605) (lf 3473749)) (node (node (lf 2080563219) (lf 7822320294045380313118) (lf 2080563219) (lf 2080563219)) (node (lf 59928551661581) (lf 140750106165284) (lf 59928551661581) (lf 59928551661581)) (lf 69826438324303) (lf 107212987154456)) (node (node (lf 1324114368224616482) (lf 1135023665873649748) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 102762089264516544363790356) (lf 8523833451) (lf 102259078201402))) (node (node (node (lf 7231862348606289805445) (lf 954857688666898448) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16443023509) (lf 14966816928) (lf 16443023509) (lf 16443023509)) (lf 16980353237) (lf 3227941)) (node (node (lf 113810124955787) (lf 138546787123224) (lf 113810124955787) (lf 113810124955787)) (node (lf 7822338331541218279556) (lf 140750105968652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257863) (lf 3539297)) (node (node (lf 3959676955) (lf 116559775957032) (lf 3959676955) (lf 3959676955)) (node (lf 100949364644900102929465414) (lf 9002947964452679057476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17248936145) (lf 123158389325848)) (node (node (lf 1342130965958639626) (lf 7822338323837052616762) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 974919) (lf 1711436586065756252) (lf 109962102112320))) (node (node (node (lf 900799099506311300) (lf 1143993478645547024) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9224227824150619963546) (lf 846753704886501384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 141302345474209) (lf 3309875)) (node (node (lf 44533509398537) (lf 1144052852273938456) (lf 44533509398537) (lf 44533509398537)) (node (lf 57729796874249) (lf 90170691289124) (lf 57729796874249) (lf 57729796874249)) (lf 7315742763) (lf 3473785)) (node (node (lf 10551960982613777399830) (lf 123151745286184) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 53331750395977) (lf 2007157) (lf 900827138461597726)) (node (node (lf 1062952877763674252) (lf 1008916274136809536) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 5973385289) (lf 9445881521099734106334) (lf 1008916280780783688)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144052852273938467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 167130062790672) (lf 9371900862525073948744) (lf 167130062790672) (lf 167130062790672)) (lf 104576584825608356753915930) (lf 3178765)) (node (node (lf 9887797105876965343236) (lf 11543052312) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1564831) (lf 7674584199774221926408) (lf 1564831) (lf 1564831)) (lf 1892547) (lf 3391821)) (node (node (lf 1677893637) (lf 7600896314765679738910) (lf 1677893637) (lf 1677893637)) (node (lf 13893214411) (lf 127555966599272) (lf 13893214411) (lf 13893214411)) (lf 139104127639725) (lf 107212047581200)) (node (node (lf 1351843) (lf 109962706092096) (lf 1351843) (lf 1351843)) (lf 123709085524113) (lf 2023655) (lf 139651063988264))) (node (node (node (lf 2483134469) (lf 7526983229984559317008) (lf 2483134469) (lf 2483134469)) (node (lf 12685041829) (lf 950373879711924232) (lf 12685041829) (lf 12685041829)) (lf 8389402717) (lf 3440925)) (node (node (lf 43431850270727) (lf 900822184887795736) (lf 43431850270727) (lf 43431850270727)) (node (lf 55530505183301) (lf 9002947931467330224136) (lf 55530505183301) (lf 55530505183301)) (lf 16443580645) (lf 3359067)) (node (node (lf 10671546503) (lf 7822338308443889827870) (lf 10671546503) (lf 10671546503)) (node (lf 100344827939107644646129676) (lf 936852087995236394) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958123) (lf 102259078152216)) (node (node (lf 26940786663461) (lf 1144052855360962684) (lf 26940786663461) (lf 26940786663461)) (lf 8117540287063797563540) (lf 16980599019) (lf 927848738104918074))) (node (node (node (lf 11208302727) (lf 7379535378184181071888) (lf 11208302727) (lf 11208302727)) (node (lf 1368215) (lf 17181696160) (lf 1368215) (lf 1368215)) (lf 1040479) (lf 3211559)) (node (node (lf 13892837519) (lf 1135017065582231576) (lf 13892837519) (lf 13892837519)) (node (lf 1630279) (lf 87970460073998) (lf 1630279) (lf 1630279)) (lf 9076870068535266164902) (lf 3342691)) (node (node (lf 12550660251) (lf 102258876825640) (lf 12550660251) (lf 12550660251)) (lf 8781650092566125297862) (lf 17248886993) (lf 139646432731160)) (node (node (lf 129205167038635) (lf 7822347331036307374138) (lf 129205167038635) (lf 129205167038635)) (lf 1777875) (lf 9445872513900345131228) (lf 116553870213155))) (node (node (node (lf 1006739467) (lf 9371873810140984098832) (lf 1006739467) (lf 1006739467)) (node (lf 139100906021037) (lf 846754804398145544) (lf 139100906021037) (lf 139100906021037)) (lf 9445746397716005191888) (lf 3326271)) (node (node (lf 79724190736521) (lf 954849988058611742) (lf 79724190736521) (lf 79724190736521)) (node (lf 99135754527527676485877768) (lf 140748495519780) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726091) (lf 3219847)) (node (node (lf 88521357582479) (lf 1008916274136809512) (lf 88521357582479) (lf 88521357582479)) (lf 123709085573325) (lf 8389566549) (lf 954870333990141982)) (node (node (lf 16040419495) (lf 1008918473160097856) (lf 16040419495) (lf 16040419495)) (lf 794713) (lf 9408965512754617893054) (lf 1008918479804039244)))) (node (node (node (node (lf 1335429) (lf 79167521751056) (lf 1335429) (lf 1335429)) (node (lf 1378164161560985618) (lf 8265096220299510841420) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 2056413) (lf 3522833)) (node (node (lf 95117487743109) (lf 123151745089560) (lf 95117487743109) (lf 95117487743109)) (node (lf 21475369022) (lf 103363220209672) (lf 21475369022) (lf 21475369022)) (lf 1990851) (lf 3359055)) (node (node (lf 10182981044251920580612) (lf 9371783745845017919518) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13893197963) (lf 140750240350270) (lf 13893197963) (lf 13893197963)) (lf 16980484301) (lf 878304191582781456)) (node (node (lf 1315073083908046852) (lf 123156845822016) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 942163) (lf 1693418338862825560) (lf 13087637568))) (node (node (node (lf 10000343173) (lf 9371657637358869921808) (lf 10000343173) (lf 10000343173)) (node (lf 1548437) (lf 103363623149582) (lf 1548437) (lf 1548437)) (lf 761941) (lf 3359007)) (node (node (lf 87420906365067) (lf 1008908577555300376) (lf 87420906365067) (lf 87420906365067)) (node (lf 125907840344261) (lf 846754804666581004) (lf 125907840344261) (lf 125907840344261)) (lf 15906676933) (lf 3539291)) (node (node (lf 10330573011789929414664) (lf 9298113863140357341214) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8117504253868195217548) (lf 140750240579646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718415) (lf 109955994902552)) (node (node (lf 57727649128487) (lf 954865381221597242) (lf 57727649128487) (lf 57727649128487)) (lf 729159) (lf 17114816699) (lf 954870335869190202))) (node (node (node (lf 22541666230281) (lf 9297996761853464100880) (lf 22541666230281) (lf 22541666230281)) (node (lf 34638576115755) (lf 140749434413106) (lf 34638576115755) (lf 34638576115755)) (lf 2089183) (lf 3309867)) (node (node (lf 26939175854093) (lf 954876376337989656) (lf 26939175854093) (lf 26939175854093)) (node (lf 13490512007) (lf 103363622862862) (lf 13490512007) (lf 13490512007)) (lf 7047028777) (lf 3244397)) (node (node (lf 1812111373) (lf 954865381221548072) (lf 1812111373) (lf 1812111373)) (lf 8781650092016033906830) (lf 140753462165712) (lf 107212987236382)) (node (node (lf 95119232770189) (lf 9298113878533520130106) (lf 95119232770189) (lf 95119232770189)) (lf 1777815) (lf 9335178535360133824700) (lf 123156241842240))) (node (node (node (lf 9597722763) (lf 9372080975723843518480) (lf 9597722763) (lf 9597722763)) (node (lf 35738356244511) (lf 738678308946083848) (lf 35738356244511) (lf 35738356244511)) (lf 9445746397715736690848) (lf 3440961)) (node (node (lf 7674566190327676371080) (lf 837764099294576670) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 128107668906181) (lf 12617777200) (lf 128107668906181) (lf 128107668906181)) (lf 16040943787) (lf 3441021)) (node (node (lf 8191210140627843104910) (lf 1135023662652096552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14027448521) (lf 16443662549) (lf 1144001175226703902)) (node (node (lf 12819161231) (lf 1008919572671742016) (lf 12819161231) (lf 12819161231)) (lf 729113) (lf 17249050849) (lf 1008919579315667022)))) (node (node (node (node (lf 1597575) (lf 954842291477086224) (lf 1597575) (lf 1597575)) (node (lf 1990835) (lf 9372081008709192351820) (lf 1990835) (lf 1990835)) (lf 1728667) (lf 3375385)) (node (node (lf 774698310208405636) (lf 11543248920) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1597507) (lf 936852085713534984) (lf 1597507) (lf 1597507)) (lf 7315726437) (lf 3539279)) (node (node (lf 1237015) (lf 954849988058808350) (lf 1237015) (lf 1237015)) (node (lf 42336231399437) (lf 140753864228980) (lf 42336231399437) (lf 42336231399437)) (lf 130307497500845) (lf 918841536031588368)) (node (node (lf 11611185285) (lf 1144024268058640456) (lf 11611185285) (lf 11611185285)) (lf 1990867) (lf 8523849851) (lf 116559775957059))) (node (node (node (lf 11074117765) (lf 954842291477217296) (lf 11074117765) (lf 11074117765)) (node (lf 2007189) (lf 10738098224) (lf 2007189) (lf 2007189)) (lf 15101305045) (lf 3490079)) (node (node (lf 10671497359) (lf 112155286831128) (lf 10671497359) (lf 10671497359)) (node (lf 125908377247941) (lf 936836692819181580) (lf 125908377247941) (lf 125908377247941)) (lf 7449944167) (lf 3440993)) (node (node (lf 1261056275853246472) (lf 9372080983420424912926) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8707854109071898083468) (lf 1044949475376562256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114718415) (lf 112163272884248)) (node (node (lf 57727649128457) (lf 7822320309438543102010) (lf 57727649128457) (lf 57727649128457)) (lf 974931) (lf 2072701) (lf 1135009371618508858))) (node (node (node (lf 110510650499207) (lf 927820693310537744) (lf 110510650499207) (lf 110510650499207)) (node (lf 103916399583387) (lf 1044942872669478980) (lf 103916399583387) (lf 103916399583387)) (lf 12986944728738600517712) (lf 3326257)) (node (node (lf 44533509398543) (lf 1135023662652096536) (lf 44533509398543) (lf 44533509398543)) (node (lf 57729259986953) (lf 7674584206371291693076) (lf 57729259986953) (lf 57729259986953)) (lf 128108541542600) (lf 3375481)) (node (node (lf 156136825372684) (lf 109955995140136) (lf 156136825372684) (lf 156136825372684)) (lf 44535523155985) (lf 16846332147) (lf 86865713848350)) (node (node (lf 130303739125901) (lf 9372080998813587701818) (lf 130303739125901) (lf 130303739125901)) (lf 2023575) (lf 14093884496544902529118) (lf 139648916504640))) (node (node (node (lf 13624500363) (lf 86865713807384) (lf 13624500363) (lf 13624500363)) (node (lf 1432179870104240158) (lf 103364831543304) (lf 1432179870104240158) (lf 1432179870104240158)) (lf 942187) (lf 3547567)) (node (node (lf 936836693155217544) (lf 927836091842150430) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7969930299079227113608) (lf 17181179952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941613) (lf 3359103)) (node (node (lf 10805821584) (lf 1144052852273938472) (lf 10805821584) (lf 10805821584)) (lf 14027448465) (lf 16443547861) (lf 13087637544)) (node (node (lf 104465014505614) (lf 1135023662652096576) (lf 104465014505614) (lf 104465014505614)) (lf 761931) (lf 3227907) (lf 1135023667417153620))))) (node (node (node (node (node (lf 155655) (lf 1135030264486920288) (lf 155655) (lf 155655)) (node (lf 35737416572945) (lf 9371864833728054919240) (lf 35737416572945) (lf 35737416572945)) (lf 1007691) (lf 3326211)) (node (node (lf 1140957189) (lf 1008893184392282136) (lf 1140957189) (lf 1140957189)) (node (lf 12819325087) (lf 1098966279136378888) (lf 12819325087) (lf 12819325087)) (lf 1876131) (lf 3457353)) (node (node (lf 1220629) (lf 837756396404949022) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 104466222415934) (lf 1663051) (lf 1663051)) (lf 16980484331) (lf 3506559)) (node (node (lf 319523) (lf 1008908582655885370) (lf 319523) (lf 319523)) (lf 123709085556881) (lf 2023667) (lf 13086752808))) (node (node (node (lf 7158066364012550996100) (lf 6862900443329807499280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1548467) (lf 9372081019704308629600) (lf 1548467) (lf 1548467)) (lf 1810525) (lf 3522841)) (node (node (lf 17043571204107) (lf 138550008840216) (lf 17043571204107) (lf 17043571204107)) (node (lf 1663171) (lf 8560226073697495678984) (lf 1663171) (lf 1663171)) (lf 7852564517) (lf 3490133)) (node (node (lf 2080563207) (lf 8265042151815214858270) (lf 2080563207) (lf 2080563207)) (node (lf 100344827939109294114947140) (lf 103365233475622) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826438291535) (lf 11544059928)) (node (node (lf 10847144904496058220550) (lf 1144030865128407124) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 102762974726248130400632852) (lf 8523833403) (lf 107214866481210))) (node (node (node (lf 1006706695) (lf 1135001673762045968) (lf 1006706695) (lf 1006706695)) (node (lf 1098981675118133396) (lf 114359947386960) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 16980353229) (lf 3260709)) (node (node (lf 13892706443) (lf 139646432968728) (lf 13892706443) (lf 13892706443)) (node (lf 8412634141899923931268) (lf 1153029266142167052) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257831) (lf 3162467)) (node (node (lf 3959644171) (lf 123156845821992) (lf 3959644171) (lf 3959644171)) (node (lf 100948774286038799349235726) (lf 1153035866970128452) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17248919785) (lf 138546786885656)) (node (node (lf 12550774955) (lf 8265060181606887161914) (lf 12550774955) (lf 12550774955)) (lf 581655) (lf 1711436586065690716) (lf 109964249595968))) (node (node (node (lf 109960357789828) (lf 7822320286348798918672) (lf 109960357789828) (lf 109960357789828)) (node (lf 9224227823600260169882) (lf 7674476113383164837896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 123709622460577) (lf 3359035)) (node (node (lf 10035389073414974177288) (lf 94568603516958) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99135754527527676485877828) (lf 103365100175396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449960491) (lf 3506553)) (node (node (lf 10551960982613777399822) (lf 138546787123240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535388905489) (lf 8389566579) (lf 918841536971112478)) (node (node (lf 1062952877763625100) (lf 1135017065582231616) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 729173) (lf 9445881521099733975230) (lf 1135017070347386952)))) (node (node (node (node (lf 1106053) (lf 1144052854756982908) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 9371954905720602493000) (lf 1466419) (lf 1466419)) (lf 1827037) (lf 3244301)) (node (node (lf 95117487743115) (lf 102258474024984) (lf 95117487743115) (lf 95117487743115)) (node (lf 2089151) (lf 846767998537875464) (lf 2089151) (lf 2089151)) (lf 1990891) (lf 3457357)) (node (node (lf 5704458261) (lf 7822257243650597011486) (lf 5704458261) (lf 5704458261)) (node (lf 15772262603) (lf 17181409440) (lf 15772262603) (lf 15772262603)) (lf 16980484325) (lf 837748699420712976)) (node (node (lf 1368227) (lf 112161729380416) (lf 1368227) (lf 1368227)) (lf 14027399313) (lf 1693418338862825560) (lf 11543248931))) (node (node (node (lf 2483200005) (lf 7822131135164449013776) (lf 2483200005) (lf 2483200005)) (node (lf 12013838485) (lf 1004417075240370184) (lf 12013838485) (lf 12013838485)) (lf 794717) (lf 3473693)) (node (node (lf 43432789811215) (lf 918836583665713176) (lf 43432789811215) (lf 43432789811215)) (node (lf 42336097181701) (lf 1153035862943596552) (lf 42336097181701) (lf 42336097181701)) (lf 15638241477) (lf 3391835)) (node (node (lf 1302679) (lf 9371864810638310735902) (lf 1302679) (lf 1302679)) (node (lf 112713566560397) (lf 114361826410544) (lf 112713566560397) (lf 112713566560397)) (lf 17114718439) (lf 107214866432024)) (node (node (lf 22542605918217) (lf 900822184887844922) (lf 22542605918217) (lf 22542605918217)) (lf 9003002018649834406036) (lf 16980598971) (lf 954865381221548067))) (node (node (node (lf 13355786375) (lf 7527109330774125920272) (lf 13355786375) (lf 13355786375)) (node (lf 2023591) (lf 936838888017231908) (lf 2023591) (lf 2023591)) (lf 778271) (lf 3162411)) (node (node (lf 7600770206283894702214) (lf 1144024264971190296) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 5302198343) (lf 103364831592462) (lf 5302198343) (lf 5302198343)) (lf 1908841) (lf 3211625)) (node (node (lf 12550627475) (lf 900822184887795752) (lf 12550627475) (lf 12550627475)) (lf 8191291231262545068174) (lf 140753462198504) (lf 139648916504600)) (node (node (lf 12550758539) (lf 8265069188806141919290) (lf 12550758539) (lf 12550758539)) (lf 1827033) (lf 9445872513900345131196) (lf 116559171977280))) (node (node (node (lf 2885787659) (lf 8265096187314162008080) (lf 2885787659) (lf 2885787659)) (node (lf 16980091053) (lf 7674485120582419595272) (lf 16980091053) (lf 16980091053)) (lf 8302034753247350751392) (lf 3350935)) (node (node (lf 88520417992841) (lf 1008893184392364062) (lf 88520417992841) (lf 88520417992841)) (node (lf 128106595147973) (lf 103365234393126) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059) (lf 3375485)) (node (node (lf 105014166282383) (lf 1144024264971190312) (lf 105014166282383) (lf 105014166282383)) (lf 14027448525) (lf 7852564565) (lf 1008913529518686238)) (node (node (lf 12819193999) (lf 1135019264605519936) (lf 12819193999) (lf 12819193999)) (lf 6510288921) (lf 17249067261) (lf 1135019269370642508)))) (node (node (node (node (lf 1597573) (lf 94567663861776) (lf 1597573) (lf 1597573)) (node (lf 11289920815357025861650) (lf 9298113888429124780108) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1810587) (lf 3178773)) (node (node (lf 112709673787525) (lf 138546786926616) (lf 112709673787525) (lf 112709673787525)) (node (lf 175926223028272) (lf 936823494652854280) (lf 175926223028272) (lf 175926223028272)) (lf 1990819) (lf 3408207)) (node (node (lf 14295408787) (lf 900806791725056030) (lf 14295408787) (lf 14295408787)) (node (lf 8634004080183119200394) (lf 1098992669026058320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980484269) (lf 89619861864464)) (node (node (lf 1315106069458231330) (lf 138550008840256) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 679955) (lf 206716105719896) (lf 109964250415176))) (node (node (node (lf 11074084997) (lf 94567663992848) (lf 11074084997) (lf 11074084997)) (node (lf 2007229) (lf 140747018493966) (lf 2007229) (lf 2007229)) (lf 8389369933) (lf 3408159)) (node (node (lf 9731956875) (lf 1135009369000722456) (lf 9731956875) (lf 9731956875)) (node (lf 112713432342661) (lf 1153002877862707212) (lf 112713432342661) (lf 112713432342661)) (lf 15906676901) (lf 3318163)) (node (node (lf 1261056275853262868) (lf 9371900839435329765406) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8707800064226900869260) (lf 936856487249707076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2089199) (lf 109955995164696)) (node (node (lf 26940786647049) (lf 1008908577555349562) (lf 26940786647049) (lf 26940786647049)) (lf 974937) (lf 16846315707) (lf 1008908582051905594))) (node (node (node (lf 40133852274697) (lf 9371783738148436525072) (lf 40133852274697) (lf 40133852274697)) (node (lf 11585104751532957909018) (lf 114361826435152) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1826975) (lf 3178801)) (node (node (lf 44531361898509) (lf 1135020364117164056) (lf 44531361898509) (lf 44531361898509)) (node (lf 15503843527) (lf 936852086116188174) (lf 15503843527) (lf 15503843527)) (lf 13282128667113555558440) (lf 3285391)) (node (node (lf 156132396138508) (lf 1008908577555300392) (lf 156132396138508) (lf 156132396138508)) (lf 1712209) (lf 140753327947984) (lf 107213927727134)) (node (node (lf 130303739125925) (lf 9371900854828492554298) (lf 130303739125925) (lf 130303739125925)) (lf 1728663) (lf 9445872510601273245884) (lf 123158389325888))) (node (node (node (lf 11476770955) (lf 86864103194648) (lf 11476770955) (lf 11476770955)) (node (lf 69823350956091) (lf 747685508200841224) (lf 69823350956091) (lf 69823350956091)) (lf 843877) (lf 3473729)) (node (node (lf 936828446616682632) (lf 94568603713566) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 128106595131529) (lf 114359947362352) (lf 128106595131529) (lf 128106595131529)) (lf 16846250155) (lf 3473789)) (node (node (lf 8191210140627843072142) (lf 1144030862041055272) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 114912858284177) (lf 139104664461525) (lf 1144001175226966046)) (node (node (lf 16040583335) (lf 1135020364117164096) (lf 16040583335) (lf 16040583335)) (lf 15101272277) (lf 141304291885280) (lf 1135020368882270286)))) (node (node (node (node (lf 1204363) (lf 1134986279256260624) (lf 1204363) (lf 1204363)) (node (lf 12550824083) (lf 9371900865823608832078) (lf 12550824083) (lf 12550824083)) (lf 2056395) (lf 3408153)) (node (node (lf 918813498284261508) (lf 109962706092056) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 565315) (lf 1044938476770623496) (lf 565315) (lf 565315)) (lf 7852597349) (lf 3375445)) (node (node (lf 1677910035) (lf 1008893184392560670) (lf 1677910035) (lf 1677910035)) (node (lf 59928551710733) (lf 846768000416923684) (lf 59928551710733) (lf 59928551710733)) (lf 139104127393965) (lf 1008913528579162128)) (node (node (lf 15369347237) (lf 954875282731991116) (lf 15369347237) (lf 15369347237)) (lf 1728659) (lf 8389615723) (lf 139651064365182))) (node (node (node (lf 13221601413) (lf 1143993478645350416) (lf 13221601413) (lf 13221601413)) (node (lf 12684927125) (lf 12617777235) (lf 12684927125) (lf 12684927125)) (lf 15101305037) (lf 3522847)) (node (node (lf 113810124972175) (lf 113254932676632) (lf 113810124972175) (lf 113810124972175)) (node (lf 117111747289221) (lf 1044923083876270092) (lf 117111747289221) (lf 117111747289221)) (lf 7449927719) (lf 3473761)) (node (node (lf 1269787) (lf 102266124582952) (lf 1269787) (lf 1269787)) (node (lf 1695823) (lf 140751448539216) (lf 1695823) (lf 1695823)) (lf 16040960233) (lf 113262784528408)) (node (node (lf 1400875) (lf 8265042167208377647162) (lf 1400875) (lf 1400875)) (lf 679959) (lf 68727732084845) (lf 1135014320964337722))) (node (node (node (lf 110510650499205) (lf 954842291477413904) (lf 110510650499205) (lf 110510650499205)) (node (lf 7010609527555859234970) (lf 140751447679056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1585320401457348696) (lf 3162419)) (node (node (lf 26939175837705) (lf 1144030862041055256) (lf 26939175837705) (lf 26939175837705)) (node (lf 57729796874309) (lf 1153029266679037972) (lf 57729796874309) (lf 57729796874309)) (lf 1925227) (lf 3408249)) (node (node (lf 156136825323532) (lf 112155286831144) (lf 156136825323532) (lf 156136825323532)) (lf 53331750412361) (lf 16846348531) (lf 89620801388574)) (node (node (lf 846771849111306380) (lf 918844280247222336) (lf 846771849111306380) (lf 846771849111306380)) (lf 9076798002143725928598) (lf 14093884496544902398014) (lf 139651063988288))) (node (node (node (lf 7453250302387237781643) (lf 900806791724777496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1432213955031851066) (lf 855771899257929736) (lf 1432213955031851066) (lf 1432213955031851066)) (lf 106994141370981130044981282) (lf 3342661)) (node (node (lf 1543675923) (lf 954857689606422558) (lf 1543675923) (lf 1543675923)) (node (lf 8560226109437932765320) (lf 103366039699506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68726792478797) (lf 3383707)) (node (node (lf 15033704606) (lf 102266124632122) (lf 15033704606) (lf 15033704606)) (lf 123709085556937) (lf 1135041812513980628) (lf 107214866432040)) (node (node (lf 130854635782310) (lf 1144030862041055296) (lf 130854635782310) (lf 130854635782310)) (lf 1007709) (lf 3252619) (lf 1144030862041055267))))))
set_option maxRecDepth 524288 in
private def p24477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4c23e46d7852a1b5636086c30cf11a8e35c86638dfe1bf2330c0d302b1197e2d78659888e14542e946518506115c328465383a2126a328c12f169d11e613c84788c9f06ac12844ef89de18c2326c3ef08bd192e2ef86fd0dfe191e33882948c8b0b4418146438de61bc231ec44f04ea05140b245038d4e13be36186f90b89137e044805714c1132e35084c98de61a0a25fc6e30d4512a6226859d0346177c250c6f10de61c0223ec3a7026e11ee35086f30c3d11e6226859d03461bc437986370e0211de0b283c90bbd0ea614285e684270e9c105c6a30dc618b40ad41fb8b8a117c0fbcb670de107a62b285c483bb1b0c31e41db8de618aa0e1c6c10d861b9a0e0c295034f18d40d2c6ff0ce1068e2ce85c4832b056c31a81878dfe18a2051c451172101260a58172805b110c15983ac80530fd409d400b899613241ef40098b6a001e2c585e6800b17bc2f54003800a2a5c5d88a99174e2a340c2800301a2001c548802d154e06e425080290c821bac327865f0d8e012410b800b001204040e08a73152607b40f58aab14de12f406a847f14ce138403b803b15522a740ed809c80932a5c5d38a8d005a2a9c0dc80290c8a1b6c36a86410dd6197c327800517622a640c2847d173e29cc0038a91000603440028a97174e2a340c281c3152607ac53780d514ce00ec03b809d013e077418c8aa9094a1412016c02d153900c637386c30c4900b65d88a99046e2ab42ac8ba7151a129c0038a91000a131c5d88a99174e2a340c28a2d145e09341278213032e198c55286d7006200b2001c0031522001e54b8ba7151a06b45d88a99000a061401486410dd6192c32f81a3000e0842001ca9700922abc00186db0cb6082a024ca97153a00145d88a99174e2a340dc8aa7046a29cc0178101009101ee5d186408093131c5d88a99174e2a340c28a2d145e09341278211032e198c55286d7095200b6323819a8007001454b8ba7151a1914330802903722a9c5d88a99174e2a342a38aa9094a000a002c00515462ec454c8255152601240f580a301ee2a5c5d38a8d14ce29bc06a807b155212940168185030e083432d86db0c8a066a0c3cba7151a00140248aa317622a6412a8a9303d6028c07b8a9714ce29bc06a818703722a9c03d81ed04ea09dc55484c714ce28b4517824d049e065c5528337064a20b40ca886a832f12bc17784dc832b17b4211817880f72a8c5d88a9904aa2a4c0c88a9d145e13bc0ed807b049a05e441282751085061e0148a97000a2a8c5d88a9904aa2a4c02481eb14de028c53380d50c861bb432c820a814700145518bb1153209545498191153a094c5d38a8d014607640c38aa909be12940ca86450db61b5428185bd04e106565d38a8d000a2a8c5d88a9904aa2a4c0c8825301462aa454e8185172608d45394049800a2a8c5d88a9904aa2a4c54b8ba7151a061454881ad009229bc0f98aab097e06540d24049952e2e9c5468a91035a061402481950345061e0c8807703b2074a001c1850422000c0cd4005800a2e9c5468a97035a092c5484005974e2a340c28005152207a40fb81f515262aac53784770ca61b6c3228028800b061c5498ba7151a00a40d3864114de1bac0fd8004830f07c455584bf030e065632586eb0c8200a65d38a8d030a06540cb8029006200bc01684a5094e2a945398a6715522ab419883a8814713bc03b81dd03a502860508011014511de2738bb8834f01240c28479034e11dc23d8197176a2ee223cc1850c96193437586ed0c8219440cb847917712e161e883d317092ee603881c4976f10f41d74bb5973619025d9c2d5004d2ec61138a9c800b2aac25f84e7000907060c281c0975f0fe41ef4bad8a16126a0a7c151029e009a002c1890c96193c0d38005038917e62fc800c9757053c13145fb8bf6003230cc6190db6183a5d4c3f9075d2e9e1198a9c974b185c5d1c6eb0cbd189e09d860b8c16189a5d0c41f0671175e33086db0ca5173e2e784150bad0b2e15182ca8bff01bc0e286530bfe198410a46098da21412276c47f0c121b32275c4eb09da10925cfc1010421180630086628c1b2e6c30644bb8546010c25d82c6973b0a8c02184bb0591186e27781d2830f061c0d24605822a181430d4b9b8dd6193a19ec44306650cde19e8413066d2e660c68043097606825cbc6d5172b1b6c3224b93894a00bc0cd407d89f201f40e94b91887a0fdc2374b8f8dfe18d25c6c4b905852e2e25a85cc9713160c2cb8b8785321b843718674970b114423484670bca107c1a64b838dca2e0636c868696ff11441fd838d08dd2df6228836d061a0d3a17ac45316b90bbe17a82ef07bd2dee2dc85b709352de628d817916ef052c0134305860a0f4417f43a985460ea425c82ca89e713cc278842496eb1aec5b9c6f30d412dc60a5807e96df10d41d28b6d82b22dae35186e30c592da63158b678de61aea5b2c30906512d8e1e483c30bbd2d862d781c704da09925afc45106e62d76168835296b70b442288373069d2d66228837f087e11b25abc13b16ab18d437f861c96a7113c0a285a702ce2d462ef863d0d861c1a130c14304ad097627c842480f7097403d81d284bf0984211825e8a3704a40a481788a1b143428d849a969f05340b94b4d88920f8c214845e969710ac224836908b70fbc22d4199830a06625a4c03b013d) (q (ReplayFast.packedGroup 6 0x11443bd893f04e2290c4a5858b052217c45fc477b825e251c1e18283186630fc4a48219188e11a4232877b1296162c5e181f904a11dee21d888d07ea1dec3be8583187a25141cc80c9018630d41d78565034631262c98c1d983a1bc2623c477187e2524141894708a22234004894b0b0630f44a28c4587320fdc21e8c43846a08dc1d74c3f84d611de61f893f1282223423b88e7034f09d40908295034e18f223bc4771296251c2f984771296162c5514c418c8619ca61fc4771296251c61cc451050a17cc0044c2184f62d462268b5094e30fd46104477928211dc49f8a43889a169c53844779282160c4a3877b0efa086452189491872097c60b888d08ee239c097814d1866098c03c841b03d6032412883d30b1a2dec61e8945186a15f41d74c3d87ea10ec1c9810f0ada0e9c61dcc0f0b25192e226864a9873290c4a489470506239c61bc4771119290e10c85af0502098c0a688e704f2251c2208583089a22341fa89430242251461183f70dfe290c30e813697930e4c0878bc8986b046408b80269867115c097814d02f130c622285d4985f02240ac4c118b162a4e22a8c10928f251c549894a98230a146084c2d8b16309e22a8c0d8b520a3c6134a5b88aa0a142f78008928f160c52d894712820fb41e18c0d129209c45f7827304f2239c22b8c2c981b251c224894117e21ae437f86fd14b630bc13b8c0c985f160c2ef85a7181b09ac49f4a5b94b62a4e2c5845515260f0c0bf8183025e02f40bc84231819309e2f785e6984b09241234a5b928e2504224894b0b06296c49f85a704ee309252dc94b0b062a4c4a3894107da0f0c61389490bee2fbc52d827911ce30b6097814d18572f6c0bc4c278b5e309a614c14d14dd309e54983c30432098c0a6817e95272a4c13989470892160c140893f0b4e30962ef86fd0dfe1ae45f84bef889210b42ce8bee984718d437e81650816177a610c1370062164a60fc3f7128a2ab44464c1d8de61b7a60dc6310d861be260cc435021e048423e4b5196a2059260bc415082e098a5e4c56d074d290e083810f128a0e642bd83ae884f0a1400443c3884e250460b8451111a0f0c4a48a4311ce0504556894507ee11c460e847782822ab44a283f70242113c2c182790b3a177c23b86e30e052ab621d83f50ada2a32521c9410786252460b8451025e2f2449f82710b422c3c5218c1d14e3160c13b864a8787223460b8451084e0f0c4738943128a0fdc60d4a2d953205924a1c121028220de1fa8435021e2ab21e1c88d182e0f0c41b8a2d07f60fdc4a18069128a015c0878a7d046a29c2516c451084e306a1e1cc1708a204bc5e4893f128222341fa8c1907ee251421a810f155e18ac37986730c3e1c0409b83c3145930762f9894a983717d423841a5834a0a5a60ccc17084e11441c8846e982f25044a3844917e21ae436086ff0d8618d437e8679111a28b44738141024218f40b2893f04e609e44a584550b1630462da8c0c945b115c0978bc9127e28b414a817304ee108c6084c1581aa0a5a609c53708aa162c0024c0d8a6e17b25f1c10702b52ed628a833a945b09cc148894b0b06169c2ef4427884e28b4606843d0882239c4a2894902820f9c2b68a8d111928b64a08427128e11245f886bb0d821af437986c30dc618ac33c8621145a20dc4468be300520a6c14a80df04e60574207814111cd28b64a3844912822fc435e86e30c421b0436186790d761bcc31586b90dfe18d4213888d17c600a4029829504e6103c4738141176a058a207c417081e28b25f1c11d02422f8c4734c11929614dc2c585ec97c7105c2078be2981f2dcc36f4c0d825e115c20b8427087a11040b98945129209cc148856d1296302e2c184a8981311241f6842d03f519a63798668980f0e4c15583a2980b1b7c2c94c0380ea009a36ac6d505313006228838b07f611b233dc67d0cf51c16382869b8db21a6a5ffc51507120ce25fec10f0ada11f25fdc2c1004d2fe62d485e697ef015c09d4bf58af611142e8447787ea1b843108593026e15942b68477073225125f9c10f026d2f861cc857b17c12fc61f6842f08bd2fbe2ef86a308bd2fb61c8847297d7115c1458b4e97d317c4220847097cf015c0014be586fa0d4a5f1c28d02e52ede21f838508d911de083810f176e25120c3c15b030e11da5f0c445075d2f7e066817897bb10bc3264bdb817a060a54bc6710cf21bfc36186350d822a5c0b24bd987322eda5ebc64d02421b140b2863f8cfa18fa5eac42f07de193409b8bd38d7a2f463718620979f1bcc37885c6979b09ac2e84bcb888216bc2e841c1838205920d2c1a50df92f261438b4e945f28bc31a4bc78b6616c424d4bc5873a16c42b14bc388aa16d414585ec978302fc1a74bbf8732110c1d74bbd87320eba5ddc2b307552ee6040815c976b02945d8c15d174f02040794b9187320eaa5b3c6c30d812abe0a1815a955b04dc555c15b1553076c30f4195828204840ca8164954f2d5409b4aa5824218f2035c12d05aa0f7a034c069001e01aa551c4550a6e0a4c2f54a998c6a1bfc3388296952f0ee422f4a93851e252a548c5370bc92a3608782138726084a539c5a10b8929be10c826294cf14a4297849a905b11344164a2f8dfe1ae223bc44d08ed28b60978172905b117c35c86ff08ef18d437e847688f310ec23c447d87d2) (ReplayFast.packedGroup 6 0x11dc3448849185a30bc4cd8c2f175231ac2208c4c9753262c44d894511e9212644f884894c71104473484988ee1a240048c2f1092266e2fa8c6d13352126004868908ee30bc22b8ba918d6110423688e7070a01a40508a43115226744248c5300b6081c5314c6b98d6266a5d4c009185e115c44d8981130e016c220846d11ce0e14034884101422ea44c14c2f985e11241f68bf10ab61b0435e88a9133a1b0c371805b09aa1b9c3108c7598be04ea617cc2f1301141e283849a96bb14e45ae4c73930e31c652189aa97e716a45f94c6f8ae615e45334c6d930e31ae4d584d507e2160c2d3827718d3165c36e8c678dfe113437e85de97db13545f645ff87da156e0a1842f0892169c13b845f0d721aec37f86f30cce1bf4315825704b2177c2f08aaf02ba062c080855b09ce17fa617c3eb0892262c5f884d50b062fb60e18596979b2f440994ba9811229a2537c42f105b169c0a1827b105a0ee41db8b508c370e7c1ef447780121a2430d89950bea11dc4cc85a9185e001c47b447780121a2430d89950bea110444e83f512fe050c22685a71452239c47b8a6f024209ec23b4a29913a0024600898d00b60fd4421806917522f341bc83850d0226444c780a10dfe10e418480890d5a28a42064ba988a211b41fb8993072610d408781330c3a187c37f86f30d5a18ac350840d02b20e94183808101120aa419a898e91cf11440bd8bec8c37227430d8999113e239c47b489f8b5217bc003461b913a10bc22c844907ea25fc0a187910b4e160c6338bdd11ee1ae436086bd025e115c37f86c30dc6227c35686fd0dce18842ef85dd0b2e164c5d482730a46133c26a8565077e2634206861b0306210c0bb8055019a04cc4c8810f0612264c4c783f91775186e22b80bd071e05e410185510296186a548c5a908aa162c5484c6787da169c13d882c9783115c16883771781318e22b8c6298cb16a4003c4570522001a631c29302e52d7622b80cd16b9310e1c983a497bf133c26a85550a9e26341ab838109fa0e3c1ba898f1086264404483090655227e21785a7089a115c0a18417088e11144c789930726117c35c86ff0d5a1bf420685df061209cc5ef89908dab310c14d46898d121b5422081610bea31341fb889f0b5e09ac2e8856514b622a460c89a6913f1b543448161088217d444f8c4d88a211c423688a1872205f244fc6d507ee0f842fa844118021a2462685af001209ac2e886590aca160c4a28593113e228c45086df072610d415586f30d420e8a630c435021e11f2516c44f1459317e1e4859698bb076c3394c4d8daa1a240048c2f913a05040b08c4d07ea29bc30f86230c4a1bcc36c86c30c561a1c3738c2f0be2165c2c18998985f22741fa8c4d088230bc1fb899318b710d41e14c2f913a1144238846d02fa0d5c1c6837b131a264402d8c23859e0bb25ebc439185d2f366008379131a30dc4c84213886a084a36aca5b00121a245e686d5135622944a2c2790b06113c09083f5128a308a574c1bd00511ade3328603801a1adc3014a7f885e0504412c44f17ad205e09081368dab20943448bcd02c205fc2f78689089e2fc435c86ff0c6a1af4371862100120fb40a085af050209ac10c8c1704be064436a88a9024204ec0b1805300aa016c052884918b2267236ac44f17e21b0436186e70d721bfc31a800907da05042c182790b2e164c36a816509aa159410381bd0372048444f85d5102e29fc574850f00be068262cc38f01f52096344816102fe209262bc08101ed315602a813a98a7212404489a098a311542134c4f850204f260fc6f30c5605725f9c273183d2f364ca83ed085e1a24227800908be1af43718621113a29be0908ba891cf0fb4227812117e520961358b0e8d13239c2fa88e7111a23dc2208451001229bc0be88250d1211ca537c8e7111a21e453780088d4f1b0c3534a6f87ea110422885af18020e4447c846d00b60fdc47f8393086a043c099861f0de61a845e683a691fb11445f64689840e0d5c6008379070a23e447e88fb00b230dc044868901d6185633e86148d2b1bfc34a413d8b5e09ac5374133827a0ee4099488d84d62232626c44109aa2634625c5f518012f362b28bcc983f115460f4c4788160ffc0ad4c43826e2f4433a48e784d6239a5ddc399177503a6044835d01d130fe1cc802c986f13541f88059059e0d841764c298cf60a6a60fc5ef000d239e52d88e68dab112436a4bf985720eaa5f9cba90c421b8c35e8bdc975304dc09d8107021e016c4c9898d169f0e64222857b1751252e141812f029a115c6158b4e92930fa45f948e78012239c4cc89ab120a11245f886c10d8619e41438c330536081c05e884891cf11342c188e70502252448083ed17e21b0435e86c30dc619e437386210b26165c2b2817f053621e400481bd03722904573813d173208e4114810f182e0ecc47f49498b5e30a24a3c2070535251637f86710dba187414c89418b2e06f409d493f86ea0bd236ac6d517e1239e2d788f70efb05343be488d829a16bc3bec28714dd1dee2d08583184111de5aa81648013250423b894708a2002449f82711486252c2c585f10b522a421e1c10f02b500263bd88e70282250423b8947078630fc4a48c1f001211944468aad128a0e6462141c1889e0702004c281128e11440048c3712951dee4a08477128e))) (q (ReplayFast.packedGroup 6 0xd5622983548bdb11542f645e588aa17922f4c4550bd105de22b817682e3115c0b8417388ae05ca0bac45702e9179e22a85e68bd711542f5437f87f60dfa326c283186501f60c8807c8c930fec5ac451b88ae146a31ac12f051a05e622b81788c570b4c1ef462782c610241a3445b87de112409d8bd308b5189631386c48c4706ac2664621806601822dfc3990aee2fe22b8c5770ae2299a05cc4d50171165633486368a5f13f419b437f88a210fc1bf846e8a5310ec1d5452188762aba27fc6c30d21132635386f8884f11445db43af859e2d9417484c90d190eae0a0815a8753167421d85c483f711240fd428b88aa16d41d440b589960b9a016c2ff132e10ec004889d005a02d44c983f707f226544c681558892193436086bd0d861b8c3738621157d02d656386a10de61aec05a898d07f6265409cc44917b902d602d84d5016902e61cc805b07ea18d41e483c50276188c31286d90d861a1c37382eb0b320aa42b283aa805b00b444e852108aa0bfc4cb85f3084e25fc0a180b9180210f4556899281730bfc4cb852108aa00b42f9842712fe16840a18271001222744c6805b09aa02d44c9843d08da0e440348a2b145102d61fa810f158e02d435083c90de6187c09c40b587ea15b4563808b981e1652016c2ff132e22744ca844917ba1aec37986a1158e264c1cc80090d821b0c37386bd0dc6188455f898d0de218ac35c86ff0d5a10ec297818302fe0e3c045827112fe050c2d0815b02ba171c083802d131e0c7c1918a570819022e004889d05fe265c2248bdd0d821b0c37386bd0dc6188455f898d071e1aec37986a1158e264c1cc868d0d721bfc35683f50a4211543c787910f261e54294828b029a134426988f70b2615942b380b5075e0ec420982a917322f044c88843089210ec184835b06520c9c04585bf09fe11fc366866f0c92066c5278add02aa103205ac449020e045c08c8bd5023a05e405a80b9004d23de29085810a6e2f0a297c2ff132e22742248bdd0d761bcc3508ac713260e6400486c10d861b9c35e86e30c422afc4c686f10c561ae437f86ad087614bc138897f028616840ad815d147e171c2068107063e210e016898e8a5f0bfc4cb889d08922f7435d86f30d422b1c4c980090d821b0c37386bd0dc6188455f898d07ea148429488f717aa04ec083852f00aa0e3c421452f8732002444e8abf131a0fd429785930aca2e341d748f7823a04845f588f6971b16d41cc84550f221e542c58285043217b45e28c1714ce08d415c83b08a5f133c1fa8009079204ec02981bd03760c145cc8ae48a5316d42248bdd0d761bcc3508ac713260e6436086c30dce1af43718621157e26341fa84550f221e542cb85990b020f242b28bd5050a041c2f68219076214a42978bc50572126a563c3f508762f2255fc3f500b6135463a4681881a1a0437f86ac88bf112422f49998b423022290c2ff132e00244cc844d0b0622741fa8c3d132614841fb83f9132a26345f68bdc8a4326642c182ff132e22740048c3d13260e641fa859d08762f7c21e8521157e25fc0a186fd11ee05ec42180550ef6041c615477b955604ca37ec1210ef514862c182ff132e22740048c3d132610f41cc83f50876148442180550c6a263437e85930aca0ebc5dd8107131e04cc044861f0de618ac0af46fd8732167421d86df0dce1bcc36186f10c4a04cc0838c528c6b0e641fa84d50062165c1e386e50dce1b6436186870c4a0bac09982a9020e0eb2290c00905fe265c2c18c3d13262afc21e839907ea1674226843b072205ec47b814102422d441398031131a2b1c2b283ab075e2eec15c8107026e187431286ff0d8618d437e86e702c617742cb80a50a46133c101855103a21482563c59d0b060fd45c6403187ea016c26a813b0062165a55fcac701460e441c2838b0a9a210c4c780a1131a022426a8abe97bf22741fa80091332160c17f89970b3a113421d89950bee2f7435c86bb0d821bfc37986c30dfa1a3437385dd0b2e148c5ef4c5383d20eba625c43f06da0cca617c42109f530ae1d78565171930362c1859d08760f9c2b68b8d8b261b7c37986f10b892b2e36f858e958f11443ca847108ea10f421f83910716264c4c780a1108626342b682ab01122b1c5c68aca97c3113c0908164928f10d40878aae90930d7c61146898d821b0c33c829a8d0b041c5de467d8b5a16ac24d455b882e108c2ea45078dc61a121d2c393021e2abc5b583a488ef2f4c09943cf8a1e141a17fc4770d12002442483cf07a630341f083d1128e0fec1fc82ff18e21124217855b1152269c5f8810f0d8a2abc319c67d0c650bfe4c5889b130e26142c1842f0726043c5a686bb0d821af437986c30dc61a843738621074a165c09982a9099e014c02a82ff071e21024a3cc2f128e31ac1fb8a43115226744d38ba980b6260621a810f02662aa45574947985e0f844c5889b1302261c2c1805b09aa0fdc2cb89850dce043c36186250265212623b868900122124616899b128e31ca4cdc4411895251e2248459085e266c4c5889b17520fb45f885830d761b0437986c30c5619e437385930aca04bc1468be1128e115c05e8179027e10740ad8107021e0ebc4c24be1851a04bc22b84171856103a4cdc42f08922fc452186bb11521bcc3158aaf020e043c5f089a6928f251c42048498012) (q (ReplayFast.packedGroup 6 0xfec1c684749a1305045f04d07870e11ca682c0890872057261dcc3b0745340e1c783049a03145c0f344c587da1312553c121154e2f8267fc3ff08bd13161f383f511b5130e26284c307bd3386670845c98870aac6214cfd8992068a0e1c1c308b933ee1fa86ab17a2165c1e4813699f302bc6774cb3855632ca67bc37908e533d61c2847299e70fec2384cf1828610ec0ae4cef956629ac06f8acc875710bc1d54cd5885e335423142cb85960bea676c5790b9d30ce0a1815c8cb3266c22083850a2a30cc32c44a18b3a09ec4c684a10bbd33ae291854e99d3160c673c1210d8133965e8894899c72aac09a4ce198ce1ae266fc05502652e9e223851506652db608786e091ef15b44c6489d8ada164a337c56d0b891986090814107d2043c21a889d074e1a7c3548b8f0c6619840b1432782862ab2158c3e5064d020e090814116da2b1c47b80d3174d00360448083056219bc0064cdd80f2009a66dc0cd06a933665b4813899af043c21a813919ab1aec0ed83aa99a70de429c855499a3104c2364ccf86de0d42165c039059533361538424999714dc2f54cc7998e0e8a664c081198f0aa419a4cc58a6a0d32661c1a9004d33062c18592997f015422d4c8d815e32341a44cbd83a2099265dc0af02c532e61c280a2996f05040b242e785ce2e0e5c1858e996b02bc5e44cb388622d9435283a29963022c1d14caf8cfe1a2a656c5a10cfd32ae21f838508dd32a63148b8f0d2a32466488162983f307c34b4ca796d2117a2dac5b50bd93296168834c96bb076c3218b5c99470c2433f42c5807e0b12650c4210671327e1678790972710a41f1836505562e4a5cccb99074d327616484b50671326e0bc8c99818603240134bc186de0c345e04c978b5e09ac2ea46098d66182264ac4e30cfd324e29c86c2844b08941ce46bf8d361afa648c3c7068d323e1ad8790991b10240b14c8b84e6179a632c5f118c9322602b8132990f0aa41944c85815e1b1a641cc3b074d320601f82c698ff14e41a64c7d868a1c142ee462797a2189a63dc12f18f5227644e83a685d3141c1744c7b851a05ca63cc3f30aca0ecc1548be997d20ba263bc03900c531d62c582910bd931c61958c6d8d1e18ba635c04b00c5317e34d863a98a70f242c94c47899e0c0261ec03900660cda619c41f06720ccc01f82c8985710241944c21861e126a60bc587043a0e72607c4070bb92fe620585de952317c454846e787ee1b9a367c49b062614ac1a646b58e02190c4c645038b3a10ec2b68503158d135e25e849d89c2127426b85050d6a1b3a5f8c59d0b061772527c10f149d2fb6019833497d714f41a84add82562b72313c6390d32189a5f4c3c702752f962d38bdf8b06177a5eec2a9066d1a162b2868497ab0b441a74bd38b062fba5e4c2cf068d1b8e09886e2974f2e9c34f4bc581820d425b6c43b021e2db45634bc3824205040b14bc18a720d425ddc10f18852dd6214856d169a2dd41d14bb7885e117c0a086b9174f2e3c0b14b9f8d46117a5cccb730d76117a193c2ab18860c9c352c68f0d492e4e6218b73171b1aec22e40b588620aac05a8c4296f304a40134b6f8b0616742ef4b5d988e17125acc0a5174d2d4e2bd83b295bb086c0824a9789720b1a07ac081014a03d2546cc0f0745298e186834c949f0fa42b68433074e11f45b983c9180928ae2048346945302940b1499782520412265c4cb05d11ac630186b0908717c442149958b16179a4c9c5f118a126461fc8bbc931f2f4435583f518be25224c6c43b14e525fe129827091ef0fd40878ac7113b11ec09a479382762f443c948438b161e562d485e68f271af410b479186120d123c7cb91177a0464163460f8c1e023237fc0bd0c99183e2fe860e8dfb0b4417d46f380ce1bc601a803907591bb6098804f07bd1bae2b2810707611b9e21e846c8dc704ac01346278896189a370c44917a9065622781948db710d454646d988922a5a369c45716f11b2e1c98b6e8d93051437e46c784f62d4a361c45317c9118e2248bf080d7115c035400588aa00120c5c18b173d06160c28b9282cf113c0b342178892118a10ac18b042908460c58216838b062c108418983120712158c29f0561066e0c2819a868f112c1a343a787260e9a1d1c3930745118622484608bbf11342ef4163889e058a0b4c44f02d1178622685e08bbb11342ee434b88960d2a1a2c44b06890d2622583488d5b1b0c35646318d8618c22fec6db0bf917ee37685fa8d6b1bb4369468f8db21a3a309c6d90c250f2e37183ca8d571b8c37046078de6181a33fc6ff0d55199e37f86668cdf19bc33f46b38dd61aca2fcc6eb0bf111fe364847e8d671b1c23f46b18d9611fa206c6b508191abe358840c8d5b1acc20646ab8d5a1032303c6af08190f2e35583ca801b181c00645fd8bfa0032366c5830d83169c0a28c2082cb113c0b246a187de1176224845c8d230fe42218bba8bc711342f145bf888a16fa346c5f514c51a1e1ba8b5c8093115c024456388aa2fa2161c2a305850b2615182c8873b0e742b14105873e04120d0c18d034111ce228847288e31144238446f88a211ba236c45108d90ece1cc83b2875b0e641d643b187320ec218bc2a7062d0b1615182c4858f0a8c163434f88a60d3a23ac45108e9074e0c881d286a3114c1a8434d88a60d321a9c45306a5) (ReplayFast.packedGroup 6 0x37f61478de4970f2e1c2c94c4184e6374227cc27514e6310414a431784ca13e418b4dfb86ba2d926efc14504ea29cc3778b8f1ac60c1c6ef81669bf309e45b74df7877e181a264cd0d119e132446f4ddd86ba0d1a196cddd065932d61b38309196937d61fb8bd89be70fec168837305f934460cf81e097670a945d943cb8bea344216ec2dd079537c61fb803b1b7537be2c18d8485970dcc16883fb059619126f6c37913f137ae20f8de98b160a3c2f64de780ae02bc16786270051332e2c5828f19952fe61fa858304f22fe26f2c5f31995378e29c8550970b17cc29a837919ee2e142364de18be630026efc0a516b537761548ddb8aca35826ecc58b051e17aa6ebc391014537562ce85a11375374e2ea8c170a19374610c8d0e9b17362c14a4dcf8a6e17b2684c58304f216742ef870703ba34226e6c5a90bde34426e5c6cd1405372618486950cfe0eec3c84dc79b8e26dc13c89da9b8f09d413d8a029b4714d46d14dc5918609d445a4c8387ce320a449c89300b220726e1c2ab1165370602b894e9b7f01a4544498393060b0a6dec5830b4e09ec6344bf98b261b745c7866317f22f82240c481090616ea6ddc3f717b22a5c47d42f385e61bc41634db9831a06440ef4db7835209426dac583024200c26d9c0af068d36c602580609b5f237c15588ce9b5b048465d407d88aa01f403b84250b66074a656c44f195936ae02980fa9b530d6c6914da79af6164a6d2c4fd03c9368e1be8350978b0df429c8bc49b4326fc26a89569b3f114c1688bae9b3b160c0184d9b8a720d4a6ccc0cb004d365e42a8c5512b136560fb8a729b271aac66042f586ea0bd26c8c19d03cd363e13d8be49987081466182029ae30dd46b845918b1a0b4c311431b8c862dcc21b83e70ada0e8c18d85908b83072c0d5849a86370c6c2e049918aca26426c6c42b1a39307660e83b69b1731042e14d898b3617b2322c3fb06e619125c4c27918ce0ee45c44d8798820a6a323c2790c8e360e5c786631b05361613c81c10816192a633c58304f20a6451686710816319a6c1c27917be102c5f041a584ee06946b44d81966611ac5974b5584ea04846a08b55005135fe5c7866302ce102c5ef4d7d87ea165a3cac5f10f2935ee60e85c09af314dc14782049aef0a941cd83de9aeb023c04a8026951b0f9c5464051817606a402842d58902122426e405185aa01426b9c38b08dd16461c984310c0d08462b785690422180423f43b78b220edc2cc4d718a723292546ca8d0b3132b60a28cac8ee31dc43b9802697ab160c13c84a886ef0ddc5ea42f58a720bd26b7c12f051a05da264c4370ada0aac53984c9074535b61e8846e9ad70dec23783d107aa0d3c2108170988710c462146598bea196262ac3f518a902d61f280b4806b00d40304b7587c62dd223cc14108f12e2e21f8b8a818b0c540624d0d87ea3432631c12f18c523ee1fb88fa8b7f0fe42df4d698b4e09dc5ef4d678b5e09ac5fa4d65841e096c0df81e5045a078a5fec43b17f92a6654c81669a430d4c1a882d91a412ebe1cc8bae9ac72e3c22785a10c7a05141df867e96e30c245b84c4b85460a9c6254d6187ee10f45c84d5f85460a9c21f838706653576052805301e5356e21185d29ab309ec2ef8d57879205926aac389174d354e2d78424974f0a8c1538ba6976b0a8c15384471769354628b826f0b9d172e0a185ca9a9f1f2415587d29a9b1fc43f482ab10091bf61ba86fc9a97148c267854e91f710f41d646db811223ea2e5c3e90db513c626084f10935170e2e183ff0b9528be2308a2f02cd14ce1ff840b104914b6299852d093535264b1856d12cd351e228845702fe2912526c19103a612440134a4588aa11445268a450bed351613c82751171350e2ac82109a8305145f041a1896200dc0d04a4585fe13962728a44998707246614d3f8a2e1752272c26f09c934f619388c689cb114422b817f08aa11442fb8a4c833713940c4407b80f6066a69dc4e10a0929162288457148934e613d896889cf139c0c44d3781a2027a522c17f148934d613c895a9a67050421781589a630fb410b4b97972e14125b8c2cf06be0d1a298c0cd0c9901d601980ed00e90bde29882d7069903160628b7080730bdc2578039059134be1d38b6b17ad34b61f5835f08b918ee1f5863a9a570fac10b4d29885e1b5c22f4983896a12e42e740138026027a0d8c1b1036a2c82420c8410112260a075c08901d52e2e1b6846c8aef11142bb8b8b17212e360ed8b8c8387070c2cb4471807603f20afc43d07ee11c20abc1570802057a693c3ed08bd1736222850f0aee1732692c10702e92a8e1e98aa29a4710ac22e469b807e01d603a809e8083010402183ac8c7710b422e44038c761a6c31c844f015e0b3c1e58403068d04de1fa81368b1314dc2f585e907a6162420a83ad177a12e45e34d21862a009a61fc35306a20f6c5bbc42102f105d61fc8c3e807700ec01f83ac825b34640bb8175025a2dda68fc0b70176009a68ec3ef08bd346e20f83328d4328bc35045958b2a095a68cc149025205ca5ccc4291731265e0a489969a2f164c60e85ca810f071c0f2400d810e003268ac6bb0271344e019809e94e315945384d118a2e174a687c1c704bd2de60968b789a0f10fc6834d0d87ce0fc44644ceb89fa33aa61dc56d187533d621f8cf49a17)))) (q (q (ReplayFast.packedGroup 6 0x3c4ee858b022a09cc6f24115801e04545138c1113b2069c470411587da003c08a88e514fe138c13989dd0432062e68789ac822b162c1f6800f022a138c54988b6822b162c23186bd17a21aac35c8b8f0d7610bc0a083ed02422db453f86e10c7a058c08380a515260484014858b001e113c4ea8e11082a166c20f89591b2e016c4e0817507f20ddc4e48bbd13a215941848593077a181a038c4231c35003e00780710bb217dc5258df90e1219ec38381dd0e02190c0ed859d04f2113c0a0847908760574294859902ca2f840b386070ada171c015806d024a0c7c08a8619011903fe080832080e301c40d383f50242003c227814108762ff47108107021a042407f85d70bee062c70e86b90d761af43628b8f03b6190c5e8867b02c6057409d829b014a020403680d500a6011c5ac88510e221c5438787131c3635e415085f90b3606ac42788410c82171c7098bc7030a067c51d418b801e175c2fb83f51c42041c0908bfd034e274c0c589c702ea26fc70f8987137e386c20f84150a320ce44ab809900b6214c034820714f5062e00785d70bee04840a08e1b0b36069c4ab818b10a631545548d04831710ec0a081a707ea0484227818b09f3095c31b861f0993058c09d80a51b55095e21d81db0c8605742e3831f0646291c303418b92ae0df41c7854d139e26fc6d0830900b6292433f861d005103fe0078e090bad01c63028257001e01c426480fe80e32c3c66a8071031503fe30280fe80e30fb470e86bb0c861ae43338b8f085a01c212bc00f0bee095c2b684c91812166c70d44c98ada10ec27c88b484af003c2fb80ff07da095c26484e384ea34a2264c43b02820fb470e86bb03b605740408cd5020e1cac39788b30543110c1f68e1d0d76190c2c585371c36166c20f85b10b6630242e3856509fa2efc1d9833907a20af42a686230935095e1f68e1d0d722e3c35d825704ea16841504257887605041f68e1d0d76076c0ae844f115e1af43558e1b0b36223c27183bd147e28f42cb8233037228ea07fc43b0282003c45a8dc50b4213240ae8529005603fc08a8617174605042d084c90a5203fc21d8e0d09f219c42b38667042a095a07fc0ff02021652302c60518a22c3c332c269115118160078e088baf069c1fa8e2103162c3a297c10719f5138e35c86bb0c86384a0c5c237044e08cc58e8b0515da15ac017c18b005e01ea264c6330df618a43338b8f087601c60a082750b4229cc6b1863d04b2059c12b85c70ace138c09280710bad0c863028664801f003c684800f1bf21c2433d870703ba1c040ed82790642132465c83850a5e20742ccc1410876057460a81668a5f050421d815d1c56059a264c00f064237e438381dd0e02167413c82a18c86076c227814108760574294816502ce171c036802b077e04940938607022a0a8418f86170e7617e2190c4330ada2f52007c00f06fe10fc1c28cf5014617cc19084c90242069c5fe89d68993343446f88b9086615b40a28a73195a1be4040863102b90c860078385014633d42f984c902422ff410c81210282070413983208993003c1c2837f0146343467a85f311be233c0a084c909aa2262264c56d08662a342cc82a90dbe00460ed864302ba170c040852e801f2e9400788d3024200440518dd706ae0de41c58de680232ff450c400f974a003c264801094130a0468744c9834e04840a08bfd0382275c13982190643343c4d34011886e237c0a0856d00220e2c19088b91c06377c37788d90612358a190c8df028222a42b683e7086e09a46208b0b06420702008c8df0ada0f9c21b8daf09920e8c45c86a9097e18cc37a815d0b86022419188a9104209a41c88b0a801f2e940518dd706f20e2c60f83f5014610f41fb81611c42041c5ec88fb1b7637c42be82f3001e00440678a090172137c41f4a0990d233e45044c1f886e208446c88cf0282307a687c2691a1d38be01d809e9c5b0aec378803b008201125c2cb850a6a0de42098415069a0f642f24e2b814a374604080f8974b2e941fa81a71c4204342f98b0f044e08dc1198b05163a2bb40c5856b00f5327e1ac8c9e974b17cc5878227046a08dc1198b0515b62c7457681010ada159c0178115174a0852636c2691ba116562ca863c86530c2463683289c43205c55485288a670fb413c85830242360c29986b91c422d42714c3ed1c392d660a0815d16b2058a713c0d90535379e4358a071bce284a663c281116d32b6219839314e61bbc37c8cad0d4e0c1c6634e2585660fe45d9805d05f9388e2198a729adb041c66a4a63887e0db46b68a6289f70af46b042e985d21af20e8c49b0a120c3c0e884fa9c43100422f4e1f86ae0e241b78853139e379c45a4e1d885a117a70dc5371bd1379e0908de69c3317cc67a4e178b1637926dbc58b1b6d314e1dc8c529c2b14f46f445d7842a175c0c44e13886e19fc18f85c6996b306c0ae4a8995fa2a240db8aec995302bc1848ca902b9307e0448c1f196938461398dce98e302246388d049c1f2aac09b4d8b8b0609e42ce864a8643362c1e483211875383613a82949c17081c14c4e09982217da703c2ab1c092e1e13c8b869bbb0c246ee4e0587ce10c41d14b878b06319c1dc8b868c57081c4ab45b58b1a18aa142c58b050a16d2161c4b50585380e21b8a729c0315e42b9849a99630f9c6584dff8b16) (q (ReplayFast.packedGroup 6 0x1b1433d842904d60a54387c279188222a2098c1311b6d1b2607e801108c61b1433d8c2d1a8a0a5202ec663171e18f445c827917be102c0b2405180ba04c402842118326064412f40fd842203f230cc3ed0d721af45c78bd1099204fc62745a5820e1b82214ca5b00210bb670a89cc84af15ec6184211871e0fb40a084630d721af45c78bd1099103f630c801101fa0844465812102822524087861d154e360c1398c13141d0846214801119ae095c1298cd70e6e1cd45a686bd0d561ae43318b8f0282086452d88cf0b0609e45ef85e30b26165c0b285a5097a049410882811601095e456882d185a233a07ec01101fa232c1768a0a81fb004407e88c90a6628345f98a7e81fb186400880fd04ae1a76222857b192e152c6b340fd8c3203f2264c121099118661f683f5119503f600880fd1192282c2998a0d14b6138c4de40fd802203f446582ed92da251450785ef1ace069c4df40fd802211142bd80fd0a2a325c12bc4e3115a14cc53f8bf3138503f600884e308c61ae435e8b8f17a235b4222857b076612ec12b88ad024204ec02980fc84af0864135824681fb050430c407d8182324a008c011001e01f4462401181fa0f9c176807d001e113c1c48141002210fc70c88c70b3a160c12b401182820e241f3856d0866230c70e8b750d760aa400845f98a32079a07ec2ed00fa003c4608321001e01f4461869d11760fc470e86bd0d5603f417583b681fb0bb4007807d0282230c216869d11760fc470e86bb03b62ee435e85070d722e3c2b285f901fa0bae26a889081fb0e2403e800f11760fc407e82a9071222ec02982eb078e28a407c45f9888617e41d9469d85da110c03e800f02ea2dfc08388c307da387435d81db07550bb603e800f05da22f2340cb8118450bb6176868100fa003c46083e70ada003c03e8141089e1a7470282ab1176342c2f988c70b3a160c18dc31b18091a762b6869f097e198c37a898d115630e44638b6f04e631b401646819bae0bb2320c4b509662e422fcc10707550bb603e800f05da230a03ec00f00fa17e450086410d0217cc683468180fa003c502858300fa003c2fc8a010c820dfc4f381210062259a31fc69d0c7e058a320c07d001e17e450089ef02420e4405189fd021e2524311c4390282187430f8b8f03b6058c715815889f314845548816855f0abc35842578ada10cc1c98c3b1b4e164c15484fd0dba0ccc183867e80fb003c12b838900fa0dfc70c80a302422ff44f189ff0b0600c44b1407d80fa095c2fc8121001e2ff44fd8c111406160c4b2803113ca05d411e869080fb095c2fc800f028226dc55689fb0d92280c4b2814107ea1f543eb828f00fa029405b80bb0b3230d402d817513c9095e00784f90722028c12b8c39028204845fe89ff0432188a12bc39102822ab40518141089e27ac4da86c90b4227fc12b858b0be618dc2398d41082a322a27cc5f9001e27b400785f909f2050409082191822280c311c59d0b062d441398d0f0059185e60d85c689f326dc2d0843b02820fd4090844f09f20d5c1c7837d13ca27d4184896507ea00c426a805b077a1a0461144f98b420504090844f09f117e600785f90c2e27bc0a0812102721ae45c78163014a29fc1398623137229bc03e8a048c2f17e400786171372188e2fc812108b2003c60885f7140a160c57e81390d7a2f4435583f50276165c0de89668c33058c05280fa8c2f363435e8bd10d561ae45c786bb08560484007844f1a820514416827302c628142c580a51b9e166c20f842b1b4627dc4b3835b06122afc30389e7071e291a03ec58b1b9e105420d84230a6e0e2410180f9013201f2176c2ed001e185c2fc88bd0282003c227838f18220fb470e86b90cc610b42fb88c714962c642c1859d0bba0d6c33f8523117e0c1c652461787da387435d814105da003c22785f9117a22ac2d0838f04ad181620a8e1a8bf30fb470e86bd17a21aec0ed86b9171e10b42fc46018aca0ec22fcc141177218021ffc309190d0d9645d8cd713c50bb600785f9085a0fb41ff836508ba1ae435d86bd171e076c355850717a205045dc81410c02224426a859707920f140b18d5d05d918060a08121027635740b145f9885a0fb445d8141024204e435c86bb0d7a2e3c0ed8bd102c604ec052805317610ffe1ff88bc8baf25340aa88aa8b473364678459982422d5c0b145958ada2662294c38305660cd224fc575182d11fe216882487ff05544af437781f203f405b804b004d0a861f3889c85330a5c62e815c838b37440ae41a5948622da08accff17bd003e150811504f2160c0078299034a319c5c38b890ce219e41dc8121024a127c3318d7f16ce2f7c2f183ff0b4a168c22f84bd0a4602944708897116e1d1c3a484d5043211fc466860107162d7c0e28b030682235a150c11514860ddc08a800f054204841fa8bf9128a360c2b2861d102e041c4a48df512e90a8644b88b70542086468788a686ef045413c85d90bee2c54007824b15e20ddc4a281b5054223841f68dbc86ef25e4299889685432514663418b993a0cd208ac18b001e04540d388e4822b162c6fe81148317050408a800f0542062c61c88e502420fd45f08aa70c72043c5e88a2500520fdc21e8dd71ae621d402b8a1083170a8410c8115001e09cc61c818a86430e1c05142a18282003c45b81210382) (ReplayFast.packedGroup 6 0xe1428a85f50882174c2e78659083e12e2301c6030ca91446288849a85130fac1678288838b1bc40e24bdb887a1bc46dd4af3825e224a464c35b1a460eec35c489382e62f6c0bc483d912620f402d805510cd224e44988c8859312bc1644255960e09545794c138a320cda0d0c1d70341303e5738c0595ea06b45774bff81ae2ae22acc55904292fde34d807505f92fce0978a3b17c7108c0bc4be1895e13725ecc38d17ab0fec2364bb187e62fda5d2c0d100ae36fa5c9c0cd030635ba34ec695171e050434e4329887237d46b0810705520ca40ab470f86f61c3a0e1c3ed038528be0a08a2e96ff05ec5bf41e983d237d25c6cb690a412e2621b8089171a33c25c3cc351be92e061fc8e2c96eb34c4351c6a31ad10d2634a866306912d9e1fa859296bf10ec0ed86430a4220945394b598c521bbc5abc521131a20960838824969b01340334b038b5211042f885d0960314b42a74a7188560da423043bb889610ac651434387760d0c3034a3b8b1617b21a4c34b06920f14607470f817e29c40bd8413082e0d3c1ed817086e314e41b8463f86c61c3c35c8a3b0c7d2bc602a8dc0952f043c5534a8d885e117a0b3c14504ea059a387c695171e1c3a31fc461042e0ff431f43b5885a11820b4c1690d720ed2538c17b1ad5291e2c38224947f0f946214a3d886a34ba201c36108050ebe1ac83ae8bc710b46ca8e1c880305143318b8f0b4e35621dac0af06c6178c10b840107fa0ed40b38c5f1b6518fe1dc863e94771004230463f815e18fc1a4496b86d634aa2f1c36308c205a435c45e1971e198c2f085e30816355a41ec83d00ae25aa515c2a705460cea514c59d0b8d073e0298a0a80ff073c03f4a0b9a3e03da25cc4b9066505a634a8b8f015e05a40b383c7145528262d48de918de14ec6e949c789b6271a4e7c3d504a1271e26c849a937f0e6c66642bd8b162efc15e83d503262f1a4cac5351199261e28c833892f310b40d1437181820dc418683508a3f147c2ea4975824204da4b6c5a1085a38740fbc1f70b8d2516186836f067123f6103800891af0e042a848cd861a333a44ec2bf0759225e6928a108f270dac02b8792912b05d4348810714e1031e0638d988e6b06ac102470f815e32341e3834a8d3b0c24311c0af192110a61be8cc486cb0b4403e42e9888e2ffa144c35f05d234b20b2c26f03c9058e44a8700827b10bc6538d328117022c1d340f585ae0f7a02ec2810c9d0046008828900ba03d4214873481eb004414484290242017407a81630c4503d602e80f5024210a450186cd136e160c0b289fb021e00441b284470a2a29c464b40f5827204f407a45e5821e0e9a09ec01114fe09cc09e842102ca0fd41b284470712145419c8c970666025c2bc869d059103d635e8bd102ca10a41fa812106ca017444e8897021e0e0c09a805301e90596214812106ca0174008870f0bca058e2178141024204e435c8b8f02c6029435d81db02ca0d92387c57b0e1d132613984c881eb043c21a812102821ae435d8b8f03b6058c07a815886cb004414483650852017439ac8c300ba231c53788ab0baf158c01645cd84de00b22b8cbbd07a613262f785e686cb048402e857106ca0b6c39a84390bae188c0aa84c90b99188e4b28d9d1405175e09085d70bcb372c4db45d78bae0554537896886cb01741fa85e506ca27b44f289fb071e043c311436587ea01741b2869d8282048409c86b9171e058c05286bd17a204ec0298c588bcb004402e85710bca0fd426489ed13ca0e3c3118107169d188e0908623102d132609c86bd17a21ae45c7801107ea050434e84c88bcb0fd409088970bca041c0878b4f1139179609081410dc2371c55345cd92c6043c5c94571802216a402e85ef0ae22654139812102822f8453f863919ca27ea2b8c5ef0b5217342c585e70bca09cc53f87d70faa15c460b8a6691972ef41d983f9097522764ff86cd1369225e4f486cd135d225633482588e6b27c44ef895f1b6a22f2387c447112d186613a8d34880b041c55741c5875a2a5c5de41658712071208ac58318d101760088289080a10a402e8895113209e408a829480bb1014214801100ba238c52188b501fb158c17f405d81fa1354202814108520fc400884630d721af45c786ab0b2e0f2402e816504d61c3a202c0fd02820b7421480110c321cd44bd42dd82420fc422785831b0609e45a886dd0c3a2f84202859700520b7431c4735802203f42148619034e04840a083f1128a016c4ed813b0c3a2e3c39a81648c33069c090842f08c614cc5b6815512ee256c34e8618912f145464b484f9b8622ba39dc05b16a904561f681148cf32f8c5de41158ce219e43318b670229064e0c9818f04a11b2613a827913850a2622085f511f903f607e80110d9211045bf873b04d60a2446782790e6d1cee2208b7f115a2a4452188ce8d9303f439d86c88f2b15ec6fa456384322822144c2890ac51cee008826b0bea2c3a2b1c56307a61e52364c3f501fa00442208b7f0d921cec0a081a7154e270c083810f17f226f4412c5651be91cee0088a9101f91b2613a82791522270a07ec0fd0d9200441358a5b0e6a1cde1408b068e6b09cc13c82191a1e26aa364c0fd00221b2445a8c2d1486238a364c1210852069c6f789da885330b400840fd8d9203f421447138282059a214c01108c6))) (q (ReplayFast.packedGroup 6 0x35842b28c588c3b1cfc1fa86e10c3a1fdc5e68e208f97050455588168c3b05840d187f90dc2114422085a902a6068c3fc89930dc1068e370873f0f9618740d18769179a25d20d1c1a30fee1b8422089bf0f5a1f2c31486dd0e7e0a8c2c183f50b2615946b08c6c8f971b840d187f708821f2c33187f50ed226fc6b487ac937f16bc4df47f5971e1cfc3e5812104f232da0d1cc870fe6068c37a86ab0fe9068e64387f3086615b40d14c8785461b846b085650e7e0ea42c183f518911fd62c182a08dc31b843fc873f0f961fd409c85330d721da43318c8712961eb2643cd690f951b8603887f50f961da43708b5382fe003a370c73f02421cfc1518b6d0dc21fcc083844516a531b64a387f2974f0e145d34c4f870a10fc28c8332937f115c0a689be8f33158c3cc4c1588ae04bc6bb4bcd8546041c08788fb0fe52eb60ed8c4e90930fac4244af195e222e25c2c56d18312aa620b8d5a951710fc23649ad8a262eb24d4c44108d9269606a8a608d97050c1f982ab0112043c36546b596de15b435a465f951606cc58f44e984d6197a15bc303060a0adc5d9418985fe211a093c0cd178104962fa840480e7169c5b186cd0d8e076c3348607024a049c557825900e6044c2748188920717d421348a78ae631b2423c02d152e26b42c188a7108e240c4c4c1211b09211e53889a915522624328817b108e229c00488fd00aa327414d89a50cea043c5e64b69886a043c6414aa9952e290c4d64a9794e237fc4d44a71914e29c4481812102721ae45c7802d0a6618f44d68c11131129c622c8a7112962622538c42f14e226b432c802c94e31164038c291025e01c44494a1d8be62e12301c60314e1286e22f83b90c7905c605e8170899710d41f984cb177514a60a0852917ad189e0578361059e04843138bb09427022460a460396d2341212ec25d04cd06263018188826b2aa409a46538ca6080a503c94713432aa44a4497185560eba497c14107d22a5a0a9c023004a054c4df48d3895a15fc450c48b09b921ae02a81450b3110160af88a10dcd0f7e1c586e6849f093c1ef43fd8202350a069c8d3192e234c0698a1b080a25c2069c9a1125e287441789cb026e034c435413782f631ba069cca5125e28744698a130ce219cc33a869503b62f4467d8157155e04dc09984cf01a603841fe83c700a6015c5034a13821e321a503ca07068e191450946d399321b4a497c8d3149e286464588d3125e028c1c8886b193a25c2497c8d3125e322e50d8c9112e124be646892f02f621ac6458673194b0a6c103897099172dcc5638a1916be322a64ec20700aa0a6c33a86ab17a23154099882518a532464f88c9d192224ba64ec8d3080b118c202886b194e2874097842f02aa281c23186bb16e62b1c6528c9d1431329e2178155140e118c35d81db194e1bfc4e54ca7955e251c0838b4f143132964f884630d8a19ec14d81bd0d7a263c50c83f913e2118c362867b0d7a1aac22c8295053609cc0de8cfb076e041c2b28893082e2ef264ec4630d7a2f4435583ed027604cc62981070aca32745de83f9140e2afc4b84c9d93e2118c35e8bd107da04ec090892f0d8a19ec22c8417052a09cc57944058d7a2f4428386ab08b203440c18c9d14321014503805706d62ec40908c53125e30c4146840e993b1af45e886bb03b611640c18947021e272c4ba8651125d101606886bd17a21aac4f88459030610142b28c5318aa25c2202c405192f32344974405885e0fe435d81db051a194420789cb080a2ef2649c17b0ca132464698c8d834e322e4e58563134104de4a48137190f286408387948bc309e42f04c79877e0ef45a8437387f60dcc6688ca496c71c0431b85a716c618f258ac277051a2c52633cc67147d31d6631842318e931be05e8d6e832b10d4087827503290d2e1678361069531b62d58c1698d305fc0084c678d3e1a5464f4c5f8cfe2d6262ec121028209e45a8432d8c5e18cc34786fb0b8e170c203832c8bcb10d42f24c5998a604da620c119188128f608783e91479314608c8b80989f05046824c43820e055a0acc435021e0562620c117193130ee21c80891bf530c663c81070265307e65a81a2982b0fc42b68cb28d131a242314c0b8b420e4c2b686ad0df2388a5f7c14101120d7465445298d3a18a223fc14508fd0e0e03484d51505040e5f78421082e0e0c0ba8529020602447128c3497df108420b8383056e025c19a4bd388860acc19945ed852603342f6841f08460d541ed8178979710cc2b68c0a973f11a4008447788ee117a36bc6d702712d860838df490e709ac5e5486f9572034c53d4791831e0644100450f8a1e33b2295c52b19490f1634a86630f220f142ee485f87de2fba422c2dd10bd09862d08260905f05345b042dd905e0b74616887285bb2e7c16e884510dd2e7e16e842f10dd21c61f68bd2905f21c4417887305ba21bc2168845908a2e7a428c2750dad20be16e818310a220bc433c07118c5214616e8161103b060400742dd85ba305441781a710390b7642882dd10e2219c4398c151b1620ba433cc3910a10b7660a882f1336219c52d8873103a050416e4c1b84de37325b0c28716c130564228851148621cc1488e16908b158c4224b9f90a219661f68b9f1ad119564e3855087af160c325439f87ae0e7c20c817906660ce401f8c988973) (q (ReplayFast.packedGroup 6 0x4740298273067a0704392433d940e2d543b64111866a162c0a18110832b0cd42c58143015204463a2833d07f21fec0ca8aad02221dba19ecc15034e1dba054c2a3002e0a9400e83fb071602a219ac2a3002e0a9400e833d07f60e2c19a80a8867b290c4054335871e0a8c15283fb13360bf419e8053148626045aa88050ef210f45bf42af85460a944a3810f130218b467d8053188d0ab666c8946853b10ec29086330df629ca10bc2a300df15ec6b04005811a068c002806f042e0cd415782ad05390cf63a5843b06790a7624a8253092217d42dd839108a20a8c14e843f068e357c0a982710a8e05ec5848b0d05be2c2a156c217066a0e441d283f3055a290c0d380a302f61de21d2c335055e17d421c833d85461d4c3a582770b061ad42548ddb0e850abe19a839102861144129844b0dce0abc1f8868d08822e9c0a9859b053a0c2421c82ad0ea6187439242ad94860ab4402433588a2094c2f982af0d1a11042d48152855f0e443738253055e0cd419e87eb087e239c0d3876c867b050c0ca8aad0fde1dcc0bd8d06866b1254242857f05461cf43a58743068e15b41388b42855f1b9c1f8814308960c241ac8439055e1d2c6058742855f1b9c15681a7163205ec3b642ad88720aac1d242179bfe027410b829d94861fc210bc09d042e290c39142178872050c1518d050c5218bc331868f1ad230ec6a688fb020e1d4c0e9c0570ef5062e2de8517031102761518017054e008c04e406f800a02340d182a3054e050c037871b03161fa46b4870103b61e5c6828c4f0fc1062e037871b0286112c00b80230be6062c3f0809f061210e4682808917de18a43b281d3113e1f9a0e9c5a1146619fa037c1430722290c3f485f30dce1ce43f18aad032a1f9c3468764800b023400287e507da01bc271876480df1f94217865900e21fa2002c08d03460a741f5806f1b521af43558bd10286074c0028753157e1e32002c3eb1b521ae434a8b71014a327c29182af000a0fac271400587d636a421586b90d2a327c29186bb03b6050c0ae86430546005c0128023091a121400e858b1a5209cc0028a3b0ee2166c26e8755076a171c26a832514b9074e6d486b90cc6169c13b85df077a2322037c1a3053a023403781d30e3a25ac35e8507186e1e220e9c1a3011a0a741af83eb028610bc10b86bb03b6190c0ae8081176a2dd40e98a711022146470d84151455074e21785a10b2a171c27e8a2b082a110c70d880480df0d7c1f582530546124401180d1055a35541c4834703a609c459f8b2d042e17dc35d81db0c8601bc54b42ad87d60ab43f7863b0d72198c6b480d309c601c43b342ad96ea30b4069429d811a0ab43f6829d07123554403833d0dde198c6b4880b054610ec153845d0102181419a433d8876168415182a7131a171c2b684fd067a1fea22ec14319690d1e1c4809918250a760d1808d0e3e1d1402b8b550ede0a7433a8507186e1e2a14ec29504ee0a72156c1a3011a1e2c15686990d562f4455f8744855b0d6418482cf193e0d1c29180a51486202c3a2873b055e1dba14ec0711015044644f88068153018417e408d811a068c05487d7055a04443ef4147870214645e941118b06169c1f6871906c61e1c38582a3053a005c152801d0e66018402a8d310d721af433186ab0a0e2f442ee85930b2e30dc62a81330a4e149426784d30f8e0efc091811f00060c041c083f90f921f4c46485690222051c35842ad81521f5c1f681a3011a1c641b186eb08ae1e1c152842f08ba1af43558507186e1f1c3998cbf023a0f242c5889f175e1f6c15087d2815302a41298733055a18343ed40a9811a1c640d187df0e66169c0a182ad0fb617d44cd80a90f8d1bae04687190f0e068c3b180af0e661b861fa886a811b1b843eb86eb026e1d8c3998121011a1f1c1c6899b0be61b9c3ed8bfd0fa5023639981210f0e0fd400b848d090a007416d84d500b61374033813b1562187c5cf85f103b6190c04687da8dd71b843eb87df026e160c3b18ce70e651b863c381a30dc21f7c39f86eb14de1d8a375c42f0dd51cfe1af835b0f8e1f246aa87db133216542b286910fa51bae3ef85830b4e0fb422c82530922008c670845d04e61ae435e86630d5602f42ee85230e6605542cb87c70406133c1c781d30aaa154428b85f68dc3068c37084ef0ec51b8637087c7071e1ccc44f87c707da0a8c15287db085a16543e983f905fa014c4cc86eb08ed1b863c3835f09aa227c3ed863b0d7a141c424805b0e6513be1ca8010872f0e440bd80a2872b11640bf42af85222fca156c5a10546050c21d8aad0fa623ec6b081070aca13bc29040ad8b8a190c565409d887e0e14199809d066902a616780d10e16112c151829d002e008c0c587c9013e0c241ae808908721b8447d810717ae18a434a8dc90cfe0d1c2938525072a0e5c51880a9015a0ab415746e18f9210e4184844b0fa6353c1c98caf1875062e1518017054e008c21f84270c920e141fb818b0666027628c809c8c1b11542d48441113e054a1ddc74b00ae1f9a0cdc1451b5902361518521131a041c087856507621f4a037c5a1087633c429085c7005601bc046860d03350ed61ad83bb0d720ed230ec27716c631e430341a38c3a1da40d187f90dc21cfc63287f68e7f1cfc3708bcd0f321eb41518521149e18b43f986ab17a2) (ReplayFast.packedGroup 6 0x28542c58c2d142e38a4549885113891cde39b8dff14311cde32388d0815316f405442618e122862015c261131a14840158cf08e131b9452189c48dcb158c4cf468197e230a4384448389760eb223bc6810dc90d3e1f7847682a7120c45040bf800a0d3c22980bf02a50d3e153834e8e4b0f3c2e941ff8e2a07fa391c2a5054e0d34002421f843e2eaa390c2a5054e00141be8c7e8e3f1c64700471d83221c5238dc7150a9d1c662a984c10aad0d3e152834f00091c5629c80050a591c360a0812113420562385c0f703e6154a24bc4970b0e18f4013434f86fa0d3a096cc9902591c1622283b28def130c26e42c9880218a201fc03f05911bae47888ef0b2a23b230bc6170a41004e00f80128a3f111c28f460989461822238c3f900be0e3c238459f8b3e32542e346318876383a27fc0890c6213fc6158d048d6b04bc1468c9a8d6310ec5ae469996d628fa347c3f30a0e2f445f446858d0a03740728a6a8d0b29ec06d8acc8c7b088c1ce463b8afa2ef2317c143087632d44c6425584aa2bfa30ec18f032207fa201c4031975183e28c80990671183660e898c895f181468a400b80160942080c1bd026503fe25784ad172100ae080802b01fe1562302c43b0b3610540ed864302b61a142e2460197b205f22fec42318c5129609780bd02f106162528b97030917e62e588448bdb09a401645e781de36c22f2c2db00d1177e06989f08aff0f94603456988260d32297c6ab17a22afa1e0c56d1c0d0d0e1e083428a570da45c444ef87e61e4a26fc43b1451134e1f48bba89970fdc5ed449187d21792189c3130a55117601b8b4c801f16f40074131851e04c2221cc4b00090af615182bc88171e44661429f84de2822006c29f0019022e1f3808a8813112c6e442b188620ac2203c0990bf10f2e1f7881680bb163402e43bb88820f2a1dac43d1be10e962ee870506950e564e383810aa20ccc15a852c865710e41958409080e185c682432b887202241958c710d1e102c37b85c6867b022421b81db0c8634140ab840b066b041c0f443018b6e291a0ecc1d901410b76221889c83470f4c4e741698ada247208dc42f145d023629e85ec80db026428c8389068e154401c80f6802f01b4059860e800b068c04680170282001423186b9171e05841ca8011001e1ccc6d68718800b023400b8141023600143a5812102d220dc3fe4005811a005c08d82a3000a117c3998b850fa5001604680170236001416e8c391b16117216ec08d002e046c0b4c2a308bd046e0b08b530fad033e08485fc802f00142eb80050b7a005c054c189013b11042d7826d07950096220802382fa11ca00bc08d000a005c248827904d6058401181810e6d008e046801d82c231a200bca5b000b005c0468161000a1e9c00e801100461144232872f02a6166c01285f30f8500962c18c5c804700440b083950f71007600287a7011a05840d18715003a1ee41b181690c7e09e429187c31bd216a440e401d8e2a1cbc31380a90f51005e00280230f721e9c046801706ae1cbc37387b5149e24bc3df827304f2210c3e14017800a008c3dc808d002e02340b0817d0039005e0b08017004a1cbc1c884050f6a046c19a4023811a0584277808d08b205840c0801d811a058400281a3004600740678715015e2b4a046c33d000a023439783010f720b7410b87b5021e005c012811b076a0a8c56d8adf02f602744cd83a4867b001404683010f7217d416ec08d000a1cbc3df82dd149e1ed216ec005011a0ed418087b905ba1f0c39783f5054635842b283ea85bb1cbc1518c650f7e293c22f87b4811b0ed437f83b50ca2060c1da814d05460cf4328817b08be068c04e80a90776005c00e8063092a12142bf82dd08d6023452788450fd61f8c1ae8be687771d2c39087fd0fde1f9c1dd835d059e0aac26542dd802e0074031802502361254242857f05ba1c343a1808d0e7a1ce41ab8a1285bb005c011809f09a61f4c16e87eb0fc6022402b8a6889a715b40878ae28953005c00e80630046027c39987c90e32137c3e3445f91f608f46b043ad972209141d6435f87da043c5cc4301876a0fb400281a305460a94215872f06be12a4029842f08be1af426985650ad21ed41fc83010762133c29745698856001439783ed085e117c35e8bd10d76076c4a4811d0e5e11641468893027e0aba269c3ed000a10bc22f86bd0d56115c1528b6718a616040978baf18c21ed2254c3ed054610bc23184770d7a041c08786ab17a21ed401483f90c02314a1afc7a90e5e0d7c69586bd17a21aac55f877e8923158c3cf448d83061942215c42b0ca111764028811149e1d4a215c4590dfe060a1dac005076a1d6a1f5c58318920ea21dac5630ead0e963d482ab0f550cf622882a7073611046a94335821e2b82157c42f07850446083856505390236151873d0e721d2c3a183590ada0aac5a24005800a044404641958ada02b2088c111032a0f4c1fc842f0cb20abc3a987430b2a309c3a542af88c61aec0ed842f0cb211640d389470eda01c440241958546050c231842f0d721aec35e8659171e076c355815b020e065415781a7066a30542c0858b16ce1804402433585461de43b68605075906563a984550b1635dc60a811d0c7a1c92088c2a3054a050c19a84550b1606541c7811107f637842f98d77182a0bf420a843d0bce))))) (q (q (q (ReplayFast.packedGroup 6 0xc2414284fd18fa148c2a784cf08ee35f2142c38b137a1534235838312a905de521858302ee133c6be86e90cf60a6c103895482ef290c0bb895509fa081c6c384de8387290c09b88450f5e1ecc4c283f507d6159c2ce858308760c641c281270a3227340bb84cf1afa1b7436f86630c8617742708a2882ef290c2a8852312aa081c34040fd8b5e229c10c826b00ba1c9202fc517051a04bc22888a704de0eec554850f083605cc07e867c808f00bc6ff89ff008e175c02f40fd96021c6423384c280bf04dc42288c1136a017c4cd89e30bea11042d381430b0600b428b80fd04c2341431686ab17a22afc4b140fd93c60e14093803f0aa627cc1838523059e0d8463e405f93fa10ec2d38143026e21142c183f500be3414314862d0c66198c3558bd10df62fc42cb85c70a46133c27e855112c60e2c55f89e280bf04dc422802d13fa10ec2d381430b0611341fa87d10f9a098421f8385024e14644f9805f0bba1c0438181db17a233c4040833912c60c1c6fb8c5480bf10ec2d385830a4614942938551099e165c30686df0ace18245e7404793fe230448e8ce90bae26d2017c05f038603f40bb802f0e16252c459402f81fa252c02f80fd038605dc23186bd0d561aec32186b90cc600bc262828d15e6105c09f8423008e275c4c28583198235f42b284cf050a145c13785d4850b275c2fb89d5042b2fc467584de808f118c35d81db085e290c6198d05134e020442280bd008e145c13780859a0208ec2ea404788c610bc35d81db186602140408aaf0212043452189a710061ffc35e8bd10c861ae433384490bee289439b89990ace171c27e831f1aca19fc1df8a55146e00a410a80470d6d05de4a586ea80bf070c07e89ff13f610bc69386bb0d72198c34a8583005e04bc1468893027e05344da85a70bba00b4291805f02ee31bc05280cd108a27cc1a18ddc80bf0a340978893029227ec3e988c1030605ac2058963012a05544f1838f00be03da0e1c07101fb05fc0e182e9050a03f4048800f002221141b488dd0dca237a1b4c12108b600bc2178369197e14cc4bb445b8c8e288a174c2850eaa0044174884481fb22cc07e89d285d301b40d388da850b230438489fa8387116c1748537050a30b426d88851266070c01744db8c2e23740d389d488b70ba442288c113f6247401784db16950ba636c817f00222214499802f1822070e49981390d8a19ec35d864303b61ae42178449121e0ba4619829b185a386c49a859b0b8e0c8c18f867f077e0ef422d81c3037a23b214cc14104ea0a62300c60119e51cf60668b7716b51ce60d387548dd7274c5218a228db331a448e46a3819a2df2347c8b304ee35a438081db0cd21ce230bc16102fa003a26dcbad0d750b261648cf0872b144c26d855687030d9c00142e98282050c4874297883e1084131402b84f6363c20087010c521bbc334802a807f155c199803f06710a260838616833706fc6d2411b9a3232640bb409781360674680406d828610bc13a86d9052e01b40ae80e301aa046a036c62903b62e3c35d8a1a80730e2428c83470072155a017c74502721aec32186b9171e00bc217845904c201b46168e1b00e210542cd841f0b6616c40bf8097154a24d43b5876d0b8e13f41ca892502aa1baa04bc91d00222f0c42280a5033626544f9406d805e09843a281390d8a19ec35d864303b61af40a1842f08b21d2c3aa828d024e2bcc20b842100da1cdc0ae8081012e1a8c51285c709fa0a6c19c833b06ae0e241c082a9108a283406f868e812f04e435d842f0e6e190c35c86630f9a1f444ff89f313fa1cf44cc406d88b21d2c3aa828d15e6108420b812702721aec0ed86b90cc6050c217851500da057404082e906720cec422838105521a8c50f8a0d00ae0a22036c515051a2bcc0a581490842049c00282530f9e27fc2d385830bba148c03681831ade00b464c826f0c7d01b614680bd05d201b41028203012e06a45264755926e290c48e474b82721ae45c78a6f154a27fa3a2c02f118211643858c2d11ba13140388e1d10a2221239fcc990815138629384e10c111cf62e38bf10a4a149c2b386088e771ae435d866703b61ce6321802a8e6f169c2d08a248e1710bc460865911bd144638581e282a3149c30440918ac623fa03fc0910622054405b807e8a131424288463f813636420c0c181161d14765dc81e4888f0d540024407973a101a176c49b0a3a3442017c45904c210bc31f83ef005e1ebc3d984630d721aec35e86630c861aac07e82ed13aa01c44eb83eb14522fc42c1856709c235f425e860885db03f423186bd0d560fbc22c828d15e6108c44f844713ae33042b285150baa09bc4c240fd936a118c35c8b8f08b205fc487853302420504007801113ae275442285a919760bb2017c45901fa252c22c817f1822086422c85f7160a2c3c1198235046e2bb456d8b1d094e00ba384c1390d7a2f4448e81210022211462a8962819f0434067463f88b222cc31f88dd1296230422c817f001e221231fc4591296230422c817f110a1b9446f82850a4614f4008863f10891b96140827904d62c1a043c099010d18fe442863f11a909864f586e5138a1c2450c82610bfe2852384c709125a1cdc4f5470980e2098638485f304c227aa0b8c17b11ce0e4420b847507aa05c2384c9eb0e12332c50c47378e6e) (q (ReplayFast.packedGroup 6 0x72c4e3431987ea10ec1fb817b052a167452183eb07ae15941398d611bea0a8c08b811908f204bc18c87110d6a326436984ed035218a43318bf10a46081218cc3f507d615946fa81071486160c21d8319090a0a6c1038951067a022436f870102ae165c5f8837d06591216339833d09090c661fa83eb0aca290c18c83850d22121414d820712a6253c034805706c2000a242c3f507d615946fa81070ce219cc33a86630c862f443048bf109be337c09984bd00ae12721bec4cf0a4619e214ac3f5087607f414d829504e611e418081430b422d645af86df0c3e0df42ef848510da136c1df83bd128220fa242c29b040e073c4b9437d887a0fdc08881d310d202e441f41d396be187c36f8143053610ec103837d0aca37d408381d312dd0df63178c5301be00a2180c857040e256a0fec6730cea2d7c3558bd110ae0cf406981fd0aca37d4348810704bb32244e141fd8d62314c0838bb102ea270a0e2c14f013a07140fe81870bd621ea0fec8b903fa222a0e2c14f02f607142f58819060222bc19e867304b90c062f5828d025e1cac39783f705ba13ec1808df5022e1ad464c86d3084606a460b871504090c062f5856507521bec33d825d8536081c44741c5813a053c0bd88b910422d7c341828d08f223640e780d30222071446741cf811214920e2cc371131053e04e843d07ee175c1fa8589080a05f4235814f0b3a0fac1eb856504e635846fa82a3020e045c08c83010422347c0e280ff0c82070c2918bf10e021c0c2308bd10102073c09941c58e2a1cd42bf414f8bae05f4202846b050208440a78485092a1c541be414f8ac624140a081210c62041c6fa8121028218c408388fb0d6e0a04108856307ea10f41fb85650afa15d4296868f0536053c64081c501ee02945e185990c7218240de8008829f23ec1408211043210f4228839900a20aec0a78add04ba347c39a46b78502084410c83f705ba13ec359c07f0d331b8c02e8b7b093e07465bd852d03a11a3e33986750c8618242e184cf0cf313f40e14589850e11e400285888017053421e83f708a20e6410c812f0506084400585e98b6e127a2ebc5d708ce061c2b188788773050421d8295038219cc33a83b90792076c35585e90b25175e233859d0b06192c1398479000a158c39385d68cef06944724653917209d4445464787ea05045fc82790aca2d84553461383e6070a149c3d90b0e1b3a005c25d0b1a002a04ec5f3080a17cc50e8005013a14dc149861c8c1f035438945c18b822d022f5c5eb1ad11806300892a83fb2d7c13a81fc8c131aac67d8825076d17f637a862d16ad0cd619a8aae8b13175c108cc450421027614985370b12310404e44fb8afa13ea2f5c66316b10b7608c82dc8aef08dc6fa45258c5e0d74292408d8b160232243c43d07ee15ec3ca878f0232045c243857708461ad22ebc64d0192030c0a6828d025e10f41cc845104322e1c2ba857d0bad11e6066853906f230fa0c3c43b028209e423c859d0aca37d408381868bd315945b0815a88c310ec0ed8643188607a2229c28d166903d6229858d01e90d6e1ad8461191d0d2e24284950695149e2898526888f0a9415384468a1b09bc286825687bb0f4c1ee84ed1125175e02e825d96f6097424d45c188d62cf22d7c1e50482078a298c81f0a6221521bec00506fa1c8a2bfc7150ca514d61c4860e8a6309d453f4527833e078a292c565065113b620b813f0cf1118635f846083fb19cc14a411182ea0444348418f831e06440fe420b886a082a268c2a909a1101e1a3837f080d011e21f804689c31bbc26dc44b19451346183833289870a34453841702d6175410282030af2170223dc417084634fa23bc57f16d630ca043c519010d119e2b188a888b7022422d434b8e2a0a9c66d800486170c7c304415186c20b3c5e4834b1bba0c2c0a8445b8d32055a1d3c5250a4e13b21c1c09301362de464d4369826e24f219cc28d15e50ab64ee8a27055a2392105c20b147d0a1667e83a682ef324c49e40fd8a6a24fa05ac2cf06b202d2074c435129211ec269409d8bd617a41ee8be2812314f40028a66800f17f4003405f870e2a2a023c385130d00be0178dff00be011c01780fd0122221430b88dd01d2027445140fd80be011c017839101221d043a1888511be362c46e84410bea26a41ea80fd01d3237c52188b28123011c02f873901220a144eb4091808e017c39c858301d2262404840e99312243a02fc0e90b7a017c417818880bf00bc07485f50b7a05dc402880100bd05de023802f01d217d42de8a430f621ed402fc05f031103a60bb80e90ac6228a074c047005e05dc07482e98ac60622074cc93108a14c432680a501d20a162b189a681d3158c07441c38aa211ac2a740e987ea0fac2b5856708761e6c4d1879d11fa0a6c34086730cee149c29286430c261acc51480e90da234ea0bbc04702ee237c34788dc82ef011c0bb89d5148628920bbc047005e04dc422817713ae050c0e182611a0a076c339829b040e25da0e1c02f008e05dc09b884513ae1cdc18c8127143e112c0e1897700aa081c14d86750d562f446be83c90051070e40187ff12ee050c21d8055040e134414d86710ce619d43218bd10b8e29cc01485670c120efc2cf417787ea04dc4228a430b0616740e1826102ee0d5c1c58379065626f44e682cf00ae) (ReplayFast.packedGroup 6 0x166c2b28bdf1b261c0a012c09d024600940b2c43508720982012c01702c200342fa802506ae034c13c81410b7a062413783bb161e166c6c08bdf0e021c1c0ed81dd0c1e0572091c01702c200342fa825c823f290c4134017823e005c00681650246266c52189088247059404e802f023e005c00685f51336048c43f416582ce047c521800d023e005c2fa809d005e16f40b2887a82cf0b6c04e802f001a17d40b38177055609ac4c18b3a82ef0274017811f002e00344408123824621ca0b3c00d0bea13a2091c56500e5005e00681230bea16f400b8277031209bc2294017801a17d404e802f0b7a005c0b2c0730aca35440c44017801a266c00b88ac824702740178435001a16f409181430b4e35a413b870103b619a46198259010206fc0c4851702c9048e00685f50d1a0274017812302ce043c03985651aa221cc0508841158a08d455b4167801a266c2fa809d005e10d41f38017103222bc427808906ce059c1bc88b106120ebc5b2868b0d261a5433d8e271791059e5a382c51591048e006809d097209bc089411f81a600341c885f513520f4c613811f013a034c006802f0bea1a34220888b0c022ea4479411f81a600342fa839113520f4c61380d3001a1a34054891481a7003454880d302270bfc00640d3802e0034137809d005e17d44cd8d5109721594069811310ae172c41041138226043c51e849102861aa430582428227022421a88b908ee233a039c4350245005e054800d813a005c2268583001a05046c58279005e0e4c21a892f0e921d1c08f8073116d00360898017001a290c1e48912801b04dc04e802f0226005c08f85d90cee290c3dd8855030e003208fc3c90227005c04e810b981a00ba00bc11302c2042c00b811f1bfe069208fc0171bfe2392089cdff002e047c1b48874821730e40858017052a10d41f388e5021e1f2a085c017023e30e40bb8874802f0ee41db8295023e37fc30b83e7028215b4109810b0226113c52784350e9a1d4445c88f7181618bc37786f9060e2e3c3538bc502ce0e8c46c831d002d0ee614a8c39149e119a01cc5190072026428843b79bfe0a54527811f104204dc1db429989b6220208fcdff077207146ff83d70772047c0a08295086a277413a82991532022405280af01a62f0451043d787720f262b188468773047c06886168247043c0914133811218ba08fcdff023d048e23e83c91905047e14a83b7052a048c08f843507ce15b452788b911ee18bc37c808101121a9c45480d307460e1428c8bdc82470a54141814d0772047e40688e5038a0036087843507ce1b5414d83c9023e048c33986751906076c5b98bd1131e15bc0ab833d02660b8c00643b9886a15b45278219077219cc14d820711310ee632185c50b36199413143b79116293c49e4295813a00ba12ec3850049090e12e88b8842f0ffc47d41fd87ee240a0e9c67d0a19027604e8125842e0fdc21e85f51802109c24381248203015c02c888e813b07f404e815f0146074c08083910be62154521887483fb02740518391048602740fe4243872e027405181d302020fdc21e8dff0716090c14a43a986ba14a21cfc7231a410d2e1ae869c854b0a941a542258b6e08921bec28d09490cf621a84d286270dd4189432d88220e7a18cc2db17490a5640c884d017220e2121c5eb052a20820e9c09d01460e4404e865103a6027432881fd8202028c0078813087a0fdc1c5882b0172208a0e9c101013a057c05183910be620cc40f864710e9053e6288bb2828f33bc43780d9134904060a7809d01a204041fb8cab02be028c2a5843d0716120c0c4807704d217cc33b8147034b090c4ee414f813a034408083f71956057c051854b087a0e2c241818900ee0de40028545025e0a346b7861d0092032411b8b8680ef10f41fb81e703c201dc7174101820202740a7800f01a2057c051843d07ee0e2c2f981a50632290c0fe81d28633242405c88e8834b21ec2f5888a829f040404e843b02be028c1ab83f719560de42a285f3000a053c2c185eb025e0a346b780490c3a046c0648119170e23ec2b282a907521be437a84ff0d562d9c457414f81a20a5406988d9039e22e2080c09d07ee32ac00780d10ca2158c36d80a111fa2ae2075c58d05250276080814f013a03ac0d281478c8e290c48940eb813a053c080843d07ee11441cc817b034a290c3df87bd10aa04bc146847913a2061c0c48959017201544e085b505d218440a389c906ba03aa0a3c4fb0d22051c2ba8c2085d30fd43558bd11982209466f4187840e256204ec14f0202027447289dd030e090e0d3893c830f040404e817b10ea053c4ee814311ca071414d86730cea076c0c38d050bbd0716103897c830f21d45e8818712f905d60ba82430d21061e21e83f70172225c66f414f85d2040604e814f038a0fd418c817d065a16740c38a4307d60f5c3ad87590aca09cc6fa8107022e046468f88f5081623a42918bf10d021c0c5e881010c110cb61fa843b087a0fdc19681430b42069c5ac8b5f0bfa19cc30f860905360cf42ef88f3017206f4495813b06ca0efc26d8930867b10f41fb8111125602e4479432d922a050409083b90c3218c40838df50aca15d43e0843d07ee18ec38a868f05361f0c05c89c313160cb436f861f15d20eda196c5650876076c321815d0b86020427e85af0386))) (q (ReplayFast.packedGroup 6 0x171c00784fd0296050c2908cf1020e02041d98add1aca0a8c12881ab178e149c16081eb0815052e3ad88e902aa081c4848827071e195200bc113000e005c2b1814b034a290c29989128297005c2b1800d0bee044c23186bd0d56001c1fa814f148633043df87bd0aca256400680070672108c60b814b027e105c14681291a8e118c35d81db085e0abc01783dd0425053e14680170ac6044c23186c50cf610bc003800d1022203c156829b005e25f40e2815510ea2844069c051029d005e00685f70226118c362867b0d7a1aac35d864303b61ae4333842f0892001c527829b005e046c0b38143034e16842908cf1131a171c08380810aca13f46b2801702fe1dd43bb8b0f01a608cc6be88f303722bb200bcd470732001c36b827308c61aec0ed842f001a04bc19c812907ba062420b814b03260e7412883b3054a06a40d58197002e009a0b3c11b000e1b5c1398a4f005e118c362867b053610bc00685630f861f04180895b02aa270c028814f02fe003c48a414f825e0ce4094841718a21b4a08dc00708c61af435586bb0c861ae43318583042a133c6be4113800e00342b181130a6e0a3c70d80710c3a10540bf811b0286069c49c876f064e00bc477814f07aa047409586050172187c4938c5518a2059c418414f801a001c0d388ef064e00bc21d876f028605fc147858b029e2bd412c825d033e08a43278bc684bb001c57a8ae7180a06dc61281070ef509662b2823b0c1a06e4573414f91de1dbc2d985b108361054147858b1a8e08dc1138235177a04c412883b307f206ac0cb89270936016c26a82c100ce2a0a08dc9d9001e2442089c00d000e17dc0898a43034e289c404880b12760c9c0978339051a04a4017841712f6053c1e980b9141e314408d86d300a2060a0a7c00714860034404880b034e24ec146897b0672052c2118417064e00bc094812f1a8e09642b2860d09aa283c0a78bae84b30a3460b8212822700342fb85631a8e001c1fa89d90f6e1ee44ed843b149e160c6c5859d07d600bc32589110aca09cc19c8129082e108c0a58957182e084c1e983dd177a18a43168633020e198c67d86fb0225084e109812f166609640d482490da630d40ce824684b309445958229048706b45924213825e0e6411a8227076609440d481ab0da626b40cb8016825304a40a4889281a7159c32180d30b8d077600385650af60d7c01740918aca15d42be8593181202442c08d888313003420a84231126061e00383d5023a16945de40738aca01cc017417791e6196447441679a3e102a0a8cd751415048e616893a8227133c10a4085854a1b4a036c51911ad00965df84ba800f0034036817f000e0094008887880db01b400386ff004a003445285ff113501b601281131151010e2d48e14800f001c021802510f2362c0c44043804a010c2178659113600342464043801a00944524007800e00944548c2d010a21e2003c00d03060094452842f08c61aec0ed800710ce2082003c00d0306194401288a918ea318c003889f0a8a04fc1388b0b02ba038c57a40258ac60094006806d085e118c32c86c50cf6010c0bf887b002209e409188188087158c0368025085e1964395872f001a0ce420b8423008631bc05e81510a2e09bc45385d5098615e438a4151801a0ce420e813f082e0a34097845708c61aec32181db0d72198c21786590bb217dc45b815b12f22fc451481070aca15b429184fd005e08142a783dd076602760d58196808700342b1806d004a10bc32c8339084204fc20b828d025e118c35d86b90d2a1cac397818310322e4c6b7811b116202941b18349013a145c0a885db06863774457809b0676010c1378d0082a3118c362867b004a10bc32c81239c16223a04ec06d08c61ae4012842f0cb2158c0068b931162060c6b780a510320d8c1a48339027e1af435586bb0c86076c34a87290e5a0fb42c185d90bee22dc57e8d0512f228a4103859709ae159c0a8406d8ac600940068a43116900960128085013a30b4006816102fe22e4471806d0022208204ec025013a118c35d81db085e021413681410a2e071c28e409d804a02140068a5b11c50216006816102fe003c47088e508c6304442888b6804b0094006809d024602140bf888b0bde09bc587408588c61aec0ed842f001a145c44f88b9186602041378339082e108c0424123804a20bc52d888a813b009400688e3113e221a012c563001a00942c5809d085e118c35c86bb0cce076c321811302fe222443d81430b4226642ca852119e2171c2b2802f0e76041c04084fd04e6386c20a841f0c0a21dc6b283b307a20f541fc8689040e094443f8813035613542148be1057a220c52482988227003403840d3877a16142cf830b0c0d02760068071110d00962b1800d0bee222c3a9874f11722394471812f028616844cc85950876118c2b2802f0e761ae435d82730cce076c321852119e20f742e38339020e020427e8417084605242768d650766305c1fc8251035206ac3698be1002f0b04580400d801a16f40c4809d002e0034012802f01a60f9c2c185f50722145c2a985570a46133c2f086dd0b1e15946a840d381a6044c006802504de11042fa839118360eec28b8d510ea61d3c2d6871e81a7027400b8943005d009600685bd031202740128845002e034c13c800d04de0f9c2fa83bb1aa2) (q (ReplayFast.packedGroup 6 0x11441388519025e0cec1a780b904ba2532049c3110126011a1a7c3f70732114412e89ae86770fdc1cc8451115609765ac866317e2148c37b8550842310fc4628211005e0fdc0ba89e70172259a108c8c502cf10fc1c285ed02a310d4087844d04e226e428c85a70286056c08fc62d0c6612fc0b34051800e17cc2fa821100a2281449188c7149e0fd401783f7087a00b413489bb16b22e3c5e180a512d202e427c89e9020e0e2c6fa80a30aca05f462b811e80a30af412e81510bda0fdc21e887d07ea10ec3b1875f04e223ac05c8051122d054615e825d0bda02fc21d843d04e222ac3d387a307ea0cec028c38b18a2028c0be805101a6045c0a8425d8b3a00bc1c9831d08660a6443e88bd0dde050426d825d06f222fa15ec583118a17b415e4211800e17cc2fa8210861717b44dc4211861608445028349949e00bc1fb843f02ea27a405c896884230c2c18e802f04220fdc21f8175122e02e4475421186160c740178385014605f40ba821106750d0e1c284430a821c8a108c37100fe001414083f705ba13ec10882190d310cee67481210b0626bc018894c863b140c4a1892086170e1439888c7118a1ccc43e825d07ee028c27d82dd02fa02fc45582190d65097646388c50b3a10ec017814f07ce063c14c84cf0df21a9c1d1889105520c1412e4301886225c2172c27b1095069e0d382c085c72c5c57d80e5150d0b7e21b8260850b0f9c2b6843305090b1e41d881b058b02e442c42c1918e23145e588c0857b248467389b8855b10cc056429b88de0f6c2b44299886619ba149c29306a5097626a825c852b1dec08380d285270d441e8841308dd09764f189e9181a279a127c2db09b9093609083ef176d082612e8208842b09341274209967a2a741718b3681af085410480d684f3001c3ea4215842a2ad206bcad501ae2cba10acac101ba2b0a104c0e301aa2b5a0d7c1af042a2c9a000c2090cb6195c5ca8b9b0001036e10380db152909de0788d1281b7036c59741af842a06bc5904275882a2e82136c4171941097612e8b3905ca2a6a12ec2df05c22a7a0d7c1af1529036e06d8ad484b30944120c5870e29081e1038a9d01ba29b211fc3d106a9089e32e820c842b197c0db81ad151d084e16d82c6840f039406c8ad6833307b42a7400189ce00040cc41e9896a32020eec0331b61074e5e280c10a721b0c20983d11899071640d88bb00b222420e0c107099504060e081c5020209dc479883500aa194a080c9090202209a0e2c09110f907060e086190d9209e402d86528383024446381a784f622aa0cdc19b13e209d44e541a584f609e44dc419b84f209ec4d84195848208fc465418f8b0616740ca41898022241a0c3c007087210ec4f74177802224820b3c393067a1344206414f8ada2302015c62f0ada001c015891c829726d42b689b88267113c30386370d2e188a091c43b183d047e0038a050c5e26ea08dc007140a21944dd813313e1044e1c886e681a716746fa81e90aca364c37a40bf88022d62048c07b1076016c42c407b80ae01544ae40298102066a00bc10f08b5003e1ba82931b3d003626d88bc801302244af4007800e002400b800d0dae335c66a8273005e041c22280290b5215ec2b8400d801a162c00b85a9000e0024090814109920702006c00d000e00240908141001e070413c89aa802f0024006816116a500260148c2d000e005c00780291822386c03d842f108e23d40048a4f0286055401784af07f223e2014c029001e0bfa03dc00d002e003c4804029801a001c00b817f001e17dc5878237046a09c41138233163a2b6c1298b0515da04341fe84a700f5005e0068071001e0bfc00b84630d76076c217800d000e0ce4211813f082e0a344a5800f04e217dc1578b0f005e060c0b58847001202fc0c7811b02aa034c4ce4017801a01c4006894b001e0034639400f800e0fd4006800f002e05fc048846303ba1af45e88563022614cc271812119ae29fc1e58011005200bc1398107088a061c5a78705177a0a8c1e98193053e2bc442b41138122118c35d81db085e003c453826f000e044c2d48de90a7a14ec002811f128e30cc01780811b72143208fc113001e16a46f4853d000a14ec291826f0122077428f8563085e229c00b80070eb2242c486850d06b600bc1e38b6c8227158c04884630d76076c217800f000e005c0898a43155e251c083802f169e05dc0aa892a8227158c04884630d7a2f4435586bb16e610bc00b80070eb21d6c48a85831afa133c0bb81551212044c017810f067a0d3c66f82a900a6340c08f4113801e02440ee88a71a8e0e6422281870b7e0fe42da81d28123003c61680910ac6003400b817f1b8e001c0908141001a00440d38a2d0c56214a048c563001e003400b89111486048a039c005053d005e0078007001a145c19c842304de11ec12b8072801f044c23186c50cf61aec0ed842f000e003400b800f0a6e0a3c70d80710c3a1054211817f0122069c4a38aaf18660a6c3b9802f020e020456e88f102aa081c4948833071e11c41bb4091801a001c00b807102fe3044007811308c61af45e88913002204844ac8c550a61003e00b858b0226118c362867b0d7a1aac35d864303b61ae4333842f000e0fd40068a4f05361b5c01782730a6e386c0388c110c3a10542cd84230b6216cc0bf8091030e) (ReplayFast.packedGroup 6 0x22ac483884b024231544a64131829a38a435d86431c36166c14c802f0d7a2f44355813110fa050c302814587f2245c55f88ea826300b471486bb0c86386c2cd8299005e30242b2842d023e13f414786b90cce14dc30e81450846166c20a828f0b16076c21683ab02ba1814083808107aa2b741d98d65054604c412882330356078c5e381c917f50536000891f0002230c000802d04d226dc430832713f604840a08e1b083e14dc4b28c550dc2187c05280af0c0a08fc4fa412380ae0dac618411f83ee38a2089c6d115da2e8c11685591609042e314869f0dde0e8c2e4832519e102864f3886302162312000cdff0001017e2d081430cfd00fe140826680570f941804001807e017c0158007140a00044ff80a1118d000600081128143001c19385ed1375017e015805f181a0004089802e80bf00ac003800100be044c4fe405f8056000400388c502e20c72015c0070056219402f884500021b9c21e83f707160b1a02fc00700733034431402b800e017c01c88ab118e050c01588bd011210e42d380d100023414314866308022f9443e8273023e231413780a11466136c19d411f805622f40a18d050c52100443e80890c5e0d0c0a7405f807e017a08dc0070059017e068800100be05f40af802f031e046a02fc039000e000402f811f140a26ec0c786e7039e37b208fc05f0072001c000811f0246063c373814d06ae10f46ea8379034e015c044862f08c21a0c30f8c30834f073c4f0414d887a0fdc4d780b91299048e4dc89e7087202243658311005d047e08f83df031d047e4dc81430b4e10e468286290cc62f7c139812f0e7a059c1ae84db0716297a02fc007005627bc5278c45005d00e600385ec8057000401583870dce017c08f8d070c9205ec1e9803f000e21f4091828b0071048e00381231189047e0a6800100560e1c373802f152209ac0008d0702f6250c21a8007070e10fc4838923028611342d38515023d05360a6802b070e0004373818f949e00ba0a6c0010056341c0bd805f070e1b9c017811b07a619240a6803882cf001c4fb4151800e248201cc271068e2e7401c414d80020a2a08dc007063a2812085c9f70c4e2482015c02b007f09bc17f402b8056000470c8427154605f2015c43f0002046c0038001070a1b9c017803f005628144638327137500ae0038001070a1b9c017802b00021b9c085403f80020e143738cf502fa109c002803e82370db45c5847307a21a8c0be403f887e19240a683d507a6193414181930432094411b81eb044a099c20f805d0a1200fa069cc7717d9013e0278b7c801b10cc16f4001800e17b400085f50be6034c0068397140a063c4f78863118a26e40a182e91a09034e00680010bea17cc502802f01a627bc18588c5021e10d410540d3805e00042fa88c50be6059c502402b870a10fc0a888c4801b00042fa85f3057a2812000c5ed005617cc2de800104e200341cb818f0236000401585f30b7a09c40068397031e10ec1a783f5046a034a0c7c00102ea01a2006cdd5087616f4017839307ce0a6437786f90cc61a9c56388c711560b040c78bf1028609cc2678523026e11e403488bf00da0032015c5f30bda09840d385bd12460c74017843d087600ac1fb80010722028c07786f10ec60fd4138890716b2198c5b78bf104e6148c205811701a509860d3800100a60504556802f07ea10ec0908ce3020e15da0d3c87d118e048c05f83488247231c2de85ed034d00ae2de8001005605f40918923063a00bc051838b00d1048e1fa843b00a605040908aad19c600bc08383f7087a028c47d863b19560bca015c87d0bda16f41388dd5118e00ac05f88aa8057160c0a0836900561284091884b011226c2015c5bd0ada052c4228261011200aa1b4c5830282113c21d843f0a320da425085c5024626d437c80810726011c18386ac86d3160c2de856d029621140158c85010225144f9435b800e212a1aac007122d0d16003885886570044475413587d2043c09a852085cb050448342cd859a0d120ddca7b15f206ec572429591d634e44a641638b4e058a0d2c1a51409097643282e5105106960d289208423247413d89b483b322ac13d887c832b04dc490412d9a3204b208fc11f0785014615c800e8003001c2f985f500a2084400088c7032a00bc1cb85ed02370dc408d41958bea17cc5278a048003001c2f683550bea001c108825d021601441cb8271052a0d5c1c5846b0a8a153421e819507ee0d6c163809101120cac53d8a75150629845428501037207640008a7886b7277c05c895e852b0e5c21d829506b62d643318bf116de148c1398369011218bc1b8c565046a37d21b4c72307ea10f41fb8717058e314406981170e7d0d6e1cb859d10960224230870116de09cc1ad847913650d6e1ae800300aa253214ac3f50876216c4d8814312be015414a4355800e084412e810b00a20d3e45e8343872e206c044859d08c21c045b78343069317b4455434384e60e5c40d81cf067711e445f425d8422014400385f513de061c462825d005e0e5c43180890bda0c464dc814302ba0ba631682e912cd097610885f5000e061c4f7805106162314087820b8286169c1c9820b02b6279c31484db0d0e27da108c0070be617d41088a050692231a108c34300a217d40038211021613ec005817509f60fdc1c28399087e)))) (q (q (ReplayFast.packedGroup 6 0x9a6002838284cf00144d64261800a0f3a081c0050205096e0028e0084af00145bc4247800a2e1a11fc005138d08de002829e846b00143714233800a13c2117c0050cf908b60028c34844b00145bd421f800a126a013c005004d033e067865a838f071c08d420f9b72046a0f0c1e10235082e20a8d1a840b00140c88cdc800b0814390820b000a0a9c0c18d71000e12a2102c00506f208120f2c1e50235082e002836f040b14e439141ff861e13ac199416384f6058c5f241fd801e2c2a0fdc00f158507de003878283d3001c4754025846200920f1c1070f9506f62d8849e82e707f40b941bb808200ec0f34035902a20fc4118ce91071008603485e7006a2e0200ac021002a06340c88db9013e14640f041978376065c53a81bd15d506de11c88ca834f160c2ce856d1af60a820cbc1bb037206dc541419387de04843128d1c804b08bc01283b0830b003c176414f935a003c0cf819d0e2a126c08f81cb03fe07940d48c028277003c10f40b5801e2c3a039cc671a9602d2035c00f0c7d012622b8d7700621b4c0bc841d00d500a621580290092001c455807308b2023608d800f08f60ce2039c0070aca15ec1af89b4809300a4097811b08b20124148858b03260ce4046841700e501260a180290236003c22c80070a2e0a3419c813b084611ec0c28565098a00bc1c9835f0e62231c2d3819703062e4c09688bf0092053a0cbc42103c5053e46488bc805305842178459000e065c1f781390d721af433186ab00521e843d289b900e226ec4388bf104fa19b44a68155135e330434381dd136500a60cb81390d7a1aac35c866307de046c2178459000e01c419c85f7084604ec01487d9140a169c2c189670bba055429189e71982165c2b284cf182e153c2c889ac8053105c09c86bb0c86076c35c866707de003c2178459034e05344c68029161e00bc0838565041e060c0a780991195065e08d800f08b2001c46288ab07da16840a18071067217dc463842114b2065c0f1c099178a22f446488be832f11640038183032d07762b58567074d066600785411a221c52014c14319e216842e3802904b5017e21d805e831f00042e041138002044a0c4c0ed03b90616007825682eb003c2874173800212e20b4c0010775056e0078bf4829f003c1234145866207a209dc499054904c60008b0282470e6c196411f888e102a089c321080d025e24a84968093003c04b4031819a001464c402d8b7232f2007c0070b9a0004007814f000e04c4016800f140900b6003800f000223141f7842f0b06349c35d86bd03b61aac5e8802d1242048400e813b10c601544b3402d801e231421783ef00020ce420b813f02b60abc08389fd12ce2afc2c9899113cd003e003802d001e04c40008a02805b000400780070062247c4618ce9005900c6007802d000e003c000803110c209e408981310bee060c461818f025e31ec6b7828d0092105c064812d063230d45c089e48063003c12982710b06000400381430876167422688c3064e27ec000837d082e10844b28bc513ea02644f68309046a08dc5de83f913ca14bc01883bf0d5d026628c8099071209b2089c0070fad02760038922801f001c2f68113013a003c09889071156212c09083ef176e050453f80a5015e180c0cd8bc11365044e2f6809d001e00040bf8188813b001c2f6809d000e003c09881691315027600385ed001e160c04e859d085a22ac089885f04e638a460486bb0d7a076c2838bd10aca22ac42580010306103c097817309da0fe409189ae8227003c09880010bee16742168139023e1ae427e866317e2148c2a9838f135e05544a6409d8b3a000401784c50289003e00381310226231c007800102fe168421681390d76190c04e85c6822710b432c842d0002003c416817f026221f409c86bb0c8628a404ec5f70225003e003809d12fe04c400780010306231c43283ef0a5627c428c85f702262c6a007c00712fe02742d0842d0262231c0d385a3023e27fc098800102721ae41cc84fd0bee050c3ef87dd09ca04bc4b4815513d20e3c1fc81750b6a0e5400785530bbe27e429183230811027609880010bee02740c18b15000202740c181310bee10b40cb83ef1c3a1aec3218a2902270fbc2f184a31c3a1aec32186b9149610b422481430b46053402f859f02120c7c28281850225065e2d0842d0e621ccc0fb83ed0b2a21c4604814d0a5623041398565020e22f420783b3057e04b204ec42d0cb204bc4bf8131000217dc04e83ef0bc610b470e86bb0c8628a427e81db0d72199c2b284e50b42050c0d385a3029a00bc0408107073235941be828d082e13b41d983d304a208cc0d581e3032e066204ec4e50b4210b400083ed0b2a21c4693811f1812053446082730d721aec27e8565020e0e6409783390cc6076c05e841709da2fc41d983d30a46153c04e8204828b15b40a241f78cb2206a0d3c3e3034d073e003891e805b0004003802d04d226da0e4c0071409069e087814c82d309a44dd414d971a38720a2c42d03f504c60008145026205340a7c0071401053600381450262054400088c502420fb4546801d0d7a218c5e88c5512cd051600080708263001c0a6802d000238a435e8bd10d5604c400e8269120e26640b4814310fa386c0a284ae829b04c4000801d123d04c6016814d1c521af45e882690262) (q (ReplayFast.packedGroup 6 0x58c04381d8809f009404c881a804b0e1401280a302e637fc003804f11822314219856d118e160c2ce837f117632ac1f082eb0159013e003802506fe0e1405181731bfe00bc02781010a0627a2027c0a3005e0dfc068800100ae2c2c53e8361009e059c28189f8808f001c4f04025808e00041c2802501a201a405082071529011e041827900d6192401280470a860a34024c51b023d011e041827900d6024c0688001002a095c01283850386011c13681e503e205e2023c2790386020c035809301a2000400a825707f600941c284510c6a0a3420e814901ee012415a8240804b020c13c816b01a210fc1c2800108a20054012846d0c92154c38c8557079a13cc0f98153030900960688083000200541c282790266011c04d809302de05ac0b6845108d201b40508127019200c40918003026a13ec12380250dee15d40f0871d038504d60b9813b06c2001c09a802e827705cc0808007005e293c45d413582ce293c45f406d88d201b4068808302d605bc1c282790266000400a8047013610fc228803102461094187832f05fa0c141ec823f0c7a088c11e899680db0344041816b02de000400a804704d209e4041800100da13dc0dd81e080db09e41c2820b02e60344041816b02de37fc0998001002a01b4240841b02da11442dd826f0abe0bbc0fc81c280db09e41c2806d0b6e082c2dc823f056a1c540e1406d812600041328263027607340364133987a179a036c2210265011e0df8279070a020c09a819d031a011c1878275000207940f9803100da091460b823e837f020c09a819f008e106413c8385066e05b40008451173a0fdc37b861303c904d613c800103cd04ce1c283fb047e0ada050c0d1000e0242041c08301a214e40be8a62809f0c3421f804e810706fc00380a101a237fc0418133034a198446340838142034404181338ada0692041c1bf0142160c04180af0d8e16740a0843b01a210fc1c28279026604d40f141338b0602bc1b082cf07e2100c1d283bf0a4604cc2a88307099e0ccc15481c083c7001c0e2c26b135d07061f882e6837f001c05080d1034a293c43e41a5870a00bc0be80a2810702841c2800701a205f445f80a3010600ba0cdc00713f1028605080d102e6040409ac17d06fd040600389e6814305cc16d80d1000e028202ec23500b9024604881c481ef0c1417d862107b21bb2075c04b0409037615180dd1566038c56640dd81ba2ffa06cc68515ee2b4406c8a80806b001c29c8379006a0d44210863506f214e401a82a50bea03dc0a888cd06a20c54075835305b20bd40c881c7120e050c43e8aad026a247207bca1d0a7200d4466837906a20c1c15285f5030e113c0a080f7140a071c0d289b917ca1b342d38100826b08b426540f7943a14e401a88cd06f20d4415285f501d60d4c16c83d105ea03dc4f483f1028214e401a88cd06f20a942fa818701d6014c17a8a1d038e26ec4638121026a338c0e089fe81ef05042278187060e104c0df859d01ee058c0e3894d03360e4c3798210833726bc357852f1155058e2c1859d089e2dbc5a881019bee1c0207bc14102c503ae50e8539006a0de414980eb02f6001c0df80f7118e21f40a081c702c622aa07bca1d0a7200d4466837906a60f441a8841305260a942fa80eb02f603dc17a8101000e0cfc0cd82a1013a054405c81a38a0600ba080c17b000e04020cdc18701020fd4386802f03c60ed2080c89112d223ac674819a81d70de429c8035054a17d41a88421119a0bd450e8001000e18d408080eb107625a44b3895f11d60224164819b838e2532080c34506aa277c4f489e701120b240e389ae81d704042ef891913de167426a83f1022a09cc075819a8203040443288630b3a13541f88115038e0972080c059070103ae10c8296819725741b3895e806b071c10d80cd03d607bc06080cb0a72064401a817d06f209c4075810104ce08740d1829b04a104061bc82d705ee1334209854719ed00d60be800103ce18841bc85530bea154403c8a1d0146298c5a4869b1be6234c01a8291020220f45888ad907422c4a148ca7714f606b453a4035806a0b8c0038d4884370de429c8079052207ac0f780cb032203ac0ce8205046a086c1284291896e0a42152c35306a20f4466840c78982031a069c02910c1013e02780d300c5013e025804e84df15842dd406785b6019a12cc45704dd07e60fc825885472bdc55e80d515a10a8648d8365122d01ce18482b109fa01ca14fc007136d026604c837c853317dc2a9429189621542147c00700522802122c2450462265a012c18d045a00944cb41bb847208a44cb411b8376046a00ac015023501ae035811a830b061408d428b8a6a046a0a7c14f023506660cc811a8133026408d40938126046a036c06d023501de03b811a84d309a408d41138226046a043c0870235011e023811a84cf099c08d4283868e046a11bc237023505a60b4811a823f047c08d427d9aa2046a0cec19d023507560ea811a8137026c08d41d783ae046a0e5c1cb023507360e6811a84f7142c08d42798a32046a0f3c1e7023509c6289811a833f067c08d41df83be046a047c08f0235025604a811a84df04bc2da426b8ac6046a063c4f5043d001600280c6830b00140c2414f800a053a096c00502590146002805081d70014075400b800a002a0e8c00503a1) (ReplayFast.packedGroup 6 0x110448b89df11ce2164044827d0aca15ec06489e28087004445d806f13c6010c2fa89e680df00ac48b801100de05ec23581c510b2050c2f989e9089a169c14680250bea11e44ef80c7030e279c023830903c6317a037c011117617d44f380f713c6010e19381c48057071445d8ce913d237fc008c8bb02b60d54090817f005604e435e8bd10022216462a80088057001c4f24009800e224401580a111d6042c53f801d001209ac066400987de20ec12680af12c202943c087850bb2010c4b38bc112be002429580a680d304841b186a1197500ae0ff80070056258c0f0806f0a06259a015c007005625841bc80a9014605f434380ad0152001c015896106f2028c0be8687012100ae00380a9004a00244af883b03fe0d740a7895d00f601a40158963012200040b6414f84d6001c0fc8963071600944af80a910760d74184806f12ce0784226814f03c6017c5ac41f9800e00944af80a9061207840378967001207fc226839302ae017c0fc4157821e18a40ab420388d605b2037c007040625840ff899b12ba0fcc054883b00f600944af8009087200ac1d78963055201ba101c0070152266c05681ff00d220ec03d8379000502b601280ac83ff001c44840a9800e224400381ff03c2080c4758ce901522532101c68d03ff009400381e112be080c0ff800712c6259c2ce844d1a920cac2c182050286324c4a6420587ce0c6a101c391014607fe0f0800702f623ac4488ce903f309ac4a641e1800e37fc4b441c18be226a20d8c033006e04b2099c10d036206e40f04093838205b41708132801f003c0494039801e00e2041c00f0105036e00780da80d7003c035406d801e01b20fbc00f0ef90056007801483e3003c107411b801e046a0f7c00f181d00b6007802c81af003c06b41e9801e156a0f2c00f03c9079e007825483bf003c0ef41e3801e295a0f0c00f163d07460078b288383003c59d41bf801e2b9a0dec00f14a106ee0078a588363003c59341af801e2cba0d6c00f14c9069e0078aba834b003c57741a3801e2bd20ccc00f14f906560078ac0830b003c54a4181801e097a0bcc00f159d05ce0078b4082df003c595416d801e2a820b5c00f1679056e01489e4829f001c4a6414d801e06020a4c00f148104f66ff80308277003c1218b32821b003c0d88b31035a2c8a084c00f035d00c600380308157003c0f040a787de001c09e824d14fe042408680a7015617ec335827e826b003c1044133801e2cfa098c00f161903a600780e8825b003c0f34127851a04b204cc17f0132060a092c4ad0465048e6ea85a71371047629182cc822700a4461411182860b92004c009107503d61ae80f48217001c4b240d38d4a0cf2064c49116d60562049c18d0322078201cc317084900c60898039109603240698093021600c201cc88d02222114064803910c9044608880c910c9044606981111096024c1fb843d001615f46b0883b05720b12088c5d901a604940188092819337fc06940318222218c21d814310ca169c00787170246211421e83f7024e05f4235811d16b2009442d8be517e209cc23c885d1076136c05c8a57068a0d046288a3502d603240618031045a2b72093c12301ee2112091c32710c504460888863012620ec1938845087a0fdc05c8c010689047638081db0cc6050c4318b5918b62112089c829012621942c18ce704d6212a088c2530206042e09288450126043c21a82530206042c4328583001e320c2b2818b01d1042e04985f10b5204c40ad85650bf1040e049886101a620a40818cd71089040e425886101a620a4217882d10ca040c2228717046d040e430884b085e034c414882d10ca024c1fa871710c6003c714814d08fe25b412686bb020e09cc27e80a5037a076c6788e1b010235e40f3842303562b740a7410189b6042a07bc001014503d621c808907520d2c083868b042d03a62fa85ce819b0a5430c81e8800b00141cf40cb84560942063c9df06ba2782056c0cb107502860148964812301a404880028137001c3ec4093800e206a043c45d0401020e2a481e6804f08d430d802680d71224035406d8ba201b42e7406b891e01aa028c31307320fe46cf80f50b0e014411f86fc80ff10cc0d340778322031a027c379019a013a036c5ab04c101ae130822f0ba500061fb843d004a00041c8854b0716120c03b405d8332080a027c53905490096012805d009e01ac0368503108a13ec0d2807f00160d6a03fc02500ba10fc027800700d601b4281884507ee044442c80b9107501b602e8007004a05cc431405d80d6001c027843f070a05cc000808300da01740178ce91372086409082810e1a03a414b8cc880bb05cc003806d009e01ac04187d907ee33a44dc807f09f608642f482dd00b901b6035804f034601ac041804f0242160c21f859d02822d441fb86c102c2001c6ff82dd09f6021c0fb806d0529021e16e80b9112a1f1403689ae810701ac2c1843f000e013c1c28451010600bc1cc83f7072e1d7c27d88eb01720d5444a82b30d22040c08e81ff0aea16d410f4083800e05cc0ca806b0a06013a036c2190bd201fc02ec05d03a101ae0358dff02e60722035c007009e00946ff843f10ca044c141817b013a04844b48bfd005e0fdc15980b913d1013e003804f004a37fc21f8173000221f440d88c7118a0a2c18381410876))) (q (q (ReplayFast.packedGroup 6 0x5e2c58455004d00060038001053e0394217802901c605fc088824d014a005c01d804300f601a407d8053032500ee00b8001053e00a40bf803b06d607f201dc0e5002e000414f802901c6093405281390d76076c088817f085e2ee401840178002039414f802901c6029c000829f01ca00a4071824d00a2042c057807a8007049405e400181ca00ec00080550011000602080171bfe0374000803b000a01ec01280ed01ea038c04483f7087a0d7401680030de2015c1548c3b0d161a4c33183c50c2a2f7c29180e704e60294024405788be005a020c01707ee10f4072803b0dce01b402b83f3004a03b421c800500f602241d782a9172215946ff80dd0082011626a80088083015c1f9858306ba027a00bc00500f60094076803b06ba0c246ff80dd005a039405d80070082005c0628089007a01b415489a902ae1a5402284cf01a101162aa811d024100ee002807b004a03b46ff80dd005a03940038133087200ec05d8393021e0104039803d08ea26a409280150222136c34f8ac68083039405d810f1bfe03742fa8285002900ee6ff80dd000e009407684390266001403d8309005a113405680cd01ca10f41fb86e7014617d4092801501c604440b18273001202e401d80410c721c0c3578bc317e2029405880b30a460d0408f8a53022e08340678a3880830fd43558bd11982209440b403b807604643788041021a0112068c0bb07ce160c00a814b055902ee00389b4816f02dc05d822c8087010c6cd40bd817a35ba030c0d100c104f606885e4826f03440c140f981a205f2018c0f9006103ee07d803080a30144018413586f600c2099c391006103060608030817b02f4018412582f600c205dc0bb0061023e0478030812b025401840f181e200c205bc0b7006103be0778030818b10e4062402181de0082035c49300d5048e2ae812481d3062c074401186060042090c2fb0021043615d801082170dd400841038572004207ec2f1002103de17c801081e70b4c00840ed800e26c2072c0071155038e003890681c3001c45f40df800e231a06ec0071375034e003875c819b001c3d040c9800e1f72063c0070ec102b600387a480e70d6403940218096008201fc1c7007d02a6544854d032d026e003809d1832231a04bc011071a00c2036c38b002100b62cd859d02d2005200ec48b0ae601b200ac015000e00745008137000e025c0e48583118a054467380cc802b00c4003801d140200944f7800502ce02240c38015005a0aa46fd86930c663412016c0970392001c00e8a01004a27bc01880c9002a23141fa88fb1ac2041c2b28bd71b2618b200ac007003a280401280050062031c0568143137204fc143802d019210f41fb839908a2026c31a8651018611ac0548e2f007209642db8225047e190400a40c98062031c003801d1402025c01289ef000a059c0c381c913fa0e4c462810f0192050c066c26b137103260038bd70c52136c2cd81f70245031e003801d140200944f78089000a059c0a88141069603d431489fd02b22312056c007003a280401289ef006202240568415087a27f446280c70c5a05640a181f71371031e087803117a2337c00440c58112034c6fd40ad800e00745008c010153001c00e8a01004a27bc0088031118a005c4fe83f70172002204fcb831845007604b84590bee00a40a68459005200740a84097800e025c6ff828f02fe23140bb80311bfe001c147815102822804217824d00d2029407e8166812f001c6ff8a01085e004400481551189007e0e5809e803700dc00d801f047608e404b842315b9029e090801d09de00c204fc27b0155024e26c80108117022c04981af01c20652049c0e501be07ea045c1850006038c0d64087847606da03ec0f901ba00c203ac0f3028e00c2032c10d02660742031c1bf037204c2028c38f0021013e0e381e480870b440084031827a00c40038c11020500f61fd8010806b2f54008402398a20042009c0071179001601a8004801b00342b685831962022c155810f117900160028013015500562a881f303c9001600283790026378a002c01306f2009429c803503ca001449f82d107f60d945fb4005806a14e40c6800500860802002c025002600d40f2853906f2063401e8005003e030404f40138046004c2a380150a7e0de41b98011004a1b9c1618092802b0de400985470a7e0a940128075002a03bc209834d05b20dcc03280370151008e1bc80130a8e11b41e8804f00fa008a00ac47508e60f442b4401386f2004c3228011004a014400a80a880a312ec09a401586f2004c3228011028a04d2009c379004a01440198cd30a82018c03a8013002a0e7a031c0ed01e20a4a028ccd30152075c01b854104e2021c1bc802500a20b2c0318c6b05b20d4a028c025087a0fdc24181f106f2028c0be80c5006e095c02840878152029c2a081d706ca030404340a9806a077a053c70f03a502861108180812300a4501407b800e26ca037c02f00de0c9c45f406f8b42050c012802f00de0c9c45e406f8376136c34f83c0808f080c001404385aa054c26384b1043d00ae0ce812c8023001c0e2804300de00ac48b8011008e0d140218170808f00ac48b828d002200944ef80890056245c4f3843b08f2011c063826b135e050c2d08cf10c5e18a42b284db06520e4c4f1406f828622ec008802b004a) (ReplayFast.packedGroup 5 0x1c23484650056009c00680b90afa21f406f8213017e0eb400081c7015500ae2f98022804f008c00d846b08ca11a400c800b002a00240028003004d00a604a802a804f008c00384d5001a046c05c8d61117a084c1ac80ff02d5003626a8007005e00342b6809a8017008c007813301d217d40058553024605a2010c0090036008c09985570e32154c013812d01e20082013c19f049d008605581ed0211001601180070042001445f4021804600140108003000e246c0cd8ce9008500866168015004205040138aad005d009e0018025804617cc20240218046000c003891b026a03045f5853d1bd5007660c801280330094011400b8882062c00e81750e35000e146812f0046000c00a85f50051000e01180250006002c007826b0002009c01783f7087a046c0048127003200841ab806d00b2011a010c0db0116030c69b40198046009409e80610bce01b400c827701ad002e0118dff0042002c0178043004f15b41c9843b00460094002800702860c9c2d0898d01c2138445e400b89fa10ec011800707ee10f4320800b1bea00046ea82888043008c018843d0966008c0018031001600042b280270a96028c31780810116008406b403189fa008c6ff8007005e09ac000807f1a79009e21d8023000a001c013803100de010a018c0230dce057c1ab8549008a063a014c44104fa05d40c5806b001e096c2c681ab0195008e0118007022600c2011c023005200c2011c009004604dc00b4023801200d400a8033039e001c3ea80bd149e27ec1468071067204a42fb8417004605bc09d8099010d008e097828d035206ac042802309aa016c0b9816d049e12ac0d840358066073c44f80070066073c0488583011a001c2b2857b16d227ea019c161006305fc00dc009002f068c00b80310366069200bc199002e00c402480b50a8e150c0f281890401005e00b8199006206940d981a2802f005c01881ee802f012400b854d0169005e0248229047200dc11d81a103aa12c40c8807d009603ac03c8067003604ac08280f701fa01dc20b81e9002e11bc14c40318092131c01984b1006a00dc0268249049600ec127806103aa07ac0288030806b00d40f58249008100d6019807503aa00d2021c26b000100ce01980358492010a019c04903d600cc041807c806707ac01980a900a500ce0d480330092019c07b80fd0069014e06c80fa8093068c0318053009201540eb804280ab0124029805503aa010a02ac04903ca069c09881a303da07ac2a8817901aa135402840498092068a029c1a3049201260d281b50261010e125803a808307d401dc1e70302000201aca4502920852013c06d0069)) (q (ReplayFast.packedGroup 4 0x87c079809302410016011800b012e003437385f5002a00146b088fb0aca041c14e8042800b003c011800b012e00343738583003a0fd42fa8015000a0c2421c844b0006001c0108bf104d600046748b5900be031c0698d17037a077411340218046002c04b800d0dce17d40108014801f0034005810309fa008c0058097001a1b9c2c1802d003a0fd42fa8015087210f41cc8019000a006c01385230386133c0498597022a1b7c13981db0c86003c19a8000801f003c21c833f0046114402782250102023c01c813f02b9009e011800b012e003437385f5002a2fc4010c66316b2010a00ec0030046001c43e800b012e0034373826b0002008c2fa85f3002a02fc06f400d801a0054011800b012e00f42fa89a8801b00bc00c8003000e15b4006801d123100360178393000a112c184800d158e1a7c02f8042801b003400c81650006001c43e80df0282058c13581d8801b008c017839307ce00640b2800b012e00f40028003000e09ac0e08001022200542d0856d155a040445e400b8012002c0c580150042151c29f8dd9004604cc373801900060032010c00b0316005401180090032006c0018007004211a423285f3001a02e443e80df017e010a010c0230266006400186e70aaa14dc006400b804200a4005801500120064011801b0006) (ReplayFast.packedGroup 3 0x4001800901f2005a000c00700320014009800312320034135800119d200942ef40058046002c04b800d0dce17cc00280c9087a00f40078bbd016e041c001809d028200741fa85f5002a13e4553800104e6071c050805c801f00340058023012e1b9c2f980050192003c08185f5002a006c2b285750e2a007c1188011099e151c049860d043e00042dc81cd185e00fa008c0c90046025c01e81c304ce075c079801101de06ac100401f801a15d40058023012e1b9c2f980050192003c081801f043e024c00481ab00c9003e21e803d1ac20eb42ba857d003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24477 : (runProg 6 (evenMask 217) (s24477,get4 s24477 0) p24477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [33, 51] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h64 h78 h87 h88 h90 h91 h92 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u96 := (R u92 (R u91 (R u90 Z1440 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1441 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1442 90) 91) 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s24477 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5781 u96 96),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u45 Z2301 45),Z3324⟩,⟨⟨Z247,(R Z4929 u76 76),Z247,Z247⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z6773 u16 16),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,(R u113 Z2507 113),Z3652⟩,⟨⟨(R u1 Z414 1),(R Z5217 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1887,(R Z7345 u16 16),Z1887,Z1887⟩,Z2751,Z3882⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5455 u22 22),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,(R u120 Z2087 120),Z2999,(R (R Z4273 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4750 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1287 90),Z5852,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u109 Z2326 109),Z3434⟩,⟨⟨(R Z297 u78 78),(R (R Z4958 u22 22) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6855 u30 30) u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2526 49),Z3708⟩,⟨⟨(R u43 Z519 43),(R Z5275 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1955,(R (R Z7425 u30 30) u88 88),Z1955,Z1955⟩,Z2785,Z4044⟩,⟨⟨(R Z932 u84 84),(R Z5487 u22 22),(R Z932 u84 84),(R Z932 u84 84)⟩,Z2175,(R u45 Z3115 45),(R Z4513 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4802 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1351 90),(R (R Z6258 u16 16) u30 30),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u109 Z2358 109),Z3488⟩,⟨⟨(R u87 Z336 87),(R (R Z5015 u76 76) u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1777,(R (R Z6973 u30 30) u88 88),Z1777,Z1777⟩,(R u113 Z2602 113),Z3762⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R (R Z5317 u22 22) u84 84) u96 96),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z2006,(R (R Z7790 u30 30) u64 64),Z2006,Z2006⟩,(R u120 Z2868 120),(R Z4098 u76 76)⟩,⟨⟨(R (R Z1063 u22 22) u23 23),Z5723,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R u43 Z2219 43),(R Z3179 u64 64),Z4550⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4863 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1514,(R Z6715 u16 16),Z1514,Z1514⟩,(R (R Z2459 u16 16) u64 64),Z3557⟩,⟨⟨Z366,(R Z5049 u76 76),Z366,Z366⟩,⟨Z1850,(R Z7282 u64 64),Z1850,Z1850⟩,(R u49 Z2682 49),Z3860⟩,⟨⟨Z724,(R (R Z5375 u84 84) u96 96),Z724,Z724⟩,Z2056,(R u113 Z2937 113),(R Z4215 u96 96)⟩,⟨⟨(R Z1143 u88 88),(R Z5754 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2242,(R Z3235 u64 64),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4706,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),Z5801,(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,(R u45 Z2310 45),Z3328⟩,⟨⟨(R u14 Z262 14),(R Z4935 u76 76),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u87 Z1613 87),(R (R Z6778 u16 16) u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2511 113),Z3660⟩,⟨⟨(R u14 Z460 14),Z5259,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u45 Z1892 45),(R (R Z7363 u16 16) u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2763 120),Z3886⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5462 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u120 Z2091 120),(R u107 Z3042 107),(R Z4284 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4774 u96 96),Z35,Z35⟩,⟨(R u92 (R u90 Z1335 90) 92),Z5953,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u45 Z2330 45),Z3451⟩,⟨⟨Z304,(R (R Z4965 u22 22) u76 76),Z304,Z304⟩,⟨Z1731,Z6870,Z1731,Z1731⟩,(R u49 Z2532 49),Z3715⟩,⟨⟨(R u107 Z551 107),Z5283,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1965,(R Z7534 u30 30),Z1965,Z1965⟩,(R u120 Z2815 120),(R Z4077 u76 76)⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z5501 u22 22),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,Z2201,(R u109 Z3134 109),Z4520⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4812 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 (R u91 Z1388 91) 92),(R Z6273 u16 16),(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,(R u45 (R u43 Z2383 43) 45),Z3496⟩,⟨⟨(R u87 Z343 87),(R Z5023 u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1781,(R Z7026 u64 64),Z1781,Z1781⟩,(R u113 Z2616 113),Z3771⟩,⟨⟨(R u109 Z657 109),(R (R Z5325 u22 22) u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2020,(R u120 Z2878 120),(R Z4115 u76 76)⟩,⟨⟨(R u87 Z1071 87),Z5730,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u43 Z2224 43),(R Z3183 u30 30),(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4875,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u90 Z1550 90),(R Z6730 u64 64),(R u90 Z1550 90),(R u90 Z1550 90)⟩,Z2480,Z3591⟩,⟨⟨(R Z377 u16 16),(R Z5197 u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1859,(R Z7299 u16 16),Z1859,Z1859⟩,(R u49 Z2700 49),Z3864⟩,⟨⟨(R Z749 u16 16),(R (R Z5381 u84 84) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2064,(R u60 Z2949 60),Z4228⟩,⟨⟨(R u87 Z1185 87),(R Z5760 u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u43 Z2246 43),Z3261,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1275 u26 26) u27 27),Z5816,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,(R u109 Z2314 109),Z3394⟩,⟨⟨Z277,(R (R (R Z4942 u76 76) u84 84) u96 96),Z277,Z277⟩,⟨(R u91 Z1617 91),Z6800,(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u113 Z2516 113),Z3677⟩,⟨⟨Z474,Z5263,Z474,Z474⟩,⟨(R u109 Z1925 109),(R Z7370 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2772 120),Z4006⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5466 u22 22) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u120 Z2095 120),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z4330 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4779,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1342 90),Z6073,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u45 Z2334 45),Z3456⟩,⟨⟨Z315,(R Z5005 u76 76),Z315,Z315⟩,⟨Z1754,(R Z6877 u64 64),Z1754,Z1754⟩,(R u113 Z2552 113),Z3737⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z5297,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1988,(R (R Z7655 u30 30) u88 88),Z1988,Z1988⟩,(R u120 Z2819 120),(R (R Z4082 u76 76) u96 96)⟩,⟨⟨Z993,(R Z5709 u96 96),Z993,Z993⟩,Z2205,(R u109 Z3143 109),Z4530⟩⟩,⟨⟨⟨Z139,Z4853,Z139,Z139⟩,⟨(R u91 Z1412 91),(R (R Z6457 u30 30) u88 88),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u109 (R u107 Z2409 107) 109),Z3519⟩,⟨⟨Z353,(R Z5030 u76 76),Z353,Z353⟩,⟨(R u107 Z1815 107),(R Z7062 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u60 Z2637 60),Z3810⟩,⟨⟨(R u109 Z664 109),(R Z5365 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,Z2046,(R u120 (R Z2889 u88 88) 120),(R Z4119 u76 76)⟩,⟨⟨(R u87 Z1083 87),Z5736,(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u107 Z2228 107),Z3207,(R Z4567 u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4892,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z6748 u16 16),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,Z2484,Z3614⟩,⟨⟨Z390,(R Z5206 u84 84),Z390,Z390⟩,⟨Z1873,(R (R Z7319 u16 16) u64 64),Z1873,Z1873⟩,(R u113 Z2718 113),Z3874⟩,⟨⟨Z772,(R Z5396 u84 84),Z772,Z772⟩,Z2079,Z2978,Z4246⟩,⟨⟨(R u87 Z1189 87),(R Z5767 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u60 (R u43 Z2250 43) 60),Z3293,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4740 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 (R u90 Z1281 90) 91),Z5827,(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,(R u109 Z2322 109),Z3415⟩,⟨⟨Z289,(R (R Z4951 u76 76) u84 84),Z289,Z289⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6833,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2520 113),Z3683⟩,⟨⟨(R u90 Z505 90),(R Z5269 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1943,(R (R Z7387 u16 16) u64 64),Z1943,Z1943⟩,(R u120 Z2776 120),(R Z4012 u96 96)⟩,⟨⟨(R Z906 u22 22),(R (R Z5472 u22 22) u96 96),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u109 (R u107 Z2129 107) 109),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z4344 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4788 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z6209,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,(R u45 (R u14 Z2338 14) 45),Z3463⟩,⟨⟨Z331,(R Z5011 u76 76),Z331,Z331⟩,⟨Z1771,(R (R Z6920 u16 16) u88 88),Z1771,Z1771⟩,(R u113 Z2556 113),Z3758⟩,⟨⟨(R Z589 u28 28),Z5305,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1993,(R Z7777 u30 30),Z1993,Z1993⟩,(R u120 (R u87 Z2823 87) 120),(R Z4088 u76 76)⟩,⟨⟨Z1002,(R Z5715 u96 96),Z1002,Z1002⟩,(R u43 Z2214 43),(R u109 Z3151 109),Z4536⟩⟩,⟨⟨⟨Z160,(R Z4859 u96 96),Z160,Z160⟩,⟨(R Z1490 u30 30),(R (R Z6597 u30 30) u64 64),(R Z1490 u30 30),(R Z1490 u30 30)⟩,Z2435,Z3546⟩,⟨⟨Z359,(R Z5041 u76 76),Z359,Z359⟩,⟨(R u107 Z1828 107),(R Z7180 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u120 Z2660 120),Z3830⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z5371 u84 84),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z2050,(R u49 Z2902 49),Z4210⟩,⟨⟨Z1129,Z5745,Z1129,Z1129⟩,(R u107 Z2238 107),Z3211,(R Z4582 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4922 u22 22) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1582,(R Z6766 u16 16),Z1582,Z1582⟩,(R u49 Z2491 49),Z3618⟩,⟨⟨(R Z403 u88 88),(R Z5213 u22 22),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1883,(R (R Z7338 u16 16) u88 88),Z1883,Z1883⟩,(R u113 Z2726 113),Z3878⟩,⟨⟨Z776,(R Z5410 u84 84),Z776,Z776⟩,(R u120 Z2083 120),(R u90 Z2990 90),Z4252⟩,⟨⟨(R u87 Z1193 87),(R Z5773 u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2270 107),Z3317,Z4672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5782 u96 96),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u45 Z2306 45),Z3325⟩,⟨⟨(R u14 Z249 14),(R Z4930 u76 76),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u91 Z1610 91),(R Z6774 u16 16),(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R u113 Z2508 113),Z3653⟩,⟨⟨(R u65 Z437 65),(R Z5220 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1888,(R Z7347 u16 16),Z1888,Z1888⟩,(R (R Z2756 u22 22) u56 56),Z3883⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z5456 u22 22),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,Z2088,(R u60 (R u43 Z3005 43) 60),(R (R Z4274 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4768 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1290 90),Z5856,(R u90 Z1290 90),(R u90 Z1290 90)⟩,(R u109 Z2327 109),Z3436⟩,⟨⟨(R Z299 u78 78),(R (R Z4960 u22 22) u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6857,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2527 49),Z3710⟩,⟨⟨(R u43 Z521 43),(R Z5276 u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1959,(R Z7456 u30 30),Z1959,Z1959⟩,Z2787,Z4048⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5488 u22 22),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,Z2176,(R u45 Z3117 45),(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4803 u22 22) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1352 90),(R (R Z6259 u16 16) u30 30),(R u90 Z1352 90),(R u90 Z1352 90)⟩,(R u109 Z2360 109),Z3489⟩,⟨⟨(R u87 Z340 87),(R (R Z5016 u76 76) u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1778,(R Z7003 u30 30),Z1778,Z1778⟩,(R u113 Z2603 113),Z3763⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5318 u22 22) u84 84),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z2008,(R (R Z7796 u30 30) u64 64),Z2008,Z2008⟩,(R u120 Z2871 120),(R Z4100 u76 76)⟩,⟨⟨(R (R Z1064 u22 22) u23 23),Z5724,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u43 Z2221 43),(R (R Z3180 u30 30) u64 64),Z4552⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4866 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1515,(R Z6719 u88 88),Z1515,Z1515⟩,(R (R Z2460 u16 16) u64 64),Z3559⟩,⟨⟨Z369,(R Z5050 u76 76),Z369,Z369⟩,⟨Z1853,(R Z7292 u64 64),Z1853,Z1853⟩,(R u49 Z2687 49),Z3861⟩,⟨⟨(R Z746 u16 16),(R (R Z5376 u84 84) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2058,Z2942,(R Z4216 u96 96)⟩,⟨⟨(R Z1144 u88 88),(R Z5755 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2243 43),(R Z3236 u64 64),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),Z5802,(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,(R u45 Z2311 45),Z3339⟩,⟨⟨(R u14 Z265 14),(R Z4936 u76 76),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1614,(R Z6784 u30 30),Z1614,Z1614⟩,(R u113 Z2512 113),Z3671⟩,⟨⟨(R u14 Z466 14),Z5260,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u45 Z1904 45),(R (R Z7364 u16 16) u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u120 Z2764 120),(R Z3934 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5463 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u120 Z2092 120),(R u107 (R u91 Z3044 91) 107),(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5995 u30 30),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u45 Z2331 45),Z3452⟩,⟨⟨Z305,(R (R Z5002 u76 76) u96 96),Z305,Z305⟩,⟨Z1742,Z6871,Z1742,Z1742⟩,(R u113 Z2549 113),Z3719⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z5284,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1967,(R (R Z7538 u30 30) u64 64),Z1967,Z1967⟩,(R u120 Z2816 120),(R Z4078 u76 76)⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z5502 u22 22),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,Z2202,(R u109 Z3137 109),Z4524⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4849 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 (R u91 Z1391 91) 92),(R (R Z6289 u16 16) u64 64),(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,(R u45 (R u43 Z2393 43) 45),Z3498⟩,⟨⟨(R u87 Z345 87),(R Z5024 u76 76),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1782,(R Z7036 u64 64),Z1782,Z1782⟩,(R u113 Z2617 113),Z3773⟩,⟨⟨(R u109 Z659 109),(R (R Z5326 u22 22) u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2021,(R u120 Z2880 120),(R Z4116 u76 76)⟩,⟨⟨(R u87 Z1072 87),Z5731,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u43 Z2225 43),(R (R Z3184 u30 30) u64 64),(R Z4564 u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4882,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u90 Z1552 90),(R Z6732 u16 16),(R u90 Z1552 90),(R u90 Z1552 90)⟩,Z2481,Z3608⟩,⟨⟨(R Z379 u16 16),(R (R Z5198 u84 84) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1861,(R Z7302 u16 16),Z1861,Z1861⟩,(R u113 Z2712 113),Z3866⟩,⟨⟨Z752,(R Z5384 u84 84),Z752,Z752⟩,Z2067,(R u60 Z2957 60),Z4230⟩,⟨⟨(R u87 Z1186 87),(R Z5762 u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2247 43),Z3262,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4734 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1276 u26 26) u27 27),Z5822,(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,(R u109 Z2315 109),Z3395⟩,⟨⟨Z283,(R (R Z4946 u76 76) u84 84),Z283,Z283⟩,⟨(R u87 Z1618 87),Z6812,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2517 113),Z3679⟩,⟨⟨(R u14 Z477 14),Z5266,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u109 Z1930 109),(R Z7375 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2773 120),Z4007⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5467 u22 22) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 (R u43 Z2103 43) 45),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z4331 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z6097 u64 64),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,(R u45 Z2335 45),Z3458⟩,⟨⟨Z318,(R Z5006 u76 76),Z318,Z318⟩,⟨Z1768,(R Z6885 u16 16),Z1768,Z1768⟩,(R u113 Z2553 113),Z3739⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5298,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1990,(R (R (R Z7659 u30 30) u64 64) u88 88),Z1990,Z1990⟩,(R u120 (R u87 Z2820 87) 120),(R (R Z4084 u76 76) u96 96)⟩,⟨⟨Z995,(R Z5710 u96 96),Z995,Z995⟩,Z2206,(R u109 Z3145 109),Z4531⟩⟩,⟨⟨⟨Z141,Z4854,Z141,Z141⟩,⟨Z1466,(R Z6469 u88 88),Z1466,Z1466⟩,(R u109 (R u107 Z2419 107) 109),Z3521⟩,⟨⟨Z354,(R Z5035 u76 76),Z354,Z354⟩,⟨(R u107 Z1818 107),(R (R Z7067 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u60 Z2643 60),Z3811⟩,⟨⟨(R Z665 u78 78),(R Z5366 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,Z2047,(R u120 (R Z2890 u88 88) 120),(R Z4120 u76 76)⟩,⟨⟨Z1093,Z5738,Z1093,Z1093⟩,(R u107 Z2229 107),Z3208,(R Z4568 u96 96)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4893,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1572,Z6758,Z1572,Z1572⟩,Z2485,Z3615⟩,⟨⟨(R Z400 u88 88),(R Z5207 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1876,(R (R Z7323 u16 16) u30 30),Z1876,Z1876⟩,(R u113 Z2719 113),Z3875⟩,⟨⟨Z773,(R Z5402 u84 84),Z773,Z773⟩,Z2080,(R u90 Z2979 90),Z4248⟩,⟨⟨(R u87 Z1190 87),(R Z5768 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2251 43),(R u120 Z3298 120),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4741 u76 76) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 (R u90 Z1283 90) 91),Z5831,(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,(R u109 Z2323 109),Z3418⟩,⟨⟨Z292,(R (R Z4955 u22 22) u76 76),Z292,Z292⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6849 u30 30),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2521 113),Z3684⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5270 u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1949,(R (R Z7394 u16 16) u64 64),Z1949,Z1949⟩,Z2778,Z4016⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5476 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,(R u109 (R u107 Z2139 107) 109),Z3105,(R Z4345 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4789 u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z6233 u16 16),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u45 (R u14 Z2339 14) 45),Z3464⟩,⟨⟨(R u87 Z332 87),(R (R Z5012 u76 76) u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1772,(R (R Z6923 u16 16) u30 30),Z1772,Z1772⟩,(R u113 Z2558 113),Z3759⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5306,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1994,(R (R Z7781 u30 30) u64 64),Z1994,Z1994⟩,(R u87 Z2831 87),(R Z4089 u76 76)⟩,⟨⟨Z1005,(R Z5716 u96 96),Z1005,Z1005⟩,(R u43 Z2216 43),Z3153,Z4545⟩⟩,⟨⟨⟨Z161,(R Z4860 u96 96),Z161,Z161⟩,⟨(R Z1491 u30 30),(R (R Z6600 u30 30) u64 64),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R Z2456 u64 64),Z3547⟩,⟨⟨Z360,(R Z5042 u76 76),Z360,Z360⟩,⟨Z1837,(R (R Z7187 u16 16) u64 64),Z1837,Z1837⟩,(R u120 Z2666 120),Z3854⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R Z5372 u84 84),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,Z2051,(R u49 Z2908 49),Z4212⟩,⟨⟨Z1130,Z5746,Z1130,Z1130⟩,(R u107 Z2239 107),Z3226,(R Z4584 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4926 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1588,(R (R Z6767 u16 16) u88 88),Z1588,Z1588⟩,(R u49 Z2495 49),Z3619⟩,⟨⟨(R Z404 u88 88),(R Z5214 u22 22),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1884,(R (R Z7341 u16 16) u88 88),Z1884,Z1884⟩,Z2731,Z3879⟩,⟨⟨Z812,(R Z5411 u84 84),Z812,Z812⟩,Z2084,(R u90 Z2991 90),(R (R Z4254 u22 22) u84 84)⟩,⟨⟨(R u87 Z1194 87),(R Z5774 u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2273 107),Z3319,Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4692,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5788 u96 96),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u45 Z2307 45),Z3326⟩,⟨⟨(R u14 Z256 14),(R Z4931 u76 76),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u91 Z1611 91),(R Z6776 u16 16),(R u91 Z1611 91),(R u91 Z1611 91)⟩,(R u113 Z2509 113),Z3654⟩,⟨⟨Z455,(R Z5221 u22 22),Z455,Z455⟩,⟨Z1889,(R (R Z7352 u16 16) u64 64),Z1889,Z1889⟩,(R (R Z2757 u22 22) u56 56),Z3884⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5458 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u120 Z2089 120),(R u60 (R u43 Z3007 43) 60),(R (R Z4275 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4769 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1293 91),Z5862,(R u91 Z1293 91),(R u91 Z1293 91)⟩,(R u109 Z2328 109),Z3437⟩,⟨⟨Z300,(R (R Z4961 u22 22) u76 76),Z300,Z300⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6863,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2529 49),Z3712⟩,⟨⟨(R u43 Z525 43),Z5279,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1962,(R (R Z7460 u30 30) u64 64),Z1962,Z1962⟩,Z2801,(R Z4056 u76 76)⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5497 u22 22),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,Z2177,(R u45 Z3119 45),(R Z4515 u96 96)⟩⟩,⟨⟨⟨Z87,(R Z4807 u22 22),Z87,Z87⟩,⟨(R u90 Z1353 90),(R (R Z6260 u16 16) u30 30),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u109 Z2361 109),Z3491⟩,⟨⟨Z341,(R (R Z5019 u76 76) u96 96),Z341,Z341⟩,⟨Z1779,(R (R Z7008 u30 30) u64 64),Z1779,Z1779⟩,(R u113 Z2604 113),Z3764⟩,⟨⟨(R u45 Z634 45),(R (R Z5321 u22 22) u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2017,Z7821,Z2017,Z2017⟩,(R u120 Z2874 120),(R Z4104 u76 76)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5726,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u43 Z2222 43),(R (R Z3181 u30 30) u64 64),(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4867 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1516,(R Z6722 u30 30),Z1516,Z1516⟩,Z2477,Z3560⟩,⟨⟨Z372,(R Z5056 u76 76),Z372,Z372⟩,⟨Z1856,(R (R Z7295 u16 16) u88 88),Z1856,Z1856⟩,(R u49 Z2688 49),Z3862⟩,⟨⟨(R Z747 u16 16),(R (R Z5377 u84 84) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2060,Z2946,Z4220⟩,⟨⟨(R Z1145 u88 88),(R Z5756 u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 Z2244 43),Z3258,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),Z5806,(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,(R u45 Z2312 45),Z3372⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4937 u22 22) u76 76) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z6787,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R u113 Z2513 113),Z3672⟩,⟨⟨(R u14 Z470 14),Z5261,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u109 Z1918 109),(R (R Z7365 u16 16) u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2769,(R Z3976 u76 76)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5464 u22 22) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2093,(R u107 (R u91 Z3045 91) 107),(R Z4312 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1338 90),Z6006,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u45 Z2332 45),Z3454⟩,⟨⟨Z307,(R Z5003 u76 76),Z307,Z307⟩,⟨Z1743,Z6872,Z1743,Z1743⟩,(R u113 Z2550 113),Z3733⟩,⟨⟨(R u107 Z556 107),Z5286,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1968,(R Z7599 u30 30),Z1968,Z1968⟩,(R u120 (R u87 Z2817 87) 120),(R Z4079 u76 76)⟩,⟨⟨Z990,(R Z5508 u22 22),Z990,Z990⟩,Z2203,(R u109 Z3139 109),Z4528⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4850,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 (R u91 Z1394 91) 92),(R (R Z6292 u16 16) u64 64),(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3500⟩,⟨⟨(R u87 Z346 87),(R Z5027 u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1784,(R (R Z7056 u16 16) u88 88),Z1784,Z1784⟩,Z2626,Z3774⟩,⟨⟨(R u109 Z660 109),(R (R Z5363 u84 84) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2043,(R u120 Z2883 120),(R Z4117 u76 76)⟩,⟨⟨Z1077,Z5732,Z1077,Z1077⟩,(R u107 Z2226 107),Z3205,(R Z4565 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4888,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1554,(R Z6739 u30 30),Z1554,Z1554⟩,Z2482,Z3612⟩,⟨⟨Z380,(R Z5202 u84 84),Z380,Z380⟩,⟨Z1862,(R (R Z7306 u16 16) u64 64),Z1862,Z1862⟩,(R u113 Z2713 113),Z3868⟩,⟨⟨Z755,(R Z5385 u84 84),Z755,Z755⟩,Z2077,(R u60 Z2958 60),Z4232⟩,⟨⟨(R u87 Z1187 87),(R Z5763 u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u60 (R u43 Z2248 43) 60),Z3263,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4735 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1278 u26 26) u27 27),Z5823,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,(R u109 Z2316 109),Z3399⟩,⟨⟨Z285,(R (R Z4947 u76 76) u84 84),Z285,Z285⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z6820 u30 30) u88 88),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2518 113),Z3680⟩,⟨⟨(R Z483 u26 26),Z5267,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u109 Z1931 109),(R (R Z7376 u16 16) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2774 120),Z4008⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z5468 u22 22) u96 96),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,(R u45 (R u43 Z2114 43) 45),(R u60 (R Z3076 u28 28) 60),(R (R Z4332 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4783,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u90 Z1345 90) 92),(R Z6133 u30 30),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,(R u45 (R u14 Z2336 14) 45),Z3460⟩,⟨⟨Z328,(R Z5007 u76 76),Z328,Z328⟩,⟨Z1769,(R Z6892 u30 30),Z1769,Z1769⟩,(R u113 Z2554 113),Z3741⟩,⟨⟨(R Z587 u16 16),Z5301,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1991,(R (R Z7775 u30 30) u64 64),Z1991,Z1991⟩,(R u120 Z2821 120),(R Z4085 u76 76)⟩,⟨⟨Z996,(R Z5711 u96 96),Z996,Z996⟩,(R u43 Z2212 43),(R u109 Z3147 109),Z4532⟩⟩,⟨⟨⟨Z158,Z4857,Z158,Z158⟩,⟨Z1477,(R Z6529 u64 64),Z1477,Z1477⟩,(R u109 (R u107 Z2420 107) 109),Z3524⟩,⟨⟨Z356,(R Z5036 u76 76),Z356,Z356⟩,⟨(R u107 Z1819 107),(R (R Z7109 u30 30) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u60 Z2648 60),Z3813⟩,⟨⟨(R u14 Z676 14),(R Z5367 u84 84),(R u14 Z676 14),(R u14 Z676 14)⟩,Z2048,(R u120 (R Z2891 u88 88) 120),(R Z4192 u84 84)⟩,⟨⟨Z1127,Z5741,Z1127,Z1127⟩,(R u107 Z2230 107),Z3209,(R Z4570 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4903,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1575,(R Z6764 u16 16),Z1575,Z1575⟩,Z2486,Z3616⟩,⟨⟨Z401,(R Z5211 u22 22),Z401,Z401⟩,⟨Z1877,(R (R (R Z7334 u16 16) u30 30) u88 88),Z1877,Z1877⟩,(R u113 Z2720 113),Z3876⟩,⟨⟨Z774,(R Z5406 u84 84),Z774,Z774⟩,(R u120 Z2081 120),(R u90 Z2982 90),Z4249⟩,⟨⟨(R u87 Z1191 87),(R Z5769 u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u60 (R u43 Z2252 43) 60),(R u120 Z3304 120),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4745 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 (R u90 Z1284 90) 91),Z5837,(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,(R u109 Z2324 109),Z3432⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4956 u22 22) u76 76) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1678,(R Z6850 u30 30),Z1678,Z1678⟩,(R u49 Z2523 49),Z3688⟩,⟨⟨Z512,(R Z5271 u96 96),Z512,Z512⟩,⟨Z1950,(R (R Z7397 u16 16) u64 64),Z1950,Z1950⟩,Z2779,Z4020⟩,⟨⟨(R u90 Z926 90),(R Z5480 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,(R u109 (R u107 Z2140 107) 109),(R u45 Z3108 45),(R Z4347 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4793 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (R Z6245 u16 16) u88 88),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R u109 Z2356 109),Z3465⟩,⟨⟨(R u87 Z334 87),(R (R Z5013 u76 76) u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1774,(R Z6926 u16 16),Z1774,Z1774⟩,(R u49 Z2576 49),Z3760⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5312,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1995,(R Z7782 u30 30),Z1995,Z1995⟩,(R u87 Z2833 87),(R Z4092 u76 76)⟩,⟨⟨Z1008,Z5719,Z1008,Z1008⟩,(R u43 Z2217 43),Z3158,Z4546⟩⟩,⟨⟨⟨Z174,(R Z4861 u96 96),Z174,Z174⟩,⟨Z1500,Z6633,Z1500,Z1500⟩,(R Z2457 u16 16),Z3551⟩,⟨⟨Z363,(R Z5045 u76 76),Z363,Z363⟩,⟨Z1847,Z7196,Z1847,Z1847⟩,(R (R Z2678 u84 84) u124 124),Z3858⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z5373 u84 84) u96 96),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,Z2053,(R u113 Z2924 113),(R Z4213 u96 96)⟩,⟨⟨Z1131,Z5752,Z1131,Z1131⟩,(R u107 Z2240 107),(R Z3232 u64 64),(R Z4586 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4927 u76 76) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z6770 u16 16) u30 30),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,(R u49 Z2499 49),Z3620⟩,⟨⟨(R Z405 u88 88),(R Z5215 u22 22),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1885,(R (R (R Z7342 u16 16) u64 64) u88 88),Z1885,Z1885⟩,Z2734,Z3880⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R Z5417 u84 84),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,(R u120 Z2085 120),(R u90 Z2992 90),(R (R Z4256 u22 22) u84 84)⟩,⟨⟨(R (R u87 Z1195 87) u88 88),(R Z5777 u96 96),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u45 Z2299 45),Z3321,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4704,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1218,Z5795,Z1218,Z1218⟩,(R u45 Z2309 45),Z3327⟩,⟨⟨(R u14 Z258 14),(R Z4932 u76 76),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u87 Z1612 87),(R Z6777 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2510 113),Z3656⟩,⟨⟨Z459,(R Z5258 u96 96),Z459,Z459⟩,⟨Z1890,(R (R Z7362 u16 16) u30 30),Z1890,Z1890⟩,(R u120 Z2762 120),Z3885⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5459 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2090,(R u107 (R u91 Z3041 91) 107),(R (R Z4276 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u90 Z1334 90) 92),Z5868,(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,Z2329,Z3439⟩,⟨⟨Z302,(R (R Z4964 u22 22) u76 76),Z302,Z302⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6869,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2531 49),Z3713⟩,⟨⟨(R u43 Z530 43),Z5280,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1964,(R (R Z7503 u30 30) u88 88),Z1964,Z1964⟩,Z2804,(R (R Z4062 u22 22) u76 76)⟩,⟨⟨(R Z959 u23 23),(R Z5498 u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,Z2178,(R u45 Z3121 45),(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4811 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1358 90),(R Z6269 u16 16),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u109 Z2363 109),Z3493⟩,⟨⟨(R u87 Z342 87),(R (R Z5020 u76 76) u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1780,(R Z7021 u64 64),Z1780,Z1780⟩,(R u113 Z2605 113),Z3765⟩,⟨⟨(R u45 Z638 45),(R (R Z5322 u22 22) u84 84),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z2018,(R Z7822 u64 64),Z2018,Z2018⟩,(R u120 Z2877 120),(R Z4113 u76 76)⟩,⟨⟨(R u87 Z1070 87),Z5727,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u43 Z2223 43),(R (R Z3182 u30 30) u64 64),(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4870,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1518,Z6725,Z1518,Z1518⟩,Z2479,Z3589⟩,⟨⟨(R Z375 u16 16),(R (R Z5193 u22 22) u84 84),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1858,(R (R Z7298 u16 16) u30 30),Z1858,Z1858⟩,(R u49 Z2694 49),Z3863⟩,⟨⟨(R Z748 u16 16),(R (R Z5380 u84 84) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2062,(R u60 Z2947 60),Z4224⟩,⟨⟨(R Z1147 u88 88),(R Z5759 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u60 (R u43 Z2245 43) 60),Z3260,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4730,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1254,Z5810,Z1254,Z1254⟩,(R u109 Z2313 109),Z3375⟩,⟨⟨Z276,(R (R Z4941 u76 76) u84 84),Z276,Z276⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6797 u30 30),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,(R u113 Z2515 113),Z3675⟩,⟨⟨(R u14 Z472 14),Z5262,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u109 Z1924 109),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2771 120),Z4005⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5465 u22 22) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u120 Z2094 120),(R (R u60 Z3073 60) u64 64),(R (R Z4329 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4778,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1341 90),Z6008,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u45 (R u14 Z2333 14) 45),Z3455⟩,⟨⟨Z309,(R Z5004 u76 76),Z309,Z309⟩,⟨Z1744,(R Z6873 u64 64),Z1744,Z1744⟩,(R u113 Z2551 113),Z3735⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z5291,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1976,(R (R Z7654 u30 30) u88 88),Z1976,Z1976⟩,(R u120 Z2818 120),(R Z4080 u76 76)⟩,⟨⟨Z992,(R Z5708 u96 96),Z992,Z992⟩,Z2204,(R u109 Z3141 109),Z4529⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4851,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 (R u91 Z1395 91) 92),Z6325,(R u92 (R u91 Z1395 91) 92),(R u92 (R u91 Z1395 91) 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3517⟩,⟨⟨Z348,(R Z5028 u76 76),Z348,Z348⟩,⟨(R u43 Z1789 43),(R (R Z7059 u16 16) u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2628,Z3794⟩,⟨⟨(R u109 Z663 109),(R Z5364 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,Z2044,(R u120 (R Z2888 u88 88) 120),(R Z4118 u76 76)⟩,⟨⟨(R u87 Z1082 87),Z5733,(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u107 Z2227 107),Z3206,(R Z4566 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4889,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1563 90),Z6742,(R u90 Z1563 90),(R u90 Z1563 90)⟩,Z2483,Z3613⟩,⟨⟨Z384,(R Z5203 u84 84),Z384,Z384⟩,⟨Z1866,(R (R Z7311 u16 16) u30 30),Z1866,Z1866⟩,(R u113 Z2714 113),Z3873⟩,⟨⟨Z758,(R Z5389 u84 84),Z758,Z758⟩,(R u120 Z2078 120),(R u60 Z2960 60),Z4236⟩,⟨⟨(R u87 Z1188 87),(R Z5766 u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u43 Z2249 43),(R u120 Z3292 120),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4736 u22 22) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1279 u26 26),Z5826,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u109 Z2317 109),Z3412⟩,⟨⟨Z286,(R (R Z4950 u76 76) u84 84),Z286,Z286⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6823 u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2519 113),Z3682⟩,⟨⟨(R u90 Z495 90),(R Z5268 u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1939,(R Z7386 u16 16),Z1939,Z1939⟩,(R u120 Z2775 120),(R Z4010 u96 96)⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z5471 u22 22) u96 96),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,(R u45 (R u43 Z2115 43) 45),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z4336 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4784 u22 22) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 (R u90 Z1346 90) 92),(R Z6165 u64 64),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,(R u45 Z2337 45),Z3462⟩,⟨⟨(R u87 Z329 87),(R Z5010 u76 76),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1770,(R Z6916 u64 64),Z1770,Z1770⟩,(R u113 Z2555 113),Z3756⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5302,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1992,(R Z7776 u30 30),Z1992,Z1992⟩,(R u120 (R u87 Z2822 87) 120),(R Z4087 u76 76)⟩,⟨⟨Z1001,(R Z5712 u96 96),Z1001,Z1001⟩,(R u43 Z2213 43),(R u109 Z3150 109),Z4534⟩⟩,⟨⟨⟨Z159,Z4858,Z159,Z159⟩,⟨(R Z1489 u30 30),(R Z6577 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3545⟩,⟨⟨Z357,(R Z5040 u76 76),Z357,Z357⟩,⟨(R u107 Z1827 107),(R Z7139 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2651 u56 56),Z3823⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R Z5368 u84 84),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,Z2049,(R u120 (R Z2892 u88 88) 120),(R Z4196 u22 22)⟩,⟨⟨Z1128,Z5742,Z1128,Z1128⟩,(R u107 Z2234 107),Z3210,(R Z4572 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4921 u76 76) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1576,(R Z6765 u16 16),Z1576,Z1576⟩,(R u49 Z2490 49),Z3617⟩,⟨⟨(R Z402 u88 88),(R (R Z5212 u22 22) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1879,(R (R Z7337 u16 16) u88 88),Z1879,Z1879⟩,(R u113 Z2725 113),Z3877⟩,⟨⟨Z775,(R Z5407 u84 84),Z775,Z775⟩,Z2082,Z2989,Z4251⟩,⟨⟨(R u87 Z1192 87),(R Z5772 u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2269 107),(R (R Z3313 u96 96) u124 124),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4749 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1286 90),Z5842,(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u109 Z2325 109),Z3433⟩,⟨⟨(R Z295 u78 78),(R (R Z4957 u22 22) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6851 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2524 49),Z3707⟩,⟨⟨(R u43 Z516 43),(R Z5272 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1953,(R Z7402 u30 30),Z1953,Z1953⟩,Z2780,Z4032⟩,⟨⟨(R u90 Z927 90),(R Z5482 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,(R u109 (R u107 Z2141 107) 109),(R u45 Z3113 45),(R Z4368 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4798 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1350 90),(R (R Z6257 u16 16) u30 30),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u109 Z2357 109),Z3467⟩,⟨⟨Z335,(R (R Z5014 u76 76) u96 96),Z335,Z335⟩,⟨Z1775,(R Z6927 u16 16),Z1775,Z1775⟩,(R u49 Z2588 49),Z3761⟩,⟨⟨Z618,(R (R Z5316 u22 22) u84 84),Z618,Z618⟩,⟨Z1996,(R (R Z7786 u30 30) u64 64),Z1996,Z1996⟩,(R u120 Z2867 120),(R Z4096 u76 76)⟩,⟨⟨Z1042,Z5720,Z1042,Z1042⟩,(R u43 Z2218 43),Z3163,Z4548⟩⟩,⟨⟨⟨Z180,(R Z4862 u96 96),Z180,Z180⟩,⟨Z1513,(R Z6669 u64 64),Z1513,Z1513⟩,(R (R Z2458 u16 16) u64 64),Z3553⟩,⟨⟨Z365,(R Z5046 u76 76),Z365,Z365⟩,⟨Z1849,(R Z7277 u64 64),Z1849,Z1849⟩,Z2681,Z3859⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z5374 u84 84) u96 96),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,Z2054,(R u113 Z2930 113),(R Z4214 u96 96)⟩,⟨⟨(R Z1142 u88 88),(R Z5753 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u107 Z2241 107),(R Z3234 u64 64),(R Z4588 u96 96)⟩⟩,⟨⟨⟨Z244,(R Z4928 u76 76),Z244,Z244⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z6771 u16 16),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,(R u49 Z2505 49),Z3641⟩,⟨⟨(R u1 Z408 1),(R Z5216 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1886,(R (R Z7344 u16 16) u30 30),Z1886,Z1886⟩,Z2742,Z3881⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R Z5454 u22 22) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,Z2086,(R Z2993 u124 124),(R Z4272 u84 84)⟩,⟨⟨(R (R u87 Z1196 87) u88 88),(R Z5778 u96 96),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u45 Z2300 45),Z3322,Z4689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24477 ok24477)
