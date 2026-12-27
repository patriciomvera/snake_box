import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s43906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 936856480001851440) (lf 57349)) (node (lf 1368103) (lf 837748699420655632) (lf 1368103) (lf 1368103)) (node (lf 5167996939) (lf 8265069192104676802624) (lf 5167996939) (lf 5167996939)) (node (lf 15638241477) (lf 9002749775282748817420) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3285391) (lf 13490004101) (lf 13490004101)) (node (lf 3959840787) (lf 864790088797028376) (lf 3959840787) (lf 3959840787)) (node (lf 44535523123217) (lf 122606285127700) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438291535) (lf 1044913185855242254) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44531361898505) (lf 139648916504600) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341803) (lf 1144016568389681180) (lf 4228341803) (lf 4228341803)) (node (lf 729159) (lf 122609505796144) (lf 729159) (lf 729159)) (node (lf 16443662517) (lf 801734202898137130) (lf 16443662517) (lf 16443662517))) (node (node (lf 13745439023113) (lf 864793393975787578) (lf 13745439023113) (lf 13745439023113)) (node (lf 614467) (lf 9371783757939645825076) (lf 614467) (lf 614467)) (node (lf 6510321749) (lf 1153014972222357512) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 8560172045895129923620) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 140753461166128) (lf 7158066364012550996100)) (node (lf 127555698213028) (lf 7527082309176361648144) (lf 127555698213028) (lf 127555698213028)) (node (lf 100344827939107644646129676) (lf 8855392028460266979400) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257831) (lf 1153014972490792972) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 3557187621) (lf 918839882200645656) (lf 3557187621) (lf 3557187621)) (node (lf 114912858317001) (lf 122607493185586) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 140748226986004) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817677) (lf 112163272884252) (lf 114909770817677) (lf 114909770817677)) (node (lf 532539) (lf 1008918473160097820) (lf 532539) (lf 532539)) (node (lf 2023623) (lf 140750239719486) (lf 2023623) (lf 2023623)) (node (lf 8523833459) (lf 134151156957232) (lf 8523833459) (lf 8523833459))) (node (node (lf 3959676955) (lf 927848738507571264) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 8265060178308352278580) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843423) (lf 8707745983091911983112) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 1153049059096592422) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 8560172060188781084734) (lf 11074183301)) (node (lf 401445) (lf 8855301925681393827856) (lf 401445) (lf 401445)) (node (lf 130305886822541) (lf 9371954912317672259668) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388489) (lf 7674674273965792755724) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112159649513604) (lf 89619861569552) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702322573477) (lf 1008922871206674456) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353737) (lf 116009482977316) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 1062930883168043028) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013756563) (lf 878304192522305566) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956063) (lf 7527082316872943042590) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368585) (lf 8707493781512778776584) (lf 14564368585) (lf 14564368585)) (node (lf 17248985309) (lf 1062977066146562152) (lf 17248985309) (lf 17248985309))) (node (node (lf 88521357615247) (lf 1144024269602144328) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486430125394151096454) (lf 7822284280641524072506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005191888) (lf 6051198665889813790732) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293461) (lf 8707718980185845383210) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 8781713142954398154832) (lf 11208351879)) (node (lf 12819161231) (lf 105557411463192) (lf 12819161231) (lf 12819161231)) (node (lf 114912858300559) (lf 122604942131212) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 1153049057351761932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113809185431687) (lf 98966985670680) (lf 113809185431687) (lf 113809185431687)) (node (lf 1396146674166186006) (lf 837768490630152220) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1744981) (lf 950367284923760682) (lf 1744981) (lf 1744981)) (node (lf 1153054011597586640) (lf 1153052356423565332) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 117110136283283) (lf 918833290969448500) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581121) (lf 8855301933377975222302) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 1098966279136378888) (lf 1827037) (lf 1827037)) (node (lf 141304358953151) (lf 855774093315014692) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 123158188531870) (lf 1144037463741677664) (lf 123158188531870) (lf 123158188531870)) (node (lf 128107132035271) (lf 9371900854828492554298) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 882793497290637324) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 936846584397054000) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1044949469739221040) (lf 1138821)) (node (lf 15503515783) (lf 927820693310242832) (lf 15503515783) (lf 15503515783)) (node (lf 13758980235) (lf 8855392024062220468288) (lf 13758980235) (lf 13758980235)) (node (lf 15906676901) (lf 8707610877302113878028) (lf 15906676901) (lf 15906676901))) (node (node (lf 1812062219) (lf 3441009) (lf 1812062219) (lf 1812062219)) (node (lf 133603213615283) (lf 954862082686615576) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395977) (lf 1062965520469164052) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 7674728318260832927758) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44533509398541) (lf 98959536447516) (lf 44533509398541) (lf 44533509398541)) (node (lf 138001528610995) (lf 954868679756480540) (lf 138001528610995) (lf 138001528610995)) (node (lf 12617996333166321254422) (lf 129756532932656) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 134705544077493) (lf 1044928582776586282) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573011789929414664) (lf 927848738104918074) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 7822284277342989189172) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 936823494652854280) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 8707800041680603316260) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 9002866889763781591090) (lf 4630585349)) (node (lf 12550758539) (lf 8855247882485865283600) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 9372026963314640552008) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 882782497342357516) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825639461) (lf 1080969471201902616) (lf 3825639461) (lf 3825639461)) (node (lf 123709085573321) (lf 116011631378500) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 8707601874500905631764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936828446616682632) (lf 116553870237724) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 483357) (lf 1008919572671741980) (lf 483357) (lf 483357)) (node (lf 1777753) (lf 140753058463827) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 855785095008075832) (lf 2056435) (lf 2056435))) (node (node (lf 12550627475) (lf 954870336271843392) (lf 12550627475) (lf 12550627475)) (node (lf 8412670170696942895236) (lf 8265069185507607035956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 8781587002582412951560) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 882798990016774186) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 8707908142365311565886) (lf 1006706695)) (node (lf 892977) (lf 8855337954478412857360) (lf 892977) (lf 892977)) (node (lf 8707854109071898132620) (lf 74772361117704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080992019110461640) (lf 7674701295563557027852) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 43431850270731) (lf 810737552788455440) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702591025301) (lf 1144037459110920216) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609906966728) (lf 1062972118612672548) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107217) (lf 9002812830075578630164) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46730922074131) (lf 918841536971112478) (lf 46730922074131) (lf 46730922074131)) (node (lf 8523341855) (lf 8855247890182446678046) (lf 8523341855) (lf 8523341855)) (node (lf 761939) (lf 7231763262812585050120) (lf 761939) (lf 761939)) (node (lf 140754267570412) (lf 140753327358060) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 87421577519247) (lf 1080976073842098252) (lf 87421577519247) (lf 87421577519247)) (node (lf 40136939708425) (lf 7600959380553625829434) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445746397715736690848) (lf 6789068428839538032652) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3473689) (lf 8707746001783609655338) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 1153051262549065832) (lf 13745036271623)) (node (lf 104465014505614) (lf 116553869918232) (lf 104465014505614) (lf 104465014505614)) (node (lf 8781650092566125297862) (lf 950363984375562252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177963) (lf 1153052355886694412) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671480971) (lf 105564055535640) (lf 10671480971) (lf 10671480971)) (node (lf 466997) (lf 927840484519739420) (lf 466997) (lf 466997)) (node (lf 102762974726248130400632900) (lf 1071979318270083114) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846348531) (lf 855774099891798052) (lf 16846348531) (lf 16846348531))) (node (node (lf 116560313360530) (lf 954862087988478004) (lf 116560313360530) (lf 116560313360530)) (node (lf 1441187619047669808) (lf 8265096195010743402526) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810587) (lf 7231862342004387381256) (lf 1810587) (lf 1810587)) (node (lf 9445881521099733975230) (lf 1062939679261065252) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 303139) (lf 810727101253746704) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 7527172407557188288576) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990851) (lf 1098966279404814348) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 855785088431358000) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 140751447654448) (lf 1138823)) (node (lf 15637733541) (lf 1143993478645252112) (lf 15637733541) (lf 15637733541)) (node (lf 42336231399437) (lf 9372026958916594040896) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944167) (lf 6789167508031340363788) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3178869) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376486105250) (lf 864793387331960856) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 53331750395921) (lf 122606553661476) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 765699907515662356) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389090457605734408) (lf 107214866432028) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 138001260109995) (lf 918844280247222300) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023641) (lf 134155384815664) (lf 2023641) (lf 2023641)) (node (lf 139654554599654) (lf 97867272699952) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10330573028832560971784) (lf 1080971125435793466) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926681115943859833552900) (lf 7527172400960118521908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843421) (lf 7674647250169005228040) (lf 1843421) (lf 1843421)) (node (lf 3285391) (lf 1153051257985663012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3440973) (lf 7674728341350577111096) (lf 4630814725)) (node (lf 3288686629) (lf 7822257235954015617040) (lf 3288686629) (lf 3288686629)) (node (lf 121510062301381) (lf 8265096220299510841420) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584161895) (lf 1071933684510490636) (lf 7584161895) (lf 7584161895))) (node (node (lf 5167620109) (lf 3383707) (lf 5167620109) (lf 5167620109)) (node (lf 3557072917) (lf 1080973869248479256) (lf 3557072917) (lf 3557072917)) (node (lf 123709085573265) (lf 129757338665068) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856913457) (lf 8560054943508725055508) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 131948911812636) (lf 1204243) (lf 1204243)) (node (lf 434205) (lf 1080980466318344220) (lf 434205) (lf 434205)) (node (lf 5973385241) (lf 5460866824533992112136) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 140749837697080) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478164980977407000588) (lf 1080969474624847936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6912811079) (lf 8855392017465150701620) (lf 6912811079) (lf 6912811079)) (node (lf 1585320401457348688) (lf 1153052355618258952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326223) (lf 1071950177184907306) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 1153055657777070142) (lf 2617368583)) (node (lf 7315169293) (lf 8265069165716397735952) (lf 7315169293) (lf 7315169293)) (node (lf 61028331806735) (lf 116009215295500) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 8560172032700990390284) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593089371192508422) (lf 878307490117713936) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1098979476296319124) (lf 864777994168942620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8855446076609772716176) (lf 116009617195046) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419347177) (lf 1153022669609173012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46731190542357) (lf 1080971123556745246) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575583) (lf 8264979101420431556638) (lf 12953575583) (lf 12953575583)) (node (lf 778315) (lf 1153002877594271752) (lf 778315) (lf 778315)) (node (lf 140753864851676) (lf 6567806592340562624548) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 8191210140627843072142) (lf 1144027568137027662) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 9371846811632964010042) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892581) (lf 8781316788803793485836) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 1153035865225297962) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760533807327459983364) (lf 3260771) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130854635749518) (lf 810734797835190296) (lf 130854635749518) (lf 130854635749518)) (node (lf 8781650092016033906830) (lf 1004417075508805644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823949) (lf 855771899660582926) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892706439) (lf 112163272884248) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542169) (lf 1144013269854748700) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311307415701) (lf 116010422517808) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 1062939682751217700) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 1008905283517022260) (lf 2080579607) (lf 2080579607)) (node (lf 141300197695649) (lf 9371954882630858309662) (lf 141300197695649) (lf 141300197695649)) (node (lf 1728715) (lf 1153011673687425032) (lf 1728715) (lf 1728715)) (node (lf 17249067249) (lf 6789203550022498926628) (lf 17249067249) (lf 17249067249))) (node (node (lf 1351843) (lf 918813493921251344) (lf 1351843) (lf 1351843)) (node (lf 7969930299079227113608) (lf 8855337980866691924032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876069) (lf 6567779557548658819084) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 1062950674377408560) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 140753058463792) (lf 1335435)) (node (lf 15637880997) (lf 9371657637358869921808) (lf 15637880997) (lf 15637880997)) (node (lf 100344827939109294114947140) (lf 8855355999663247949896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 6912794663) (lf 8560054939110678544396) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 1008908577555300376) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 10738098224) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485263) (lf 882793497827508244) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88520417992841) (lf 109962102112284) (lf 88520417992841) (lf 88520417992841)) (node (lf 1126004372998013082) (lf 1080973869248479260) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728663) (lf 1062965522482430002) (lf 1728663) (lf 1728663)) (node (lf 1693417238545760312) (lf 114359947362352) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1946378251) (lf 900825483422752832) (lf 1946378251) (lf 1946378251)) (node (lf 125908377215173) (lf 8855337974269622157364) (lf 125908377215173) (lf 125908377215173)) (node (lf 794719) (lf 7674701293364533772296) (lf 794719) (lf 794719)) (node (lf 3514795) (lf 1044926379994775590) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 1153035866164822072) (lf 13221568645)) (node (lf 352293) (lf 7527136352371890192400) (lf 352293) (lf 352293)) (node (lf 121510062301325) (lf 8265096221399022469198) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282160193960349040712) (lf 9002812825677532119052) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 79174300680324) (lf 3506559) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973740197) (lf 1080976068271767576) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724066449) (lf 17181696160) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129722499121) (lf 828743699055116308) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403094675) (lf 139651063988252) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244511) (lf 1144046255204073500) (lf 35738356244511) (lf 35738356244511)) (node (lf 729161) (lf 630578717843881992) (lf 729161) (lf 729161)) (node (lf 17249034485) (lf 1044942876427747396) (lf 17249034485) (lf 17249034485))) (node (node (lf 10551960982613777399822) (lf 927851487487967304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 9372026952319524274228) (lf 15503794375) (lf 15503794375)) (node (lf 141302345474209) (lf 7674485122781442850828) (lf 141302345474209) (lf 141302345474209)) (node (lf 3522833) (lf 7010591503803715354666) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 1153052359644790852) (lf 10134560903)) (node (lf 16040419495) (lf 9371954874934276915216) (lf 16040419495) (lf 16040419495)) (node (lf 100948774286038799349235726) (lf 950350790235832332) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 8707800028486463782924) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 1080971122617221136) (lf 9731956875) (lf 9731956875)) (node (lf 3825623079) (lf 954849988058529820) (lf 3825623079) (lf 3825623079)) (node (lf 1745107) (lf 950357389318963242) (lf 1745107) (lf 1745107)) (node (lf 1153054011731837160) (lf 1153029266679037972) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46732801187861) (lf 864790088797028387) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325179) (lf 7527136360068471586846) (lf 17114325179) (lf 17114325179)) (node (lf 1007691) (lf 855771899257929736) (lf 1007691) (lf 1007691)) (node (lf 1720444884026638398) (lf 8707628904894762926116) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 123708011454623) (lf 1144030866671910996) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135164195684672269221896) (lf 8265069188806141919290) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876131) (lf 765699906978791436) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 9003074050948594499626) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110510650499207) (lf 3309929) (lf 110510650499207) (lf 110510650499207)) (node (lf 62126769446929) (lf 954849988058529816) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434573) (lf 140751649472524) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 738668407435853838) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 131948911812632) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526453) (lf 927843783054671900) (lf 12953526453) (lf 12953526453)) (node (lf 9003002018649834406036) (lf 116011630624816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564533) (lf 91270202916902) (lf 7852564533) (lf 7852564533))) (node (node (lf 253975) (lf 1144013269854748707) (lf 253975) (lf 253975)) (node (lf 1153027620231119008) (lf 7600896326860307644468) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1663131) (lf 7231889363602151653384) (lf 1663131) (lf 1663131)) (node (lf 141304358904001) (lf 9002839860469435924516) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10773348927598900822020) (lf 1080943082922508304) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560262142083443753096) (lf 8265060184905422045248) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 7674584201973245181964) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 1062953972912341040) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 1044942872669356080) (lf 90117)) (node (lf 1324114368157466630) (lf 864770297587531792) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302214667) (lf 8855365002464456196160) (lf 5302214667) (lf 5302214667)) (node (lf 15638241445) (lf 1153011673955860492) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490069641) (lf 3309935) (lf 13490069641) (lf 13490069641)) (node (lf 7718002739) (lf 900818886352863256) (lf 7718002739) (lf 7718002739)) (node (lf 62128917192783) (lf 950352989795991572) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995278) (lf 1062927584633159694) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 44533509398543) (lf 139651063988248) (lf 44533509398543) (lf 44533509398543)) (node (lf 3959840811) (lf 900825483422728220) (lf 3959840811) (lf 3959840811)) (node (lf 729111) (lf 127557509644336) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 828755800662409258) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759301641) (lf 878307492936286266) (lf 31337759301641) (lf 31337759301641)) (node (lf 1614019) (lf 7379562419573154644020) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 828737101985349640) (lf 6510321741) (lf 6510321741)) (node (lf 141303419248833) (lf 8707745998485074772004) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1089541) (lf 3375433) (lf 140753863868464) (lf 1089541)) (node (lf 127554490237064) (lf 7600869285471334072336) (lf 127554490237064) (lf 127554490237064)) (node (lf 100344827939109294114897932) (lf 9371900862525073948744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577847527) (lf 801717702841729036) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944059559947) (lf 3473785) (lf 15944059559947) (lf 15944059559947)) (node (lf 3557187605) (lf 927847081589604376) (lf 3557187605) (lf 3557187605)) (node (lf 123709085573325) (lf 122607895838776) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 738671705970737172) (lf 17114718415) (lf 17114718415))) (node (node (lf 114909770817673) (lf 113262784528412) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362559517) (lf 1080976068271767580) (lf 4362559517) (lf 4362559517)) (node (lf 1630359) (lf 936856480203276356) (lf 1630359) (lf 1630359)) (node (lf 8523833451) (lf 17181179952) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671579283) (lf 954868679756480547) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 8855355988668131672116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827023) (lf 1153029265873731592) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 801734195516145706) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3293521) (lf 1153029269497610302) (lf 13221666949)) (node (lf 3288637453) (lf 9371810759746200797200) (lf 3288637453) (lf 3288637453)) (node (lf 130306960629901) (lf 9372026969911710318676) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145189) (lf 8707691942095406694412) (lf 16175145189) (lf 16175145189))) (node (node (lf 112159850864772) (lf 107212047613968) (lf 112159850864772) (lf 112159850864772)) (node (lf 134702322573461) (lf 1080980466318344216) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085524113) (lf 122606552743972) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312604388730732592) (lf 1071938082557001748) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7748434236364146507923) (lf 864780749256523806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341791) (lf 7600869293167915466782) (lf 4228341791) (lf 4228341791)) (node (lf 15101272265) (lf 1152998479547695112) (lf 15101272265) (lf 15101272265)) (node (lf 17248919773) (lf 1071984265401319528) (lf 17248919773) (lf 17248919773))) (node (node (lf 105014166282395) (lf 927853686511222860) (lf 105014166282395) (lf 105014166282395)) (node (lf 1646665) (lf 8265006138411358617658) (lf 1646665) (lf 1646665)) (node (lf 8302034753247350751392) (lf 6272559594774731063308) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375385) (lf 9002866885365735079978) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 1153051260938453072) (lf 13356032135)) (node (lf 16040583335) (lf 109955994845208) (lf 16040583335) (lf 16040583335)) (node (lf 131405532717255) (lf 950357387305697292) (lf 131405532717255) (lf 131405532717255)) (node (lf 1941613) (lf 8781713105571002810380) (lf 1941613) (lf 1941613))) (node (node (lf 10671497359) (lf 107214463729688) (lf 10671497359) (lf 10671497359)) (node (lf 1396149973103722518) (lf 864790088797028380) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 64327403610181) (lf 1004417077522071594) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679219) (lf 765702107344224292) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136283269) (lf 918841538447507508) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592313) (lf 9371810767442782191646) (lf 4362592313) (lf 4362592313)) (node (lf 1810643) (lf 140748226887688) (lf 1810643) (lf 1810643)) (node (lf 141304358887615) (lf 882795691481890852) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1008911880453079184) (lf 1144046259834699888) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147913) (lf 8855446063959214129210) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 936836692819181580) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 1044932977064558640) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1062963868517138480) (lf 1204357)) (node (lf 15503515783) (lf 954842291477118992) (lf 15503515783) (lf 15503515783)) (node (lf 13893197963) (lf 9371900858127027437632) (lf 13893197963) (lf 13893197963)) (node (lf 16443547845) (lf 1153012773467504652) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 133602810945683) (lf 1008905279020367896) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843418185) (lf 1098994317488193556) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 8560226076996030562318) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398537) (lf 98966985670684) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015911211163) (lf 1008911876090232860) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777875) (lf 129757338239024) (lf 1777875) (lf 1777875)) (node (lf 1103514964915290292) (lf 1062942981286101034) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573028832560988180) (lf 954870335869190202) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 46734412161093) (lf 8265006135112823734324) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 1044909887320358920) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 1153035864822644772) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3539273) (lf 1153049059901898802) (lf 1409392645)) (node (lf 15772115115) (lf 9371756716550672252944) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871749) (lf 7822347340931912024140) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 936825693676109836) (lf 15503777959) (lf 15503777959))) (node (node (lf 1946296333) (lf 3219847) (lf 1946296333) (lf 1946296333)) (node (lf 3825639445) (lf 1144019866924613656) (lf 3825639445) (lf 3825639445)) (node (lf 132505178595529) (lf 122608701145156) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 9002749779680795328532) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 936836693155233932) (lf 116561319460892) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 532533) (lf 1080977167783411740) (lf 532533) (lf 532533)) (node (lf 6510288981) (lf 140753058463839) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 882806692772347960) (lf 2056427) (lf 2056427))) (node (node (lf 12550627467) (lf 1008911880586788928) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172895966150788) (lf 8855364995867386429492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 9002947931467330224136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 936842186350526506) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3473749) (lf 8781695118660283990078) (lf 2617319431)) (node (lf 7315267597) (lf 7600977371862391160848) (lf 7315267597) (lf 7315267597)) (node (lf 8707854107422429315212) (lf 116007603929096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 8707718963693170966540) (lf 7449976939) (lf 7449976939))) (node (node (lf 17043571204103) (lf 878300893047848976) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702322458773) (lf 1144046255204073496) (lf 134702322458773) (lf 134702322458773)) (node (lf 8265082710607389065360) (lf 140751649669156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419363561) (lf 1153019371074240532) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46731190509587) (lf 927848736225869854) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953575611) (lf 9371756724247253647390) (lf 12953575611) (lf 12953575611)) (node (lf 761931) (lf 7674485120582419595272) (lf 761931) (lf 761931)) (node (lf 140754267570396) (lf 140753461575790) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 8191075032088930599054) (lf 1144026468625399884) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874311) (lf 7822320309438543102010) (lf 57729796874311) (lf 57729796874311)) (node (lf 843877) (lf 7231790286609372577804) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 1153029268155433002) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852209157) (lf 3539297) (lf 1153052362060709992) (lf 40133852209157)) (node (lf 130854635782310) (lf 123151744991256) (lf 130854635782310) (lf 130854635782310)) (node (lf 8191291231262545068174) (lf 1004407179904008204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 1153055654421626892) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113810124955787) (lf 105557613084696) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362543129) (lf 954862082686615580) (lf 4362543129) (lf 4362543129)) (node (lf 102762089264516544363790356) (lf 1098994318964588586) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 882795697656070180) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087049461892) (lf 954862082686738484) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115691389089) (lf 8855392005370522796062) (lf 106115691389089) (lf 106115691389089)) (node (lf 1827019) (lf 7674584199774221926408) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 1071946878650023972) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 319523) (lf 837748699420622864) (lf 319523) (lf 319523)) (node (lf 128107668971721) (lf 7600959383852160712768) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990819) (lf 140748226920460) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 882806686598234160) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1062977062656868400) (lf 1204359)) (node (lf 15637880999) (lf 6641539514444890226704) (lf 15637880999) (lf 15637880999)) (node (lf 59928820162629) (lf 7600977402648716738632) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274567) (lf 7010528436916257636364) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3195253) (lf 13624254603) (lf 13624254603)) (node (lf 1089970077883973778) (lf 900822184887795736) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 62127843418129) (lf 122606687879206) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735759) (lf 87970862727188) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 79724190736521) (lf 105564055535644) (lf 79724190736521) (lf 79724190736521)) (node (lf 855786745484361882) (lf 927851479636181020) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777815) (lf 17180549168) (lf 1777815) (lf 1777815)) (node (lf 7852597305) (lf 101165807632432) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269787) (lf 1144021520219095098) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 7600959377255090946100) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 1153019370268934152) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 1153052357497307172) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 1153029269094957112) (lf 9463472261)) (node (lf 401451) (lf 8264979093723850162192) (lf 401451) (lf 401451)) (node (lf 130306155323589) (lf 8855392030659290234956) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161893) (lf 1098955282677366796) (lf 7584161893) (lf 7584161893))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7852171301) (lf 1144024264971190296) (lf 7852171301) (lf 7852171301)) (node (lf 132505178595473) (lf 134154579869812) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856716849) (lf 8707628896098669903892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 131952334995484) (lf 3422724115) (lf 3422724115)) (node (lf 1423172670513905692) (lf 1144030862041055260) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 6510288969) (lf 720652915320127496) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 1062953976402378814) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 1080971125838446656) (lf 1302559) (lf 1302559)) (node (lf 4899528711) (lf 9371900851529957670964) (lf 4899528711) (lf 4899528711)) (node (lf 1585320401457315920) (lf 1153055654153191432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375377) (lf 1098971775351783466) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3473751) (lf 8781587035567761784900) (lf 4764852231)) (node (lf 892941) (lf 8855364976076177129488) (lf 892941) (lf 892941)) (node (lf 61028197556295) (lf 122606285062156) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 8707745985290935238668) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593097067841052682) (lf 900827137522073616) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1098977826827436180) (lf 900806791724777500) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 1062965521677123622) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 8707718968091217477652) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46730922074117) (lf 1144021518340046878) (lf 46730922074117) (lf 46730922074117)) (node (lf 17114341567) (lf 8855274911780210950174) (lf 17114341567) (lf 17114341567)) (node (lf 680011) (lf 738678308946083848) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 6789167521225479897124) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140077751713934) (lf 1008922877850550356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 7822338323837052616762) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925349) (lf 9002677717688710758412) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 8707908131370195288106) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205138888510980100) (lf 3309923) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362477585) (lf 837756396002066456) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 1062965519932293132) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 936836692953399310) (lf 16175177933) (lf 16175177933))) (node (node (lf 13892837519) (lf 113262784528408) (lf 13892837519) (lf 13892837519)) (node (lf 4362543157) (lf 864793387331960860) (lf 4362543157) (lf 4362543157)) (node (lf 134704470204565) (lf 116010825220144) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679253) (lf 1098968479770247204) (lf 7852679253) (lf 7852679253))) (node (node (lf 204823) (lf 1008913530995081268) (lf 204823) (lf 204823)) (node (lf 106115624272032) (lf 7084387492795500675124) (lf 106115624272032) (lf 106115624272032)) (node (lf 2056403) (lf 7674593206973476683784) (lf 2056403) (lf 2056403)) (node (lf 17249067233) (lf 9002812838871671652388) (lf 17249067233) (lf 17249067233))) (node (node (lf 1368227) (lf 927820693310210064) (lf 1368227) (lf 1368227)) (node (lf 8560226109437932765320) (lf 9371846814931498893376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852597349) (lf 6789140486433576091660) (lf 7852597349) (lf 7852597349)) (node (lf 3162419) (lf 140749836845104) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597579) (lf 3260741) (lf 1071986461069115440) (lf 1597579)) (node (lf 15637717129) (lf 6862999522521609830416) (lf 15637717129) (lf 15637717129)) (node (lf 100344237589254090412032012) (lf 8265069196502723313736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927463) (lf 8707628891700623392780) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 3825639475) (lf 1080966172666970136) (lf 3825639475) (lf 3825639475)) (node (lf 62128917192721) (lf 14161281072) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718443) (lf 936836693356052500) (lf 17114718443) (lf 17114718443))) (node (node (lf 114909770817679) (lf 109955995164700) (lf 114909770817679) (lf 114909770817679)) (node (lf 1126002723126591642) (lf 1144024264971190300) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827015) (lf 1062965522885083192) (lf 1827015) (lf 1827015)) (node (lf 206715166064696) (lf 127554087092272) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 3959660571) (lf 900827140743299136) (lf 3959660571) (lf 3959660571)) (node (lf 117111478853765) (lf 9371846808334429126708) (lf 117111478853765) (lf 117111478853765)) (node (lf 778319) (lf 8560145008904202862600) (lf 778319) (lf 778319)) (node (lf 3547567) (lf 1062940778772693030) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 8707908139066776682552) (lf 10000375941)) (node (lf 7315218469) (lf 7600923328666862616592) (lf 7315218469) (lf 7315218469)) (node (lf 130306155323533) (lf 8855392031758801862734) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404873) (lf 1153019370537369612) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740181) (lf 954876376337989656) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353741) (lf 950352990869733412) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 855765297221992468) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 810734797835231262) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 6862999530218191224862) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973286937) (lf 6789032397843495747592) (lf 5973286937) (lf 5973286937)) (node (lf 17249034477) (lf 140750643003460) (lf 17249034477) (lf 17249034477))) (node (node (lf 10551960982613777367054) (lf 954873085252239432) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 7379562422871689527354) (lf 13490512007) (lf 13490512007)) (node (lf 123709622460577) (lf 8707502790911056789516) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391763) (lf 8707691958588081111082) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 8707908152260916215888) (lf 11208302727)) (node (lf 12819193999) (lf 86863432089624) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465358) (lf 950352989259120652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1153035863212032012) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431691) (lf 1144021517400522768) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228325415) (lf 1008893184392282140) (lf 4228325415) (lf 4228325415)) (node (lf 1728707) (lf 950360687853895722) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 8781587009179482718228) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83418980840614172431630340) (lf 864790095440904244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 140200551866527) (lf 7600923336363444011038) (lf 140200551866527) (lf 140200551866527)) (node (lf 614427) (lf 882793497022201864) (lf 614427) (lf 614427)) (node (lf 14093884496544365527102) (lf 8781415881189735350308) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123708011454609) (lf 1080987063388209187) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485877768) (lf 8855364999165921312826) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925351) (lf 87970325856268) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 1153051258388316202) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13490004103) (lf 3342697) (lf 13490004103) (lf 13490004103)) (node (lf 1369155863667154960) (lf 1080950779503951896) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 44535523155985) (lf 140752454778892) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826572574827) (lf 1153011674090078222) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 26939175854093) (lf 131952334995480) (lf 26939175854093) (lf 26939175854093)) (node (lf 12886417588) (lf 954865381221548060) (lf 12886417588) (lf 12886417588)) (node (lf 9002984002601856041108) (lf 122608700391472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852433461) (lf 1062940782262845478) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 1144013272338382900) (lf 10671546515) (lf 10671546515)) (node (lf 140750441873568) (lf 7822257255745224917044) (lf 140750441873568) (lf 140750441873568)) (node (lf 2056347) (lf 7674611221371986198536) (lf 2056347) (lf 2056347)) (node (lf 141304358772929) (lf 8707718976887310499876) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12148056197) (lf 1143993478645219344) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 8855355995265201438784) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549)) (node (lf 3309875) (lf 1071961172301299760) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195197) (lf 1062957271447273520) (lf 77978150488493595035746308)) (node (lf 1368199) (lf 900799095143366672) (lf 1368199) (lf 1368199)) (node (lf 13893214411) (lf 9371873836529263165504) (lf 13893214411) (lf 13893214411)) (node (lf 16443613413) (lf 6272640659568023879692) (lf 16443613413) (lf 16443613413))) (node (node (lf 900799099506311300) (lf 3342703) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92487031319405306755432466) (lf 918833285130780696) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412305) (lf 116008409235476) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503584177088541573198) (lf 1098956382188994574) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 26939175837705) (lf 86863767650332) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015911276715) (lf 918839882200645660) (lf 105015911276715) (lf 105015911276715)) (node (lf 680007) (lf 127558314950704) (lf 680007) (lf 680007)) (node (lf 16443547829) (lf 882798996190953514) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759285257) (lf 900827140340645946) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 7527136372163099492404) (lf 1630403) (lf 1630403)) (node (lf 6510321693) (lf 855758700152225800) (lf 6510321693) (lf 6510321693)) (node (lf 1157564758318907584) (lf 1153029267752779812) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 872488965) (lf 3408201) (lf 8707691962986127622194) (lf 872488965)) (node (lf 127555698213000) (lf 7822230214356251344912) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912724082885) (lf 8855446071655795523656) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 828739301008605196) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 3506553) (lf 42332338626571) (lf 42332338626571)) (node (lf 7852171315) (lf 954868679756480536) (lf 7852171315) (lf 7852171315)) (node (lf 132505178595533) (lf 104464342736958) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017742) (lf 6567779561946705330196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 720655664502898824) (lf 116553869975580) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 483381) (lf 1144026463994478620) (lf 483381) (lf 483381)) (node (lf 2023575) (lf 1044949469739245648) (lf 2023575) (lf 2023575)) (node (lf 8523833403) (lf 1098976176351641650) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671579275) (lf 954868685058244672) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 9371864822732938641460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2089183) (lf 8560226073697495678984) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 828755793683021866) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 8560226103384309628990) (lf 13221798021)) (node (lf 7315267621) (lf 7527172381168909221904) (lf 7315267621) (lf 7315267621)) (node (lf 8707854109071898132676) (lf 9372026976508780085344) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241481) (lf 9002839847275296391180) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 878288798419763216) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 1144030862041055256) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178546321) (lf 1004417077119418404) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107241) (lf 140747420860436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 8523341883) (lf 7822230222052832739358) (lf 8523341883) (lf 8523341883)) (node (lf 123159866671304) (lf 720654014831771656) (lf 123159866671304) (lf 123159866671304)) (node (lf 16443613405) (lf 140753058922600) (lf 16443613405) (lf 16443613405))) (node (node (lf 88521357582479) (lf 954875284275494988) (lf 88521357582479) (lf 88521357582479)) (node (lf 44535120453701) (lf 8855301948771138011194) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445746397716005191840) (lf 666609713886167052) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408153) (lf 7674728333653995716650) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 1153052360450097232) (lf 7305658333200028598407)) (node (lf 16040386703) (lf 112155286536216) (lf 16040386703) (lf 16040386703)) (node (lf 113813078204559) (lf 828739302820610060) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194637) (lf 9003074034455920082956) (lf 7584194637) (lf 7584194637))) (node (node (lf 113810124972175) (lf 107214866432024) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515577) (lf 900818886352863260) (lf 1515577) (lf 1515577)) (node (lf 51132995510293) (lf 1044951123436044330) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 90170691289124) (lf 16577896691) (lf 16577896691))) (node (node (lf 98966046916740) (lf 927848737702264884) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592305) (lf 7822320294045380313118) (lf 4362592305) (lf 4362592305)) (node (lf 1810635) (lf 6272631650169745866760) (lf 1810635) (lf 1810635)) (node (lf 140204310388927) (lf 936838887815643172) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1008911880453079184) (lf 79166716444688) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035269) (lf 9371954898024021098554) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925315) (lf 1044923083876270092) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1062947375842476080) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1071971067906097200) (lf 1335429)) (node (lf 12416508069) (lf 1008885487810871312) (lf 12416508069) (lf 12416508069)) (node (lf 8634004080183119200394) (lf 8855446067257749012544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547813) (lf 765688905688498188) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 133603213598867) (lf 1080962874132037656) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535388905489) (lf 140747421147156) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 1153035863346249742) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389073414974177288) (lf 107214463729692) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 138001528610987) (lf 1080969471201902620) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827033) (lf 130856849883184) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 1071950180540858410) (lf 17114783987) (lf 17114783987))) (node (node (lf 84628054252196339615170568) (lf 1008913531397734458) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97926681079912863791333380) (lf 8855301945472603127860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 1062924286098276360) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 8707908128071660404772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 1153055656971763762) (lf 4630618117)) (node (lf 15771984011) (lf 7084387473004291375120) (lf 15771984011) (lf 15771984011)) (node (lf 112713566560397) (lf 8265069198701746569292) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 1044912086343614476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852204085) (lf 954873077803057176) (lf 7852204085) (lf 7852204085)) (node (lf 114912858284177) (lf 127558315409512) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946225) (lf 1153011674492731412) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 936836693155233928) (lf 123156241842204) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362510365) (lf 1144027563506122780) (lf 4362510365) (lf 4362510365)) (node (lf 5973385289) (lf 1099008065611399276) (lf 5973385289) (lf 5973385289)) (node (lf 2056379) (lf 1062950677867495480) (lf 2056379) (lf 2056379))) (node (node (lf 837756402512576650) (lf 1008913531800387648) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 9371873829932193398836) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 1153035862943596552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 1044928579018031146) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 8781713133058793504830) (lf 4764803079)) (node (lf 303117) (lf 8265060158517142978576) (lf 303117) (lf 303117)) (node (lf 8707854109071898083468) (lf 950340894631034892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8255299691) (lf 1153025967607234572) (lf 8255299691) (lf 8255299691))) (node (node (lf 43432789811215) (lf 878304191582781456) (lf 43432789811215) (lf 43432789811215)) (node (lf 828761849185206420) (lf 810734797835190300) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8855446076609906966672) (lf 140752454975524) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074449) (lf 7674674278363839266836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944596496389) (lf 954870333990141982) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115691405471) (lf 7084387480700872769566) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007709) (lf 1152999579059339272) (lf 1007709) (lf 1007709)) (node (lf 140754267504860) (lf 1153012775078117412) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 8191210140627843104918) (lf 954876383787122766) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 8265042167208377647162) (lf 57729259986953) (lf 57729259986953)) (node (lf 876647) (lf 7674512144379207122956) (lf 876647) (lf 876647)) (node (lf 3522841) (lf 8560226092389193351210) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 1153052362329145452) (lf 40133852274697)) (node (lf 130853293572238) (lf 131948911755288) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092566125297806) (lf 950367282910494732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726093) (lf 666610813397794830) (lf 15906726093) (lf 15906726093))) (node (node (lf 13892706443) (lf 107215269134360) (lf 13892706443) (lf 13892706443)) (node (lf 532537) (lf 1008905279020367900) (lf 532537) (lf 532537)) (node (lf 102762974726248130400632852) (lf 140751649718314) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 936838893184614436) (lf 16846315699) (lf 16846315699))) (node (node (lf 116560313360516) (lf 954870335466537012) (lf 116560313360516) (lf 116560313360516)) (node (lf 141300197744825) (lf 9371900839435329765406) (lf 141300197744825) (lf 141300197744825)) (node (lf 2056415) (lf 8560027915313891016712) (lf 2056415) (lf 2056415)) (node (lf 9445881518900173848766) (lf 1098968476816900132) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 352291) (lf 864770297587499024) (lf 352291) (lf 352291)) (node (lf 128107668906121) (lf 7822320312737077985344) (lf 128107668906121) (lf 128107668906121)) (node (lf 1597603) (lf 6272631652368769122316) (lf 1597603) (lf 1597603)) (node (lf 3326247) (lf 936849882931986480) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1071984262045827120) (lf 1597575)) (node (lf 15637733513) (lf 7084261372214724771856) (lf 15637733513) (lf 15637733513)) (node (lf 44535388872717) (lf 7822338331533634011208) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274535) (lf 7231889365801174908940) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403045515) (lf 3277173) (lf 10403045515) (lf 10403045515)) (node (lf 8929061900174174208146) (lf 918836583665713176) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62128917192777) (lf 116009886548010) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 801728704534691860) (lf 17114734831) (lf 17114734831))) (node (node (lf 88520417992845) (lf 107215269134364) (lf 88520417992845) (lf 88520417992845)) (node (lf 1126004372998078634) (lf 954873077803057180) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728711) (lf 17181597744) (lf 1728711) (lf 1728711)) (node (lf 206715971502168) (lf 104464342564912) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 2080612379) (lf 900825483422728227) (lf 2080612379) (lf 2080612379)) (node (lf 125907840344261) (lf 7822320306140008218676) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810645) (lf 7674674271766769500168) (lf 1810645) (lf 1810645)) (node (lf 3318163) (lf 1153055656032239652) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 8560226100085774745656) (lf 10000343173)) (node (lf 3288686605) (lf 8855274904083629555728) (lf 3288686605) (lf 3288686605)) (node (lf 114912724033677) (lf 9371900864724097204300) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047258185) (lf 140746883989516) (lf 7047258185) (lf 7047258185))) (node (node (lf 112709673787531) (lf 3441023) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852171285) (lf 954875276826345496) (lf 7852171285) (lf 7852171285)) (node (lf 123709085556937) (lf 134155385176180) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 1153014973027663892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82814444134824463330082835) (lf 131948912074780) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564735) (lf 1080987063388209180) (lf 1564735) (lf 1564735)) (node (lf 794713) (lf 6051162634893771505672) (lf 794713) (lf 794713)) (node (lf 16846315707) (lf 140750240350270) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960965571011592206) (lf 1144021520621748288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217785703672605851654) (lf 8855446060660679245876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474257) (lf 720654015100207116) (lf 141302345474257) (lf 141302345474257)) (node (lf 3440913) (lf 140748897255466) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 1153035866970128452) (lf 4765048839)) (node (lf 12819194023) (lf 8265096187314162008080) (lf 12819194023) (lf 12819194023)) (node (lf 61028197523471) (lf 950349690724188172) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 1153029266142167052) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593097067841052678) (lf 918841536031588368) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1098979476296204436) (lf 918821190502694940) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 942163) (lf 116009885630506) (lf 942163) (lf 942163)) (node (lf 141303419347153) (lf 9002866873271107174420) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46732801155093) (lf 837768497676632116) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200686117023) (lf 9371783745845017919518) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007699) (lf 765699906710355976) (lf 1007699) (lf 1007699)) (node (lf 1720444884832075870) (lf 7674611236765148987428) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 106113677910161) (lf 1080980471888609364) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729796874249) (lf 8265060181606887161914) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990885) (lf 1153002877862707212) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 9003056036550084984874) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205143286557491204) (lf 3178857) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7583834161) (lf 864777994168942616) (lf 7583834161) (lf 7583834161)) (node (lf 44535523156041) (lf 1098994316951322636) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676941) (lf 1062937482520002574) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600770206283894702214) (lf 116561319460888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639449) (lf 900822184887795740) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 116011227922480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679221) (lf 140748495519780) (lf 7852679221) (lf 7852679221))) (node (node (lf 2080563219) (lf 1080962877555081268) (lf 2080563219) (lf 2080563219)) (node (lf 140750441922744) (lf 7379535397975390371892) (lf 140750441922744) (lf 140750441922744)) (node (lf 1728667) (lf 1153012773199069192) (lf 1728667) (lf 1728667)) (node (lf 17249067201) (lf 1153019372147982372) (lf 17249067201) (lf 17249067201))) (node (node (lf 1400995) (lf 954842291477086224) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 7600977398250670227520) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258181) (lf 7010501415318493364236) (lf 7047258181) (lf 7047258181)) (node (lf 3195187) (lf 936853181466918960) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1099008059235991600) (lf 1335443)) (node (lf 15637880969) (lf 7084360451406527102992) (lf 15637880969) (lf 15637880969)) (node (lf 100344827885064449117683724) (lf 8855365006862502707272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577798375) (lf 8781415867995595816972) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3408249) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 1144016568389681176) (lf 31339638579221) (lf 31339638579221)) (node (lf 101553901283135817486237712) (lf 14966587440) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773452495) (lf 1062937482922655764) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520417976457) (lf 109964249595932) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227823600260169882) (lf 927853678659469340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023647) (lf 140749837066296) (lf 2023647) (lf 2023647)) (node (lf 1693417238545760312) (lf 129753110380592) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 2080595987) (lf 918839888039215168) (lf 2080595987) (lf 2080595987)) (node (lf 125907571875973) (lf 7600977391653600460852) (lf 125907571875973) (lf 125907571875973)) (node (lf 1040479) (lf 1153025967338799112) (lf 1040479) (lf 1040479)) (node (lf 3178761) (lf 140748628820006) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3490127) (lf 1153055657374416952) (lf 11074117765)) (node (lf 352269) (lf 7822284257551779889168) (lf 352269) (lf 352269)) (node (lf 130306960629957) (lf 8855446074954330406990) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145191) (lf 7010591487311040937996) (lf 16175145191) (lf 16175145191))) (node (node (lf 918813498284261508) (lf 89619861536784) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025331) (lf 1008919572671741976) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085556881) (lf 1004396186398179364) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 936830091722620948) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 810737553727979550) (lf 10403111059) (lf 10403111059)) (node (lf 4362592287) (lf 7084360459103108497438) (lf 4362592287) (lf 4362592287)) (node (lf 729113) (lf 7674476113383164837896) (lf 729113) (lf 729113)) (node (lf 16846332141) (lf 1044949473497514064) (lf 16846332141) (lf 16846332141))) (node (node (lf 86441664369572064459407374) (lf 1008916280780783688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503843527) (lf 7527136375461634375738) (lf 15503843527) (lf 15503843527)) (node (lf 141302345441441) (lf 1152999579327774732) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178773) (lf 1153022671085568042) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 8781695128555888640080) (lf 13355786375)) (node (lf 16040583339) (lf 98959536390168) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644900102929432590) (lf 1004396184787566604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 8707908114877520871436) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365063) (lf 13086457880) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228276263) (lf 1080950779503951900) (lf 4228276263) (lf 4228276263)) (node (lf 1990867) (lf 950363986388828202) (lf 1990867) (lf 1990867)) (node (lf 1153054011731837136) (lf 1153035863748902932) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 83418980840616371454885892) (lf 864790088998453300) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 17114325151) (lf 7822284265248361283614) (lf 17114325151) (lf 17114325151)) (node (lf 1007643) (lf 936836692550746120) (lf 1007643) (lf 1007643)) (node (lf 141304358985975) (lf 1153014974101405732) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 105563922088080) (lf 1080987066810892384) (lf 105563922088080) (lf 105563922088080)) (node (lf 99135754527527676485861384) (lf 8265096210403906191418) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990887) (lf 828750301762093068) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 1153052357899960362) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9731907717) (lf 3195245) (lf 9731907717) (lf 9731907717)) (node (lf 1466419) (lf 1144001175226662936) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 116008006582286) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 882783596853985294) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361898509) (lf 131948912074776) (lf 44531361898509) (lf 44531361898509)) (node (lf 1531963) (lf 1008908577555300380) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 114354779979824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 140748629737510) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671546503) (lf 1144013269854871604) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 8264979113515059462196) (lf 565315) (lf 565315)) (node (lf 9224371956932425629850) (lf 8560054936911655288840) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248952545) (lf 1153025969217847332) (lf 17248952545) (lf 17248952545))) (node (node (lf 15369412773) (lf 711647907975233552) (lf 15369412773) (lf 15369412773)) (node (lf 5302231115) (lf 9371864829330008408128) (lf 5302231115) (lf 5302231115)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733)) (node (lf 3359031) (lf 1098982770468175920) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1106053) (lf 3244349) (lf 140750642249776) (lf 1106053)) (node (lf 1892519) (lf 918813493921284112) (lf 1892519) (lf 1892519)) (node (lf 15772262603) (lf 8265096213702441074752) (lf 15772262603) (lf 15772262603)) (node (lf 15906676933) (lf 747674507178983436) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 102816485367955) (lf 927840484519739416) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843434513) (lf 122605479002132) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503584177088541540430) (lf 140747018207246) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 44531361882121) (lf 107212987154460) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015911276699) (lf 927847081589604380) (lf 105015911276699) (lf 105015911276699)) (node (lf 581655) (lf 129749620514864) (lf 581655) (lf 581655)) (node (lf 16443416757) (lf 936842191719497770) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428896601853558792) (lf 918841538850160698) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663171) (lf 7600923348458071916596) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 882780298319101960) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 8560226089090658467876) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 9002839868166017318962) (lf 1409359877)) (node (lf 127555698196616) (lf 8264952072126085890064) (lf 127555698196616) (lf 127555698196616)) (node (lf 130306155323595) (lf 9371954905720602493000) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911015) (lf 855760899175481356) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 3539321) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987412501) (lf 1008911876090232856) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858316945) (lf 122608298491966) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 6789140490831622602772) (lf 1974385) (lf 1974385))) (node (node (lf 7674566190327676371080) (lf 116559171977244) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3959857181) (lf 954876376337989660) (lf 3959857181) (lf 3959857181)) (node (lf 9076798002143725928598) (lf 1071984262045827155) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089211) (lf 140749435043890) (lf 2089211) (lf 2089211))) (node (node (lf 12550660251) (lf 954868679756505152) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 7822347327737772490804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826975) (lf 8707800026287440527368) (lf 1826975) (lf 1826975)) (node (lf 3195149) (lf 855777391849898026) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 1153035866567475262) (lf 7231862348606289805445)) (node (lf 401421) (lf 8265042144118633463824) (lf 401421) (lf 401421)) (node (lf 8117504253868195217548) (lf 950352988990685192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145161) (lf 1153022669072302092) (lf 16175145161) (lf 16175145161))) (node (node (lf 17043571204107) (lf 810727101253836816) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702591025317) (lf 1080987063388209176) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353681) (lf 1062965521542905892) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363565) (lf 6789203541226405904404) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 15944596496403) (lf 900827138461597726) (lf 15944596496403) (lf 15944596496403)) (node (lf 69823216705567) (lf 8264952079822667284510) (lf 69823216705567) (lf 69823216705567)) (node (lf 778333) (lf 639585917098639368) (lf 778333) (lf 778333)) (node (lf 1153058959936815324) (lf 1071986464424575084) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 105014166282383) (lf 1008918479804039244) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259987013) (lf 9371810782835944980538) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397716005126304) (lf 6567707499954620760076) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424537) (lf 8560172049193664806954) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3490145) (lf 8781713156148537688168) (lf 1122313)) (node (lf 16040583311) (lf 113254932381720) (lf 16040583311) (lf 16040583311)) (node (lf 131405532717199) (lf 950360685840629772) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148749317144652) (lf 1153051256375050252) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892722831) (lf 105557411520536) (lf 13892722831) (lf 13892722831)) (node (lf 3825639449) (lf 918833285130780700) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 1062965521945559082) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 801730904363253796) (lf 16443662515) (lf 16443662515))) (node (node (lf 116558232961156) (lf 954862082686615587) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362543153) (lf 7822338308443889827870) (lf 4362543153) (lf 4362543153)) (node (lf 2056413) (lf 738665108900970504) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 1044925280483147812) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123158188531856) (lf 711647907975200784) (lf 123158188531856) (lf 123158188531856)) (node (lf 114912455598217) (lf 9372026955618059157562) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925283) (lf 1062937482385784844) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 140749434142768) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1098992666072973360) (lf 1597573)) (node (lf 11208532105) (lf 1080943082922541072) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 9371954901322555981888) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 6567806579146423091212) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403029131) (lf 3506545) (lf 10403029131) (lf 10403029131)) (node (lf 837768498751226002) (lf 1144013269854748696) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 62128917192781) (lf 116009483894820) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 738678309751390228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10035389090457605750796) (lf 102265520603164) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816351084699) (lf 1144019866924613660) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777863) (lf 134154579509296) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 140748898172970) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988168) (lf 1080966172666970147) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681115941660810297348) (lf 9371810779537410097204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305037) (lf 140746615554056) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 1153049058962374692) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 8781505964177399201848) (lf 4630683653)) (node (lf 1053944578863022218) (lf 7527109330774125920272) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871693) (lf 8855365009061525962828) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 1062926485121531916) (lf 1908841) (lf 1908841))) (node (node (lf 5167521805) (lf 3359103) (lf 5167521805) (lf 5167521805)) (node (lf 64325255864341) (lf 1008916274136809496) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353743) (lf 129756533358700) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 765693303735009300) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936836693155217544) (lf 123158389325852) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 532509) (lf 1008922871206674460) (lf 532509) (lf 532509)) (node (lf 729173) (lf 5239505895649074839560) (lf 729173) (lf 729173)) (node (lf 17114816755) (lf 1098979474886524984) (lf 17114816755) (lf 17114816755))) (node (node (lf 1946329101) (lf 1080969471201902627) (lf 1946329101) (lf 1946329101)) (node (lf 5302198343) (lf 8265096207105371308084) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457348696) (lf 1153049057083326472) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293455) (lf 1062942977795948586) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 1153052359242137662) (lf 1543626759)) (node (lf 892965) (lf 8855355968876922372112) (lf 892965) (lf 892965)) (node (lf 44535523106831) (lf 1004384090159480844) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960235) (lf 7674728317161321299980) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961376916589078724614) (lf 864780748316999696) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1098979476296319140) (lf 837756396002066460) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8855446076609906933904) (lf 950352991003951142) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419363537) (lf 9002839851673342902292) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 29139004497941) (lf 1008913529518686238) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200686117051) (lf 7822257243650597011486) (lf 140200686117051) (lf 140200686117051)) (node (lf 761883) (lf 7674512142180183867400) (lf 761883) (lf 761883)) (node (lf 137455329968348) (lf 765702099828031524) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 8191210140627843104910) (lf 1008919579315667022) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 8855337977568157040698) (lf 57729796874309) (lf 57729796874309)) (node (lf 106994141370981130044981282) (lf 8707529812508821061644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 8707800044979138199594) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9739988966106397196292) (lf 3195235) (lf 1153055660998295662) (lf 9739988966106397196292)) (node (lf 130854635782286) (lf 139646432673816) (lf 130854635782286) (lf 130854635782286)) (node (lf 8781650092566125265038) (lf 1004410478438940684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177957) (lf 87970460073998) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671480967) (lf 109964249595928) (lf 10671480967) (lf 10671480967)) (node (lf 466969) (lf 1080962874132037660) (lf 466969) (lf 466969)) (node (lf 102762974708232082422267924) (lf 140752455024682) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9224480056519836713138) (lf 1044925284241702948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 1008905279020367907) (lf 1237015) (lf 1237015)) (node (lf 141300197744801) (lf 8855446048566051340318) (lf 141300197744801) (lf 141300197744801)) (node (lf 1826971) (lf 8707601867903835865096) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 140748494602276) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 417827) (lf 900799095143333904) (lf 417827) (lf 417827)) (node (lf 8560262142083443769540) (lf 8265042170506912530496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8929278100447367282850) (lf 738667307924226060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 1044936275599491120) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1099005860212703280) (lf 1204363)) (node (lf 12416491657) (lf 8264852992934283558928) (lf 12416491657) (lf 12416491657)) (node (lf 59928820162573) (lf 8265060189303468556360) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 7674611223571009454092) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3309941) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376418857106) (lf 954865381221548056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750363153) (lf 122606956314666) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194319) (lf 855771900063236116) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697059469) (lf 109955994902556) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126004372998078618) (lf 1008916274136809500) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023635) (lf 17181696048) (lf 2023635) (lf 2023635)) (node (lf 206715971371064) (lf 107762877497392) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 1946378259) (lf 900825489529700416) (lf 1946378259) (lf 1946378259)) (node (lf 112713432342661) (lf 8265042163909842763828) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810637) (lf 7231979435594699227144) (lf 1810637) (lf 1810637)) (node (lf 3482023) (lf 765703199339659302) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 8707800052675719594040) (lf 11074084997)) (node (lf 7315267627) (lf 7379562399781945344016) (lf 7315267627) (lf 7315267627)) (node (lf 130306960662733) (lf 8855446073854818779212) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584161865) (lf 6789203536828359393292) (lf 7584161865) (lf 7584161865))) (node (node (lf 112709673787525) (lf 3473791) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 1008918473160097816) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579145) (lf 17181179987) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695729) (lf 801722100888240148) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 131954482479132) (lf 10134659219) (lf 10134659219)) (node (lf 4362592315) (lf 1144037459110920220) (lf 4362592315) (lf 4362592315)) (node (lf 6510288921) (lf 6272523563778688778248) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 936856485370658884) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777399830) (lf 918844288233209928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 9371954894725486215220) (lf 13893181639) (lf 13893181639)) (node (lf 123709890896033) (lf 639588116121894924) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457297) (lf 8560090984400371990570) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 1153049061109858372) (lf 9597689991)) (node (lf 11476983951) (lf 8855446040869469945872) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465414) (lf 1004392886252634124) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 8560226075896518934540) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365067) (lf 1008913528579162128) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228325427) (lf 927828389891653660) (lf 4228325427) (lf 4228325427)) (node (lf 679955) (lf 122606955397162) (lf 679955) (lf 679955)) (node (lf 141303419314385) (lf 1153025968144105492) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46731190509573) (lf 878304193998700596) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819325087) (lf 7379562407478526738462) (lf 12819325087) (lf 12819325087)) (node (lf 679963) (lf 87970057420808) (lf 679963) (lf 679963)) (node (lf 1720444884831944766) (lf 8560054952304818077732) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 123705863954577) (lf 1144030864524427348) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485877828) (lf 7822347331036307374138) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876163) (lf 738678309214519308) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 1153049059365027882) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9731907719) (lf 3211625) (lf 9731907719) (lf 9731907719)) (node (lf 7583703057) (lf 900806791724777496) (lf 7583703057) (lf 7583703057)) (node (lf 53331750412365) (lf 1099000914021089292) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152652) (lf 140748226936846) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1187857) (lf 123158389325848) (lf 1187857) (lf 1187857)) (node (lf 4362543129) (lf 918836583665713180) (lf 4362543129) (lf 4362543129)) (node (lf 8117540287063797563540) (lf 122608297689136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852564565) (lf 765703206855852070) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080563207) (lf 1080971125033140276) (lf 2080563207) (lf 2080563207)) (node (lf 140750441922720) (lf 7527109350565335220276) (lf 140750441922720) (lf 140750441922720)) (node (lf 2056395) (lf 765686706665242632) (lf 2056395) (lf 2056395)) (node (lf 141304358904033) (lf 8707691955289546227748) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1466531) (lf 1008885487810838544) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769480) (lf 7822338327135587500096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693637) (lf 7231862344203410636812) (lf 7315693637) (lf 7315693637)) (node (lf 3227955) (lf 1044939574134423600) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597587) (lf 3162439) (lf 140753326932016) (lf 1597587)) (node (lf 101166211170440) (lf 7379508356586416799760) (lf 101166211170440) (lf 101166211170440)) (node (lf 100344827939109294114947084) (lf 8265096218100487585864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 9002776796880513089548) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 900825483422728216) (lf 64325255864371) (lf 64325255864371)) (node (lf 101553901350691461298487312) (lf 97867272970290) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114718439) (lf 1071944682177413140) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697043081) (lf 112161125400604) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362559541) (lf 954875276826345500) (lf 4362559541) (lf 4362559541)) (node (lf 1826967) (lf 1062972120357503038) (lf 1826967) (lf 1826967)) (node (lf 2056315) (lf 130852622024752) (lf 2056315) (lf 2056315))) (node (node (lf 2080595979) (lf 918841539252813888) (lf 2080595979) (lf 2080595979)) (node (lf 125908377247941) (lf 7822338320538517733428) (lf 125908377247941) (lf 125908377247941)) (node (lf 778271) (lf 7674728314962298044424) (lf 778271) (lf 778271)) (node (lf 3211529) (lf 1153029267886997542) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 7674728344649111994430) (lf 13221601413)) (node (lf 892971) (lf 8265006115321614434320) (lf 892971) (lf 892971)) (node (lf 121509793800333) (lf 8855446078252865290324) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257865) (lf 7231952416195958210572) (lf 15638257865) (lf 15638257865))) (node (node (lf 112159850864778) (lf 107212047581200) (lf 112159850864778) (lf 112159850864778)) (node (lf 99517816152213) (lf 1080977167783411736) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579089) (lf 90165523906596) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 1044916484390125588) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 878300893987373086) (lf 12013723795) (lf 12013723795)) (node (lf 8523358271) (lf 7379508364282998194206) (lf 8523358271) (lf 8523358271)) (node (lf 15101272277) (lf 8559919828922833928200) (lf 15101272277) (lf 15101272277)) (node (lf 17248985325) (lf 140751448309840) (lf 17248985325) (lf 17248985325))) (node (node (lf 88521357615255) (lf 1080973874818842696) (lf 88521357615255) (lf 88521357615255)) (node (lf 13893165191) (lf 7600923351756606799930) (lf 13893165191) (lf 13893165191)) (node (lf 141302345375905) (lf 720657313635139596) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277077) (lf 8560145027595900534826) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 1153049061915164752) (lf 10134610055)) (node (lf 16040419471) (lf 102258473926680) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644899552838074382) (lf 116007872364556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 8781695091172493295628) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 107212987154456) (lf 9731956871) (lf 9731956871)) (node (lf 1396149973103820822) (lf 1144001175226662940) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1728659) (lf 1004407181917274154) (lf 1728659) (lf 1728659)) (node (lf 1153054011731804368) (lf 1153049057888632852) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83418980840616371656237060) (lf 878307492533633076) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1144019871287689374) (lf 8265006123018195828766) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 104576584825608356753915930) (lf 1062937482117349384) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953199) (lf 828752495148138532) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 123156108132496) (lf 1080987068958376032) (lf 123156108132496) (lf 123156108132496)) (node (lf 110514274869385) (lf 8855392020763685584954) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892547) (lf 855771899526365196) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 828760191729549360) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110510650499205) (lf 3211631) (lf 110510650499205) (lf 110510650499205)) (node (lf 3959857203) (lf 837768490630152216) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434569) (lf 116009215361044) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 936826793187737614) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 26939175854089) (lf 131954482479128) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341811) (lf 1080966172666970140) (lf 4228341811) (lf 4228341811)) (node (lf 778329) (lf 116012436029488) (lf 778329) (lf 778329)) (node (lf 16443662549) (lf 93469226172458) (lf 16443662549) (lf 16443662549))) (node (node (lf 86871553228934) (lf 1144021519816441908) (lf 86871553228934) (lf 86871553228934)) (node (lf 581699) (lf 8855274923874838855732) (lf 581699) (lf 581699)) (node (lf 1810525) (lf 8707628889501600137224) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 7674728330355460833316) (lf 17248952513) (lf 17248952513))) (node (node (lf 1026919682161262724) (lf 810727101253779472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7181279307) (lf 7822347334334842257472) (lf 7181279307) (lf 7181279307)) (node (lf 16443580645) (lf 8781388846397831544844) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 140750239547440) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p43906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e048e151c78b4e0d6c84251c58ee6470e2c885c4a38314e48dfc6370e3546f615781888b5714cc24a85aaa377039485251b989ba15f28dbc06d223146d6394874aa36712cc23751b18b1e12ec2e051af8cd21cac3a351a98b4e46a28d6c533092e16b28d5c51d0a4a46a61a69084a277161489d51a781c6079a8d2c5690af61d3a885c4d92215468e89d817110d606dc3f0c8130fc146862c784bd0b85467e2bd874aa33b0acc7ba47ff91421ffa8cdc5850a6e44ec8ccc18b232f218c8cac8a10f8d464e2c891918e5a1d2a8c7c5090f8622c4427486784fa0c5a3ebc80b101e22c443487d710ce06dc2a785aea247448c457518b8b4e462a8c6c4971e7d462e1ab9084a3131a4c23451878b4a0d540e6857b0ed146160b98343230945568aa87d6a30b14dc2cc81a122ce06da8c1c7310e5e17ba8c0c03b02ca45fe00b80c0a2fb137439786eea2f71694399835b0edd45e6072846a89f313642c984f8a2ef136427c5175872613d28b9c4a7080a111a8b8c0a1024945be26c84f4a2db21a443351118c9e1b14888516b82760a3a8b4c7d10f89459e84a818aa2cb05c489b51638b4a0d7434a876ca2c316941ae8768a2bf16443a5515d8cf21b028adc69b0d3e17ba8acc6950ecd1a36344868d0bdd455e2ce9152a2ab22c442f51538b5e217c4589151915e1d5a8a7c1a501ae072a423c2f1108d44c629884d32261200e4098802a29b219c434880e908f134c298817102aa062c3e187c5116222b43eb8847036e153c276514b90be452645888aea28f03e40d851458e5a450e2cb86730e9945062ce833f0ead44fe0d385a7210a0c5c0bd8292a27b16741a48756a27714dc2d75139876e0fda89bc59f067206840db5135815a01b46995133908e2096456882490932284424513189da062c897c847115a1f12896c3590ed144ae30d87668fbf21a43ef47d1915a1f42894c717224f219c43488a4a24b1f5c891c8b11015448619e8f2985da3ca288fc7d711621f3a86fc5a121bd44762c9839309ed446e17b853d031d18ae20590a08c5318ac3148526a2331e246b582411b11445e01d80c0a22b22943e5c8690f95444e04880b8a22317f433b510f8caa024411740c3813615f205fc0bf0012030a873c1f721cd1e6628785110f314436393874aa1cf04ec16190e6a217163427c51098afa41d421680c0a20f07dc15e86e70525440e06090f9885e110c2be50f387720fda876c13b1b5700ec0b24da7877600826d2c37d09ce0e3a6cfc5fd044536660d581a9004136561a583128f4f22ac3d34d918b2e1d2a6b9c8b111351e1e3c380048fe706a418b478b8f1600123c4cd8921f236240f88247046634f46bd803d03fe1e246d582c7058236548818d908f1336241248da7046635ec32a81f1048e34f401e81ff012208bc17e91051b3e43cc2fc8d991b2a083410c82b9058a35cc1f98d911a9e07ac87686e302660a143f9878911221bf26ccc0910caa07c411791031b220c146cc82db1ae608443898da4a20b00f422080c0a2070b5c16c8d9904aa35ca880c893115621da87ad0f504f50eae1c18441075543fe1be85f909ce0e4287ec54109f110f621e842b0af943ee45487f28f9b063c3cdc79b0f99225e37e815d0f2b1e5444b47498e92159c3a850e387060eaa44ac37d07221bf440d8881112943860f890e28fd307c487047e591521f923c6c78d0fd143ce14c8d8903e243cc0ff90f98c1209246d350f78ca2194c2be50f58fca22a43f750f3807a34f41238d888ff307c430686e703fe002c14947918f221fe2878c383008a183c1d350ef8ec61e12876c4e109ce367c3e0c383008a183c1d447958f2a1f02875c6550ced43a63f387f591561fd2226c5970899206620484488f531ea444c8818a1cf1b9c14a50e58cbe027411750e38c1a1b9c14a800b03fd43861478291001617540ff50df8b1a14fc2e150dd91621f5a86dc61b211d436630d8648a1af181c3a350d58a121f6c4508850a1a71b9c160870aa1a3012c30a8202a19f089410f86030c91433604e857c905314342858095013215f23ccc5a10b7a16ec3b3857708d11e5e45188a50f2e1e6441487cb07b6141c0c650cb914643264468828a18f16842a184c30b85431659f86371691430e2d084a3080a11aa860c5a3214531a66348c6b0a4d40ee37581f7052e0c14183809e9fdf3fbc35d86b920753fbe7f786b51fe142fe32c86a48dd3149c2be86e90bde1cc438850bd8e6e1cd42f750bba122074c1fcc1a500410fce1fc850f07e51d863b087848cb3196432b857ca173218485bc8ad108d42d60d2809ea167162427581b121632124857c8a10fa542b62c281b10b5a42ae3e888ad10c142a61fe841aa14f102c238483d8f3220f2852c5a3076e1014250846aa1470edc23750a1876e1684254846aa13f1ccc3b5509d8b4212d42c785c0a1371cb43a75099880a111284bc25f063142563eb88b10f85424e3ab83158fbe21a445c4313862a15ec189509182f6068c0e9508f8bfe1922846c66d211719d42f75089865e0c8457e50878b3e06542a35085834e0732841c27f05bd420629e82ef0e2d151e19e907c89ff134c27f854709d941fe2cc852b0b0216ba83ec179036d41ee2cc849b0a6e16ca83cc5830b32124483bc5370b5541d604780930af941ce2f385d3008207fa838c13b0525) (q (ReplayFast.packedGroup 6 0x1d5e2ce8756837b167c0de41b58b3e06d20ddc59f03751d562ce875488bf16743ad445d8b36117a22dc59b08b9115e2cd845683f3166c22d41e983d207e23ddc8690f751e8644c87a090a722ac429478b91561e2a436c8ab1125205e4558816900b22ac402485d915621f2419c88d10651ede44687b6903f228440f485b9142227a428c8ad10a104d64568134905f22b4417455f9162157a404c80911092166404887a903b202440e478f90ba1e3a421c85d10851ebe42e87ae8f4721743d147bf91021efa42bc8a910ad0ed645483b48f0f22a43c347ab91521eaa2e7c8710b9d215e43685ce90ab21cc2e7485390de173a2afc8590abd214642d855e8a13214c284482190ae142240fc8510a111eee42a8508876b207c1da478f90420ed209ac7bb026900163c78004a4171c940d0920a8b5716642d552bb82f206de2cf81b6a57314dc2d6c5990b5945d62a0859322e91d662ce87588a8f167c2a3512b8b4a44aa8d0c5a123414a2e3be928aa50f12ac94352378e4e48da900c1db240145ae0fb916aa38b16948e251c98b42472287fc02f21fd434e30690d2a1c30b0487047f985821fe284fc5a5213d429e2d190a683ff07c40ff43a387060e8a1d4c38307511bbe26e86ee8287137c0a145c78b42171a2e2c5a10b89170e2d085c28b8316842e044fd89b213f227bc4d909ed13ee26c84fa881b0e1c20643a587060e921d3c383074d11ae2d1846a8b9316842e443c1870a0f02117c1f5045d11b62d1846c88d3168c234446f8b4611ba238c5a308e11dbe2d2876e8ecf16943b3476b8b4a1daa6b5c7891ad50a560fb8294852f07dc14b429383ee0a4a147c1f7051d0a460fb8290a0e307dc83841d18b4e07420e5c5a7039542162d39084839b169c0e641cf8b4e073a3b4c5a50ed11db62d2876ca4b3150c92c517d8e1a45f2887c1f5221d43960fa90e4a13b150c84e50918b4e42420e9c5a703a54ade0da855b08b14ad61db84ad07ed4ace1fe8418a0ef14dc2cc818f232e41da3e6c53720fe1f3443552b1a3e21c5a957c4b907e14ab60b982e2a2571c3c89552ab8e061bfc34652a98cd247b23a8c66f0e0a1d428a7c5a7229d4a9e0b99130a54b139c68752598b42163c25a85c2904f4964413483590d220d28d8c5a123614a8e1d790a907b22096412882ea25b1694399912ca54344cc1eb513b8b3244ea06bc0d701ba00822d7c5990b5d4a7e0c791150e354a76202929b8b1e128c22252998b3e05c40db5123a2460da294bc14522ed4a5639587290bdd4a4e2538444a5232284413528fa32e061a944c66f25114a363b888138e4e450a3eac8130fa948f62c8923ca33f15a48cf528b8b224732944c6690bdd4a1e34b90a2a4871c9c92151598ee21c9c8ac52858e4e0d7491b52838b4216443be85c4a5031c6c44d9151916216748a851c38b42470a939c5a50d2a49ca8acc5a522b11fde44c87f6915f1f0c45888af24f949fe3398748a4fb1c942ce83450ead455e2c2872503360d1c8ab8503212549ee0568de2a39b16840eb91cca4f3048422252778b4a1a4c3b3852101ce46ca8bcc5a7076e12b48bc52758c5e1c6290ed21d0e3149ce1ae876aa4e320dc41150a38b4e428a937c0b70041428e07990a289d7134c275526d815a49ae1fe841e89eb13d48ba83990ced49a60a785890df644c2933c5a10b8a1704932c4c703b9498e2c4926182a244c2892c59f2249497e32791eca4bb0e2c82b525b875e0f6a90ac58b242949664508888a4af07c416752558082059a3c9c00510ba1e4a926c72d2499494e2c281952347167c8d152518bfa17ba927c171031549361ac9236a0fb167c1a4907ca4971cb490e52498e2a491e378874ea48b134c0a284eca4870cd491b5189876e4622920d0c90f9148d691a88a28f73204c3dc47b5a32a1ed241bc8b1106d48fe30d86a4832300cc05c41878322140c0c3523d8efa478a91bc5a5246d48ee269852f02b21bec2c484eca2eb13648ba5239815a11ec087511d89b2447291bc7710d2a1daa91ac6c11117223444552338b2e19cc3a352318b2e1d1a87ec4d90b2a1c1c87e522fa3ea217a3fec7fd116248b64058368a3a714c48e9522b806e0b52914c67d0d81489e2cb874ca44b19cc911c5970e9d4886392920b868e424e2ce9092a15f14f490547c78b1602b43e390af0361487e8ff8716a43b1bc43a5521b82c6058401052198c6e0f6a90bc5950e9d485605681b0a4271dfc1ba5211880a15f2907c7030dfe17ba906c717056a062a894c53520fe1bec894520b8316445438b52098b1205440b89130a127424c0db51db8b4a1dd48ed52078ace15a418b520581be04b2892c1b7224a0da2901c0c522e148062d08783239947fe85b889ca3fb1dfc1bd51fb89a60e2c27451f9806602f28fbcd7305bd47d645887fca3e71a6c8f64d739ae61ff28f8d149113547be1d7884f9162213c28451ed8e1a1c3c2f751eb8e961d348f4c64f0c0a19da8f3c55d227947963788716a3c7168426085430b8147861ac83169023204c40851df916e20ee446883aa3bb19cc25f8448a3b71c9c3b451d980da063a8ebc70723ab16543a551d382a2062a841c2e9210547461a78376a39f14d42c285aea2a71664392834522a5473626385c6a3570d542d38733034e46ac0e79097a12e45ea8e5c5a7034e0d3407181cea393) (ReplayFast.packedGroup 6 0x1702a31c2f906e95186373870aa8bf46540c4545d82aa516e173818aa8b34d4442f545785be47d43e154558072438aa29c3870af9514634a876ca89f0f1c38c544da86a16baa25c77928930d3ca23c695213d5116893907ea8870d2c1ba54418b0216b2a1fc69308d150f68aa907e862b0c543ac51eb8e4e0dac8f5876aa87714940e95439a3061d9aa1bd07f286b0d0c0d0885f21ba4aeaa19c35323b54d2630383f4a5c342049a4889b0aba4b82a18c17102aa0b9c0c591310f86153c970542f90021ffc3ef942d916a479aa15c03d03fd50a60408020a84f18fc32285eea84b081410f54238e9a18148ed925f0ed55086302870aa83f193c2f7541da24e4202a0dc86310b60bbc99894198c5e5032a0bc733062d505632d85eea82708ac18c5411819a0432a07c0cd03695036431919510be47d40b9818b031e051403382d1044a09f410082e0a73b06849ce538ba00e139c762469d83624e2c85446998d3a1a642f7540b8c0e0e9aa04c19520f9501e0ca81b6a80b05e49055403819a4ca2984c4e92612108aa00c4e923ff47fc38a53ff8abe20b29fec7bb11494fee40f88b4a7f314e499153b3a76606d29fbd2390d5a107a9fac60b07454fce32384c107ed4fc63f088a6a15742ac2d753efa2da16ba9f6c6730cde0e9a9f5c08d01714fa642d8716a7cf1ccc3b753e58a420fda9f1c61f211d4f86393874ea7bf0edc23453dd85d21c5a9edc6f10e294f662ac841ea7af45b42d852a98cde4aa29eac673097e1b829e9c03f07494f462bc8448a79f00fc30583a8a79b03340dc51cf875e473a9e5c5810a5612241c59304a7930384010530da61a13b29e3c3a90c0e11229e2c1d301d303a40778020a787039409653c1894a1014989537f875e4dfa9dfc40107fe4b8a84cc4a521314ef634b8870a64f0f3c31783d3264d4eee1028064a77345542d653b78c1e438a9dac83b10c94ece2838458a7630964114821f03f600829d7c34303424aea9d6c3b709994eae3278676a753016c11053a78fa206c29d2c06d26554e8e2908470a743218c8ca92df82e64b7a9cbd3970eb14e7e90f84eca73b0d1c94c539b8de213b29ccc03f074d4e5e0628335039d4e5634b8468a727115c8ef8754a72305c40668189232a4cea9c7c52503994e361d780cd271a4cea968d2d109d94e3694883daa7170e240a284f6a66f14ec37884fd07120f7499b83d8a71315dc22553878cc61b629c2c03901094e0e8f29176a2c31c9c8b0482b90561e6c995538180ae02129bfc0cd11314df6042937b802605929bcc35d26ef1ccc3b4537590761f729b9c15522614dc694a857ca6df10ec05e52458de249129b6c2f50e2d4dae33e8754a6d315dc2248445007e0ea29b3c06d0c6e4d1a915c03524554d962c5853d02e60bbc857818b0de21f148b787d1105e0e240d8855b08354d8e01d80b8a6c3101c2f7535fa11a101c222535da11a1d3a9adc45726b315643aa5357836e4d562ae8756a6a708a418c5351a1ba45248f3d1e720f94d3e28490c907b54d3617a86fb02aa42ba450c53f11414d2e188857ca69344f48f89080a68f4cac88a9330a68b069c0e95343806a02129a0c01702c94cfe3cd88baa67b1a8c2365133a26613a299dc7db1072226299cd32b222a420299bc5070e26063a99ac01101094cce39287568cb31bc494b44678cb2119c206533185de1c6a997c3b708d54cb62048446a65705cc177818ea6530ebc22c53278f12089a992c03907494c8e31b8714a643144c0e9531f880e15f298ec0830c8e04bc09683f3007e4c6e04680c0a633039c236531781ce04b298ac171032a06d2989c69708d94c4685c84e8a61f16142d7819510be43740da511fa23e06d2986d0b710c216ba985c38b09d61064984c83310954c1e1008222a60b13ac85b930390c216b2950c58707164a84275483d88ae1af441e888e904b0f5c4128418a6030bbc0c552ff875e486297ec17b00414bee2bc8470a5f3207c1e484eaa5ef1c1c27e52f58c160e9a979c40508d14bc61fe8458a5df156c22c52ed82e6062a975c17b02854ba627e90f105a94b9e3318748a5cb1c9c3b550bb8b1605448e9838b21754b8e3c98854a5c3437483e52df85de474a96ec3cd109d4b6e30083a6a5b31aa422b52d78a8245da96ac2ef25a7216c29e871aa5a344bc0c452cf81220302966c6f121014b2e37884fc8f7b1e1c3de52c98cb608ba960d2c1031d4b1e022860f03fd4b068ca92c0a58b1c9c3b452c3a24e16ca38ec6370e394b0643185b2a57f217c2d952bd90b646fa95bc7270ecd47469558766a39f0ff422b51b38b0a4ae28d6d16f22ee058c1d3519b80860e9a8c4c40508d542ee89784eaa167109c2be50ad8cfa115a81dc601074522c60fe81fb21c50526013814900e61e2c3cf48ad806a00e427b48ab80ba149a454c6f1028a13ea450c58d0b81227e20c8457106e20b244cc59b256d13d626c84f4912b16648cd47d78b321f5a449c5f911291e5e29d8796911b169c85d488589a642ca440c5992159211e2cf884690fb14d48a9487b802e40ea439c4ab231121c62d191b290df16648d648698eea47423adc599239d06e62cf81b88b6716642d9428583de0a12101c1eb04050e361be838c871f0df41c7439186fa0e42277c4d309dd11662cd845889db134c27644e989a613a22d8c5990b61))) (q (ReplayFast.packedGroup 6 0x1d642ae82010cf206f4062834b04e11e5e5368a690df614bc3cb863714c6208e2a191c88f2f1dec8c38a5b0e32226c8fa94dd14be1ccc1a787690a2247221e4c50905ca14f41e488230f0253cc59881730f2e1bc42c89191294a2bec58a8637191a44345994c8da94e35cc38d4797904653cc0b983c9166214243c0853d05ca1e5c2c885c5294a14442898b150c6e1c6444d91f5191a2b64a8195011665540e493892b23b64b4419a908315f554061a492a785460b7a646d18723524a9a3cbc82329be0f243c094f3191a05cc59882e50b221e5a646c59d0b3e2ccc8c38ad88f2f14f42e394a508e62c5431b871911361e5c0368a0b09622c9c1d78c8d109d53cea6f85090f020554750538f86a2038c0e85187a71e17142888513230d4ff69fe871a90471424a6f8781104553c61aa91daa9530b940c554338a86130c1fb538f8ad2159c1aa938f26ff0d543b443c98a120f243c194df1047053c75043c9879216443c194ef162a4d3c58f853d0b8e171490094b108e6144c5058b2700da0ebc1fe882308b2525441c52a795f6529c5994823818a033456c835103a10f263c1934f29de142417286fb02aa0f249538b10879314240aa86fb0f0614f41728591240252c40b9882300da06343e290b70791208e29e8a090b36459a284c2f90f024dfc269852f0a1253bc9a7943315ce2974572838b02e61644a778ae50b8e4804a58847313fe2ba4036859b075e213c41183d8a8671e049bf94df29e650ca8f7c59b23dd50ce9bf87810a120be42c894ef15064d3c542838b0b1214bc2e39201296211cc4f48a87015a0ebc85483fd254620b441b845901fe3c8a9a7c58f295120ae26180830a860fda2e4c54309861722284d37f0a5e134c3c082f90b22171ca52847328662bbc52e8ae502e618dc28489ff00da4d3c57484a315ce0e2c41583dca69f166c1d7934e8a1311cc26984bd09622b9c574838b0b360ebc1eb90c90a1150ce3c0859123921444a52937f0a5e537c17c82e529e253cc53f8a8d150618dca1984ef89de2a3aa7fcbb90c6e2e6aa7dc6f1226153ce0a88ea0a9e3464437894d124c22a3454194bd8c6e3d12930c58902e649829bfc78105f22a24a798b7b26fe4654a788591297a53eaa78d37f232a0be4544878129de2e549d28a2528931644900537f85f253cc5bd8aeb0f021f6c9bf94f1176251245d98377069a50245a254fd869a0ddaa78c63729e14dfe17c94f316f61e049bf94fb8e5a16443a594a529f353447a2537f90721f6c17c94f316f62a240b9878129de2e542c883770b8e4804a58834d08e628945d3937f168953de0ca9298a9eb12f42e354f385f20ca457554f1972a1644a5254ef8a8613042e453a58a7a4e92a5ec53d297a529451293a5172953b635b871aa9d714f4033932aa9d30e2c79d521f8716487c27454e782f25372a72c5e30ced538e3ef8800a613161c1c59308a9c30a8474754df85f205a2a6ec34321054e461d79390a9b709dc79154d98c8e13141f954d78a261712a5ed201218e52f2a69d4d3048208e41268e0ca9ab1d343a487290e15534ea698def047a3d3aa69c233048e37b209bc13702fd53468ce8649299f177438554cd9c6608f47d954cb8082513e30681fe87d714d41f5516789a60f24422884d216e213c3cd889d031a0f3438c44ff82e2459c94c44efa9421c6a1e4c4d309fe13bc1e4818d0f861e6c42788a7289d0f261e483d3109e226c38c539180da4e42a64c54d0b5d0fae297853d15810f861f583e10a4d531e30f861d0a4d4cfe99f818ca98b183438554b38d4211b2a38c82f083d46762ff9470a05b08e41208fb49f2b3e54152919c9f2b40b47ca4f25a9663c92a40d4810b5952ce15294b2a98718240ff52a78b0e4a9aa5ac17321053c96a5a8f24a98314bca5fc6fb0b0e4e7aa5ecbb10c6e2e52a5dc38b09d552e638b94b7a24e16b2a5ac2a11de552ce1598ee6a96312bc2e354af8a9e1534849502d854240b2401c803117552b693e88b5232a062aa55c173215d52a625d85c6a94f0d1484154a58a861712a51d081294347c493e549f87a63cea958d2b124f922be45792de9a8b36d46a281051cdd52761db84ab07ed526e24d85b0a93314d444054978b0a065412381b0a92b46549955455a8aa0fbaa49c14f112952463b4876b0e1a4aa4346948f8e0a1d22a46c86310b6522e17793312102503631786f1281952261a49252a8b7053ca2d5369a47a164425d867326d2450aa43c0ad0716395284cc673213152162a184c10c8e0fbaa41c171032a4882a40d15110bd42e685c923a82db165c339844482d305b40058168a6674524999547f82a22252a3ec0f3214951e619a9478a84712fc094487590ae0f1c43a8638a5a31c9c1a79423232147ae393836b23d6476c3a5874d0cda18148f65147801202123eac171032a14c40a8858925a213b4422884d21ba1f548a381b4a8f7157c3e752e78de24b9aa3cc2e506e951de296930aa8eb4b7c84a9408a8e7053c1738894a74300f405c52e3812e008233dd3a120fd0a060a882ef1129028e1a28725033616740b981510b12134c0c587c30f8a47d48a4884f0fa242dc16f82e308be06c427582810506015430c867b0152028c2fc92e2a8e317f43a4546f81e611c2a36c2f9281951ae25786970dbd51a634a876aa8cf12bc23454658aca) (q (ReplayFast.packedGroup 6 0x113e0b8947e878b05cc2c084d30a6e16640a892df032a1f0c3e2919521ba213c3e890b710c606d40d884eb2882113c0298087005a03f41e2841501a20e3440b87ac90a705cca2286f70de61bc437a82f905ca51fc845885281c30efc070846a90a74a9c172817328fe160426985370b3221f483f87cd10be218c86e91f52292213c42d91e706fe013438d8613079a24245708acd0e5a069c1a6831704fa0b8410187e70fd6214c3c787230cfe1d52953c2e502e651fc578508b8b02422c1aa834f159a50f4953508b921a242c39387750a6e0b948ed876b0a221484387870d0cf21d2433192a90c9e422c57791ed15ce4674303848f0b5a218c432885b111646fc35f8ae504ee0fbc1fa8377024627faa6cc08307e15116a229080a54f4ebc570520d968211dc5a1508382e646543ff818f05c6019c98346f5aa061bd417291289dcf178c3854e958cc6108a494c08329b11bd605183eb2a060cc4a6f82e50dea0dac1b68a6902e60cd44948afb0e5a21a4599950f254e3a82494c3351daa420c56c87ff06aa22d4492d27d16651be637c82a329c11be674a82b11dcd1bd605183eb2a06166419882e51252249453481732a16483459994a715f61cb40d3831704fa543c17086f5116a22e442d919522da1c6c995818b0b5e16cc30a802721a2012c2a483d50fd6207c3d1878f090a01ca37ac173294e2bec39681a7062e09f4a8782e10402249449495130b5e218c42d91950e2e1c6c99586f50df2185486887e710a61c8c3aa86790cfe09c40798b26aa2715342c18755163e19e413880f3164e19f459895118efe450aa87c80123ea1ffc8b6889b116a16bc2d987170e3615fc2a686f10eaa1d2c357877f1661529e93e8803294d48363ba833105f2028ca818a6902e60fac172920d2615543612f81d2aa170cc4051950314d205cc493892b07d60b9456c8ed515f61cb4a858b330eea4b44906c57f2419542e0b98349285e0b7c13e8317032641f427f87db054e4fa2a84d27d16d948362d7886310b646549065507834605ec0e6530d8b024c32a82c20105c54bae0d192eaaa070cc40518a6b0662028c5978173269953d60b89492a117193c84552e78a56162424880ad0b5a2204430855b105e42dc20f92e709d9539e31c807329c71e8c43c5431834615f2a10c14f205305cc44a445388ee0f261fe81f88147028c19880a305ca0be4a6f83c906d60dc40ec94f508a6296c56c8adf0a7a05cc37d81550b3a44c48b3858715a6427456a44539daa50842298a6914de297c2c8852f20524642a10c6f10df6464c57d44538a7a05e42cf859108a650840aa94312262459c2c38b1b213a2c92a10c5910a7a3b545998afb20531cb43a686050e161b9c18b819320fa4fa43ed4ed5a9ce538c9d74453a3221d2c394829108a62ccc57d834904fe40a2229c15528623b541a18b0081470b9417c83c906d60dc40ed81d901462974566817313fe114c9728aef292a50845785495869209dc7ff52e58cf21a545788349062a06ec066869715d1114e2298aef24424b9457853f38e5a0c5a910c3490a7a5014a178ae105c60b7c100827d04e2481c06291e303762b943ed806d2929114e29e92e515e20d247ff904f26ce1acc33e8ae5208e12a457440a385ca0be41e4836b06e2076c0ec80a3151229c44f484d30a5e167c0ca817908a6488454694670fb61f7440f883b25ca19e49f980cd090e0ebc0fc8a8307fa4274542546782f24ebc0da8a7f019a427c9f9c6a3150d48860bc9221275e511c53f52218b3e1f6c3ee881f0f6e0eb49108a87019a0ebc541909d0a864fcc5428067015a11ec0865221895e1a4c234855f8aee1daa229c179032a167c2c4852f09a62a3c1a494090fb21f6c3f0885b0ffe207c45d82df075a09f42af922114fe1c9422f88510cf20fec2299467150d4886297920723c62a0c1d78a87095e1c6c1e590468abf2a3c546871b0eb21ac47ff40a385ca0be41e4836b06e2076c0ec817301462d1451281950abe1f6c3f091950ffe22ec9d28b950a8653d45d9834905be09f49108b7b240e478c2e08bb109522e9ca80c67d0eb148869108bb2a9eb0be41e4836b06e250862c8930a927706a4149455f832a50249d781b517662dec066909f0d462e9a051c1510b12134c17282f907920dac1b8853d03b607640c591310f861f1437890dd0fa242dc275837d284224ec509859123221d24985874b16762d2c38f819b014616742af81b1169210443398b40a8430be4a6f83c906d60dc40ed8195036a06c4a1094090b224c2c515542181f63b12985d1db0e4e1c343a594210e994bf60be92fca15b122c1fe83af21594b6624583fd25b24c2a9cfc0e3039d208e2c794f48f2f05442988509832a13fa1e4c2e50a120f243cb8823273e53e60ac85890df6487a9cfc327152d487e297939e90471e0490f83c905f254045618823155a18dc2c894f9232154063cb850902b2162429794dd05ca4e7aa79c4b10b8d53be2978539155953763789192a43f1e0c8c3c34b06ed1e5e1e4850905ca29a429786fb0f2e1e0ca77934f14c629942c3921e8f2f14241e48a690df614bc172879702de05e452d91a914be4ac45378c8d8ef6461a3cbc3c90a1229a437d852f05ca1e5c5378717113643748fa9149294e297c6468a5b1ae746a428991c8991b0b941a4913d05c6) (ReplayFast.packedGroup 6 0xb9429e818b028a549c4b98971014619e43f78bb72a2b1db43b585110e1e159c27b91770c16460aa25d44b01ad1fbe17c8a8b05ca05cc29e818f0316289ca93837703aa2bb45a383490cf2289c172836103aa2d1ca0487db0ffe0b8c100804b0c2e09c410181150fca54543f7827aaa4f0be41a8835306962d1c5db940516f95496848952503a622342bc83bf08d55496291817d08d6548e2058020aa4311bc23685230af2074aa8fc5412239547624980ad1c55546e0ea80d6aa33194c20655178a820fdaa8ac1af1c4d544e2ed8648aa1f1654886550b8a2245daa25c35101c64e3c0e7944b0a2615a4a81c03b007e13daa7ec63720d553ee03b80df0249035ea8380d6a3a31c9c95491d0a9ab081413440d781ae0fe6a8381d1039e05f41fc544baa0e4e3c071817d039e04940d2807d004150e68f6876ca6ff036406f8020a69301f403b8020a4db00f4a6151f38d26101436f84690c7a190c29094389d771da48f9876a9d2b4b1c1114855850a434417043ff8aa60ff41ff884f10aa01343c749098a6e16ba429c08302591bd62d5848f0936120c5418a8524da27a2051c6f501460be4172885315162a2447088e307d616642698a5d1d2a2a344848a7102f2065483f885f10c64374427885b275e4aec83e83ad237e1c5c38d8a7f066a2a3c54186f10c5e1cb48ed87750ed61d241bb85110e1e1c3434d81df0bde020c9a4490985f21bd442980a315163a545468a5d15120fac484837106da1dd4547950705f2160447188e105ca41fc43e885f10c629fc8fa885b0e5a069c8d491bf0e360c5c18c81cf0a2605bc291817d150618bc13e809705c200841008081044601141fa490985f22a341728ebb151e1c9c1aa937f0ed6149433c92e713d2126c83f886310ca216c44587170de2242433182770d7d4b9e0ea938e9d770be4546858105ca1d4c75d89e924ea29fc1a2872509de520431b848f09062a0c542926da3762a1a75dc581093641fc43e886110c629fc417885b0e5a1c5c378874b0e92165c3318a85015a4b9c27384229d2b0be437a885314ba028c5458a890b020fac172877f24da27a475d9285151e21f483f8a7f10c2218c396882f10b6450c38b8a850de202b424892e70e92139c74a4ebb85f21bd40518853151649b43bf8a8907d629c4a258ebb14fd512e051926d287b077c9e1c77f230d49b63bf82f90dea214c52e8a8901462a2c9368a7f28962a3c93a8a71260f05e40ca8349287a06da93ac1d529f949b63bf82f90dea214c52e80a307d62a2454582e524da29c40ea9275150a02c4a6a8a8307164c1c244930300fa2a1c1d284b320a94c1e9839303150e12cc9e154d5898a4c72983c47308ee04b40728a86a6070e2c2c090a9105e4c0a93ac77f05f2165c33993d50c865352936c58110fa4ebc54787db21ba1c9c42d885f288249b4542923327aa1bc493a526d88e611dc2448a8715061a4c898c6470dbd3aee2c089e910fa4ebc54790dd0e4e217c8a1944109222a12429c6f501460be44298aed0dea0be405188531d7644c45a34ebb9d761bd417c80a310a62ebc172879706860d245be944b176d44c675d877f01461bd417c8853175e05442c4817309a60fac172930729f64a145db859d109e540c51392df22621f14378882f2a162e5c9438ba90e92198c3398ba108f649b2a85c0a30dea0be44298baf05ca05440b9858922621bc475d877f07d642ec93f8ba0aa070eb41a8892903aa038c5cb81cf075e15e45d4869708e153ee3e191d2a9db15dc2225307975e05442c4817305ca4c1aa70c34d034e0c5a75dc0a30dea0be44298baf02a216240b983eb05ca3aec983c38909d621343cd91d2a117069c0e74ebb85f2214c05186f5176a2ebc0a8858902e60fac1728ebb17424b7c85d87c5172e1f444179307168e422c5138493015a06c42ad94df8cca107a983c58902a21f440ca92a7816206c2845c1d501060d449c780e30a4a3b4c09691db042618fc256827104d2196c3524ed38a26148c1fa4ebb85f2214c05186f5175e05442c4817307d6537c17294fb0b2e2ed40a882e521160dc41b68775176e3aec39d832916fa3b4c1a48b470b4e069c84281cf0a3203cc071857d1752289c21384871d353b4e0a88e969d771d3c3968b7d24fa0d1445a8ebb1da6216ca76508b8b2e46445cfc32916f925a6a1e92ba90a725a437882f90dea214c575896da102449c89d4969a1160be437a885302e625ac4b3853705ca4a9c57585852276225442f886110c605340a391f5105e216c8ca871b031e019c4b48bb310fa2dec1a69191240e1d242cb827d0cc62e7c17086150096080c3f383770f1607540588401144a02fc71a810b083d25a6172871b0c5e25a44b6872706aa4dfc484876b0a221484954864f176247b48df860707ea2e52953c2f90dea214c5a282f910a61bd40b98aeb29122ecc393908b12d225b429b82e52276494c43183350686216c8ca91db0ed62dec38d818f25a21a6c31780670e9215a48f683190c120964111508b85f21bd442987751766422c5a2834924a62baa845c2f910a61bd43bf8bb10eea2ecc1b6837102e625a44b6853705ca541c5758585227621f442f886316f647d442d91950e5a069c8d4831706321c6c8df818f039e144c291817d04fa025c3178b9500ce0fd401082e1008a4c1a484c7750e91)))) (q (q (ReplayFast.packedGroup 6 0xbe41728d2106921dd45474d2182f214d478a8b79275e06dc53f81930a9e16bc42f91f522920b7c8f3827d282e2a3a5bcc5350fb6437442d885f0e361aec2d94a87a8e22182511c62b0fde0be4511877f1519288e3bf877517725224577493d8a8252723e4c63d0d221b7a38ec55308ad1a6e19a92ba8c57028ca828371114211cc0ed81d90b1a14fc17c82e50f92051427b917707121bc43158a13159a29c40b9853d0d362d2449e8b3f213a12a45a08b43015a162c1fe8f328d3711cc8f191b1095e2cfc5a08d21168518ae051858d0a7e1f240a284f7070654140ed837106d60be4172862b034206544648a5d13fe05cc570952f15e252549108aee8c57028c2c6853f0f9205148bb86f109ee0e241c1950506e222840ed836b0b42136417c82e514461a6c3158a5d16f2519c3ec87db105e216c5438a830a721c72543c473213a12a45429531150d2de60bc8349212606bc38f8e4d007e10d483a80ba8c57163429f814522ee1bc4315907d27e24202315c58d0a7e05148bb86f121020b941b888a108e6163429f84f70712076c8bb83830d3605e449e853d06d6226c45290dd0f964ebc0da818f018a033407f80f9119218ac5d684a9173523260fb81f506262552315c1db06e238d42c6853f22ee13dc3058383114200fc21a80bb074e18aca978b788d371bc41b8836b119227a4840889b21ba41f434d8a2a94470b9417c80a32a0a0dc40ed858d0a7e1f240a284f707122284239836b23d61f64417953513fe28a48d884af1442288c2c583fd0162106aa9ac7db232a1f64417817908e654dca9a853926ca476454684af150d4d963ee883b0fb6167c9b2553788e642748f184a917462bbca988baaaa6b11cc5cc8ae5236212bc5c88b932a6302b42c590a8a3d741f4a984d2180da02b42c592a2927b14f431b806d031e49041ee47c9814654141b881db03b20dac17c82e51a421a9c1b888a108e6076c0ec82e523d6284c5668a7102e614f4a9387c30f8a1f243cd91490fa24324453893d242a2d0484e84a3167e43145a1806d24b524f6538853d127a24fc56686a7114215740cd8b3b2a5e2d2c38d8755218a19f42548b42aa5f163496851eb83b60dc41b5858d23d606840ca890b121a27fca4a8ae125a22bc28f5c3711142076c1b5858d05ca54bc46588c913d214f427f834923d628aaa97c1792a5e41f40bc952f036a03349d7953928ce549c3e2879b0fa2229c90a95352a6d519ea338a8eaa732bc4570953315d154de5d28b772a662e72a9ad09d094647045c9552f8fb64654a9387dd10761f643e887db0b3e11cc52e9215150a42742518a83150e14e49b2c0cd075e207c972c55308b13486450853f0b1a3484a9792e5151e2a344f48a5d23620654542936528cd4e9e9d387d8a5cb05e429e818b0f8643749d79531032a2bbc57889ff15c24b9484f5531a75e05e40da9531019a28a45159447143554c6a988b7f17722eaca99c6a3213d54c62578bad288e2de2a97cb4914262b3453891e3236212bc0b9853d167e2d045a1818b015a162c2cd83af0f861f1442787d10aae06c29b2c7d9015a162c9d34d218b3a22849b2817906923484a978a8d14ba48f4257940915062a1c3ed8539075e207aa97c34902f214f427f819515de27fc910d2e524414d9645084730a7e16345a48a13159a29c48d88b41015a4d92a93c53d03154d9e29e93668cb314f432c9080aa0b028c94bc53f239144fe42d91c08cb319640c54f338836420442d883092e314fc2c68869a2de54148bb47ef8fde549c17c8a8b12e625c405182e50b2a4a5c5be872d10d20dc48f591910e9a2edc378866302e614f426c9339215e42040368145113622745cb90dd229220bc2a091e709ee44745a383891742169c0d38aed0afa02b42c583fb084121a639685950a7a25c426c837710d21dfc5db8bb51e664d9c5a38b970b4e069c89f83170632073c2be85e30dce08a4079917508194a5e05182f90b2a1fbca938a8b02e614f4172952f06ee1dd43bf8bb7176a49f49b392b1116a2e5c37891950a824a5c0c5552f81460be42ca87ef2a4e2a2c4b9897105ca47ac5db81730a7a49f445a885b232a1c5c0c593a50de2051496b8b96a3d70dc491b91eaaa571ccc3b4870d05260c5ca94c1a703bd54568bb916f027654160218164a897159c2b48318a41f14f49d781a10fb613fc42d814527051fbea9382f912e625c40518a27194a2d1c3f783711e661dd45db4f3386923c5412382410492377c774926d1e651fbe17c80a312e225cca938a27194a2d1c3f787c321ba165457693af28122df49688bb6994b0754a2547ef85f2289c54581730a7a0b940c581450fde0be45da9527151605cc4b9897101460b94576869b176e329433c867d06ee2ea40ea80e7168e09c41a4942f2a091a6e2ca91db0e4e14443b591770d361c0c8f64ca586ee07545a3831586920c54a0447ef85f22a2c17281730a7a063c033818b028a289ca93897312e2028c35387ef2a2a2edc2ce952b0d161a4434b8ba92a5e483c5be83450e4a117c45a88b9103e1f7c65293af2a5154be1d683af172e1504262864707ed483e2ca920f232154ae17c80a312e225cca938a8b02e60b9429e818b028a5454a958bb6aa5b081c316552ba09e3d2c1a4952983aa2d1a8f8c71723e21d52a8ac6952a291fbe17c8a8b02e6) (q (ReplayFast.packedGroup 6 0x465442a82f90f1e14dc995885b266205cc0ae8a130b0a01a42cc80a305ca100c28985412352287c50d92bd079a21f4514881f14561de465b44038c561fbc17281732276218c20180a28f1f18ac3f7853705ca44ec431919502e6063c036806902ba028c17c8b770a6e44ec431919502e6063c0368b3f0b2a1e3a5bbc1732276218c2c285950cb21444289854123522dd443e94f117352d2e396857c9197165405141ef84ae088a034c1730c561fbc05182f905ca01a40f780f710f221b65bb8ae510da218a43cc537092e01b42d9919726551e3e0b98541223a19645a0886320f107be17c885513fd01a60b9837106d618ac3f785370146138417c82e512da44ec44a885516961bc4431814503be0bf40d3885b232a2324998818f0c5e019c03488cb03de28ac399909f2a564ddc18c865b212214448f6826509f6183c11140698c561fbc4b685372276218c42d93310be60b940b99195031e217c1b88599274a01a45c8849b090a042c689884f06fe184c3c788790c712e4631587ef0a6e0b940b9913b10c646540c793a512da216c998885f10d61ee441b885516960dc41b580a305f232646528b91015a0be45c8862b03be0dc41b5907d2106031407983c91725420e05f8e3501fe36f283ec67920fa09c405f820d1c6a0904701507d8cf218bc06280f3021e132c35886df17313296378859323213266431885b0a6e4cc431790810de205cc8ca818f00ce062c0a2885f23ea150432c84fb240e0e6c1cc827d05c208040ff8222969705cc42a862b0fde028c17c82e51696286c5bb8863232a4e944368b74969705cc42a862b0fde028c17c82e516962ddc42f88632292465493e8a2b274a21b45cd4b778a6e44ec2d785b313fe160c24b8ae7223a2b925a5c37110aa18ac3f7853701460be45a588a522da44ec2d989ff12162434239849b2a1e25d45774b4b8c561fbc29b82e50e2e1bc41b8950f014525f60f981f10445215631587ef02ba028c17c885512fa0dc40ea8acd12da1bc4a87497d82e625f25a1c04109f925f642a862b0fde14dc0ae859901460be4172897d159a16144b6913b112a1bc44308863028a20bc42d91950e364cac31780671696150495a917509f62d0c9068b41071206bc8544b4b967e43141e68779196e207a4bec85506aa4e3c29291da92f7010402284f692f31bc44b648558c561fbc29b815d01460be4172897912fa2154995919510c644ec4bd497d82e6549c44a919512f725f4566485581ee14dc27082e503de2b344be885b0e361ffc27081ef02e614dc172897b0a92135c2d7887d10be452442a497d83aa22d493e91cb15c125ee0b985370b32207c1e68ae510db1504201c5950cb107be01381730a6e1664172858512da44ec0a3887d10be218443191f52292216c0f7871b0be6215440f837f0c2601341e680730f3a1e7c1da878710da066420188510e421bf242ac2e503de0d842aa84d50eaa25f44bd87f10fee1e3442a497d99320dc4689497b8d6209ea4bcc1730c561fbc29b815d0b32028c17c82e5169625fc4bd8af103aa16144b688952276051c3788145029a2184431882f10b6465438d818f12f2207c65b836d194925e6033862f12f225f407b83ad009a0f345cd80730a82447495a879d09f60fdc5d28bad0f0e0e2423980a72151288e4bb8a8e92c71a4c25986de8f7b12948f9415d8c561fbc29a80a305f20b942ca87bd12c625dc511885f10c6057486e885b0d4e479ca7f93309447258c17c862b0fde25dc89d8af092ef05e429a8349295e204a4b1c0a30b2a05e4511862b0fde14d417c82e5151e0d244b094af0b5d258642f88632292216c93e8717249629fa409d4590b5d057631587ef014616540bc8a230a6a06cc2cc84e105f20b9442f886321ba47d442d9195275e07bca93818f02ba0cd41a48bb912fe2e044bd91910e5a1bc437f87030e9a0ddc38c86690c5e17bc34882070dbe09c408d81de8f7b288c31587ef0a6a028c409858312c216bc4b1886282bb009c94c81bb0aae06540cf819d0092207c0ae837f0f7925d695591d10db9258631587ef0b06028c2ca8a230a6a0be447088e325a2513453f481381461654511862b0fde0be4172896111c2238c54292d1102629fc5468535275e46fc3ed8a8310b647948ba49618ea6288c31587ef0a6a028c17c896112ea258c3ed88630b5e16cc2a7913b09064aec19a953892c716544b149758b2a4ebc3ed896390b64b3488649618146288c17c8961174616544ba89770e4e1d343a586750cda1bfc8f685ef0d3e1d9a4b0c7271446450c51191eb0c561fbc39380a30b2a14d417c82e512c2258c9688b77230a0d0c9d781450fb6216c83e862f243941f62ca908321e241f427e51eb8e4e028c2ca82f90c8e47ac4b0896325871d348e8874aa3d712dc33986e0a0fb474495586d88d131c9c8ed876b0d1247b2690d011024238d25bcc33524a5288e511836d06e218ac3f780a305f20b9469091bf23d62de49d781790b2a1dd48f38b9b16ea0d24a17907d0e5a0b7c910c19310cd479e0bc85350a82447432c88b510c6479c2d78583174947ae8df81790a6a3c541a487751736150488e8595174a160c2d788630cb3216c8ca8658a37f14d424a92c3237d44762a09175223a1bc40a294aa83df07ac0f782e09e67222c35f4d2194460db41b8862b0fde) (ReplayFast.packedGroup 6 0x43460f590d0ab0b09046805565ab0a5592ac3cd17048233323ebc7d706d1561612482411991560e0fa822f0bca0082abbc00d0181347e1b085a70b4a0d7c68f55658ada1584685874f049e559268fd57706c2554c65347e3849208cc68f41e98fc607a268fcd1f221e337aaa8d5772aa1560612d831aaaff1b8c1424c57aafe31841208c56aaff09341238cc298d331a4abec24719ed55ee0d09298a60714e4981557998a655de1b095548fc71e8c3f155758bb619daab9c2c70e95314e6299571848e3272ab7c2690c4e1a92ab6cafb068a2ccaab5c9fd142225dc506420b8bbe082c010405b80b6015c13655698b4e2b445ae8a7502a23202ab3cb5d07162d5aaa9c5a50b4e554caa7d54f2a962d8a94fc171253d55961638cc2aac70ae418b5561809201caaaec0972ab9557e2b0850d057e0b048bb555d8b46169c12b821f02321ea2aadc73f05a9556607b81deaaaf1cfc16755438442550c13855558b42169c0f05553867e16942d38337067a2d52aa8cc9d06ce328aaa7c349068a2d32aa6c04b2a81552e1a18bc6aa93168c2d3808d02261ea2aa3c6b10c2218e2aa2c0512a81550e30d85a30b4a193c36286a4aa83185c101553f823a077aa9ec08d01e954ee02895398c2a080aa9bc1950b0a06c2a20c52b2881216642c87ec8f53015c07a402d805a0e343d480b280c7018c030846aaa6b43c41d38039044d54c61f390f0a1ff009c1e890ff00e620743d24ec7aa623b1c1588f70aa630a8c1508ea6a73f0d449cf552f875e11f422c552b890607e29cfc1d5273d543e3738292983b307460c847d185d304e2478c12aa0b11e423f8c169827120c24a8c12983b11dc2448c1ca16b1a3c1de846881d703ac85a53718b2e4dc2a08c47b28214c262969308a9e314cc23e85aca96f04e404a8020a76b14cc2d9530b953e45d455051558a02141c2d69155036d40de9da8456a06b40dc7f686b72069479632a8f478c1219da7a1cf471e3e1adc7a151db807a030286bc9370c6e2472277c11d0246111a16ec77523ca0b7486b800f003e006c00a91db0a221c9c3ba930b23ae13baa57c8ff05de52ba985c77528c64c2aa57c9d511fe498449b54ab8a7a16240a884ed109a1e6c96f4df18a6a37c42d94f33911621926f8cf3310c923262ca859721c50b76a5581f503ee0c4c0f8801d001a0b748ed85170eea1c9c2d28df1295e23243a654af801a00642cb80c0a95707d40fb81f105ba37c4a4ec00d003202e286bc77506ea435c05154898a421444a4454958c0e182c3a4548987ea0fbc09184cca60712249815467a8ce3dbc1268e34a8e33db41268e32a8cf09041238e02a89b1834163870aa71f4e3c11982411ead4e3e7b382391f594b469688e2d048237ea968c24d048e3d9a86bc7270eea16548eb90d69ea3165c33a874c9be337c411c824d1c1d37c67a8823d1be14b369668f5d049a3882966c23d0472380a958c23d047237e2955ce17049a3d5292fc2d502760a5a925c1d303bd48760b382d2a41b002400b8166a3e7001c0098166a3cf006c00780c0a39706b42be518585de461283ccfa704723d8216ec2dd05321dd4034837492c3258412082491ef525867b0824f1ff1238e4c593af129923863dc886a85bb09f48ed85170a221dd4393876b0b4a238c8f3930b0e9a2ae432790790fde23848e582dd11930ddca6981d520ea06b488142dda3b61dd4393876b05ba479c3a6907912c223228e5c7750e4e1dac3a6864f03ea08bc00d90d691930bfc4648241049a389a464cdf5048e3d8216ed1e70e4e1dd43b591db04fa238c3a690791192472c86b81f305420b728f5c4a30b81472e8f3827d11c623241988910919323244ab90d6945f472c05880ab145d479e3ba91e58b2a44328e8cdd90472375a8e5ca01015e2bda886c0a306e9435e8ed85110eea1c9c3b5930b0e9a2ae492f48e3a3b61dd4393876b0626481c0fa865b11c64c2a4b0d1db0a2e144439387750b4a02fc2cb89612615420e04892c8a0fb4ee40da50798c9e18243f781fe91c7144439385951572238a689d07526c52ae62ca870321ae45ba471c8e300362ae2652cf6f1c06092c7c84c99a96e1c6a16ecf7d05ba3d32471c5950e4e47b438188e30e8d2ae628887ef11c247b400a84ee92c341d4a8180b891c71444434916f0c0e238600e801f23d91fbe006800f23d91bd62c6853f0b891a260558a328c3b1874388462b8c56124424d8ab88c5727e424789f089df0594010838309ed01a6344877f00d1057603e812c80d31a241b683710c561fbc17c80690a6a057453888e311c2028c1728a8d12c22a3c64c8a7f24fa13bc95888b90c6e1bc48b686f499331654a8381a70e5a0c5c18c91a9039e441c04b851302fa45dc8b78043004125863ba868890db14d42d746f58dea2a0c2c1917515091a2617c80690c561fbc3448a8d0146165429a815d14e20b944368a8f0e4e29742c286f510c6216c8f291d490db14d44b086f50b0a297237ac6f50b591a2605185950c561fbc17c80690a6a057453888e311c20b941a8886d0d122974547858512c216ba5c8c5950cde1c0c3a34b778a9616b2436c66f0e061d2242ac76b0eda1c3c8c1406980d218ac3f780a305f20b9442a89ff10f205cc4364b3f8b0616b250fc35501ad1e3e2c1848f0b59100e2ca84fc80d318ac3f7913b10c6))) (q (q (ReplayFast.packedGroup 6 0x58ae2978539183d0eee1dd83f6ac53019c096562788ee2cfab12c1792bf60bbc8cb9526a27b0d2489e53c9812202f206dc0db27911866073812a8b9f0b7c17182850c32173aa16c7db2859588e177885b0ffe420416f86f104fa0b42b10cfb504823d72b0fc7270e995876259961b8d2e4c62b0cc09704e103c60788020a70f18bc9c355c3869e427a9d4d3a9044d12ae25595c2ac2f1dfc8eb53a9a7520212b0ac77f28855786af08fd2ab9b12acae6561388ee300a9b6c5350b5e218c42d936ca75b0fd49d683f2ac230cd4af8560f876e5552988c48907164c442d6560d88da11c41db84d0ac17169439990cd063152fe17a94bea5d34ba48bb560985de493a974c54125d13b9e2e98ee6ac0f07c41664a4989122922b02c1fb043d580e29e818f0e36019cb00c62f044957fe3a784f58a8213d2afec1fd05a957ee2c18908abf3465c48452478cc6491aafbc2f305ee2a0aafac17124152d5619f833716a944e62a184a922714fa69f4880cabe70ff406681b526ea1162af8d15b0edd57b60b895ed2bd743748a495eaa27b05cc0c584ff0f8615748a4913cabdf068419c9124a7b315349ec55ed85ee14f444d87c30e2e0ad4aae515186820da4892880b0aba4542af5c3412bd31d5c2ae929886770cec89195b0abcf3fb42df8ff2a12b0ce40b8957b212a446a9aad0dd22924d540dc529f8a7a0bdc38d488f8a7a4a7a41ac835111d4b163b992c4abcb0ff41d795c0abc73da411c8faeabc33eec3898fd8abbf08bc2e981feabbb199435f55dbabb611dc58948b19162089aaedc47509122ca21dfc3bf0991576671984e71b89575e7b1824f2009575606f93bb87764eea81ed03d1da2139c81955d387760192528c493091e11e452855d189a6161c42855cf924e24ac0105133a2660f5a2e7c7910b9d573634b93deab970b5416686e7052d57261ab908aab8f470c2889160a9af073c0e8856929ad5716073932f895a4cbaae1c69721815706392867d27252ae639387691d76144455c55bf8e1a0a4aadec3af107956ee2a184a90b8552fe29e8155297d56e628785c2ab6f039c351846eab6b19f423c86beab67131442955058b3a452442785550ead52ee25885c30a1e144c23585790395516e2c394baa06b16144094fef9fde40d29b4c17328b54d1e3be9368a67314f499c53318a7a4d1a950c52d25411c6629e8718841707cc1054c1d98263072995c4832a0947ae29e933089af14f4995413589ae04d21dac37f0769102e2c791ea81d7102c07551db8122476aa77c53d29dd21ce2d28872a60b14ac2c09304aaa714fcaa94c8d83b23232a65c2cb299556c6392833b0ead56be39691d6ab5b0a248be552388de11b41df9522ab5716ac24a95a990ca222c36151838e1e1c348c1868d0ed5115e23e83af08ad119e2be809908cd227e1fe889e8e330bbc38c55a7834e169c39685970af954be1fe952e9e533ca41b183651e2556961a982dcab4704bc09295a181ce1322acfc471099153661c183850a8253627e7cfcf0466402a94dc383070e4a6aacec53f0b1a45baacdc387070a12c4073846aab330e0c1c2854309865362acbc0b111a95656461892b124224740579308a0b7416c80486ad20b9564e0628067024956462bd874ca56318dc47752aba5624aaaac7c00f003602e4060958d897e05b2ac5c30b0af95616396874ca79b0d1c9e6557d829e23b24e1c9c308ee12244dc49c3938611f44db416d87060e1c0b64a878b0611dc1fe8a87288155e61c183870b2e19cc2255569933e0e2c4d4555d85ee549a413c47f24b6209c361555581b6102c23552d9875e162c29d838b02a213ac9508845106e4b62aa9c58d09ed195e30d86570bdd55261a19252a41f0d0c177920eaa870be41b954a1a276452c93e51a390be43740bc81b4a20b15342ae91a299ef14f4a509330999314f40b9933105de226c8fa82e099870ea42224cb199ee320462b8cc5197a342c1ba873f19620e0c0078cc518ae32f4887856d0ade32046858317050e33dc2b0850d05aa45bc0b34cb1997a315c0488cc519ee320468583732aba550c12c8205221e15b42b7831705120a1c32a81f5199232c265eccc30466090465e4cc3998608e466b4d0b8696443a67bc2f9190133262b7856d006655241378091004208bc1438316998b3314120824f1a1533166618249199132e623e8b02875700fc30383aa996b28fc5fc848d17dd32c6113821f0c4208142f780210bfe00ec16a4cab840e087a653c0772849320664095551921328eac28cc499431a4434585ee992726d44d68977128931aeabe8c6a9903555464e8c530466092464b8cb101224414aa98ca319020afc6494c81993a09246588c530466325c04891052aa6328c65585610a1a13dc64082c11927328467b825505b2324a640ccb92ad2320464e8233192e314c1248cb1221e16941688cb5060a139c65383491815554e6558cb90ac2143416282c7190213dc65a84e72af133de2b7856d062e554c3f1c7e319ed56261248cb0aaf316942d085a72acb302c603897716b933be11c8ceeaaa30afc18b4cb99972554268fc263044932e61b085a10b4e078468f95790ade15b42d2856119721e14ab2874f0ce6562401e82b90182024418d55898b420d842d381e1192332741208c90aacb16841b085a703c232e4163873f2ac9) (ReplayFast.packedGroup 6 0x308cb91972906460c7c52e572994fe0cb452f572785e614d419e96d1054a2002b91d7232e4b14d43ad907f0b5e29a42c1870722ea2992b91c85f21ba4ebc42f90dd210e297ab77c3b72b6d309e61196ef184d5c86578815516655bbe17e96ef05fa5b2443153838b2a15049c1571f83ee07d418956ef9212153cb8a51f7807e52548714c2786425bbc17b91f7184e2b82b8ac5470fb65b2617b91f72d915bbe19096ef2bf61d6c83f8af715f61c1c8ba56ef85325c8296bc59525ad485e3839216abef16549744c2398462abcafb8b97065a2c5aafbd71f162e0a64b774c2398465c54afb971b14c55c86b648862abef0bdc613817116321f5e13a833d0fad309e19e925298475c5461195f7155e2c5c17b8171032a474c0a887c309fe57ac19a9237184d5c7e1918b16abef57dc83f885f21ba421c53155f7a0fe218c8ca885f21ba05c417b96e123a644dc57a924d1635308e61195f72e3e2abc8fb8b96ae3f5c6cafb8ae523ee298a611cc2324ef0cbc58b4c23a4ee2ab4b708c23162a490c9295277ae2a49dc23985b310be4374b8e90872e255c762ca870721361b54ad75277a4ee5c6e3ad971990be437484357178ee21c9c919562982e258a293bc5950e0e49dc339909b2e255c5629a853d155d5c4e1908af4a4ef2c4453196e116361dc439392772bb63cfa9dec0e72779432e1eb90cb23815c460d78deaae1f03846cc570d81b204b21ecc3af08ea0f62b85c6070c0a45ba920d035155506360c6924124b55c2606290c2a5f357a494c87c3108a1f6c97c8188ae0f00ec0b35705907e1f840da57038b1606543e187c521ba1f440da81b1018a028409553fd8a7a0bbc9fe5701aa3e0b248ba5189894e46225edc6f109f5113e54f844f17d92f3e8df8aa897932f2424a847d17b52f265e48483179d5bfe9bf8124adfb01f409248b18106191c4588928adf74ebc5dd56f982e22ef49058bfcadef04ac09780d92deb015c01056f38cf256e2b78d4c90ead4f1e9e38446a24b0cf40bc9124addf421cb6487daaddb12f486f5353a6a60082880c6fd220218e2874c4bf08990a161158312833b06740288615050a43a410156eb892e04428f0c19323c15b260b896c8ac5306d40c780c52c515ba63e1911a8e131c241cfc39f09f94f360d093cca45348a455d56e7a0ea1032b72d6810fb51e661cd88ad2a0625ec02346938f321a4c25785650ace11a42908766a39f11d48e756e3a2b64f9ab70c535068205c4af591052dbf217cb669092adbb14542be56db8a7218dc1d784d327f95b6617b84feab73163c25195b925e55b5e25185c2adab0e7cace480182f22002b69c5ef0cd65b3e203822b0cc1200616f880122da1f7cb6756d1ad0e226c45290dd22da5b3e2a396cd8a9e16ba81bc3af08fa40daa5cc53529715b2e2818716ad930cf4b4052f188ee4bc2b62c38b2d8950062c3838b0c6e5002b63c2e917195b16297858709d14ec6399835927ce4ec418c56c3ad86140caf756c386724fa2b05d60b0af95b0671a8d8f01f23a1ab53c0cd07fa5a9a1d1c6070745500629c9400ad7f1c1438085eead7b198c84d56bba2561922b4ac3b70952150ca2a83ef0c165a543a756b98a5e5002b5bc2ad0e295ad613a95dca7b718bc9ed56b3ad522a92b58c54309521702b53c1bb26ea5a9ab05c7332c165abe18c96ad8cbe1032b55c47b21515aa61c58f36ad4f11ec22c5403891a0ff4a0153e9a7d20da2b52c63723d55a8e3bb944786b2511a885c53f22155a862a183b709520fc26d3c3851b4d5a7eb40942cad3b0f3440f569b8e5a0c641158676ad3301b499c56978a7e540cb25545589520edc2a1945522715a5630385fd07dd5a4e317806722715a4631b8b82ad1f1e9c3cf568d901a0da2b2cc2f70a7a0d04b2c54518eee514281dc493015e537a79bcf3720763cf23ccc7770d2612bca5887990b8121462cf968c8a0b1414428468d8d1a1ddc3b3568d87fa033423d95f3036a141442887d8ad17191c36d5689980618dc5f5568785da1c5ab42c5fd0c915a0e406968185ee216c8ca87ff23d64204aae911b05be0b8c3718133050a43a486847f58fce1fd414254578e0a1c048ad51f7867a05c48fb82b5054a515ca9351f782e242048fb9634acff1e4c3f5567d810604a2b3dc7030cde1d3a0c5c53d101620348fa885b232a0b7c84082a7031559e625690c0acef482c607567581060fdab39d67317860d045f2567386720d1c607567185623de2313c627044959be2ec85e10c9159b62eb85df0c9159aea638648a3ef0a8c8fb566981460deab33d1490eb14ede02293b6accb18dc92e56638d921d9ab30c06d1ac5597ea4a83a2acbb1994361565ba85e0d2416f56598e2e226caf4d0dd229257a2b2bc4ad262d595604182249ac306146b056538082530a92fd25f059d59462ec85e70ced593e9d4807b044d59363758710ac9714fc88592f52aa559263328277015e38bab23d50f232153962ea94e4ac8b09047c8563b8caa08ba211c227284e58ea20ec41d0a96108ab21c34306922f92b20c0df040a09b2b1fd08127e24eba974c70725d158f61518fdeac77089c10f8621211d4b6e1f292daac7304ec18b563781460dcab1ac171215d58ce06684589abf357c7964e9d8a5e14f45614d5f9d3a06146af563182e2503ab17c50d0af958b6302860709f9)) (q (ReplayFast.packedGroup 6 0x22c3d080a7814e2fe45f78c07010605448c192de814f14f40b8804d032a022c07b913b10be43740da80c526be56cc177913b10c64654430882f0b0a51fc44a818f17ee30244d189a7029a051c024848f00e61e743cf8787102e029c200841b083e17dc1c7535fa276218c8ca9203a5be2fb23d0c53d02e2022c3d08bf917de020c90192bd97160bd40a79183249d480e041853d02e243f40a296092307162c0ca87c30f8a43743e881b5240606c23d0c7a10116460c0b8947317d22e0c92985950e4e1c1c84d92bd028a589295ed5ad132e266c19a91772c5a1444af847a18a7a065404587a126be301c0a892bca6bf05c40ca913b24a6217c43090dd0fa206d406296fb010645c48d0c15106862f028b8d1712a6d1e8604587a10a7a06548d08bef171643f40a292bda56a0bbc27f52b586862f0a8d0c08b2276217c86e96fb23070bbc2a0913b10c616540b88658904b59dc5e147bd82e2065444a967309fd104620895d08f4305c417a9493064e2f0a0dec727178a26045e189830ee22e4492983350ed101360458a610f42165c3de8b0d009a431c41184bd23422c0c3b990df0a1e18dc5878b0909a614f40b8859f05de0d248f593fd2502226c1d7855d21ba06f4b848b06809b022c585882501162c2c3de8b0d0f4229848c18b092e6641fc42f886310b64654b5290dd09a614f40b880f70b3e2c0c25c8083256a4af458384831aba0bbc02652bd89725bba95ac1710342214e0da80c510a5460e0458b0d0a7a24544898393160618dcb648cb9a5aa218a1c9c5970972020c8ba83930dfe0fcc31f935f284d1ef63d0808b12362c2c3de882592ee2c3a3dec91b161612fc48a89130ee21ef49ea8f3f160e191c65c47a18116298429e81710b3e2c143d08b0f230620942c890c7160618dc24592b3160e12c486f96a916114ace24590ad0cfa0ff41d788392726155440f518381161e84587969d104b25dc5854807a2ee13f42a090f08f43022c5828a610a7a1c9c3d085912d3a431c3b98b030dea171c31b848b161212c42c3838b28022c1c37883fd075e1d1c33188248f43022c5828a61161657ec42f90dd23062c34abd92b316120bbc04595fb10c6216ca5f96a509a60bf48ca885f0a7a05c407b859f0f9a013692781530666201c3d0884f009a01ca959c48f2bf6218c8ca885b10c220bc2c1853d25662b8c17a924f028a4af49c18b02a5671654383909b0cc647ac31786371606020c2a092b522de2c1c1c492b2aaf743749d78af2a307022c8c1924d15e5460e921957a8ed3460c3b4573b9822482c5e2573992ee2f1ab9bcbf324162eeab99c5810df64db2b98c495091e2fa24bac7270ee225d2b97c47d18055ca630390e2aa970d24aa557158de258d2787cf0f047e3d22b4ec08b12362c32af5c2ed2e6548863789686a3c304ec0b5c04102d544ae1c589c684071f941014765a2565a14847874681170cbc17691e10eca022c9108a6d14de470442d942ca44347840458765067a488459c863704ea0da496a880ca44305c429c859f068257acb4e889b0f86155c2ae92210e35211e37d8846a9d31dcc41151e18eca022c17691e1067a53a48e088a7102209d41b454e987862cd43b986f51046597c59894e916454786b94972f0e4e14e419e82fd100209f48f09714ae5316a419e97312e525cbe8df8a6cae5314e484a957b0fb6437442d885f0b660f548f556c9892a16ca88ad11523811d961768764ac37165cb974975897e25d49194f3591365b2445247659236022c29c859f0eca3cd459b833d14d605c4af5969d11361f0c2ab855d253e488688d8757079a4fea79ad61b0eca022c79a97292dc2488279ac97705320bf429c8a6f067a05c4b4088631e69586e3b2891b2c362cdcb9b817124162bf2b9bd4051531586e3b28321184557e627f924f0a9e57e279ac5b32bf611cc23e8b25165a1014b0d47ef90121fb23b2c7711e621c9c8a18f2301160f0c8ac97370c5e0cf479a87650dbe1b64334866f0fde0e9c79d83d31ac6085c08f8ef5048637aab9bc7711e623d1410c973584823bd2b99d08727e34fc48e052f589ee4bd48bb53efa7de203ab98caff237e2bf2b4ec2f702e214e42cf95eb0682424c44d87c32532155438d911b2d3a1f6ab97c673213556de25395b6ae5b00a44495729ae4e2bc2b78c4c50ee224a4323812f07561b82b64d14922da5bc2611c9771601246e2c8877d098e171a045cc2301161644863832f14c5022e6118591218e022c17e82672e52246a5e8c7072215246e17e8b1b2d9250b2133c35903db471428892c481170bdc29e817118461644863833d011607b40ca832309fe2f440a281512cb22f2c378910a83db2bd49058b1a8117308c2c890c7067a03dc3b98727238a1bd479a85110ece099c12e82631cee3c3c77e805103da022c89082f70a7a2bd448d8b15034242540a484feae57191c3c25725832a053c27f572386562bb2611cc232e460cbc535572398465c8c17e97252d925c54a168195166d5c96611972305fa49341ac833d1e2a5c94b94c1952e295c9613a8b34ae47308c8445121832a309e19197149847308cb918c2722424886b938a22a2430d6417d912098475c8c6138c232e4a217c86e9221210e25dc537522186b248841728f28a4435c941ac885f21ba1cb429a833d100248842a35723984e) (ReplayFast.packedGroup 6 0x584494c4c9fa276494c431885b2d4a2f1a5e7c67923da1dba5e3c3350cea19b439389b1136642348f6869f0edd06f604580a7024e06f44d689ab178625d417793af27e230320dec08b009a049c17781bc907b0ca45e14127814e01340458127089f113c25c883c911f0bd4934483d82e206543d092df0f86437442947a18a7a06540458c0722760bbc42f886321ba4654b14469d980e51cc5c4444f97de0bbc2274127809a029c04581270972547c8ba94d90e0e0e4c0c6c00d003a0592093c1710b2e2fbc4cd89972276494ca39885f066a2e0c86e87072df656b484d866d0cea47b4b7140a78116029c2c8891b218e049c5508aa9153e122c31b818d15561a7455184b121be5aca34ec5390c6e122c1fe83af0cfa42b441e93931072198c38f885b249106362c890c7153e246c554863709161c9c3b991c50dea171c2888aa509621d9ca008aa30cf21bc41fe83af0e8e198c41e4127814e01340458127031a1a745fe947517ed1a76045804d014e246c2c890c7024e06341ee869d0c6e1e84414d2d528591e862458c0b07164b6479b84b118091a7629e8171105230221eecbf328ea2fb20c6c04d014e049c0b88591218e246c045853f07ba06345fe8bfb24162ef43b4869d17091da629e82f5029e4454927418d87ba029c29f804d024e16448638769031a1a76383959d2136181c8d6418d8116246c0b8853d21be12c40268591218e06345c3968905ea053c927869d111d06362cf808b123605c429e90df0a7e01342c88473075e1e8431b818d25662e3a0c6c53d02e206323d0c53d02e2167c5c682f5029e493c85787c30de2213ca8a82a5193d1da686f84b10a7e049c29e817112361644045859f2e761da4959920f178d1da6602920b177d063617a814f249e063434ec06723050f76053853f009a049c0b88591218e022c5f9826585de1964a1641278a7a05c42c890c7032a022c2cf87270ee647140f686f50b8e32dc288833509621d9c94c86790fb21f6c3ee87e1216e465441d812717d22fd41d78820824f14f490191cf17fe0544a2d40a7809a022c0538aa70a6a4904026808b014e2a9c29a8aa10b1616bc431929110c242dc42f90dd032a167c1328aa509a648ec540812702f24aec0da884f066a031434e924d153e2aa4244945b07164c445e783af0c6e05141ee86f105ca2a8c03382d50d46568c8ed826e8d3b2a9404196f115520494b2b80a1154619945434127814e022c0268aa70a6a049c5504265809a022c0538aa70a6a2a842c585af10c6216c430882f0fa2217c86e85950ed2099454f924d15522f3c31b82e505d21c5454086f121364ba43318145292e56aa132c5950b160654041854104ca2aa42478179036a0314092965701421a74551426581061dc4ad98647098a56bc36f82fb04ca08923b4c535024f162c2d7885f21ba4ebc54840a7809a022c0b8853d024e1da405387a117f2301c414c2ef21751e8629e804d011644ec431919525be40d460540a7809a049c3b481710116029a3b4c53d02e2065404587a107861da45fc8c0f0b16482c5e1882917160bd40a7924f0f8a1f4495348298e5a16540b887072b5e426c3c2967b0daa20a4033807d27da13f40a29703031120a68d6812d025e20a49cc80c102c613f23b4c53d02e2022ca3992b5032a05c489d885f21ba06d4062859509b21c1c8d08707032a05c489d885f21ba06d40628863232a21843e887a10b2a14f404596f922e21da40a284fd07124c7495e8067031e0b94974531d9822455c5e252bd891244ec430882f0b0a022c092812d014212cc854973922ae30123d0c53d02e2022c3d08bf9181e2fbc905808317864af42ca87072b5e426c3c286d526391e8629e8171011651cc3d092b5a06a2e3a3d0c19502e244ec42f90dd036a03142ca84d90e0e1e848d0c72d2b5e426c3c28c810daa2e46096812b00fa213683a80c08f4306540b8913b10be43740da80c510c6465443087d10a7a022cb9b9171071f051487e41278a7a05c4026819501160e3c09387a117f2301c0a8838b28b62214422884d014243743cd81b52b2606223d0c2ef011614f43d081712276218c42d947f2382493460447a1832a05c489d885f21ba06d40628863232a21843e89253234245c2093c53d032a022c09389ad13561e845c582f5029e493c27f879b066a229c20091c118191e86177808b024e1e84ad78771181a18dc29e8b91249e45663cd88a723d52e460458bf9091618dc38385952136198c0a284fd071247ac44e882f035e10723d0c08b024e2fe43d082ef178614f40ca834309fd1e8638385950a7a06540a2917709fa14441c492b525321f6c42d929122b2303431b848b07ba061438d412782e2022c89d925328e6218c19a885b024e256c4af84012d4a2e323b4c489232a4a4442d8595028a44fc0c2933727f11006393877117221da2093d35f032a05c489d885f21ba06d40628863232a21843e89253066a1654393853d011656bc38387710e9e56b43d08707232a16541e187270a7a0514200917709fa58b40c7913f0a220e0c9cc806713621dbc093869909914d7e0ca81712276217c86e81b5018a218c8ca88610fa251cc929853d011645c49af834316e54d7e20081bca2e305c43d0c18900ce45c2200c2e50b2a051497441bda4a644ec431913f068606f21c7c171009a))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc19f9680837306ec0dc85070ab6157422e91df08bd0df61fe847b019a162c0568195036a53643ec87dd105e1edc9fb40a586fa1f9c3f588170f161e8c1c680a500e556de07b91ff17de12646064ea79d9e0acc75352bf8cfa3c7a924c17128e5425619c81a10a6a425494c924921ba042c95f55b38b0a21f2ad5c5850b5d568e0a28185266d564e19a81b890df4bbc42f886eab03028c17d53bb80f64eeaabdc0832ba955763b995c696ab0cf45aa54bb83ae52ea9d9c353276545c62959170a8b714d4b1545518a5a516a1ffc55107fd19661778658a2cf14ec8b3511d85de44729b2c48126c942ee29890baa54711d495152d988f24b629d1d3a30ed9552e2038660aa2319f4b33537582f2424a437c0cd090a21bc2d9854f0a9614040dc93752c6553a6ac08316a9b30334b8281f8a97f1a8c9f35497a6a2525a44cc497276921be24285b125de217a414c485019a14cc43783af10be20a441b8898a7cf0d649f3549790be16c28ccd19920f551d602081fea8d3081c1125453a32e0622a1fd4cb2ca61d3a1cfd44f073e07fa8dec3870706112a73fd1bd031d36e66dc81051cfd50663969510a7e3137c26e8292a7af145423543dd8d46468204fc229013d06f60de83dd17e106f624a81bca7ab0be4afe53b38ef251a2882c53702e20d2440991050a9e424a9cdd37f02514e0e9eb88b88c17182c22252ef906e437406681bb0372141c977535f82e206ea9a9c2ef05d22a0279ac5351e694c761208f8aa61744140b885352bd25b7a97cc4ad2ddd4ba631187108c8312b4b07463b8c8218ea96ac03d27910f2e396909b0daa1d2a0ced7270796067231dc63b0bdd4b06176833d06d14af617b91bea56b2e9c2418bb0a54f102404f526989b6514a924c17105ee57ba920c273021d48ce24d85b2a423599c42f520f890a2faa8ffd1ff146e126c5f852038daa598a8ffc497092a29028eec673096e11128dcc4dd0e1546b60fb9606a343039c880c4a71003101423647d7a1024f7454045498df64f721e5c2ed0a6a05e43eb419d8a6a5b44176833d10021b8c0bc859f033a16bc83f85b30a9e15242a387db10b6207c38d83cb0be6184c880419d85da0cf40bc885f10c643748fa885b275e151c0dd82e3033a1c6a8c1c1712ab945c62c084e8a2b3137c26e8296a2ab1014b6e8470a22b168c90850b9874213da856c4052b9942ae24b806d258121de21d842f08d103c607680f08c7318e41c6881710ed3cde13b965c979f47ac5e3c0a328312dde13b95dc92eb09dc36144a1880a12849ef488f86b23aea429c6fb2d8920a63ee90dd1076217c5bb8458904b12142c185ad10be437441b87868f7b17bc85e91b88f0f0ff406693b28ed312cca1f46bd82421b8234ec3b7277913b631d83f2889f165c8ee43dd892a5cba1c8c585215654da140d1ff09d906f62418bea836f1beca004177a17241fa0bad0351605049e2479612814f36649a9408b8cfa2c1a026c08b009a029c2cb812702ea2a040bb891b218e5bb45548a9f29de2a9431b923b0df647fa0bbc127011605d454080a7009a2a9c29a85850b5e218443190b710b648ec55281bd155205dc31b81b6837b022c09381751502013455385350b0a16bc43090b724762a9447488ed014e25d492041b7ad6e1c6a0bbc8e911da0e4c54f4175814e165c045804d024e05d455284d30a5e05dc55581b7218e2a7c1a481790b3e5024a16881f0fc20ebc45d8aa32de61d620dbc08b024e05dc0268175154a14bc9208aa682ef029ca74804d0116049c0ba8aa50b1214bc26980a7032a167c55385af10be43740bb8a9f02f2213c1d683af2b6e2a8a0bbc4b902f2214a0bac127014e013404596ed154e05d4555828122ae2a420bac40f0e0e4c2cb8b8aa90c6e1c9c29c88e711d623a44768597154e16142d7885f10ca4374445849502ea0cd49d78a912136198c3368675179e1af20bac5390b0a16bc431929110b621843e8885f21ba13840ca81b7037245540bb817507b60f5c38a8389005217e427e8391028a2054a9b80870f0d049e09380a7097a437c41187730b2e431c48d804d032a022c1ee81bd0b12054434e8c110c6e456496f41bd9816302431b8828824f1da4093804d032a022c22781bd180e303c2c481510d3b0d24269853d02e2167c97c41bd824e029c2cb804d037a1a72227c769009a029c045844e837b1cb44b686f1213606f43a547a182a213b23b4c127009a14f4053859701161e84412888f17160bd40a796350f7a1da4378872d181a19cc3a7488f8a7a05c4a3992b4904b05c44128bef171645d417a814f2e292096a398b8312b6257c1c947a1824e05c4053808b0502209434ec127009a022caa5925285031c1c2cb95af213606f63398784824f05c4026808b037a049c34e87a105022e2a3d0c171111d049e0de8127009a029c2cb808b0f42301c177879706864b7c9308bc30f361bc445395ad213649348e08bc68f43022c0268127037a44ec431885b232a1e84b5292df18111e86026913b10c242dc2c281bd0e4e14f405384bf0ee21e8491981512735327e1948bc4837b049c0268171011606f417782fb1e621dc464f8b8b0ed2303264fd13b28e6218c89f8b8c837b022c02680a7024e1c9c2cb81950e0e06f4ad795ad21361dc43368675193e26b44d58c0d23da0bbc8e0889b21ba) (q (ReplayFast.packedGroup 6 0x504623d941083730d040dc577f905a107abbec67d0a0a1d52ae0c0e303951416ae08505116506e633e81f9019a06e20c5c18b06d15dee0d391c706b6149484b81ceaef303ccae4517f807645fc0b357778a264b9abbad365103e155ca0757738aae207abb8c1950f9f1f3c90a4e89875e3a22bb7c84f108a5b12bb6c0ad1b6925ee4bd944ea71b14ec036938ca26714b41c58475075e44caa18c4df2861104e05b8412a133165c84c56298dce58a26c8c7291b2253929bec03526f945a68b491d2aed712e422452a387164a8a27fc1a109fd5da629b9368aecf12cc98957658036007c0d69268947b1c1c2ca90fd09fa201ca058a3d05a553ce0ed94f285e314c41785763a24e3a2a932c6f524ca2282bb0c53926c94b0e2ca87272585442601f91088bef15f439390be871b06146ad4071809200a42fb83d1071a0404038557f847e55fa6d2c02f1b495d7e2c98b42aaff092477f4133826655fabaec23d049a3b8abacd759163d5d6e3f290d093e327c405780b113c927c64f880ab14c95d6605789f4aeaf08f47845755817e5d5412382331bb15d5605f8eff047a376aba9c4e7005e225e09986e3054e225ab41c4e7005e1b8c15388928317062cb41568183165a021edc3db1ee9062e0b9818aaea303a44465053865e2c9219cc1730cb10bc619c81a105e136a66d483d320a507e63f088bb0fba20ec066867d03f15d3e2a184a928ca4f7aba6c2f706755cf6b9e8550968701145a1574b867a0bac3cb574980da12040865747a5fa149ab39d673288149fe3bf927eae8b14d42ac854b290133466798cf105b23342ba1c33d06862f12a0ed41d10d94d669ac845689d70544275574183c20132b9fc1d52de54846908913aae7b211441b91ceae7705c40ca834121255ce607180d72a0622b409253a3834e15f29a5c30f26951e862c487a08abf157c9d15411815a1e1c3d994109ae707646b947998b2a1e62b9bc34d26895cbe0198085002202eab93c58f0946111ab8bc58902a206c2b8ac7810b8d5c2609d8312ae0b07648e453378b1602b4b554183a66e05140c381890e26060ab81c5950af95bee86e9406a2ab165c8aa56f991c216c23e7c7870f9d5bae03696ea85e30bc40aa84fea2a305c417b9150ade7038cae4568da32a5a32b53c52107e151e62bc856909720e5c05b8446a2d7065494c9479249d3f1615f916a9d17069c399835b06313a261a081712d4d352e6a58e8a9b6336c483583d320b1352e6a583d31d1135ee7e283d31af55bc61ae80f30ede15dc2bd84710a46074ab77d3f10af95b9e074825b2a0d4a3e94785aeadc71bec17a921eadbf439432a80c3045d5b7638385950f022f44450959d0e921d2c0b1860708661cac1d391e30ced5b5e113822503f6081405356d181f20622b64c1f703ea0c72b38c76304d9599e030826aa91f376c07c8d569ff73fdc7fd86a91ff101c640e87a500e13b46b73857c9d4f06940e54a55817e165c83a4a3d80160a5a518cea7056a59c2159c2b31ee128961528f788ea319bca47468d8e4e1644a5d874d0ea21c04954868c94170d3c16e49f593ea282c5188a2514aa599c51e82f5029e05a40518ed09463599c51e8a3114aa5ade1a59462979f163cb6b4a55979e27d417781732cce28f43c08a55112a282a5e7c9f505de14f4b338a3d1416053c512878114aa25b489d86f110c6216c5e756b3acc60c6ab54c7812cd15a261a8837694635a24518569d8f064d3ab44c32914154c7e98f85eeacf71bc4a5d567789462002b39d5cd10bd4c060b99300a87747b495b5347a8761dba305c4bb0ce61df42c8874d0e924d1c2bb860aaccf0cbc505564b8b1a22b4b2551a7839a469c0e95663869608ba796cf1306e608cc12482471e063cb46858ddc9ee758b427e9177088215049cc44138c020ea21c6c41307a20e32764cbef09023002158cf7305620acc1508ec89ee7598c15182b51ee5598e75282a51d55597607e8ddaacaf3c8c73b80fb1bd558d637286eb05a558ce2bd81d2a75b0d7435180f32a414bb617592eca3b3130c2a185c09eeb14ec8ec47958346072a3c3c83721ba06543c3445f8962117a0adc13309ce1b8c0ad87950df93b2e9d684d09d5b3b2c75682a31ee93b2e15882a11d9558ae1dc83f4ac530b0c83856258d621adc8365619827206b2b09c5810b06161458f561192220d0c4834c998a6a326288fc195223e54daa86c5852a6e1f4443085b0a0fb065429a858520f94dde0eb90c691c32384087512786b6069c9bb909f0a4a54321aac35505b916ae29a86370b56449c38a437986a20de2b07d0190e26408ab05d60b20321abc808560b8d661ac482f56078dce0a42a6cc049004a03e403948178bea43443f3c38d102e1f9a779d4d91de557f61ad81a70e661694b05446788ce50ea1edc5030a0e0f6aafdd619045d425e0d38733212d060e29d850703060f6aaf8c70724fd1e662a08798a04f19741174f799ef23dcc15490269ef30a6c1508f78abdf57548a595b0abab14d42d955cd906e45240fc55c78a7a0bdc38b54d98482093c1268e2e9de73bcc12482531bdd3bce7b482471bf93a3e7798e8f09ce3baaa5dc7270b221dcc3a553f78b0612442d851df827205923c5c06905f507e69ac81f888bf0394a5d81d70aca15a423585230395117634b91a08377217c8a495b110c6) (ReplayFast.packedGroup 6 0x139482b4e97865224ba4e6c59b0e4a5df2265c9cd226a003c00d8e970996271c05c9578899744d44e68e9711ae24bc0cd88f727060bf4479859b001e006c20783fd0b1602b423d80bb09965ebc9d989e113a61c94269947b2e2d132e46b88f7001e005404284cb137a01b469e49d1801e006c20780bb11ae24bc479801503be03d44e8894e9d2f4e0c4e6913511ee0bf4bd789e12f76253c1a281d511ee24bc007801f2eee059c4e9815106a23a5abbbd77726d95eee89a89cd05fa4e0c47b97af13c2520c49757af925e16941aa82dd0e4e253c19a976505de16543cb89d2ac234b7c4e25135865244d2a78d2df12995206bd18952a8230d54bd153b38a824db62ca8383001e007cbd784f6a26b4e0c17e8383001e0e1c2f4801f0036005446e91350afe160c2c094111242573c46191dd0efe247404295f100da0a540b2890d1b27364c1518d50a26b23749c188f326da230c24292b910be43749dc890710fa44d29b6c8dd07064db4494891ca6db4db449c94f110be437417e93b30af64e7c96589072c224a629b6c47d26d950462c1958d12414ffe3928345290144d61aa8938939b4e0ca2489cd27061e0c479859b27f612ec89a88dd11be23c447788bf0336162c64681d907fa240c37a872511ea134c1c593fea26b4fec0078015010a12ec00d80bb139a4e0c3c194111ab6076448388c5128e5e6474cd7ab1299356e0078015010a0e0c00f801b0dea059c74c891d2b9e230c1c5806d1ab53a6674c89f5226a26ea74cc38302a23a646df838b015a234aa08c949136e23540ec9660939b4e0c2d082fd11e606ccbdd81db27f612ecbd589cd0b225d924e6c71f0e4e2734bde89cf125627d44dd806d28215ef6490948313955eee9c187830dea59a49c154518a220d4ca2849cd939a23c2bdccfb104823d6a7aacfab04823d52bdbc7852f295ed613c8368af670bb41b457b1890a120c46c538386424e0a491c33712455ebebd4916ea25744ac4e957ad8cfa41aa9fec17327f95eae1c1800f003e554cace97a98e0e05926d7c08500da36babd3c0cd11b55e961c188a120aa0e2c49557a38e4e5d92bc4c1d7104512ee1c1800f070e006c25d4215842a09c2bb6c1d72dd95746aa994cb2b39527e2d481e0a90b1bc499c44bb8b1e12ec05c8446a7ff4ffc99b540787062284ab48e4ea7f70e0c1c29484a62314ac98853cd86a20dd29dcc1a12c614e7623e88d2a7070ca448a4f7990be589a159cf7905660ab47bc536da70649f296cd3b9280d4b2e0d0819b120d2746066976c939f0ff40d0859b0b0e574442887d9273a236a4e6c3fd0342166c47a88bf120657443ec93cc937324e44ec89e325b22702428c17110a126860368d4c9313563cabc4965a93e3d124a5c17327f5248e0d0896891e7248c47989cd131123ce479894b139e27444b287330b22459a479c8f30a7a26e44d082f712ca248c19e97a30a11273e4b288f3137226844e787c32596252c8c197a312454b2e4b2859125ee4b2c4c449cf92ca16444dc89a12292273c4a592f72b62262297bc72d22cd273e86e88f3137226840b88341280e248a4e6c9b9064626824b2c9cf11e6248c0b988f31372268417b838328fe51cc44a89cd12ca05142ca92f6a59726e44d08323124549a625d816ca2cf169c0d392689373459c4b289b90b2216544e7892302ee27324dcc8f31372459cbd289cf12ca0e0c007801f124605942c2978926da4b2c4e657a58e5a0e0c00785e9003e175c3c0874b02ca554c385516793721cb447982ef22ce2734bd297a70de25ea44e785a124d2248c0d3920912955ea6bd297a70de2459c4e6944511e55e968b389cd11e605cc17785912f495e9e8b389cd11e605cc17789b923221e04bd2c9cf28fe248a8b3c8f302e60bbc1c185950e0e13f4491959d028a22544e749b9937256944e849b9af4e273c479853d02e60bbc2c887812f4a259400f85e9052e2624007859d068a248cbd185091296076437a94a5139a059c4dc91670de2028c16857a793125e9c4e8887d0b0a248abd3d7a512ca26241aa82dd0e4e1dd44a5833523ae06844b489ccaf4b26241938922af470e0c0a281512aa62732ac8c07f025d238647085ac8d0f15a4ac846858e5a5e8a2e6c6850b9a1a1a9b9c2f526e55e8e903874caf4316548b7579f8b1e17029c6c17127195e7609080beaf3716442e0575787f619e4b065271aeae3792699c0fb1a6511661d7838b07fa0f649388458af33066c29d838b015a0544442579782e60bbca93919710d9452e3928757229621b2bcac67d1e955e4e2cb9114af2305cca395673890619f4b394803868a200c93e555d83ae5572b4fc1d72de507b61ad81ecad1b1e041bd52818c6e4a02a88c27903154fee9fd927caa0b05cca884f75867e05cc7ba95050f85587e19e81792c3d5a0640682ed2d01587eaf694052d3d5446036853b05d65a340c7522d8ee6587a19dc279067e5444916418b85de05cc19f833b03155e3e96f89f48ecb1c9c3b2578d87ee0fcc1cb8da6af174dfc136535b875e11fc33e935aa78303cc9e043db80da18dc24c91c11146229486487cb07b55e260a785892dc55e1e3be91b0af0b597c72a54b58af2111232cc65910c5200e40194b4af07219c16f52dd82e647ac96e84d68d271ddc349426582e20992bc0c179285e0b8a0dcc4870371))) (q (ReplayFast.packedGroup 6 0xafc16084fc938b059427e4951929223c61a6963682db25440d3939f02d9238e2f4801f0e5a0a4c18b416d92a2252447988e308e6121423b97b102da2352471c95111e22714007801f003600545ed95cf0a6a16cc43191950b520e0c1c384db05de4c04ad384e7014640cc471903097b7254447889c52276218c8ca978f2276218c8ca8861105e161437885a9070e136cad3961111eb003c00d80bb11e60ff4056841f0cc61d243bf84cd24f60dc41778e4091e327144a885a911e6003c1c384db003e006c45f8485129223d4a2088612b4e20bc47880bb02ce237499b80ad09ce3b6c6ea49c592a225244e2944512da24aa4e2c951070e136cad388dd0b0a14d447988f107fa11dcb138861138a075445f88dd105e1614a5c82e520765854a5749c5869a3a64a5c49c382a24c324a8c4cb11ca4ecc4a6c98b2596132c4c5907f10c64654472853526010f264628535099623cc1c183850792260c47282f7129a254403389c30b5e218c4e2898b0a820fd431792d2938b0f2426588e50a6a270c2d78863232a4b7c48849c38b0a24424a8c91105ee14d41c185850eb64a3c431814502a2216c8ca898b223615045ed96ca929b26144c188e512a211f49da886310b614d4b4389110b0a11f447293b510c242dc29a894d07a613ac4c58863232a0e0c37889c309fa051498049c38b0a11f49da8861216e14d41e984eb0b2a262a4a8c47d19724ed24a6c47d276a218c8ca885b25220bdc29a911b030e5b2c0a8898b0b2a060a1e4c3c91293165497b494786ae469a1e4c3c90a6a23cc7a5894713b2272cb138863232a24e496f8902928f3d2c4798535001e007c00d8015128e252449095cf2c4e1526431885b0a9206ec46e4949865e251e29a899f122a26a4b138863232a4b7c476494189ce3b8249fc85f0b5922a684088a92601116e29291a688a7097c74543c98e66459c1c384db2b4e16541e48921138a1d6c431919525be23c21e4c4530ee21ccc8b3859506b6069c29a88f308ee589c4318865232a222c1e493470cf2116c49f92df122a5ad449b493f93525ad44ea445b91da5ad447f43c991e614d4b138863232a217c41b84770e66459c2ca85a9018a54bc1e4867922f6144429291c708b623be4dd891d25be23ba22dc383070a079c08d811907e1114e39991670afe0d6c0d3853511e64de43b585250cf2074c06285af10be20dc229838709b6569c399835b0ed619e40d393790a4a074c06291670afe14d48e385af10be20dc22d886310b616a41c1899f05da1c6c31794472911116e47989c30792116c1d789b6918b254446284cb128223cc4a7893f08e611dc0b68948927f24fc3bf89450ee2254c4a795d5120e237c19681ba927f237c007801f120e24fc4a393b3129a059c0a88edd1d4213140ef493f91be253c48391b310c6465442d885f0a6a166c49f81e1196e4b7249fd6b72ed224fa4a8c90711e623144a78951090614d42c285ad10c6465495088df0c6e251c9d994f0a543237c47988c5129e254424185350b0a32e42d64e9985ca0dca462c907118a0cbc4a248c59d322314950895109c2241c265894111e6003c2f2801f0bbe1e045058167213a26e635289b8a543163c90084ba918b252448388f3099625049509387128e4fecacc88c5015a003c00d80bb09c2179400f85df1416237c0b386a528f54e1e9c3973ca54319e4a3b89530cfa4a844a893fb128d51de3bd95c2a54311d41d7867907fa162433e89510f064a849c3c15111bd4a86a3b9387254155e60ed85c891a711ec23a88d2a90726141c58986969716841c384db0b222d2aa40d57f1e3927364e68ee086770bac19d547b82a23742a08c15122d5473e29b814f22d53de629991cf106e3de29c1c34110dd4dae36486c71cb603ec808535983ce5722965c15112214ac633e9358a4bb054476e513582a219f47704f4b870e136cad34d5b8176356a76dcdcd11c71dfc266485186a2518a272c1db0de9132e9c188f30996139442889370906238c42f95d491c743748a489cf12720d549d7890690a323cc17e938309ca14d42c28851090616b442f886321ba45248ca89cf1db63d2c96f88e29e9713949c1858511e60bf429a8851090616b442f9149139e3b6c431885b2766165474b8edfad4a270276dd5a51205238e4ec835511c53a5e2d29410939f1c949b5485189964e0c272885112a20d544f194a111fd214629a94352b55139674b84cb09ca24dc9c182fd001e007c47f97ab0f0236bc4ea816713c60544a41895106a20d1476b44e591e64e0c27284cb10a217942ef89cf0d4a5eac4ec87810cfa57d47a581d91299273e9c182fd1b5d2146bd588f489cb132c9c188f309ca21424e6c5bf1db513960cd800f09c2007c0b384cb27060bf447985e50bbe1e046d786a509ca26e42a1909d2e0a23c4bde8948937359b44dc815112064ac4bd649b99dbe3b8431b867d1381139617e8daf001e138400f816709ca0ff423c89cd139e26e44814daf8b22168464697a2939f16442d082fd0a865664b82976529021c7c39389cf1205214600784e1003e059c27285a105fa23742c887811b5e248489a85432b325c1446192cb120e5d9438f8850a26b0e0cb36891d21ae49726d7c8dd001e005484e966d123a435c23f905f097a36bc46144e58706161c2c489210f024274b3690d71dbe) (q (ReplayFast.packedGroup 6 0x12ec0dc816d11e617dc1978658919b02acacb48bb8b221f3e0ee85c68cb31df491e92691242247423a86591186131cbd2465988ea0ebc5a5819302f257ca2fbc16d0bee19644bb853512725c64ad545f78372493425dc1b90bee282c45d84bb02da23cc02688cd135a24543e788d0919b06e42fb8a0b117605b40d984bb009a005400d80f511e623340668359067a39c2466c16d11ae5c6c46145f7917612ec0b681b311e6179400d85df002a1a942fb83610f0a013407a88cd1cee5e54bd348cd93be278c46c97b1270517de46689e3117617dc4ef48cd8bca177c35288bb097623cc46697b7136923360b681b9097622ec462834b06e60cc403448c5899624ba45dc4bb037223cc2f285df1696064c46286a511762334471891512721e04bca48e3837205b4479800f003e5eac0b388e3136a23b44d4867d02a23a7a471d7ab0b221e048c886f12f2a240c4ec82ef241123362c889b30f02464437a86f1295d22ee0b688f3067a151c17690dd0fc2202c45d88cd13c6587c47f48cd86c20134a8097b511b5231625d8267037121be28892b6897706e40b6886f097619645a58193067a151c17687db21ba216c40588c5126e5ed48e088c32b322472462c32f097721bc25d81b902da06cc47985e50bbe26cc4d688c5136a1a9433e88cd0b7e238c4cd959903b9238e1e1847f0c6e59b482e48cd936623344cd966d29f9233648a800f00364274acc899f017623440568e68918b24545a581931366166c3b98179118a2344acc97ab11da266c4d494ef075e134c8c792de918b503c1be899f213a5d844cd486f897605b43eac1b3293d17de4bb816c897705b42fb897702da17dc25d81b9141624e44818171069651cc1ba82f912fd043e055810e8bef12ec2f285df0372282c352872d02da21bc2fb89e10b22076c49c874b2f56240c46d86f10faa2762437c9df0b22076c3a597ab11fe24dc46c86f10faa27522fbc1b911e619f40b6834b0692413a25dc36f06e21e042f285df0372282c352816d11e612ec4f089df0cfa23dc1a482ef205d12ee2f285df0372282c352816d11e612ec4bb8902897714d4505817109764ecc2fb95ab10c6216c4bb8edf13c517deb36859b21ae24dc49c891d0cfa0ebc1e48d27103d12ee25d84cb92ee24e225dc5352b56218c8ca897725be27620dcc4cb0bee06e425d816d132625dc3c0898c8bef12ec3ba81b9897605b40d984cb130606e402685f70b4216e447289112eca1c7cb9d88c48bef260c2fb898c8373132c4c184bb02da23cc46681b9131a121419e886e837323344c181b9118b1dcc4c941b983721df44c844bb8996238c4c684bb130605b448888c508e62394450974b1315231626588e3131a12ec0b688f502da12ec0d981dd118923d64c181b3001e007c47288f5098e49944c5816724b923d64c895992bd62612471c4cb0976260c0b685f7ae36244225dc16d099623cc2fb898d0976233448887cf819a12140bc907c8977132c2fb898d097605b4479891111ca06543e7898508fa46cc42f886321ba46548e7929912ae0cd4a3147cf870624a22fbc4bb289212ec9fd816d0366132c479801b002a03d44c288cd019a003c00a88e5010a268225dc16d099623cc4c884bb028a1f3c4c2853908fe238c2fb88cd272223922fbc1db0bed238e26587cf130a14e425d814502da263447189108f9f132c48884bb028a05b426588f3032a23d484e9599130e233423d87ce91eb05b425d81450996263429a88e3ab56217c43190dd232a45ac47244bb899605b447984bb131a14d448895ab10c6465442f9149106e43744c895a511c6264c958898491c7239448893b32822262a2fbc5f7132123160b681b3099623cc00d801501ea23340668e768977132c25d89108bef2614b3694bc8977006c00f816d036606b426583832aa6262c2d0899111e60e1c26d85df0b2236bc2fb88e5226a264a0b6c4cb11e6003c2f2801f0bbe23140b688f5131a24444a085912f56262c0b3894d0976260c0ec94a511c626e44c848e38b22529400788e500365a7448d8d5b130d12ee4a684cb11ea2394488816d131a5eac4c58151001e007c0b388c507063a8476c81d711c612ec91e948291c723d426588f3118a05b44c689411326239448897ab131605442c482f7243e1bc44a6800f003e059c1c185e50bbe2644352867d11c5253626588f511ca24440b6898d2f56262c0a8800f003e059c47988c51282264c2f285df0efa2644352867d1d3e075c4e684871199250648888e5191a260c17b97ab131659ec93048f582da250441c816d128223dc4628949125e274c0a882ef034e4bdc2bf838709b6569c4e3853d11e64c0493087c50de220bc9cf88d708f623d24a0c8c5034e2d2a471d06f1282416241cc9ad0cb30cbc49743c9907222d49ad416d918a0f2426588f302da238c472898508fa25340b98879119a4e7c97389110ad2144c32c91b2929b132c471894d11c923be0b9884e91c723bc1a681a728c6238a477c95111e605b40ea8d23129216a41a68371197223bc90984ce9a4712149ce48ef8a6a166c2d9885f10c6465447783af0e5a003c00a81d5010a44641b8801f02ce0d340d3801b0bbe0c6405c8e991a46484c8674d238706095c9a2816f0422213c69183d31a493a66aad8ef299730d340d388e2996f45bc16584f697b7) (ReplayFast.packedGroup 6 0x136c11d445183ea137426d86550c1217ba11dc65524a100e626c85150a165ca41d1803907ed08c60e381e0840708c465d820304760afc66c82c519b6172c1188cbb040608ec1628cdb0596199c675423b99aa192c641849f040608c465d85750ae613641d58ce104760ae416382170432336418d8ceb188e339430b8d2509ce0f4c1948bca8477114466a8cdb06ce127c26c83ab19c208ec6418ceb0d06139c552423b990608c465d849f007a080c66a81f10ae6136c26c84df0ac6193466d823b058233ac34187a719c2139c3d7874b0efe1c4c5618ce504ee08441d2978b13e91ebe1188cbb040608ec16087ad8ae6158c3a747a7893e335426c83ab0c951a0e66d8ceb046232ec0c28c470436199e3898ce48477193411d8cd919b60b5c66e464d89b2028a24fccd5048e316a101c4df09ba15cc2ba849f0406193462d45cb8422172a11dc23b1929193666a8231197649b4325c24919cd185e26c85150a160fd41fb8435276d172e16c8cce8407137426f829519b208c465d8203188e083c10b8ccf05b2336a101c4dd09be0a5466c82311976080c66785cb041a08c465d8cdb02d6320c2e6c1af030a29720b5c4d909be05aa2e5c23119760a6c1068cda8407009466a810509ba137c14a8cd905b2336c1188cbb0b964b1c6728615009633841e9807304061e722e5c231043232ea24fc29306350e9630d83a4893b0f4c40b44518e7e33b220bcaef02a22ec21d2c4dd09b617f4a0f423b86de33b211bc04901fe01ca118c24119a9035626c84df006a059a069c57109b2158c9e383a481a300cc26d84df011a5bd2044c4d909be059a037c4d909be5c1a027cc85030a312a001c50b2c5d000636b86d10d9608dc00180011c5e406c8058e83010e03f42288ef30436363410880491bda3e6a000c0030dae00041298e2a8003000c36882370002094c6db400180061b2c353800104a638c2000c06f0002381c12a8e0d047608446f7400188a20cd41288417011203f4043841708a2034406980010092014c02780d5046221fc44187a7108602cc24f849d2b565bec42f4231882e192c34185cd0b9608c424e884110ba199a24ec49f0a661272118c59f10421eec3f088b926ad035665f821b1891022632587ad0f62217440486830b96199a037c4510c9601ba001c6cb0da21b5c11b86a7046209541238249000501be30b95450fde1a0a001c3351cb2398c7048dbb0206114402886171de6086c6a0954d0fd61fb43d187af1012035406885cd0d06000c044864d00de05c48494dedaa8a1fac3d780d084631b2c368823704da0844118423784b608d611a8237049208cc70d4237848e08d611a8253047e383211ace2f047a3eba118c2310486092c11a8f58846308dc6fe82311c3508de11b82451bd92ff68298bfc9d3311942344c19892e126c60c4e978a5a47ea60bcc170926123c5234c17948a126c60b44658b461454232857c9cef22ec0f14a259d6a36040c28fbc856728941594a3194620aac15482ad1d550c36186958a9ce304ec0b34dd3abb238a26e4c1a7282d043e13b810e911f1ccc4474dc186b6425a50fc1d5143d205e01488169b5f14f4b044da58a7642aa4e1c52b1385356e29e93009a4f282c74b4d258bf25d4a691c587226513ae29884ea997314fcb254b778efe57c25a5c583262104ce15381328f4314c43d04a538bf236924ead59b01e9173e04e96ac8a0f4a6c07a43ff8a0e173a1c0c38107fd274e0b996228faf5a1c3eb49d18b2a57fa4e6c59d2565272e2c89694937b14f4b6c42818a5e0a024ddc0072c9d26e623c95e4873f164c1cf49ad89262dda4d0c4931e6d264e29b95f8932305e4b2d498b8b52576a4c3c59723b9261603b920492ff1634b4b49578b0a4b622a7c279224a0da42a7880f22da526a4a8c03327d5253601f83ab0882545ca0549418b2642e247ad38b204523ce2d3857d0a32073246dc47714a50a7e6e48dd3053e371a46cca65064e2a52469cf4311a61ab43588f4091a73c743548f1a919b038c13848c58082541c0b2475da38e14948bd4659869a039484545f78ee2524225dc6a32de106e61ae86a301e6157cb78875d268d055e29092fa815316240548157036105b629784d30b360ebcbb740f58cb217dc25d81b902da06cc479801b002a231407a88d3032a563c4c488f514161dfc46689d1138d233646688d912ee236a47ac9ad133e234429a882491a7234c48a94191241234e462800f0036103c05e89150efe230c06680af1b792316469891514162312469d58d11a6271c4cf8a0b12ee272a469c3831252234a471c1511b8a09046e048d391a611dc23a89bc91a706cc469877f2e81234e058958f032a563446988e30b2a516c4a088f513a644ac442815111ed23d6058858b07fa589c430882f11ea107a4a0c0b1137a26ec54388f5849238d2471c0b10b160ff439691910e9a1bc4331841f105e218419888e3137a14d4b1348e38a724c24b1389d32c2e25ca469c195135a266c29a9303110226a4ad7957d12bd19662fb84bb11e616443be9269247a563c32c9201098e24544cf899b016211d4a03465982da06cc0dc84bb247a49a4396877d0b2223cc00d801501ea1964490919111a61d34bd586f10cc6565232cd58f24d21df4466865911b303346de46598efa16448c897ab117e1bc4a5589f48bef)))) (q (q (ReplayFast.packedGroup 6 0x348c5344905920a0f8c0c395a514de07544bb8a5a920b061c20c8a6511ba1dfc46584c50966298c53389051ef21d2477986790db22d9466c4905af3a02443e6d3c3045d1a760488ede88331dfca0c84bf0ce6439436e9083089d0e06048822e830f061c30e81d5206219ccad29097030e18740ea903120fa1bc4ad2866302e614dc0fa877f0b06413c1c0897712722ccc3e685ad10be218443190dd105e46549d78b010e5a46442b28419165a12cc34e90b5272a2c6c944852127961e44b904419a75e2c041fe841909ce52a4a2147cd891211dc58d869d16590e0656c84d3120a160c29b85990dee0bbc43686f30f9a217c4308863109e20bc42d919523d64b746ad861315a60e04273869d083211dc56b504f8b06061c30e81d5206241f437895a50ce61dfc2ca9053232258ec8278a3d028a440c567887d15bd440e4bb9185160141f681895a50ce618740c381d520fa425e56a8977164941f62c1941ca063187429b877f0e921bc446584730966048407a8ef311c61b643178b6519b21cac3a6857f20f933663bf87490c1a07d484b4b658bc6414c38080a3289e0dd4004966291c71dfc3a4860d11c62d943808b79ab0244aa5b2c77f0e92183486848e38efe414c86848cb8efe1d2436e86e120ba097c325812904363bca325c77f233a196c0fa958f012217bcb5f822f2886414cac0461d87c61dfc1bb837b0c3a0244b31872b11961d3230ec77f06f63bcc10c82170db2097c09243e38efe0ddc1bd86730cd2342cb318097013a04ac26280a305f21654827873d2269061e89986690cde07d43bf88e3221e58ec00d809707c6061c095836b2336414c051418787c60b942c2853708e616b443191950c3a019c0c3814f00d1187689986c9098a0f8c471963b012e443c334866f0ce61dfc092836b2bf60dacb1d801b21ca07d40519463040e165494a913487c744cc3bf837506f609541f186d307db048c11243e3a266238c3bf837504ba58ec00b801101364e7c0bf80970036002488790e50cd256942d4812926261b7c10d83e30c3a414c372816705aa40c21f1c21b0cd207d41f1864b0c7a4a241e090530a8a2d921f1c21b0c760fb41f184dd16cb315c29348e3a26619cc337866911c6131436486d3096603d42e78b790a6e161423985ad10c6465442d8861216e217c3bf92752062028c86e85370b320dd419a9663060a53dc004801702ce0b4437887a119b22d92818d58106ea598c68580092986519a5bcc72d03ea1dfc2ca90532b5e17bc89a9663230e2d06103903091c71dfc471859512f24642471c77f24ea44cc334867316f246cc8b596630012005c0b3910329860cc45a288e31681440eb31809702560dac182858522060b428b5c72d0efe0dd48c7958091c702c447142c98e5a0b2415d916aa3671dfc89986690cde19cc0fa958f1a1602448ed91872886445c08a919b2b0246b639682890e0258d4377519b8bde40cc13886210dbd2de63bf8b792219463ea3382c7057245ae903874a9beb389c1208df4a2d30dd4a268ef2a26b002404d880900064bd2899c77f12f21d2283ec5ad20fa218a895c25d06e9440e378941ca1a307d481950b9a0661b62855c53d2e49425e31e85eea0fb216c38c506fa0de3e941208f52a0df08e41198f5ea0bb1b7430d86e0a0b3048435e861b0db9414e2ca87290dfe1d2a785c3851e1603d2827c809002e00242ca886908061504a0540478242048c2628046a0671a5c07a8ca0a0631b7c08d8270a05f19a43bf86c504e2046408a80e701be03d4010863b008f597c0235025801a00740b391ac9fbf06540b891692e2d3ef600c95769c3f533412382331c3d3ebe31e92949d6f3ebc75b8eb89f5f58f475bc2ab05363ada7b8c12904be1b727a5c23d1c6917367d28d771d5e383415a85cc99af335c11e8fa51f4635dc75782a30b99335e7128e231c5634e46e28e29053a06141e88a8298c33174630823d19ad3176119824718b93d0e00b800b01813cde26c97029e1712cc23542459fbe3dc4122902487f303a41fc4ee181c65bf276fc03301813b76abf8f0a9db71e044114ed98b2a25ee963897b22dd3b3e9858a5c9d6b02bc5734eab828206b274fc673017d386e00581412205382600b800b0171339e6738e269bdf00d40b24dc9849633ca6ddc08303bd367e0ea96189abb1834a154d1d85220a3c2f18017045d33b6034822699d7042c07f8db899cf392c1228df499cb1a7c38793e690df21bc8e1495782e214dc4ab4ce1834e0c6266eccbf11691fae29a93dc8f271cb4053479185121bba002c96d05de47ac0a384d7009200143c987910fd6336e09990d105c11f1e0a887c723a533661778d1d25b933562029292999f14d4a5c854d23e132fe8ca89d3028a356a65dc1691ce20b3a64ad075222d119e28b8466990756748cd910a98b70d6c6e44c499e3235740828de2988f29ac2478a6c937b1744aba48978b2e1122441c28b0ddd21fe2c895ba90bb165c223473193ea4d9c5b2472f8e5e1cc48ad943890871254ad191be908307cc0fa826a9043001c9bd481782b2053c552480980124d023f7c15516111fb617a81550df63b3a300c6010bfe45ba3d8c85f0eb51ebe0a789bc8f4f18246cf4683804e225a333c1c70236078a326c73f05a5192e31e823a8b970f9c992449f84aa089211dc1f509ba) (q (ReplayFast.packedGroup 6 0x381670083db18661df40ec96889c030bbc55a43db9a3e30d42c883db1c0227d21edcd1f186a2ad41ed8c150a865c14a888bf69c03117c9bb8c2b182a44fc1e44d1f956a347c6468a0b16ce2f4c6cad67b2c7d347e39387730b222fdc3d78b671a3e069c2d3835b26f2119c84f47af867a05e455a8b1f032a53dc3d783232dc91f561b087d5212a01344fa4d1f97a60c8c58f4d1da2820bac8914cd98b225c5266bc5cf061931768788cb6973f154c9c949cf83b64a5a282c9cf07fa14125bcc58f22292dc60fa81f71b292d96aa98b41886a228240bc5a705260a3c9f886ed27451fbe40b87ef14c12af61e0934902592adeb0985ae8d9b0d5c3664a9581c2101453f46cd8d2e5482325c64b048251c2325cf6d048e3802052cf550472192a023c77f014a011c366803d155e0be41bd8121023a2a52557d4c3289e1d2254ac6e10dbe49b417c8d1f28c52a4e17c926c94ff001c00880c08c2b012c30a94e6947b08e46bb48e3a1ea54ea3a8cf430525198628785110c5917366e28d39030a38922a2d60f1fe51056396831a808f1dfc0238130827f04fc0bf43c1870e3c2a0f5c729052d04de714823d1f5104c64828f4b1f69029636682190efe04dc366821b008e0f0420a94cb057e01043a486730d8a191c10890f10832238c0b380170262445c70f8545014a08f47118e0705b23892052cfab1aee3e5c7d48e0d1f62012c1e8802503d617e4052954c8a8b08cc1238e0f1c0a0b64708441587821dfc366875103e246740238415007a0454ac7863d04224a548a180c1012615143a486c504d915160f892952d7e1c0433490330cc110561e0877f026e1b3402380f70422241411a86732bee4edc36284190cd2086c0f884151c3e18f4b5f44159c6a08f47d58d771f2e3ea4757804b082a43fa1e0c77f026e1b343a881db03aa086c0f8919d008e07fca1592c70c7a191c003800b001e010411a817f2512414c2a283c11c3e24147a585cc87831374094950f0dca335c62e852701ce0f02482c233048e3882471c1f1233a3ebc8eb475184320dea366c0470d7b1dfc2b0464b9eaa08cc7b2461d8c3a18a611c82411dfd187677282331dc51586b10902d04663dba20cc385070e11a407a4187830e106411982491eb110667b4823f1e9d061e120824f2bc504de09b877f02420dec08b86cd008e084c13641378da608d4023c77f030e1d240238419026e3bcc3fc834b0d09106630e877f030e1062023c61d030e1dfc02384198d7a1b644718ef2808f011c09bc77f030e18743a484192f3a416432586dc808f1dfc30e862f026e061c3a486f103b6011c20c8ef304363dc426284b301460f8c1778ac1156e2af46918aae87c70f8c71282491c850f8e12982471fe1061e1f187510cd218a402381f50efe076c1ba8d0b2cc6002400b8905026e059c12e8255030e572c2b086d304364e6a482c77f0ea2510a465c2892b011d4617c875090f70a1c3f947518c5207d43bf9581026e0d2c5a091868c530e141c380f509664e5209bc5950efe21ec27f813706d6096c12e83e31dbe049209bc13710f61dfc0fa83770c5258ec00d8b408c53414c2ca81f50e921d34381872b204e434400d95fb0db218842f744ff8122443c272d0270e9904de43d82e50efe1654ad2905309ca1364023841903ea1d4438391d721a21d248d7856d0af6409c1f18a3d273e004400d836b028a04dc94a95fb0c5214a427f88b1ac862d441a28b7089ff13fc54c8afd0a122d4227fc32914d613fc56d487b8efe07d487284e5008e0dd41bd825b04ba095478581870ea2475c94a863d0ac30fb436f4187830e127e192833115f9061e5cf8aec808f1dfc0238595093e1d240c388cb0ac21b648ce80a306f604847798b650e1515860238595030e1dfc5bc41878efe127c3a480470aca07d40c386dd20ba196c12f8f0b2d7d061e0c3877f008e165424f87490e021584090834b22d115869e181878b52011c2ca849f07d61dfc3a487010ea21bc448281870832434436e8473098a16142d68861216e0ca454a8a971d2e2a4a24fc0470b2a15942b18561120a061c2d484190efe19bc1f1874503aa127c887963b0022002400b809702fe059c53f9463014622c41688545052e21ec29385dd2ece0f0253fcd1d03fe0ac4374c32914fd127e02385950efe0b260519442808f127c20c877f0e9a0b24048910f008e0302164c49f0dd23364023c77f28860d2c3a683e30e9607d40078b41001e002c3bf9443069608a4334866f083207d438095af05920b1c819804723361b7c12b902e99b31dfc3749443093e1d2c3a68f790efe519a5a0c66f0efe56048299289206618f45a046e98efe127c3a683e303aa1d2c0fa90e52c76004400480170036026c0bf800319b2131425986d302461ba41038223044a3de616394c299b343943bf874d2c76026c00183e303aa004400b817f012e006c004874b03ea4e6c98980830f921ba6334866f25125afc1e084dd03fe315c374449f83ea1cb4394902700363364944863d19b20f8c0fa872d204e1ca433790d100364a24395877f0dbe048c7bc836b093d3de610395fa99b31cb4813809100361cac394877f0e92336436c825d21a21c0c8b44cd999b23bca76fc21d0db124160c384190efe2994482872b0cd2196c46586d9098a12cc3178a6314ce1d243a686f10b2a) (ReplayFast.packedGroup 6 0x30ec6218371081e01fc6208b2f1cfe2ebe1988bae9cff103c03f8b6915820d2465f942c9887103c03f877b05922f7261dc40f00fe1dec5058bdc8ef730ec3bd96a88fab02ac6f5477b98761f540ec877b0c162b0cafa8b6a8ef730ec3bd87d50c16310a61dc40f00fe2b043bd8c410faa30fc93f86f129451dee3ea8e7f191a1dec61d81db213a3b7c3bd945123613b7e4fa8ac3184201b4a4294ba987742742c785c50b8e208c9a78529094627d45618b6b184230ec0b89365277139fe3ea840f00fe4a3461f4e43962a18dc72147d5865239fa398c7310fa939fe7968a691cfe496458a8edf2d4a2ccc44d8c8d21ba3d3e9d78ad89cff29a479681db03b227d473f8b330ef642747a5d36716293cb6207807f1e170ca45974edf962a18dc67b4e9786a20dca73fca692bea2b62721ca6915b22c549c68b269863200c53447d59582076453c407f83f201fc61887d49c0314d47004e21a86a48ca3eaca691c862b643ea95a51c41390e72183551c4329a45998e2116620bf4ab6927d064222e4584916d20f627d493e88b50ffe216c0b982ef19ee5a94171862f162a080404180a304491f563ea8b089c433884721c3211611388653485371c0a0d5459982fd2ada0bbc79a87170de249fa702cad9280a56945994daf8b0a526a68fc5670aee111a68ec25f0251333e1a28337181530d6a508323181530c6194807e97670c8c55240d981b20c9c5d94a898b0a16bc42f90dd22924ebca8440d9a9420c9c544409f816a10240d580d9013d113e19f8f350a6a5a1a209c6730b2e12fc2278413088930ae23880f4968b12dcb45432d865a2d125e3c4832b992d9e071942312f302d4937492b844a558c1114867a2820cfc16f871f10cd23c62919344912b44ec431885b0a6e23c23fac2ef2c0519660ea95428193075432c407f83f2165c0648895174e14dc03f892b124e2c2457d82eb12f22ccc9468b3116ce5a1c37895ad0fe92d9e8df8b15114a45b4aea9233090627d497c8b2692f32d9c5988275067e0bac29b8c2a80ff2e9c03f832f178125ae14c81ba80ff0cbc14c897900fe165c4d289a918160e5c62d828912da1bc43fad09b19ca42321cbc9a7134605cc89d8863232a216c42f91f50a6e16a40f08b5d261e36bc026814d13ea031c002407f82e644ec431919510be45248fa8537220a01fc17592ed067e4504908818f05c6051c16f87210fea553203fc72d229220dc2cb85a9134a26a46048b5d034e0d5c8d385130a32148c0be817b2b4e445405383fb17fe25ac95880c517da4d641cb807f255d25e62cb867312f2426a5d3ca69065e2a9244ac0c9112a2bac1958b0896cf19cc2cb833f21361bc479a95c6912b032444a913b10c64654bb4832f171122565348aa5065a2a22064c1f90192225457d89d7152d23c64b682ef281a47aa44ac1f901921cb45058895034e0d3418b827d11e22c7c599817322760bbc4ecc85f10c647d442d9195014624fe17082012c0523c61a6872d034e0c5c14396c903f2165c97b85a907d6506449f88f103aa27d44eb8b312466218c42d919523d6135c317806701465b5a4ebc5a912cf0fac4b3496b8cfa54aa49fc34d0e5a069c18b82872d92165c97b85a907d650645348ac30b0a24fc0ea875b13ea21ac432849b0f72222c05180ab04ee043c08880c500ce4d14b6b85190c5e4454914493f839e23cc0628405157619f424195cd127d22562d480c907d6282c396896b163e275c4ec8b3316da05cc92982ef066a028c44a496b8b520fac5b389671829225689d8863232a216c44a87170e36063c0a286f10c5e019c16882872dad259e89d886310b625b417791eb0de22f1a064c0c915f62a5cbc88b7a8193165c2d4872d2832282c6198c31034e0d3418b827d27e244541f59581186a07544fa8d1d01922cc45758b27093648cc17781730cfa217c4318ccf23ea216c8ca8e7f05c247ac03382012c01032689d8863232a216c42f91f502e64da44b5896717624ad45d38d5b0cfa57340a680c900093476ac085a907d61cb42cb81a7062e4fc488a85a702d229a45618a8915761614174849b246619f48df94b91932217c55686f10c5e57343a78a31018a10f4a6180371da64d1261ac34d06e530ce58f8b332f222eca618c5a907d62d9c5e98c1592ee2b625e9d13b10be218c86e919528124da45a24b6792ee29e258fcac514162a5a55acac328322a5a3d7c53722820bac68e8173116a22e48ca916d031e042c2d941f98f5e30d40fc8c31163e2ad4ad98bd2956b2c7c60a8b67156a0bbc0518f2c985734741b4854d27dd2d9e68f87af186a07e4618834b12ee2d9c05181d524262ad44fa80bf163e30cc1778bf784ee02ac71247af98562d9c3d795a517ed3806919914d2f69347e60a8b1e98572c7c1aa8c15865e2fda5cfd3812cad0f6e177913c83f30f6c5b387af17ee07e4619923d182a1e0455a8d1f186a164402389f500da05c49058bd3290a46420fcc3db16ce1ebc5fb8781156a05c468f8c350b3a16440fc89f529e6076c8ec8c2b2386305433e847f075e14a41e4881f0aaa2e7a0fccab503f24d9c60a41f9956a0f6c5b387af17ee1e040b88d1f186a16442a196b12f362c7c6158473032a07e4a0743db956a347c61a853d1c020f6c619928b0efa48f44fa8c1500da38145fb93311eea18bc1d7946b1855))) (q (q (ReplayFast.packedGroup 6 0x16440b9853d181201ac2338c0b09622d749bb845f17da27345ff44b1a85a0c5442d91950cfa5a948f584d717fe5a4c5f644678b2214f4604877323b22fb43b286372d4a122c6958d291136417c47784b1075e2ffa035c59102e630240fc8467181618cc5ae937708be2fb40358bfe8c67302c60483150cf219f48d08bfe88cf12f43b987e085070364552819b0506162c31989f526ce124c5f6839d181649f467b8505116a18bc5ff919529d644e21cec54301b2103c2c885a1135226943b991c503ba1c9c8b0835d1d761494290876b0c8a119c0e093bb111a02041ce83f48c670a0c2c8889316ba4ddc0eb845f13722fb45ff8c0b0e3a1dcc33c886e85070bbc0b981f9157627d49b38bed213a1dcc6058ccf100649f4a518cf7116a18cc8ca87ff09ae0b7c17182830dfa5d6c4484abb83f216440b9889316ba4ddc0eb845f17da208c5ff877300d6302a449c5912bea4ebc60587db0ee6216c8ec96a517d90e5e06c8aa505de05cc6048c0700fe161489d848f12da524c8df90771932103c42f86f117122fb4033862f23ea0ca45e0889313ea079c0568397156e1e1455a4ab79d161d7412f9358872f03641cb8aa491271cb406c8c0700fe103c55282ef02e62ab40d388930f0a1d241ab91a72d3652547694893834e0d6c62d83d784fa0b84100892a80d7167429e863708fe0ebc1e4885b2522207c8e0871524b60f5c26a82f500d6224a556c0d92e822d72282c7250b3a14124dcc45f26ee2ffc4dc8bec8ff751f45ff47a38f461fea4ecd23523d51f8689685112f3d1c762cd82ef0c6e11fc8e083af11364ff441b871c86fb51e46cc43798a7a01b497f434f935a40ec062975681b303644ec81d9069e1e0c0518378869f0df406c89d9191a2ccc0ec834f03f22cc46b987810b222beca528b1513721f8459349d981b21e041be89d905922bea4ecc37d1c0920fe71a8dbd0206396a3dbc0ad0b160ff43c3977e86fb0df406c8781059117263ee87b702190df62e4837c8fc307641a880f329ad172606c878103b259a21bec0d90f020d3c0fc89d706522a5c5a7837d247a011c5e589f5091a01b43f080ad155a2f5a1bec329152e2d3c0b880d90b221e041a781f906fa2f5ca7989d913e90df65ef85910f020df44fa81db0b9247245e585290c6e3d143b289cd17c11f864fa80cd280620fc88687e12b252ab62578e5b2e5e36b24eccb4f17be05c41be849326ce0bbc5eb8bcb0952028c81c49d7832a066c5a740d993ae03643968a69165e14dc1a78aad034e0d3418b827d02e60bbc4ec8ab6955b275c06c8a0b1666305459749d793ae2dac4eb8047287a03624ebc0d905fa275c58f8ac1069e07e42c58ac3091e2ab4b9f89f51b5e21844358865105e1ee444582770cca26b481d810f2b6a19e41fd80c52c1a2aea556c9d715820d3c0fc848f01b20bf458f858b292e29e24ebcaad13ae2dae051873093af2dac89d8863232a036455681a7069e4e7c05f8b952ed2275c5d84b9583f227d4248913b10ca222c43587b910c220bc2c58277135a40ec087951d0cf20fec0628b7bac1a13325b5c0d9155a0d3c0fc8c3f2e7e27d405680bf04ee0bbc0518e24955b0364556804728792ab6556853701b2282c17e8ac517a630ca562d13b10c6216c29b91eb21020bbc31786f128d92ab661f8b6902e2065406c8a0b18820d3c0fc93510692226c4168315212619e433e8c39155a27d4056849327b21aa48f54aad81ce59e460f848b016219949ec4a898aee15e418b49678aca1dee2bb874a81b31dec06c8afb152e44ec431919512ce5da45bd496781b21dec57d8967152d249605894de81b31dec49280d915d62a246188b3295130d5476a8ad881b3569406c4925869e07e43bd8aad1512011c4fa892527ed2a26556877b07d62b1454488518efe2142562caad069e07e43bc804706aa27d40ef80ad156b02fc6f54aad8ef60fac1a781f9155a2cc43c7892590be43748a4892506aa3d3a556c77b07d60d3c0fc8aad15861e3c42f91492b4a49f45624aad93ae1dea3eac3510cb11dee7858bdc8e630d44909434f8ef61cc45d7834f0b1e35cc39687811db6336456c874d13ea10ec3ea477b869e1cc4b4e9259175e163c0d9872d0f023b6c66c874d13ea11cc251843b1bd602ac7218b308e632ebca0c8baf069e1e0484e81db13ea07643bd840f00fe1cc45568a691e962cc2398c73116d52ab63c081db13ea163c396874b0de242745568ab52d323082556c7810b1e1cb43a68663213a076c4fa8b95163e2ab49a886370932221c4ba4b958f02076c4fa909d18764d9c1988b9498771e04b5b4baf869e182c3bd8a97069e163c5ef8baf24b22f2c29e86370f023b6c66c89f508e6128c0368bd71e8a496c3b2929107922f825d7c77b152e0d3c0ed89f50f0242749b38bca869f103c03f877b17ba50643bd840f00fe2f7461d834f235214641a681a7187e46ac62085970e5a445418c8c390cfa0d340d381cf2de6097c4fa82771e3d0d3e207807f165e2ebc3bd840f00fe2f7461d834f1882028c73f434f869e58da61dc40f00fe1dec5ee9419187607544fa8c4306e21dec207807f17ba30fc5608b2f05de1cb42cb81a7015609dc6798e252b4e44542148c39090e3fb2621c77b081e01fc5ee8c3b069a069c62185970e5a46447a89461062d310e1a694629877) (ReplayFast.packedGroup 6 0x538caa34a45948a29262488c1891b7236c5274a45948a123c5244a45949e125452250838c0e4e6283ec6550ac141765078b1900da29b274ac0831252191c74a505997f2301c1c58bee8ed70d7434a876aa09f075c071835d29ad022e0458b0ea07340e419b833f160140e65798345161d306e9958c1b091630b2818c48b149921c6b0e80e70d2e21c42b2850f24cd40be56a8ad307162b626f4cadd0c6e2b4a6f0c6090ac136fe6df8de109ce37a2816d59d0866437a5a6c04d16993ee6ab38b589f633824b834fafa1361d3c81381869f2f05948ef96389ef3101c872966315113dd6019933501713dc660f853f0b1a228437a83d7098e04847a74f6d80664ea27b4c4a7080a5c3c88a4f5989322e0a7aacb8507162e0a7a8c32f015602c451c4f4f9de6534cb8590ea9e970d249ba450588f21412796c67d0e3925fe65c897f1a85149e93e83391169118e23185269e17144ca87951485d30ba4a7c4edf807e111276dc17b0346469a766c2ed0e352ffe20284a701c22ffa75dd6190af939fe08a812104da084436d4c43934633942cb908d2136515c62196be850b0af414296be9c8713e48784e05897e19cc36d4d9589661b32191c1a7064536463898fb88647251c1ab816f10be45248fa8322978f19f45e34d4d85da38026a2c77d095e22ea699c33f2a011b0623f86c08793216c1e446c18c6e1b02695d05527a6396a694c2ed27d1221e2df83f08a0f14fc1c180f50a0e5e8439f840a8d8319f43608887106e45249ad4ccf82e65a0265cd37d197125fe29f858d2a0602ec404897e994311ecbb84c9986925e020adc02f02b5323620c9522903302d440c4c438e6e5b3a561c5d1299d1b3607986cc92a304549f5478788f61e1a437c38515850c76399831c8f231dcc43747358e6a1e42089c11312a113ae2c484ea9613036458449ad935a5b5a620c53d25b9060e29c8182915314f445448c5858a2312211c9ad0845029eb8f80a68bef1c9c2fb468d8ee21a320adc5f902b523be29e88ee987f36443a44c3b83ea5b9a61cc5a322a905560aa96e2986b3514a4780ff1a6530ce6d383f6986342f465096d2984f06a46cc937f040a09c2610c0fb1a99307e96395d0982b0d743974c0b887a56725d7d2fd175d302607181f32e71180630086489283058c4a04bff92f204a240cc4bf103110060d3873306b65b244a4840097b30ff45ec4be182c645da561c5d70bd22b0a5efc77125852f761c2838718551cbe3978eba956f079c55b454f867a153a5ecc475265124ee189893b06312f5e3da93e697a712bc079946526252f3624c91b69797128c20288f186ae03cc478846a97830e24b554baf834e0d5c5d74bb3a2fa1ed25d7d6c927892e7685e931e972b0e6c27d4b79890640425b6c04507e52dae2418b9c915b11ac07a4399873213ea1e0c59301c6027c1ab83c1268a42440be81f3004222b45b341f383e607d413444598a5a11d422c4b698a264d125a7c0f526fd275e4eb82ce963f289c1938a32958740cc1c3946f01e92b062ba81d2957710a405f4aad8c4a42fa54bc61b04d929e62cb917283130624083971693b31134224839526c1275e92282cc9373128c97949ad83e607c410f4947834e251a4d3c5970e4e3d443a6874b0cda515ca1d49a38e0256b24b5c58923a644bc275495786ba224ca8380f507f1224e1ae84bb01e614940e8486790ce45ea3b6c7270edd1dae3b6876b0a4a58ca433c35b0a4a4d1218ec35b034e0c7241ac51920e91fee0be95d28f6f11ec3db4439885210e42be47b58d4603d48ad47b197922f8c5e48bcd179211fc5ec445388a6422a36cc0e5220118d6072918887af12f4bcf439d8b3614f49d28481075e1f0c41b92e511dd0cb62858b7880ff0cbc03f42838db616fc36c407f81b22a9403f806b065a0a0c1ce969f13ea1df491e8bed00da537499c439d81b2302c5e0927d116a465491e928b17da4e944fa428381b2302c2ce8aa50a7a269c4d18b5d032a05c4afa8bc105de0d2489e942f285a1df491e828321261fbc0a38bed0c6a1554391872107fe207a196c7770d262ffc196835d24e6458c2b3857b0a2214948f191cd2362074c5f689f503f2031405693a50f6a5d22196d6a3178236545ae432385da219a03fc32f064601fc06c8aa5180e30d45e080d906ae069c5528c070b0a21b4431919509ae019cbb48b8910b647ac31782ef02e6217c8fa872d07ae0c5a191c07f250a01aa03fc0d900fe55941918a7916d20cb45b6896b0eb50c8e843912121ba1ec4560407f80d6493403f80d9073a2ecc54b407f864627d406c806b154a301c5ae807f0922490c4ab4323955a01ac06c81e1009a493419147e186b21dcc84f945723251d9606e80648c670364ab244b1844655cc112439d93ae309c191c323169d0e5e8fa978280d70cbc035428390b6537438c406b872e03646048aa505062f04396806b13ea4d9c5f684b103f20e74605863317fe272c31791eb1146222c4d046338b160ff433e89ad106a40ea258c0d918122a941cb8283178201ac4fa936717da49640ee87fb01b20e5c5528c0905062f0403589f526ce2fb484e8773181649640ee84b50a8626a44d284870cfa18cc0d38357096209dc31789d88c67036455282ef02d20bec5c487ef1d9912c6396831706320a1c114978d08cf020403d879280d7)) (q (ReplayFast.packedGroup 6 0xe2c5519179153d336e3788707138601aa428c32915210436428810c9957124493047f79cc2391c3898e6a8f1b1fdc3c68cda981307541a892e718124e7a086c35502191fd612b821e8ebb05cc3fa445388a61d7251ac329146904362d48ac50219309e23d9240983b0bb48d74c17811e46aa609c01b22452fde3b8917a978f10247bc402581f200923d7c33f0f5d2d9e197972295b322b4a924abf865e491244fc475113d2ac617792ac952b0bb49a949f9982630724ecc0f7182d252608b918e920310ec84348ffa12643c247dca95000d056e153815a91cb036456c48c58882420a437c5ed10dd22f6aaf8cb0800b00146ad43ff86fe0ffa420c841184d1cde4378b668c5746f44ec4467802e386a1bcc36d11890b6e24c837882f75c7c396942708ce26b2074c0f301ea03a20aec737282504360bd88fb159623fc1a885850a6a05744fc82db0eb6217c43591490f7249f454d81a70e5a0c6418b80ab045208ac1438289021a43fc17c92b2821b23ec47f80c504ae03a4086806705f258120aec8fb06a2075407196f302ba2a6c23993fe85b727e43158497090a2ac4a3e8abe82f722f46d7886b0f72126c16d89010a6a0ca413b929b153a05f40bd88e485b722f46d7886b0f72126c1a892a1212207cc16d934502fa23960d383510e5a0c5c1448319045608a417c946301ee09dc055811100ce23943c992b103f632aa472c72d001e0e0c8b38949017238a43a080d91ce2576216dc351117a36bc43587b910be126c95081f305f20dcc848914901ee169c1948277015623945e381d30a324b0c6f890e501222fdc7158e2705ae0b6c7118e07052e081c12c85d526e22dea6f8c26f0cf21d546f8871f0cc6295411a52c3a12243fc0fd95cb26c64ad6a69963b1de52f1e0c981a5037e126c07b832904ee02ac4729499028a572c9d081fb17ee389cba882db040a381a45fd70705a90576456815d01ad22f61a888bd0cb227ea45ec3510b0a0be432c88bf117a1d6c43e885f13d6069c3968319062e08a41158289178e43fc959c1fb2562081c138861b04414ac60fd82990bde5afc9ea803526c633b42fe8ef2978f03140798bc713e54a8e1a8908b25430314087529b8652238454e80c52e6d23862c280ab09362382933c52b0a6e29a25c8c1bd2572499c2d6445d8b4611749de84b32c3a039c28a85650aee2e42341d52709ae41fc3415293898a4a4cb7b4b6395be0cbc5b15297887e4422128c24b04a14a4e2629590a51f2d7c1978adaa4f70cbc56e5275a27e2aa2939c0f3141149be351960c988f311c53249819d824014273901c863b07dc0fa831d130130262b48513181149a60f383f8a4cf14cc54f52618b0602bc4704be9892e12445f4525f83665d025cac5411729074607286350a4607421ccc54107311c262c98708a4bb03143b54183893201b442d9291232a060a421c8430b55060e0c193f8a4b75a445c652519ab62a022afc35d0d4603cc2af46fb8df64dca44fc38b0b0e227a922c27504e6283a8e7c3592a6505b60b9816c8a5b14b48e75241819a4bbc3d980af248130866108d42a287138419781512285227e1d7889ea1ab14f40a782f50a11167e2cf817921aa4eba5aacb552a9d166e1d784810b3614f40b880cd2eea4cea7b0c6790e39022e0458b0c80bb0174861425184a23d82921d56f04dd2d76350952c933b12f4226491f933a0cbc48f4ad996ba0cbc56c5235945a0cbc50049fd942a0cbc4fe4ad396ae0cbc5695229946e0cbc50252198a724862908c2770156376a4a5c59d1295482e1778aa8a40b013453a5201830a355a8fdc27701563a4c7d88dda9e2b33fc625810718bd377e2e995129ab33c546ef81051ab147e629c9280a3e3166cb6d43f9aa0e0fe28f1c16915de29b43f68b30a3bb1b1c20c51cf8b0e4a8a8e6cd571e2e0f4c78d4d859c4e041c6c24d2f820604246974db7820e36da8e4c07f1611471e0b88537261d47161978b18a387236c52b51bf82c243f28dbc20f025146268c4848908ee2faa8d9c1c303c126ae0b48142925b26ac4964c1d983a309461b8475187946c60358b30a35f0bbc55351ab9c1206b260dd1ab2dbd304e6098c1aa35754a42be51a9806602e48a388092a3d26ae19789aa8f2b05ec3ca48ad870a0e1c456485583ea096c42a51478022451a230c4610b9d46861868270a33702448fc518f811a4dba3bdc5970ef621728c4cbef08ea30028c2d49d211a02fa8bdd2a9256d001e0038011017145ce2ca9584a2d7024408e91f8a1eb43d4aa65169807a38240b2839ea2c702449d0516185de2a2a455ca0f065e290202cc0591155456e2b494b4a2ab1d348a6c5672711450e3f78a80a27f0cbc53651398ad24f4289ac577112d44ce606832f166944be0f381ce985717a41c387b51855305e24c8c16a25b497c1484063880a018a895c5112d4d448e00789d50175448627380d8a207003c00d8989017502ce0f880b2a203169cba350ffa5fa074a868c0a305f20e7a0f5c31103d53db67b68226a16b26e4287840aa12f00f4022844aa12b145c2b987669a472c145818b071a462c22849d3b707ca2282615c385185508de1e982368fcf07d485e9026806317ec018804b07a21f9caa040b38c1a40ca012c025010e5364b4780b2a10f047c05f4c198d76238a527c6c9275508de01485f5046e) (ReplayFast.packedGroup 6 0x16bc432888b10c220bc07b85a904ee0d3c470481390260d2c01a80f7021a16a444a492b8e2a491c4ba4813806a204c2d4810d01ee077c17c837a902700d406c852b0b0a16bc409867b02a216a408680f703be0ca48fd8b529027036429580350eea16142d7885f229204344959035102524ae539927d14f923ae81a8a9c912b077caa1414ba6a22ee209ac14b026906260a887d90fb61f448ca818890272a747108aca8cf7218c8ca88610fa2217c86e819502a205c498a96d12e2d05de2cb935c806b03640bb80d90cf641fc4319195006a0ba429585851416204c96f8a8e8cf7036401a817b82ee043433d8a70806b0ba401a817b0b520434a1e417b808e00d601a817b01b121462eb8c2a82f704342d481df10a206544b483352a8500d617c82e902f60364475907f10be43740ca92bb112a0cd4505902501b241fc431885b10c242dc295858512061cb401a887b00ee01f43c948eb85f2043444a8a0b14f905ee0bd930701b100d61a5872d10f6409406c8035135a4f6c053417b85f20ba406c852b0b0a16bc431919525be0d2c06c852b0b0a40942d7886310b6218485b872d0532043453d88df006a029c37891710b561c541c48a770c5e020c6768ed3135a1fe40d48142806b409439691f3006a275c18b81fb1b3100d614482871ce20afcb838035043e089c1038ef329a619540bd9684814f0d2c16893d505aa0a2414381fb014e4dfc03b8205135a09c4134861b28292146086867b13cd0ba6ad282e8909f0bbc81442e9909e0364174867b15390ba606c9307109e0364086885105d22cea428c10d158a29ca427c0d9286e0364086884f0cf629f2427c0d90a5616148a947d786622872379c3271439074687781d0891307dc92b43f986a20fe21d9cf311e4e0b6477e43b18d5240321aad7111d4104361d883b3029e04341aa8a9520510ece1aa83b287631bcc0868355076212242d481e7152a0bec3b88f308de704341aa832f150244ec431919510b614dc92887d723d64b7c0a286f1109e2e22244c355065e0434540913b10c6465442d853712b6257c1d88a1d0b52079c37992510fae21e496f81450de22e0c5c48357172a0fe21e0cd631e4604146f5435586aa0f0429b913b10c646549b484888ebb0dc41134489878212241a681a70e5a0c5c086913b0f16217c8fa886304fa05cc8ca885b05de24fa374c2010eb912261e085372276218c8ca93690b0a04341d883c10a6e122489d8863232a1ba447588508dd344ec431919510f24b7c3748b9a91d716141e088e78a6e454a428c87925be2dd4374c0d90a821ba2244ca2b22a6286a200c56109fe519a1e0c10d07820cc43c5873115190f061e0834d034e1224086872d062e4fc41d885a70b521a9c6d7849b10c221ac85b87b9254610049a290910a260a4ca8785d5187e214491d80d90b2a5452428c6a70e5a0c64055827710a21d0cb4d90f91836109c71548518e9e165c54287f1817e5922244c3b1021a0cc44f4440189364a821e0c10d04f50ec620083b1021a2a54a1083c0880304341d8832f1502122489d886310b64654428925112da47ac96f81450de22e2420087f090a30ec4086832f06522dca427c32f0fe34b5c92d478d82460fba379c32f15022e3ca508b7289130f0429b83b1021a44ec431919509124da489d8863232a04342d4832f02e652845b989470a262a548e98b890dd3165419c4489865e4da45c7441d8b2e18d428a911488371bc48ea43c187620ece197810d06622a021d8c1d5021a0d44973851307624db460443b1ab020dca13dc3310dd1043613d841d021a16a44378357128e3b6cb8f851302fa0ec43c9867b076601fa1d8c5a904f604344a3817d0a260d5cb8f8edb034e057420e886f065e14d43ad885f0e5a1e4c18c831705120f041d88aa507671c1c2ca8be087630cbc0868aa10162008c3ad8861105e217c29a88eb11ce05bc20e859909a6213c1d88a9f250e2a8c54386630f190ec62c293cb071612245a583b10766052c20d86f30dee4efa3c6c32f021a2a84058841d10de1614943863b15460ff423b841b07123b4c34e8453806e3bca1e0c357034e1cb418b8289065e251c0b78edb02ba21bc9e083c12c362a8c03f82bd09a647bc0bd8a9e8783251c28983572e3e21bc4a083c124d109ee428841d0d4e04342c28599065e44ec42f886110c647d4417885b232a0ca433d807f0e0e16540b982ef09ae356c19c941d23d605140d785410f1a100c5dd87f1071231049d283d504f6154c516841b177a12fc67e441d865e04342c285a91be2069c1ab894702ba3b6cb8f816f0a4a05f470393e70e66316c745845303720964144822903ce03d45eb9349276207f43d3892b05ca0af47d79217284e310c2b2806b172251fc4308aa9105e1072703c5a9021a37c43c28e072276218c8ca95af25be01aa703c5a9021a0cbc6f88785128e05f428983572e3e3b6c0d3815d0b0a2aa447685350eb6218443190b710b61e4cad7806b1c0e1bc4b5f85ab0e2a13a454f862f07120204b154e079be20d5c0d3810d065e2aa42d4875b10c21cb418b82890f0a56bc035882f11da1d2c3a489670b2e2a844de841d0162079c8c28dea9be30cbc08688512276218c42d91950652356c96f814500d643f45e296a517752146086832f10a110761978aa1091e1994058841d150e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc20c95690f0202ac73044199e7216fc82b418993aa136c456841904be17b40c48945065e241a0c4c1110a9227540c4832f0bca24e20c4c9d50832136c456825f0bda003c00f89a90a5e059c0c445ed801e006c3c080b90261062645680c5122a23440ee88ed262a06540a8817103123a6a2f2c361065e3de48a888dc8a9303d42578fda89b70444007838709b6006c2a480d90bda29f406480b90ed2043446b85e52b4e26322f2c10d138e17942eb886f13be19dcb244769801e006c05c83870bca136c2eb892f11861da4a20885f229249f448895a710de19dc814476987060e1c239849110ba2482064c0f5001e179400f83850036175c00a8635008e03248f386772b0608d22f6c54901ea003c2f2801f0036175c00a85910f0207646b994b10b8e560c25186771e1d15262a488390b224bdc2f68915064224422f6c5491072164497b832f0652260a2f4c0e921411526088800f003e006c00a810d1272573c0868535122a152483f4111822217a42f685d70f6a003c00f85ed01d22f72088c8730ed224bc00f8015001e006cae795a5122a17b4483907f10d620444288111249a3de49604851920e24440d080f50bda1a8c4288419018a11cc8d195d490e7175c07a86930ee63cbca5d86f10ed2003c2f4801f0bda0e1400d8015126e573c48e940112421ed44dc4769ab4a0cbc07a800f070a26a43b4899f0b2e21cc81284a321861dcc79593ea90e70cbc29785ed10e51da619789a90a5e17b43b4877310e720e4086894502f24c3c06288508ed30cbc4d487691366162429780f510e63cbc41c848f021a16b44a2885f21ba416c9d78982a0b7473c07a4f2f8b225ac2439c9b30706177c2eb86492cca266a3b4c32f01ea0e0c1c383850ee226243b48873133e440c4689487133533861a68ce09e573cac2e340bd81ea1644207800f0bca006c2eb94f30cee02f43a69585204e08d2795c121022a22b26cdcd8d07a64012476c8ed065e23726b0c3cf1b350e366b084e7071a3caa6b0cd611e5d2346461832f11a140c61278f6ea053230c49b964912412636194898c92e70cc44b9502581ea0e0c1c397269d9f3b3c7da823f203d403614b82d09fb71a5c20c4f79922a230c13c89369ebb0454046936327420b4a785c43b2f3d22660b9945c815302a444c4efd8d4226e2449c86b10224b022afd3ad112616fc2af4ef181e6424478593449dbb08a45d74e1b9c363882767c23304923f6a763d1330cca2c82752cea51f2208fc7ae4ea58472093c7ed4b2197f20cbc5904e9f865e2c72499c9b1065e24ca73bc95b065e242a738c48709022fc2726c331064a0cac5794e47816a102444b4e43ac16408483586bb20c90ec61d8900920261aac80a43b187621ad4357901a87630ec48054e21a0b61acc35c90669c371ac435d90609c0f39dc3be81e29baf375c127824d1bcd375e6eb82531de137c60238e9e9b6708cc6e184e71c2936be123823d1b473abc2738fa89aa3165426c94d3030e32f405a873f0e7610bc75d8f7299fb52041198edc99bb400c75f84e7202d311e1b88c2b985609041278f1c98573b941248ef09847094c80f4c21847a3e9a60dcddb0482375a5f0cac504dd2eb68b480be974b3bcc88981868f1b1e341fa414b8582052a4e2cb4313892e6e30190d8972b5d748e84b918a6e14cc5314b7583b65a32403c775100d2a965378adf16020d0c552490d8a6a2bc4570890d15de242c52e872524fa0d14177928111722b941c9916d0f1e2b9a522ca3314892d3e5dc85ab17352ace2c29249159616ac559480390062bfa275c869159d0d0e1a2834315bd104685b87d12e2e10442754b1f832a4e9ca7b4ac994b629bc6239496958b039c5a74aa58a6a32fc3ed88632d9a4aea522cacd15da3b3c57849d993b22914523903114ad0a46b0391b505212a7676382a905560a6c752460b8c1614fcbc34a7d927200d44f049bb94fa00d44ff48e7a84e089c4dd94288cf704344738a010a9a0d1433d896913fd2a3e564810d14dd29f658f8a0c912b0bbc44a4a19943204345084a7785de2a62524cb3912ee2cd24ecca4913b230942468c3681ff5b0461080ff020a36f2539c72512d129661778a5c94670d2456643bb80f60eea50bc6d523b9239e5008a1111ce27924ebc2d502760b3a4bac86310b6297c29a948a92d333743ab495f946629644fb95f5142d25069178b3e927f15cc94a8625220124ae2c194b891d7160c8a548e18f061bd244aca9914e614d447548699daa200c56f481398462b3a403c72723ad1fce4bb8b388cf7200c4f2463185463f9a1dac2c5100d0d3e7ff8d9d020a3932174cdb31b46139c6a842c98906126c5044183aa2a1fcc434417b8a6e05c4a29890882970afc72184fa822303d4073885081970fec93740a98306218a01ac0350efe0b241744035ab4a204c06c852b0b0a16bc42f8861216e48ec0bd814b006a036429585850b5e21840bd8195216e48ecad288130152032c5d28825069e2eb2065c0d90a5616142d7945902f502a601a849b01b214ac2c285af10c21f440bd8195015219ec432888b10d61ee4431885b09a616642cb88950e5a02ac13b88e11256044406680cb0c6218dc03a879d076a05e440f489582f603642958585006a16bc43090b72476217cad2881326a238845c0417b902605ec06c434f8b0a) (q (ReplayFast.packedGroup 6 0x18ea486c00f28ad1ef600787bc8727003c1c9490b801e5bfa211c00f0845241e0078ab88caf003c32b4903801e4dc247bc00f296d23b60078d9881af003c06b48df801e509a46ec00f25511a66007869891b7003c94a48d7801e486a46ac00f23d9234600790bc911b003c44648c3801e42322f7c00f0bdd00860078020915b003c6044885939e028c5ba487384665782088d01302223fc2437c86f0482093c809486f9f1a09247b3486984663592428c23f1f59213e80982531c5920e611f8fa8900f08fc1248faa8ed328cc57846e584b604b2341c5230a264aba33dc5e30baa19dc3bf90528cb32d641978ad4837b06f45f78c0108fe30322f6d0912a1d17ae8ff95b7147d179667c92a51909177e7da8fd10d663f722ecce6b1caa139c6ea41c9a11623cc0e490848baf3d6c1268e1c8b933294127824d1ccd141e12b812484873dec67382431ff1105e28384170b9211ec2428c368b93470c283ca510a0e120c2438a4c8a0f2944525849b1859105e61e88db092230ba158cfad048e3862074d2eb01d1006620b82b10032256c47482f512260434a7a89428563105c1958e76831b069c20a4019882e17ac0fa81f10bb207dc73b892d030e0634158873f0e16136c006801916ca030226dc1f503e2534a20bc507082e07d40f881870ac207c40fb836d09b5141e0fa81f70626105c2838331121d141e192841689b71cfc159441796e22554194890a87b70f6c1c38b4909962ed46b98b7f06522bba1c3c3db09962ed457784db032a2a342838a2901560e1c2c6853f12f6105c5cc96b1213a2eac5d180bf0f6e093c7014417870e132c5da8aef09b62284239853f0b1a25ec0ca8a8d0a0e28a4055806d082e2eac20580bf1e9d105e06685c92c610e1e5778195151a141c51480ab070e2ee45d884170b120d2458f450795de136c2658bb5139e076cabc8bb1082e208c5cc853117460e2c0588884870f0e1cad28b8c89d7003c3278623252a17bc372874a89b70cbc5c684cb0f022ed2265c3db09962d244bb95a51771132e0868aee87b72e341c3c32f15dd0e162b394ec8707003c0fa92e283132b84571892315d503d61268f5681930ca43c08b7c817b03d4064833505de02f45d68d5d258e2434201814513260d4427540bd81ea02f406440f5808e02fc5bb8bac819305cc064910503122eb402380f48313032488282f903122b3c1a18a728313003c17c870701920bbc0b9803d03e2165432c80bf27d6001c8ba888d0a2619ec2938da515e903d62ca8bad1aba4b1c4bd890d138a100c28994a702722b3c0ea81cc8193003c01e81f1160203245788bad2a3621a2064c2ef02e61c1c17c8aa50366196405f8a1922ea369458d40bd85f202f41a88aa4817b0cd429a82f9007a1c1c064854122ea5e8405f91db2636020c05e836f025a11cc1f29655040203d44a08ab081eb0cd45398af681930cd49858351159e37a467b40bd9d9e003c7de89bd017a00d48eb8de1252902f64de94e51e860a6405e8a0b100e0a5cb838069001e1c9c2d28fbd05a20b34b5f8745007a193c84a884c817b003c4de80bf1f7a16a42b08609007a4a5406082f923ae48341bd961303aa2b2451282331b1e3fcc0c28ec4815305140548321161902a6a5186f1068a05cc177927d116a1ffc16f827d294e2bbc17c82d0803705cc1778682802b2bfc1928aee801f02f42ca800f002a0624693801b126e24bc49c80a9120e4bdc0648911118649f445c916d20f62372054c01b002a062449780bd0b2a349c265401b8036043405e838301ea051420186f1015225b446f40a9815202f41c180f5028a100c38386f12766006c2c2810d002a1654693800f12a62acc5a740f5817a4ecc00a801b0a6a1654693800f01ea56ac054886313c62704481885b2d4903d600d810d109e237a054c01b0a6a40d200dc0bd0b2a005469381890706278400d894f01521c1c9b688f7080614a40a283da815306244b9401b817a16540c492f71319005605e801500360cbc4a2810d2f5620e200dc00f126e24541c280bc802b02f400a801b2f56497a00dc32f11a2003c4d980bd0b2a4eccbd588ed133602a441c4015802a003c48a801b1ef203d21c2d3b32f5623b448e92bd107103d61c380bd01ea168c3938f370326007e1769124802b003c00a801f09b63de44ea838489b7007c48a801522a223b200fc0150366006c46881dd003e0e164bb8838803f003c19789b3017a03d42ef85d70a0e304c43f899f0c92266c05686371bc9006e0d9804d13aa078200ac9b5065e24e2007c38501ea4ef4007801b131202ec05e80f5070e007c1c285d7002a136cac193952e3a07fc5d285498daa519a26dc00f0036262405d84db142e04c226dc00f0036262405d823489531dfc098441988762e520c4d7ab01790446389901c817b062419780bd09b604446498189017a136c08880d914fa00d44a793510f864b7c47b4189817a136c0888939120e25dc49740bd81ea0e0c007801f0036177c2eb80150a92062425184a90c9202f4ae78921123a435c1c58418817b179407a8189094615244ea88d1017a23522f2c54900d60cbc07a81890946304c25483830bca27244d989bf015a0e2c3c08e548bcb0cbc07a81890952128c2a485e5133626dc05ec7810179179619785d70bbe152407a8189095219242518c130706) (ReplayFast.packedGroup 6 0xcbc50c86130be20cfc1e380d70b520cbc3c284112b5e2cc2208c32f0be2035c309833f078e0a6453681bb20fd0f1e2f880d7099616a43098785065e0bcc29a831f1e6a44a457f871716621cb420d4159802a46c447381590c26167493a8173161a134c96f920b0f861e6c4b588ef114e0e241d691eb0c5e0f1c5f88543096a0fba0acc0152362239c06b86130be22fec0ac8b0d015a16244d7859124ea05442088bc514662d8496f920b02e61f0c3e2921f21761f1c8a4882f0de22fc42ad855d0eaa426c33c86630aa2107a208c59d03361c9420887c525bd056606b80150be22c345fd91b107b60564b6394c08be3184c07b927505ee17c419f8ccf157e0da22f8c32f2b6222d48ca80a91ab51546239847b2146300a26ad4950e0656720c1cac504d9035e00a88ab002a239c06b81d724ea14f40c1832f05ee2ce456e859d06825964af681712bd20f6c44d87c3253e460c88d85f3028a009c5e891b109a650b464c881f079a18520c1cc110b22075c5b09275161a57d45e2872d030626bc5194183a4ea05c4586853d07b65b1c9a6814f2e4a42bc8d883350de214fc0c140d791ce164400a90c7009a154426a8b6118222c345f8872308be14e460183af0f0e01345b0845f180602844d88591218e14fcbb690df0e0e540c5fd84732b3a035c2c58389118a0cd4854909b105a4ccc5e244d585321644863832f126224d459c8add1632117c5368b2b075e1edc26985550aa613548d8976d21be1c1c5e884732b3a320c0b19393281617c4340867f2136215c57f88910dfa528a3dbc32f1632117c59583af0a725a7c4a58afe8e4701342c890c716c230445f8845f0a72300c1d787230f0f46c426987868f671eec45c87588f0f5a7c5e2894b15511c8e2c890c70a7e5db462e8f4e8aa30054473804d07b61544390c331161915461978b3915ba29b4b4f8802830311d41c5858709a614b4854882d106247bc42481810aa1184e608832f167113a63c387b7019a1ecc1249238802b239c2748b390f0216445368613110a2ce400a8a6d0b221e041b096dd239214c43908aff2bea2b740ec94a520ba49f40b980a905de4cfa390ca6d0b221e04309cd7323222b7437892e089d3239c1988781131e0f6cb6e8d73232601fc37884d30b1252ac47e88f9159629ec2ce81951e9605e4a168e9d0e461c8442d8849103e13a438a86130bea21d24c7c885146a0ca405583db110a2f9c3c096dd153601fc0a8898f16a607646f58fb11d41263e4c78146915b22b4b1b49dd9c4e37d412491e51c95276e16082bf1351239e5638a25053244cc4ee89db166a28a45f1872d141631145198b6f069a069c1c394e110f605749cf82290512003c52b806903f6239c612806d26724cc4378862f2456248a519c299028d28a61948b34944b28941ed47fd8ffa0cfc16f4a2586622cd227dc4fb1369094600380b911da024418c424399ce09441214a1f9d4e008250cc32115fd285e0358b310c6e2c524f0c203046608e466049c59f5e02440c3449f8b221d3a1bcce0909723d0a151ccb712f502f610c82f9014601a43f482a306da0dc460f92c7064a0cc424f8a5f0efe1dd42ca8ed915fe204c05e85412a0e2bd41bc89c50c6e278439f89e3848e092472e49e1a58e1dfc76c84030a82357439f884f15ea18dc57f42a393c2278c55785950012139401e89c905463abc11e8dc493c7532cb29874893c308cc1238aaf0b2a002401e804109ca27241518dc280c7018c35296672485018e03180f104d1277eac390f893ab091c1298f1d1fca0dbc16b8ff8939f376c1248de69393272471182331c1d2726123823d1f4527064e089bf937e091c1198d3693832724123823d138127262e682331c2206146e149c79a863954705849d1cc11396b1d84e493833e940c28eae937f34e411e8d76936f08fc7d34851936e214480949b7846609247e949b581b226b64d682470492394c73284e71b9d26ce39696b327e526a64d48e1e935b26041298dd2935336bc6d98dd28bf7044411f83ff9f663e943898fac870f1cb4670428f816e035a0f4c141061e572c1474075968e0d245db4071830e3bcc048869d222e0304011803f2e7e30ac08a812100ea07a412495d71cf23a8c6b38f6500e206143c58f5e83d33bcc0c38091018200fc34e80a107fe3e0c6b78f8907a201a47bb818515162a145388a83091e33b4323838680eb30ac12782412bae3b04741900b1b1a17ec02483d100ea3fc41b8901e80eb06140f480748a13196c2f743ff9bfa46047544147abea06540b8853d0b3a0bbc1a48f4b26a250b4a1785090aaa1c8c390889b028e207c38b871b0be60ffa007c00f1db9239e00788e6934f003c5d740f1801e03c249fc00f127d05de007817687f3003c1fc40a7801e029a4cfc00f2525266e007918490ab003c42a4993801e2fda3f3c00f0fcd26360078f689313003c8804983801e43fa142c00f050925e60078c4292e7003c5ff496d801e2e724adc00f18292106007884092ab003c6184953801e5d424a7c00f134d0df6007837c8fc3003c3f04945801e25e23c9c00f0f25250600793c48e5f003c39745f7801e17da49cc00f251124de0079348925f003c5ef40db801e036a491c00f1359248600796be923b003c97e4915801e30ea447c00f111d1a36007868c9223003c50f463b801e))) (q (ReplayFast.packedGroup 6 0x2172280d0dd10be1f7441d96270a024bc2401cf0105b23c0a35cc8030d661ae48364803a0c61ab483247b7840a00823dac9f5146e0e2c51c4755820603f469c44eb820213aa3a3cdb9021636da37ec43309a10ade7b78ec5056e408a371d2b9232e226235ac43721651a7ead084d08d0341447be82b71dad18e678c8de301f639ca308c8d527cd049e353848f09063a7c09345ed837a0cbc3614127824e120c5fa45ab91ce049c5fd458d865e27922acc679113d1546b1d82550012530c110454d821a2b8a2a5cae1065e2dca275cceb1b7203e4715441d94322c3220dcbc3065e2bf2174c2e91ff208cc7e042e9849226da173c91d0eca0082147c2ed14c20b9c571418d816a02dc1c081a7130503ae01287270b2e1a7c0f880eb0e9e183448687b503fe35743739097046a316c87240eb804a165c1ae80e3212207c430488c312b6137439f917d01d6530c3138427102d03ae01287270b2e0d74071909103e2169c0fd89792dbe18e4a6a802081cb407480786b5202d035e84486fc804b1844bc48611004a035c070caaf007a04c2012c58d0152009413a80e5065e035c2cb861101c23b3c3048131016e106c21d832116f22be2072c02501ae165c30880e501c24222072cb67004b0a3c0128b0b01ca0cc45c540e5804a0a3c308859701ae1bf4070c72d034e1054160874a804b163405480d7051e1844207810d161e0384072854d0ab21c7c3928af3034e10749638b07090603ac0c696532986002c01b84eb08061a043db967305d20f0c25c80251cb513ae0d3950f08290636054810d0b2e11343a384b90de216ac58140eb9aba49b491840e581c20a3c308858d03e24b1c07280b7155d03960868a790a950386147810d161e035c2cb861101c21c7c392874b15e60b040c640e1851e043406b85970c2216340f881fb03fa152c25380e51002101431a80e10a1e148420d80eb0aa1106e31a850f080a45e425380e103e202d4275894508361f022a5c535161e02a40458b070eaa120c45b88b9107645b4a2085ad1612152c1c98457160513ae2cb81f1094e039440084050c6a038466a84eb0a1e154649f855081af038c2cb86110b1a07c420785ed100615dc394872d0e560e04272801703d620c43a488c3040e035c42e84b90dc6483416882170432271c12388f5142e4062371c8030e561cb41c0857701ae07c439486110b2e038c2f688310e92230c27282070af6005c0f58299081e138420182a3058a144c0e584ef0997132c1238ff31fce0b647ce44cb9cd6395471d8d430dc65cb206bc1f110061ca4308859701c617b4395872d070220c43a488c3040e163414780d7086604a410d821701c603dc2a28275099520c62bb85970e7a1c1c225976b0f81200e308859701c617b42d3874d0e9619b416087d507025b7c3f9cc79048e34523eac1a706ae4fca2f6caaf0012139439681a706ae1d2c2f68316851f07c414747c7817a0dea308c1f10c220a3e0ea835107f20a3c77047bb964e299c3f68ae88f6f1a045858b071606022c81b94408f0f0cac57546c38d862ca423f8b168d8712542418b128cff1b0c79985b28c2316342cb861126ee1e12308c6110b1a19fc3c24723972216ca390c2eb14d51bf641e8b0a8d032c240868c068cff165c0eb84bd0b86144c8a7867f0e761a044c285508d03144c2bc95c08cff075c25e85970b86144c0f8844d088a0e1424f85791aba532c16081cb25d603744a246118b1a1f04bb6878487630ec470d86b71c4117d62ed84071205163607184bf0ce6163409490e9226a4b1c90b85f48b1b07c42c6860f0c221ca446d863d20663812308c58d258e12fc33980e30c4e10b40f88e47123a165c2a8921727761f022c6c4bf0ce6184408e8597088a0e14203874f03e2357416389210c7a1634702461181c607c43084639816a06949534611897e04ac05a86108c4f00f401b81288c27180c36d46118f2a2af22fac0830f8117c631685ee8b1b18f4313455da58e11122a8c5a7286210860f88021128a1082265c2471b7a382c72d8c191cc110860228446883707c446b814b25d510462fa83cf0c2218e21e3c3c7159644fcad28aa8865b0cb45e743c78ea602a60ac8015078e02a406c85810a56106c536941d0de22bbc536841110d9106e0ac8015078e02a406c973314d902a61e38b3902b2005405484cb08362b742d38a6d02e6529c57f834d034e1cb42ca93f31e6e0c6404e822b273e3bc4507840d10f2447458c441b82b200541e387f281530f1c0ac80150b5202a45248adc8153056400a83c714da14dc0b98b3905de106c57f80a92959106e383859514da169c26c81a70e5a426c87b89d10faa2c6443c8a0e878f056400a8035021a0cc41ed83c70e0e1d6c53d8535082301a4a0d43c782b200544bb8159002a0cc41ed83290b0a00d42cc8acb17ce24242ca87072136217c431885b232a0bbc19c8d5b0a8205140d78c291ee631040348c6482b30f1c06b87211719035e1e38b0d0c26035c0868535206a2d8206bc3c719022c3430988e701ae056426c853f0b1a10445b087072f422aa41c4841b034e1cb484d8f37087a198c1fd8bfb067202b42c588310841106e29f858d0a4e2f12208c8e7078e056406b86130366163429f80f7161a2f44383814515520774afa8bc5213640b4b858bfb1906328443f8c02878f) (q (ReplayFast.packedGroup 6 0xcf40bc92c1224a202c0c9839683130cbc0c6818b159a00641b0824315da24bc9268188848706341b096a30642152a0c7c18d0e4e0cbc0c58acd0032063c1ed8695033a2bb43be84c70ece237436e418f831a0cbc0c7824315da16443b991d914ba2b9433c86a30e3a2ba2121c32f03160674566418f865e062c566833d06c2063c2a58179226e1f6c3ff919510b60bb452e82e30f161ba20c7c32f03162b340c68359213e06743b98aec831b0cbc578818b159a587c52e418b865e062c1ed818f0efa2bb40c68af1067e090c52e85370e5a06ec79a85af2d0e160c378922515cd063e1978243031e5d8c578418f865e063c576818b07b6090c8a28ae70b0614d452e81bb0b5d090e1b08830831f063c0c5928b07b5063e19789ff051e2bb419d8ae703160f6c94686730b2e2bc40c7833f15c20d5c3ea909b2a1e1fe47048242867709cc0c583db065e4fdc4358811250a2bc419f97b2851f0cbc4ff827303160f6c3058ae7017e02bc3be8e34831f0cbc39287af14b906360c5928507b5062e197836114ba0a3c0c58aed0a6e0cec2d9886b102206344ff81e704f20da419b833f15c25dec578418d86c20cbc52e818b15da14dc19d85b310d62044432888b051e038c0c68ae704ea57741b48679067e20c44338af0831b0cbc52e818b15da14dc19d85b310c6216c0c684b92d4a2b920c6c361065e29740c58aed0a6e0cec2d9886b1022217c8a484a715d234cc578835d01c605cc1478863232a063c033801904ea0da419b8ae1034e0574745818d0251129e1b0832f14ba062c5768537067616cc42f9149094e10141ee88f115e249f42a5433b891e126c24a848315ce17d44ff418b865e0cec574845f13fe09e452e818b0abe2bc219dc32f14ba1d644ff833b15e21c9c00c85910ee652ec3a687658c0a256a3acc765065e1d6452e476583ae0cbc33c867d0f222bc23acc59126ee1c7457245f595ca46ec57445cba29e1e5449b455582f2155229dc5d30be9060629d8180801f07d4007419781be535209ac1970269166e0be87648a1307d42844587807a2522244c4890031155e0fb86e70bdd11ee43d892288cf46a405f445989be119a1ecc3a3276e4f4c77940fb81f60f3602984af01ee1df41b088bb06ff12bc0798a4881f70dfc02980f7065e0d8430580fb03ba0f3453283d914b50f3691e8053065e182c1e68b110b362b521e6d23d00a61df41b0860b079a2b4c1ecc341184d0f3623d8f3f065e598474485cb205e3cea07dc37f247a014c3be832f0c160f342ab80fb14ca298c52f847b0b0e14e41c5965f2b6222cc45a882f252242a41ec8105200d03ee029923d0efa0cbc305965f01f6116458840fb80a61df41979713071601b407d90068aaf0cbc26ac32115f50f3619781a709aa29a429e83cc89ab48f4029877d065e182c26a8a6514c6597c1c58a5089ab14c40d383cd85ee014c07b877d0c16164439680bf04e61d2c37893e9066a0c5c869946686ff48f4029832f16261164533419f909620cc42288370716161cb5580f917b105261c5883a80a7014c0a4877d098e228419783610c164a2c91e965f0cb22b4c817905508ea21c456b414980a61df419783610c1627f44f2853d247a05244fa965f0efa0d8491e92290c160cbc503838b033e144c1bf85bb23160c84500437f8c16281c82a8475141249cc524419f8c16281c1c58bd3141206041239006829348f42c8832f1182182c3be853f20a613545268c830e0e32e4103863d12f6088a029c14900a606cc197877d098e2284534860b14ca0d8491e965f14c60e2c82a847510e2299a0a4c58d00a71df41b096592bea1bc402991932469014e1a095e911364a7c31782f702e21f0ca93855700ce0d843be81b324ca167419784c70dbe19e43ac88b511721f7c4a5935f25320eb41bf8053079a067ca19891702922c5252bc729127129461399006949b24e4525c8db0e99116619f82732a0903ee22c80fb0a59155e0b883412bd25ba22aaca4b0aae15547a54a4b8b3a207ca164a498d2e104251ec34905de42ac0a34a3597d60cbc5894a33947a359a514c203046608fc684462b83ea176c2f186550c5528966678368943308d49d0818691fb23f46c3405d880a017250bc229004126de11a965329a526c60328020935f0afcb29498fa0ea4e824b8ca31056605a409d897090db0e0487285d319851d563aa8f53049e3eea3aac239047e3dda31cc25d0db511be2378cc10492331a237c241049e3422234c46908de071c54441038c72040c6da81091cdd040e081965c89d713ac3c4886d0ea9252e0b8853d2ee64a623aac7551a8d24fe0268a5a916f12bc34b88b70efa104241ec4eb22321d5441e8d4692630bec11347479262402a275c4eb0e8d24d649a8249049e359a49acd8d048235ba498c24f1ec924261208f8091fb09046b448f984823dfa47ac8f5048e306a45bc0e701e6096c45b48f59836093477248b78efa12bc450910d1a89227e0a082d0913339641248e2a8c2707fca618612882311bc236850f28c900a60148410912323b418d48758c7a51a2436c83d19d61e2242bcd031a0a15f2424cc671b92346a41ecceb1a5d142630d85088f1f14d438995a90f1d20ee23a9054906339342a5832906422b8a3eeca3f021a280a028c0511bd901763ee805700b91f7604293850066) (ReplayFast.packedGroup 6 0x84430b8825129232743588cac929333a41198d0c9247023c2d190a7122f145441948f19166238430493ab0bbe00f498d91db06de09ba2efc03d2636476c1bd979d2b4a02a413682110bbe582c119902091c337c445988e10caa19dc2fe822691c302fc7a18cbd13c215843a1873b0e7e0cec4128c951ee6075401f855e918f11e45d048b39be22a4c17c80a323021654b168f730cee1cfc83e48699466090443448719996090468a486990d2359a1c6c38d1d2208cc749484b841e09b2422c7b321ee34041198ce28f67080c1198cfe8abb530c2ae4421807a07c433c847301521824936864f27561d0c39d873f085e1ecc36185a30d4211ac47d85ef0a421454441854d20ea10823d9c42f06be0364269833508e600d419487b117ca2d44235945b02f216741d687b2907711cc7ba89372aaa02d44fc48298bb61744414836f19fa19dc41d8eff1e3208f421d8dda9077091c1198dd912023c1a414c37303be048c08e8ff5048e3922408c2470466384a19dc1870e7e0cea407c6bb0d5e204219dc80f030e534c3a1833b13c232f441d88290e76344a41dc33b0f02077a419c74321ee19dc39d90f890530b541b44811af7208e47b5480f85f2203a2afd4d301b25c1c2af462985aa28c4000455f8c523a3a19dc33b0abe0b5440880688abf0cec2af836d059e534c01d89e1197a061c412882906130c2418390f89053534c01d855f06da32ec0c38cbd13c220a22afc33b2a86534c01d83711976278465e81870abe20a66a888258e861cec426455f830e534c3a1803b06e232ec19d89d7059e122408a811d13c232f4144873b192a11044a2817722de08242af433ba9a60da41b7833b1b565c24412433b830e534c4088743110a0da41b8906f1ee61dd48b0803506752096a6991811aa205a2408d4d305322034407c37106d1203614c82b321da28c2128c72d04a1202e523803514091ffe1ea83d11ca11f7e1558a5c80531abc01447af9e0608f46ee46bd82820a5a164c6bd0592121c594478b9f8636447df4759995231fc2738cb28dd31ba423f849517511ba65cb848317251af61648a0c8c273c1c11c8eec8beb409c2be45b78a32145426f89b08abf143c28980648aa3496405f454d817e02e422185018e7641d207ac0f5047a14022a5c54b110a02fa2a5c78128cd140611c8dfa89831e0c0ed837b03b6238405142df9bfe090471841db83b6182c05f82df0f06519c05182f9183d0b7e0ed860b017e1e0c16f8130894f38441198e2485bf1e0c1ba82df0a06076c30588b70b9e097425384c1228e09543698224894f026c00b800911424834253873d03d60b44000861312e1129e2c880032f350e661198e2c85bf1e0c1ba81db0c1602fc11a82df04ba0a0a16fc60b03b602fc11a8ef30f060dd426d836111fe180cae891c904ba1b742db82df2cc6002490681ff135a18f449042df89b6062213dc01f15c5052606c8b8881eb03d470c4001815a0524000878305bd052625380010c1602b40a480f706d602fc13d8ef329a619541cc427b829203dc000860b015a02fc253836b183e05a428094c3001200dc281834b138209ec52e45038caa598a280cc1f02d2036496380f70c1602fc3c18019046a26b4306944f04b6002401b84eb2cc616dc0c4436999fa0da4123824104663b8c9368dd886d33bfc11e82391bb649b477240e181c21582000c36900021af4056436980020da407044a7815a01a49094397887602fa0b2c091032100061cb814901ee00040b284a487330954b31821f0442191c8a34165800202b403484a71856342c1b94001829203dc8b180ad00d20e5c0a480f703be4b1c07b837b06e6000412d834b186a154401b95df289e07fc00b914702ca0e644da44a7872e55640a444a583be23d21eccc231c690e5e0568069279a0da63bf80ac851f1cb4b7793f2815b007c0568b850c160a3c5c540ad815a007c1b4877d17150da600f83690a9a2cf21b4c01f15c6007c0a493f710be4374a0493af171e49342a540ad8292007c57183691716043459e8195015a2e1c0668397170a20942808503281d0e5e00f8ae306d22e2c0868149015a2e1c24280f703c60e5c5c184b71e7d0e5e00f8ae306d22e2c0868b3d029202b45c3858502f220a2056c14901ee0da400f8ae3171604340f180ad170a1294856918d170502b600f8ae302920da45c5810d015a03dc0f1840f01ee2ad21b4c01f15c605243058b85015a0da4257869711425d3c5c48b831eaa12346954369a47a007c5c18b8715c605243058b85015a03dc540806d0a5a25fc5c442e38c7a42e20a4c2e30292007c5c5801f05c60a3e571810d167a20c49268977171d052600f82e315c60a3c263860b25161df491e8b851ee221c45c183d900fe05245c3433b948a2bc2171c047051d0b7e034837a851f007c50e828f14260b7c4ff8d730652286a16fc28f1426289c08689fe851f007c50e95a513d228ac4638a3d13fd093eac284ff1de506262ed818884871584a15813083431d2c52b8748803705cc19783691a52202c406880f23ea216c8ca916d05be1c6c2f9801a831f0cfc1b4880b101e45248b694c92281062e7a4824f1de906262f18a4c803f0cbc0c58acd031e27fc1b0818907b609e4121854b0342007a121c32f031e27fc0c483db04f206341ac832f03162b340c6872705da)))) (q (q (ReplayFast.packedGroup 6 0x14542b1850b04360fc4017874e809f00ac02085df03e21454285804f14524b540488845022e047c2db821107e9013e01585150a16013c06a83f4809f177c0f885150a16086c1d2864704220fc48f2858704d900ae0b585df0aea15cc01582c1058e092c068829900fe080c18d8a2919e633c402b804f06060bb454842998a16145406883f107ea092c2ef8c5f11b2094c101802f1a11034601582990c1a177c0f885150a2e142c10d820f07de293c316845104062364068826c8533092c6848a2904a601fc62f424b84960a64123802b0c1a177c28a85170a1601fc1248c7308a2086c1f7820f06cf293c3164299848e177c28a850b07ea0fc4125807f005e0924639402f8da64792015c02f005601fc10182331a1d00be01585df07860a646428cf914a600bc40e87a5017e03dc4228083022e312cab08c7c853300ac03f824b8466080a03fc5df23b500ae2ef85150a1600ac1fa83f10f5a1b4c8f2897e805705ac1e1807f0056057e2f2824b048e31d2015c4d91612135426c8b090056091c1b3821718cd00ae17e84d916120a6462f8d0f190a33e4529802b102a206c87d87bf0266057c67882b905d633ca03fc9db0496136403f424b8bca091c62684e718d905ae26c850b136205ac3c38037289e530c10b824b135a13ec03f827a849721244db824b189a0abc63a49db991606bc63a47878a1614541fa860302d626c42ef84dd09b2236432382030e1647944d6807f0f0e47224dbc84919120abc696424b8cc6092c4248c85055e343a4d8d26d0a2a142c4db83f50c06136426e89b0936f177c28a850b0436421c1f749b18e161eb22efc845096a12e42b884df0a2a145c2b1850b1362112c4db83f5006e236403d8217041e080c1c184510c5a177c4e4c5750a3209749258372936f236410189b58c7e11424d8c845087612e48b18a2892ff2364101493b98ce318c16c8c5891b308f41198c5e8bbf079c2ef864a908b145428583f104360fba3efc0d9174d1f3626c91b88f17007c540464b98a2091c64d45df8bbe458c10182331935177e6478241193512a6123854486d7236cb6f42b1847a0ac2110c48f0936281a02bc78b0952192c11080570bbe534c4db860906d61f343ef8247047a25241558eae8fbf3ad44ff47cd89521e2c32580ab01620cc4510478b8952192c11080570bbe1e2c05894d3136e18240ff87cd06d600dc2f1865101c20dbc4e08a85127623623c5c4a90bbe015c110864b29a626dc30481ff06d600dc123823d129227043ef8eae826f091c09b44a98bbe0884325805705f225fc4d8813106de1cfc189878b095228bc398c2ff139112a62ef805704421cc425484db29a618244de88db05f204c439f836f12fe0b443a181fb108a04e45f049b18bbe0884a69873100ae0844098836f04d520464088c2092ff534c15f95f701b24edc4a5c9db29a52526123823d1f4912a62ef822109511cc62ef822129a618249d586c70261192e2ef822100ae2524325467b826e08cc70a464b8442177c02b867b0c960dac909873087330e6470c436b86d6209405e80610016441c18947318442015c2ef873112930dbc098473185ba02a433d93ab0442177c3988949046638743588e189293177c1108c610c9619ec9d5867703e2015c62f813106e21d0c39f90f701b6530c135826f040a070441d476b9022389a398c67b2756192c108822104d519ee304864b8442177ca69454ba24e58ec04b876a8443015c32a85df0c96015c11083510b4e19540fa877f0cde1cc488682f90cf616542f7863d0d22081c36f82712bf60704230828e844308842a584c123c9088602b822103bd248e6658ccd0af923de62f824118a9192e8f286770bfa181432542218caa08843e6464b8c964b44389946706e2227e44f824d048e3d7a44fce25048237ca3e6c0470ced088602b85df0c1217f4ad2804701521f341b892d10442089c12c8123113e23c612388e10d5e09347b548e1849a3d9244fc2df0d621abc71547cd8c12227a02bc0570f9a47942ef88f4916709046fb47cd80ae19543e691fd001219bc412877f113f177ca33405780ae011cbaa482585f207fa030c31328960ae406d94c280af015c442975480af20944de94e52ca2177ca6981310c121d0c39d873f0bde4eac3299755108a036c0ff82f900c2015a06dd4d31686011402089a901b10186baa94d303fe018406d884b828204e416840dba9a6036c06c81671351036e06d82a280c354c496d8125044a018441d40db8a1e150426480db08e121162ef8c6129ca59444de94d30c1217bc32990f71e6e137c06c93b724aa26a202bd4e52ca226f4a6986090bde194c9d5812b025e015c01b808303fe20ec4228e9913f120ee476809511ee227c0d645d78bae08f411c8dfe904b0e1c2ef94d3017a3a5a2efc0bf0bbe047408f884b137a539401980c1011e1a747de883b0106209241dc0a50c122a4c2f7837b0e862112412c5df0066030405f88c5023a047c4258cd90126044c7de8f4313f220ec2d1846d0a1e14549d588250c0a0decbd080a29097177c089869d11661b1c42580bf0bbe04747de80330d3a22cc1fc833a9167177c05f811d0d3a0dec54985608bbf37c42ef478b8f1608cc7fb8ffd0e263fa22efc0bf11662384442803d01824c6c30491db2756177c3ba80a911e204b449184c904da) (q (ReplayFast.packedGroup 6 0x2bf23f0c90f125e182c02386730b2620643f0870724be2b3c0128fae8fc3011c41847dd897a22823ebc6370a72432a3dfca61021a2a9a3dac03d0c0607fa268cbb30745003e76d800e88c74a3c247865885eb133cbc984d085e70bcc17a8a60853f1a942d184630af906de5818b09036e2c1214ec29d053d0f6e00083da8f5b091c1248e6680a7014c50847a5834e0d5c43d800f06310abe5c3848714390a9e48e8940853b0a9c71c829d1c890a9e15782a71c6d1e8e1fa84ce8f2f357411a449d893a3e723c3c09b21991d1e12d825f0ed91bde48a87948de743dc33b4695865e02ac19881b1032a2cf2006c1f7001a007490e468f9b562d9233dc7a121625c5a322c27704ea01ca315c1f103ea061a30bd6af0af917a61699635052d03561ac971f01aa268c5eb458b961a2c1423c8b068b0f0f1c5518479154115567798ba51dbe02fa06ac0d506b25c7c3f040d583fa0d64b8f897927ce1a54a5f873310f603542aa8e8b03c1155612c82290f4e24dc0f340d59de6061c05f812104b2035432289f90a631d1c12482411f1114164708e2a875b0cbc8928ad7090e2b720f6d12513f9054e7388c0309322faa099c74f0e9624e43c2407f865228b2039c04300fe29041fe8089142a01cc4fa853f148616441324073948601cc5204043808604cc51640438a0a29040a98a430b3a010c4fa84d30fba280c29881ed0b7a16fc044817305de4b7c4b587c30f360e2447788a7075a47acb52862f07de48a20f6c5051482054c52181ed011114c6396915f065a0222282c0430fba182c91e877d08d202fc3da978482a7010c1e28a028087010c0a98a428087280c02187d682a71f740a9835b119e1dcc483404380861f720a9ca03145a52ec38386f282670ca4501407f942a290c044807f12ee28fa039d5f50a620bbc89e899119324d442aa815300aa226c3e190812d4a135c03987a302650ff60448a3f14061f7450a9249143a185c4319195252216146ad815113ea16540a2884321fa48a21e2c08913ea0ff451f87dd1386285437b83c487fb0224a5d832d8de252aa021c53f0e0e2f44bd0804302c60cb4520407f8efa01fa0cdca03145a28fc04487dd2a922852021ca030fba0ff402186a70b4e165426c819b246a069c39690f713a1066e044853f0b2a149a021d1751472162c467910b2b3a010c2ca909b0e9e28b42bb819b0de614140b085e914750ff63ee8595146e18dc1fe909b145a33dc04443fda2165674021853f0b2a1364a05842b2b4e28b42938088865b48f49f6858683db1f742c88a0302e60bbc19689f525be498c3e186f1229249f491a96bd03d90cb63ee8591140614fc29392350e5a07b41988663242e28720f6c1ed034e1cb452183fd147249641968a371e5a28ea1fec17303da290c0d38a030a7a103c2c5846907fa28dc4e6977914750ff62c8854310fe170c51d847307fa19f420f882d22924e5cae6461794061d6c51f45df8e7e3bca09bc1370cf5163601b8b6c8b0f1df43a444699ea211a2078c0f11919158e54e82cd000114a63a684fb8e5a409a26ac57b2dbd11a650180af16090f262e483a587023a921d1c1f5045618421b3c24d1bd50d1e49087348607079c6eb42c397d232d214ccec9092e483a125c03d1049076e83a8a18830323dc123824d19810356779818722d6088a068cb61078e1e5c8d840ad8cb6193c0c34089811202b4ad289fa815b02b44f389e5065e27b4068878101a9034605689e701a203564bb89f681a303544f5872d01a2279419789ed0ea616a42c885c70b8a52948af84c12b0a14a44f786f1002a015c31b84a30e2a0f244f940d581a2279419789ed015a279c3a9872522ae0d1c4fb8591294a27bc260801523f20b941bd40d193ca034419489ea81a31d4c4f2832f13da02b40ef85a9066227a40ed80152dba27d429787810b22279cac2919100ae1bc484e935113de226c99140ad815a27ac4f2832f021a27b46b989f6815b0ca44f240898b1a27b203fd23d2452182c51c8a03119e164405f8f5100fe198c3348329066228b405695af232627d41d187b50de224840a881811b964c2451d82c308e652c46a2868f077a11a203fca030b221d343968329246900ae04480d500560c0c96382990582034403f8d0881ab02241d285150a160fdc181802b008a13649db860f03e215c426e84df0a2e158c125807b041e03541c191630c5611242f7873f0c5a5e7c4e48366874b00ac26c93b7086a10cc027436783ce192a18dc1af04f50c0e26c84dd289902260448219005601143078089104a13649db85150a16085c125861707ee192c25a81e6853300ac4da80d4811300ac26c808909ba4edc0f885730c7e05da06ac4d9040628a41d588d881130354044424b8a2a142c25c967482d7077441581e081ab07c401584d9276e011426f84dd052e15cc2b1850b0e9e0eac21988d90776285c10140d184920342044c02b258e0b44022808881a300ac02284d9276e07c426f850b1a36346451480d118e610d404880210776084416c8cd280ff00ac331804509b24edc0f884df0a1628a40688c5f086a024401083bb04223342027c0d118e6092462f402b8a2e142c0b5802b058a01fc28a83ef07ea013c46c8203057e177c0fe820f127603441b3845081a3091c1298d0880ff05ac02788d9040600ac16585df0ae6) (ReplayFast.packedGroup 6 0x3641d081cd10ba15c420282930bba42fc100858d0c5e084413880c501b20a3c153803506622a2a153ca6b0f7659cc537428f87d603643f688170e3622948b687cb20fe4b7c5764201814600dc05490cf0402095c313883d101618dc6648088839b109c147415f80c61d0c03889af00c21fc41b680570cda1cec3c0873f0c1207dc15c81fb05120a1c1b985ef07ee0fe40e680d9054e057c35a42a7852a0a9c05381de87f310ac219843d1e6e00ac9e343f7935e015c28685a70a3622f406c83a108661f0431f8dbb07ed0e861458247189e31dc2738c6e8517321c68884e719f5018e3a18071135e01843f8836d00ae19b439d877f0eea1e0439f80bd21ca58ec1b980030012005c04b84f929860a5c8ac85dd0dd64454b6f86a50b4e147c28d8271041e077c094847318d20fac45885b3006a0d0c4ba406186da01c402b873f00c225fc630866d0e761dfc3ba87430f02036ca618423086610f4145814103ee0a5c2ee83a1034a018c01043a1835a02540ef8129041e09a2145c97f0e76318402b80710e7e1d0c06d94c3084610f41b680610f0207dc1c3828b11d901861b9806101790db603889af07f201c402b873f0e8626bc1b7855f29861dd41b683350e761e041a8830504b64564b6f88bd01b20e8421995711b7d157e004850301b50fe63a1807100ae1cfc06d94c307f2108e0e6894b01b10fe603880570e7e1d0c1b780db29861dd44bf8c6106da0cd439d8781086610f40a0830706a206b404a83a18256040c044956b12be44ec4e98862869b0c140e742bb9bb208cc6ed428b832e077a0e9c8110ed5073e14b80172c7507362c98bda80e301c42ef80710e7e30ac0388371039a015c05f8f43023a074c0c386e703ee089c31e8643039e17ba0e9c1cd00ae061c05f811d1e860dc403886e70846073e1158296839b0dc41b780710dce07dc0e68187198a11bc0e7830f0a76074c2ff85090aae18841388113043d074e0c3809103a607a60c8875c83a704743ae41cf839a061c2378cc506e201c40fb838121ce07a429d41cd8e7e01c2077d10f062243e2038c07100ae0a2c26c8593039a0dbc0e785a703aa03bca6984411ee600ec689916f27d615ec99040ef839a073c0ea837106de01c402b828b22ea164c3f882bb09fa45bc28981d304ae03bc9a1821e839f0a2c038833b039e0aee3f880570b261364220842b18ae1cec2be41cf80e21cec145807100ae164c8b7850d09fa04ec19d87f10f0207340ef84d903ee1ad487c96df052a073c15d893702510aee09d81f7158a058c83841cf82761e040e681df06760dc41448def0fea04a20e6c07100ae0a2c2c984d9039a0cec15d916f039e14341b98813060a1bb4b6f42bb888223d20e7c59309fa04ec15d8dab11e9073602b8593069a1fc41a881cf039a245428983a122dd0d3602b859303ee534c7b9803b07f10a2e3c080710dd220542af8373101a342c19d906f069a205c14588be8abf01c402b8815088210bc22186e901b2157c19d910f06221fc464884590afa5c1c3ac455f86da01c402b8815088210bc22186e92a0e157c3f8910f062223ca40ac8f50dd31e04038805703ee0dc440a86e910320b549068cbb2c7648ac1888289044e05dc310821e9033227c0b48a31102f458401a8a588dd31fc402b8443085e110421d880d221e0c44001881703be02dc08e8cbb05aa4fc487c91150a36328c1f886e907b5205e02b87f1221e0c44048842f0886169c0ea857d08b24d8c26e82d5052520561b8807100ae0ceca6981d5088610bc704970705aa205a1a6c34d2259204e1b9830522591fc62bd856f0aea15a418796de852b02449964071988e061c77980910f0227142cb9117017e3d0c51882d500e20a542f1838087933fec1e486b70d5a412a1e4c3c920911f8601b94c28c2b174ca154027804e1852082c1051a9e04246984105821604146e645f18a2a13742f846e38a6e4662204c4091e6d1afe0868b088a9f1aa471843c98d6241321cdd2212449062657f805d15e6062456782ed0a9d062602e8af315fe09e407b85a9121e297c0f3853720f605cc1758863031e369442d919516022bd44ab818915f615041cd88a88313243c02e85a901ee079c57f8a5f0a6e2bcc13c82eb031e2c044ab800906ba3b6c83d8863232a4bb40a288651116216c24d85810dc609ec0fd96870de217a43b68679259255fc35f405dab4a01720aac67300ad017602e81550312015c57b83c9145e02fc57e85351402124459f8863232a216c430882f0b06297c177817310f241dc57a80670fc2028c1f147e1a3d618bc2a0893d11522f0457c43c9808e055602e8afd02aa280440981d506a222b20aacaff00ba2bf407b815514be036443c8af5223a1fc20c4c05d15fa062406c858124fe1bc4a0e8a5e831319cc2cb80471402243c3f08189079101763c088150c1622145008aff04ee2c0484e8af50d822be425188a100b9205644284c115fe1fc650080570fe22bda02ec4c115fe2214500890f01b216443c0805d2d621bc457a8749187e18dc24c8057118642d4251861b20bd017652f84c115fe28042c887812d622bd4a00849900da2bdc251805d1b59055657e85810a6a280457f8a5f24660554570806929190f268ba8af510f2297a0c4c77f0e0e25ec381818907911f863f08a010c16150457a8a5f10f2))) (q (q (ReplayFast.packedGroup 6 0x1adc81045298c9e2ecc35244478a224f921d2c435007e4f22121d5a703b907a601480570876163c2e341d983b2307c3c0946703b22214704868f017d07660ec878103d2090c0ec80a303fe0024130850306e909862c88528849f164452541e98f02519c0f487810ac2342c88641e98f0222147798187017e163c12741d9910a076460f86090c1a07a401485bf0b7203640b4826083d3076430686090e9107661d2860500ae17f430381d9213a163c44281e906ea4ea47b6855e83d30e9402b86052daa56020ecc58f110a00a42df807106de076419d8295087207a422343a5910a0e9401485bf00e216e41b78187087215521d2c5c90ba6221405f858f2b0a0e92113c225040e089c0fe88d108f5190e597819d161118d68c4832f13150f663d683d88c4f091c7304615a00e091c72a45fb8ee21d222facf450d6e3c8a203c407212d1796587834915a115c681c832f021a303c1a2841a8a9f153c3c4903f07a641122a7c54f1b2e0f54820454f87a235822a6d0e50be9147e18685f48a1b094c2a744f98dfe1c0c2f744399512439221bc2471a81108e12482531a71108611f8faa86f3092411f8eae86e70de41b94409846635fa1fbc08d27d6037401043eb9d6608cc76043a184960b1438443998bf60924439420181b208d40c3803d0c5608048bf93b7073226041b9823f1b450e661bc8187046a45fc9db824904663f242738eb286e70dcc80e4379849208cc7ec4373847e3eca1b4cfab047a38aa16cc73b0e7e0b4441d840911ad0ac6158839885970b4c00c42a18b4e110c22084d91ee645bc689850f0c690a2e02b81f1007a2a4c10080b9241a0b420a0c03d0a9900a6145802902820b2c1b9836900c20b647888ee5054201a21b4c2cb06e60da4014828b06f230aa165c029051602442818c2b06d20fac16596630cba178c2ed81f506db05dc8ed4369851600a4048836906da140cb31861518550db61b481411d2600a4145837306da30ac32a836905160504749837306da01c40148c2b0702481c39f805708823c5c7498f211ee644821b6c03d289e3c8415a806886d30504145802906d20b6478e809123b64e843ba877f0152550cb31865b1e3e234c3558ddf09723c621b4c0710c9a30aa0a0c28b005205040308d0b05b20dcc1b6802905160504685806100ae10ec0fa803b01224d8c1b4812d158a04e49f9910e82830da41458029012207d461583a1007a476c9d082012b1205041bc83732cc60fac32e865f07ee5c1c09c84390dc90fde2c98161061a472a1bcc091007a0b148ef90732bbe43b44d94141851600a461591db007a4344ac4828b0052024461593a123b600f41d0836906e6598c2e985e30cba07fc1bc82d1060a096c0968297028210e21bcc28b185600a404883732cc6176cac481f523b600f49d0820107420da429d830b04aa096c0d68225025a0de436b908e87d7140cb31907318550e861248cae86d30da4615873f051600a41b48c2b1a160dcc0388f2500d10db637c806886d300a4145821705b2086c048836106e6598c32d88d3041e09247a08efb04b639d447180f722c50b666858a9306e500a667e8057081e0a2c21d844100c21874549837305b208cc7838f0506d235544018ef704223c2401482631e190da610788031ded0b6667e828b15263c4c1b4820f1df233f403082d91e210da61458cfd00ae10ec78c8a931e2601842208f171e220dcc207836904220b6477c43699aae3c6c112802904c63c7a145c28b05770aec123823d1dfd0a2e3258c53051e23d4145805700c22f1c30487430e7e0c34b1b837316862092145c28f00ae01845e38c53051623d4b1d8009012e026ca61954304ba1e043bf873b18721d0c153c09b001215f41fc802b099e0a52145c28f11ea0a9c47a828f06d20be44bf8c610efe1cfc1b68e1f025e086c145436d80ae0be42198437084e0184304873b0cda1cfc2be82d102720be416884db03f60804aa1833508e622140b38cb70a221bbc2f7882912150a9e0308057178e1d0c39d873f054e10cc1b696532986100c2af963686db0be4aa182d10a06483404d8003196d0a9e02b885d02564b1c04b85032a850a3e1478f1d048e379a147c253139d0a2e3d7871324e1098696389ad007a4e8405f80930ab9057e15f91e0814f4edc92c87c080c3057c0a0807100c200f40fb808f004215ec02b873f135e49b454980070402029c0d64201922200920afc06100e2015c39f89af08863dcc220860901b208040e6826110661de43c1815e84c316842d2815e839b080c11985e482bf057c02b8061087610bc03886090b460734400846b0d8e245a0e6c03d02264fac08a931682bf01c402b873f00c208044d784431ee6036401e8a930c12057c08993eb022a0dcc13082250da207320afc0710e7e01840af8201a4da2a4c4d781f7221e0c44053916282bf018403880570e7e26bc2218f7301b210ec220926d03ee057c01280b50efe1cec336924306de04b41078083126e0a1c22c828b04da08cc2108ce282bf018403880570e7e26bc2218f7301b218243bf815f06de073602b84410eb220cc64b82331939057e3bf807100c200f4549860903ee0dcc12881df22b2169c41940639d0a39f42738e6c80c301c44d780570e7e09f43c087430eea1dfc1b680610fe202a4031815f258e530c201800b0146) (ReplayFast.packedGroup 6 0x110439d9075014a06340c88073055e5a847ac410182021582105c1d906522e045be810d0a6a40d459d410184720f5c0c38673015207641b085970e7e082c014806106761cec65e94d30ed627849b194e121f210ec22081911ee626ec8e481c1014a21a413b80638202018a11cc239064b0cc4192805c84730cc42cb872d030e19cc1c3833b259a10bc2b7843b047246441eb80a90cea19b40ec80190f9a15f40d485c509f236ac220951f09ee1b0c28786f88b8b1c2c0b486e71d5915be2b78cef12450f5e1eb87750ac11706183819687af2a5417d906e82a31c9c0a842cb8ee60f5a0a8c77302a21e420fbc1f705950a0603585890501158eaa585ee8aaf09ec00f810d17150a66bd48166836317c42be4031a8ce1584887865503ea024401881b10532081c33782b6862309047c28d711f1e3e4c11b8e7a856f17bc88b91ac8533443c32a81f505321f2434e87a70bde56bc8bf91ac85331b4c15b41b18ac2519c01881b10da60a6415bc223023e466a14cc1b10062519c2b080910caa000427e9117221e0c1410382b70aae0a6434042b78baa1d4214cc001288e015c05f979d2de60cc419585e4836300c4a3385610122195400084fd222e1f2414c82590dbe084c0d8862885331f2400084fd0ac21954a3380310ac6155ca338561221e000427e80310122445c188830500ae1a9c15b915f12ce02fc34e961d1d2a088c36282988ac71a743d340318cd619c4a3385612b0e21c4217843b088607d488780ef0f921ef40d48563006213f4000456383ea024412c82050dbe0084109803b0ac500c6a338561221e10bcac384430c1621c418694630ce219ac0fa843b0f921ef40d385c10882103c11186c503c25cd401845c1a8ce1584ac3910f03ea0244221843b085e19c433585c081df1fc407745c18f921ef40d48937032100c68038d8f1ede40447ce803120410a661208d711efa3e4c7c58f4d06ca0a6487a455983ea147c12d85b68a7b4c7480844fd9f2a1d6475644e998f6091c68b44c1872e12461e283d11b0208cc6c74407872e0f141e7901904663f5a1e2d00704663f2a1cbd01104663f42029c60b0982014c3498777247a0e3c91483c5065e010c1cb86c911750f163318a071182282449789930ab227d21cbc4c100e6233c4c9838f8b2248b2133c6030cad014e039832f00a506c62ff855682e30cbc588414f800e18ac85f86a5182e23b420380ac81970bbc537407f81961c9c2c88773245a5e6c1cb84db0d6e0014197807f065e09dc64f40cb865e14fc0a780cb02e206c413b83c483630cbc64f4171a51a02fc26d83310d1a0002065c50b029e16943938591245a5b7c06587270ee614443b3815103ae142c0a785a50b2248b4b6f915f0c0a41d40b890f9035a00744a7926d0ac105c62d290750c9e3d0c88893ab035a258c7684151904616448af891b23d248b20a7c51106b24b120a6d1db1855043e2e081210b89033639985910ee6457c9168605111d032e3b98904818f02fca4e8e0926b2316c6e089792b7d001600280c70366077413340c7800a0cbc399877322be5d8c37881dd14ea1bd4177817324c62392002c32f03ce1e24bbd8005251e031c24d849116c24a345ac40c7865e29d44a180c702a22394497814c818f161495c8863232a356a002c78901560cbc0028aa7019a54341978789000a2a9c0668145018e1f7c8a1852b0195033624d8491078e4a3455040cb865e0014553858511d21e242d6886110d620bc3dc924d12f20f1c550810f09d240ec06280cb1545031e1978aa70b0a23a40558595125e0f1c13b849b2df20cc40668a8115461c1ca8594be800b1e2405581e7065e1ccc002892d0a7a031c0a28151029e301c5c58595125e485c383838e818f001406387d3232a307492740c7800a24b40ca8789065e0cc490a8b8b12f22fe2002c171032a1e2405585850a6e00140d8911f11021f4c080945e800b1e24055832f05fa053c063895912ba0012063c78901561ccc0a8814503ce0cbc06391c919b6165490b838fa1fa13f47b985eb0dfa378a0a6c58501560cbc53a875b10c2218c43587d1232a1ee45b082772dd62b4c0a692df1ab60e3c8e4414d865e2cf40a78694818f4a343b88ab4800b14dc0b883912b56471c0a6885f10c6031c8fa885b232a00123c4c783065e1e241fe88aa8f131e0c19788cf125e0f123c1ca0b03ce280c506977b033a27f23aecd67049a34e23acd4cb0eb21cfca3345058a0a09041238df88eb3532c302803b0eb21cf43a2875d137a19dc2f08655197a21323bcccbd13c2344a3b5c091011e32f44f090f88ebb1cf439f94cb0eba137c09c89de8ebb36ac8eb97068eb31d64a65873f0ac11d6601d8673259d178626e89e103ea19542f7420b8676075401441838bc200ec9b1820b03051c262ca8f37000632044bd8cbc8be3145c2f847038ce600f4060808f02aa49b464080bf03e219bc01586471252020c26288c9129a44241dc88da8df73a4c9008f1284733e2c11c8fd08df31a8443b46ed8bfe1f9c2ab83168dd7078c61546e99f22090480f437186e200a214bc2970bc608ba35ec5a521ca1af42be46e582e21bea35bc8dd24051ab6311964c8d53239c0868b0c8abf157c83590690d5a4062347d0e5258e425c22580912bbd19360f0802503cd172658288531611157eb12901f0d52)) (q (ReplayFast.packedGroup 6 0x1745768b3705a207ec39286f10e821c1c39c81db01b208d4027852f21ca0d1463587570afa22d404d885b25921c5431783c881d30744080877501da0dc4192806f01920b440fd87410e72076c11a804f21ca03a4117809b0afa169c4588c6a81d304040378371064a1dd406482d103a207ec0ed823521ca013c1f187390e821c043bf80a90c5603b42ed865b045a025c38880e911620f246358ddf0afa06b409e83e1112e27544ee422d846a196c315824511624bac11687b704e109161e4821104e1076e08087750efe02a40e880ed005201bc4a881db041308241c041db82021ce43a0877501da00a40378a2905d222c40ea85a703b508268b1865b024209c410883b083db0d1457841d1820201c4037837101da25840e8805d05fe0914ad2834501950746080806f030e3bcc1c0865d012243940388cc508de00a41b883252b4a082c16782cd0e824d8c6cf857c820301bc31583d91d9e0e042e985db0bc604040aad1db01b71ba4061c249206101be192806e80f32a743ac82b280df015c2cb81d10e7601bc031910f2c7643940c08c57018501be1b8873f005205543ba80a900c203b402b85970cea07b403781d501b601e40e940db805207542d3806128560a2c26c814080f3036ca6182d1028a01e4086805d02c30d140658a8f142205cc37140798e62017454c868905de129a037c1ed0e761cfc03080ed06e2058402b85970cea05540e9942b00f20b4410487e300de344a104c23319e901be037805682c31cfc3ba805711620a7c01a81612ebe530a0b0c77511620a7c01a81ed06e21cfc014815500c203b402b866d03be082439f82d102c207ec244866d032e0b641349243041e25ca14fc34300b901be217806f016a3aea104c5a318c23d7492141ed80c21cfc1b8963b0012530c16890e500ae165c39d809b000607b421982a3241907b6b1d8009013603b40308371221e1cfc24481550eea02a439d802900ae165c336829507f2169c28e85a318d6060c37788b1040e077c0f682091a02091c638420984122f220e8c0570b2e10040e88aaf01c20024b1d420986521b0a0e8c0570cea165c20081f102a607ec3e380bd040e074488782090c3625441364209840e0dd41a8953f044907460aa95a50152015c33a8597080207c40a98207017a0dd41a885dd03f61f1c33681312c7643941a6825d0022005c0e8817f03da082438391d705a215b414f83ed1c850a7e26c84e100ae165c20080bd0cea0554207821b2cd613c426542098262026c02b85970cea055490682d10e7a000c1d484ef044a1fcc274966a83db237cb2a41d18b2e100405e837506a2077c3e3418d9f4a09247dd41838b2e1d3c0bb80610ddd054e2cb88db02021c043a5410191b6230c91340ed86de00a203cc20300c607f405e859705d20dd416e81d319be018439f873b10660b4483a8d13004a5862031c00d0202061c2b0801d86e20184aab400d830e19d40c6810100c6158439f873b003a534c21d8441016e02d4076815322ea0fcc03c800d0041054e080818d030e19d42b0873f0e76534c076815300c610ec0c181d10c2607b44a288fb0bda06f4197804d15b903b665884df01da20ca0f6c933125a013424a8ad283a31e1421d8e8b0c2607b40e886d883ef137c0d1883283071e1405b843b196204544f080a51066078474581c3030607b63d883210379060e21d82a1001a2b620a9c06329a602d405b8187088210bc21d85610e761cfc33a818d020232c42cb959d001a060c0eb89e1106603b40d680212e0e054a0c1c00d0b86000c0768985004105665f7810d160503d6197810d180100760c385610e761cfc031818d020232c4a6989e10ed602dc87c801d01da251407a9685126e082430d861f05ce06b40c181538b820b4a07ac73f016e007439d80ed128a110403c86832af503b6658813908b20b4a00ec01d2cde07dc244970102cd0146043805080c7018c0f3861c80c715840c3836129a61dcc0c68597030e1cec07681590c8a1cfc0808cb1085e11041c380f513c243e483a95a703220294519861d0382054c197806b00c6010a0a9c1c3207241e207ac06f1a2503b60c38675031a040465894d301da278441940ed830e534c07a80ed0e761cfc0808cb10b2e15d468982d3182e0c1c003953d04dd03d6a6980ed13c204046588187085e1cec220843b0ee6063433686a50c361cfc2cb857d20ea344c0c982d505ca05640c8864507e607743098153075a07b2076c0f5030e1cec39f86750cda063408085970d42534c704829f218603b44f087792f2607dc2f791ad03590a7e658873b1c121dcc39f866d0b2e143c29185210a2a0a7c83a8d1305a606b4144899a81eb128c3b981870e7619d40c681011962165cb3b84a12b7226e42de85230a2a0ef4232966b01da0bcc95585d701ea1abc05442f39962382468981ad235a266a11cc405296504061eb8101015206363398186820315840c6810104720cc417984190eaa1cfc4b8441982020bea11cc5610d4e08e21c3d59d0f09054e0a9807286c316fc20c4239820208e219dc3bd16b90636080818d0002158411cc3d70f090636080823907ae09ec418872d031a1e2c2d085610032534c0c389e1014210bc22080b70e7e43e4ad3959d11da2cf45c48fdf05ca329a11cc5a10ac20f6c08083d70b2e534c0c389e10876) (ReplayFast.packedGroup 6 0x218c42d833923d61504862401594460174034837500e2481c8828af1006a44ec431885b00020ce48f5854129fd001e0038015005203b4038878100ba54a49f94015800e519c00380db00ae10bc22180590caa024405e805d002a01bc0d386752b4e46444d982bd0f9901be05e81df00dd02f600a82f903b101be003806f03163bd40f4836680df461c02e4015802a001c06d4015802a001ca334015802a01660038560802b342c1ba401381865912003c06f01da0d2c1a9805d0f8e16a4003801300ae08d412e80590506157c00a405980de001c0098057046a0d2c02e81d903f607f407687c7017a016400b826080eb1eb471a405986960d4c02e8057046a096c10d80ed11fe574412e83e30b520d440b380590b761b7441e8015011201d435c85cc80b3013c2d081f100b200440bf94c7049d016613082348027001c037834b00ba07640fd81fd01da1f1c2d080bd06a60d442c7909d0c16040406585bb029e01640d58255044a08240088013035a1562104c34b00ba182c076909d0b420d44104804f0416005c6ef822e841705fcb35420983b2168407681f10a06005c0a9817f0fe6531a0d5c06f01da001c098405b8e7a15f202cd147010a004c0d681ab12fe08d402d805921ee188c35241abac76013c28f414f884e439411a40cb80ba42742c781d903f622849e390e50261001e037834b00ba07640fd81fd01da1f1c2d480bd06a60d4460b93eb2742001c70480bf012605fc2c7909d0c163dd400a80cb2e0e0ea40a7979f088a000c39e87292019053e05f860b0b1e458c2d085bb0876128c51481ab0422531c0a7826c83570894131855e81972d04ae8406f819606acb5b81d900de0dd45d680a2840308641ba41ed8a46149431641ab81960174a3181d88203163c20584a3080a14fc9e340cb81961e0402e40cb819600f40f8825081971e04030407585de27c2030c06f03e20174030807501da4fcc0d5872d10f62a24189877f05f20404505822b019654a449b82270c362e6cae286a4819701bc0fd805d00c201d407693f30e5a0be408094e11082077a030c06f00ba07ec0fe82bf0e5a0b04065806103d901d603a806e83db0ae4a2141eb869601720b0c4cd02c107561298247203501d6b5b805c80df4b1c03780570fc2594ca61840f001201d4201873f0ff2075410c8069041a271c12381db8c623b1203ac06f2986002c00480570b2e19b402e807513660184b234075814601bca61800900ea07561ba850301c101d602e81a7014601bcb298a0b01da018439f81d503b601d47f482471c79076e14e82471d6d075605181d5102d01be02e8a0b0e5a08d40f5810107c6076c2b4830f06161a1c0d3943f0efe07b40ea89d500de01d63b4803500e907b68d2944f006e18342b492c70af2112c396943f046a0c2c0f886ff0f3254a411a822b0bde081c11290db04e2039c34f89f9027907ae1b891730145076e02e872d258e076c18b87f92136165406c91e11359076e07683d883ab0aac14d8eb7048e371a0e8c1d1081236320e8c23f049235da0c6c37907d5060e2118d8c82c3105c09ec13d04a6226209ed00b048e3962080c02906f503a60c6823f04663fc2064c253048e3fe2037ce270492392a02ec1d1020203b4014806f0eea1dfc054805d21c21fa47e281fd03f6032410480cb03d6005c27d40cba42e1d3c06c88c91359032606481010052074402e87e903f601bc11a895101da0ba40fe90e10eea18ac134826f040e1ab446d8183242e02fc01a8201053d0326080802903a201743f481fb00de08d44a880ed05d207f48ac90e1234a1dd431588b104d2169c0ea8983040e236c52a405d82020744014806f01da0dc407480412996017411a895107320844134405d80ba0ca406481010eea074401480cb116207548b1816081970744074813d00ba04041b8806f006a032c90b83e30e560e0209ec04102790586080837100de0f8c53b80cb80ba04043ba810d1129032602e81d101d2532c080877501da0dc403782e90192043401a85950e9e1cac1c08329112a0f8a064c10100de03b4174805d03a203a4a65877f0c56032411790270bb6178c0bb91db13ba02c41948bd48193017419281010eea032403780e903a20dc41948be5002e01040b392170e3e0ca44b48a9880bb03a4080877506e20c9402e80cb15da2cdc392834512d229aa065c1d100820404076806f02c20ba4065813d9012577a065c10100de03b40b082e900ba0744a6580410eea1dfc05480290c560dc40fe80cb03b6075429a927d22a622e42bf916d0e9e04f42d988db012e11cc11082390591076e93e9405116a32fc52d40cb81962b7c9d787db197e29ba065c1d522c6032c1f1416180ba051408087750efe02a4014829f03aa0582074c1010eea0dc419280e903b6082c02e853503da0b4411686f101b2160483f886310b61c5c8a980ca83b703a4080877503a20dc4192806f03b6082e01a820b045b1c1c16841db8eea0dc40ed8af105a21c1c29a80d920fe523453741db80ba03b417490e50eea1dfc0548029045a09140ed820992a20822122c1fb212e23ac573422d8afe452a0edc0ed18d6017417490e506e2076c39c804f0afa026c09e41db85a24b1c34784032c2621f209ec2e9204e577c90b80d90b02452a074c1010eea1dfc05481d101da0dc4192806f01d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c3538473275a17b200dc0fb0402008c1978a6300360cdcb798af48037008c176853504ea006a07dc02301860cbcaae8b1a8187008c1979713000e008c1978a63018604d456940c381865a7c07d4135ac3e008a061c0c3004503ee01185a1065e069c3968135163203ec3be860b079a3cdcad785cf01c104d60038023065e298ca88922880ab09f41044023800e008c0a38ad28047008c0038b0306622e0a011c00716062a7c0ac802300aa2eec1139193065a2fb202ac00706522c0a011c007028e2d5c0ac8a9f160605d40eb8a3703d62fb43b98bf30b3a008c4578bba8047001c2698999132a1cb43ea87a504fa02ac011817305de4b7c3e187c50f3647d447787d1026a229c17080552e2e47aca9c81992cfd07ae003814716ae05640ba85b90b7a07ac5dd822797a21cb40b187a483d7001c54f87730a4e2fca0bac007028e2d5c0ac8b0302ea5a7c1948bba82eb001c0a38b5702b22a7c2c8877d0ee62fc45f98175177607ac29f852683d7001c5f98b03153e22bc5f64175800e0d5c0d395c92ef21cb418c81eb0c8a097c95f4147800e05d45dd8a9f160605644ca8997019a2fcc1138bed0b121b940a34227800e056454f8997019a2fcc2c8853f04c905d60038159153e2c0cafa8bf30ee6001c39394bb0de20c9c1779209044e2e0a0acc007153e2c0c100815915a605d4aa48bba844f475c5f64175800e089c5f98a9f02b22b4c100853702e9089e003815903c22b4c581804d0009030e0618007045a0cbc1008af50416298c9148b1905ee0cfc70040c3800e08b43a9832f15ea082c92f82270f0a2b4c19f80c2845b0cbc53182012b6257bc45a885b2e9a4a7c35d8227065e5c4a113c32f1632082e10581b3249a089a105d24d000e0804197820b140a2b4c29a9359018a03cc0f584852baa1cb443182731956216c1cd8b10844f001c100822112ee2b4a105c2271b2a082a113c007040214d419781eb041608841138b110646589a113c72d244a1bc4227820084430cbc58d420b800e08040ce8ad284130cfc17581730ff90806003927717dd07ae0038a3483cf001c0f3418f85d6063a0f4c0070009078e21d910f2f3a57220efc03308a50566003815883b3001c35441bd8a961b1c0d141ab8ad2069cb6f41a3800e0d7422d876e8317001c0f088f482ff001c5838487161905f6052938f07aa21a20b8cef30702061a0b3c00701ee079c1e0414f9f420f4c7cf4101877a3bf2076c007160a043459040d9800e5cc4247849502e1035e00380d68197001c0de85ed065e2c64595847d11cd02f60038753017a0364065841a81b3001c17e80d68197001c59b8b0b067e032c00382fd1616289453540cb800e2cdc585833f125a017413a928f0152169c0d380e31b2a0d5c9a28edb0a3205f45b382410e5a1e4c004807d03f61cdc4b08f7d0e86185a061c35704ea3ffa05ec0070e422c2a02ec00724bd007600e80358bbe519a00ec05d006a007203cc00700f1028e00381e3057501e60f082ba80e301bc1248e630d623972037c84f0a1a38ba01ac05d0e82001c02e80350e0e07ec1638c810c1a136c39f87390f0a013c4bc90e50afa112c224809b07520f94bb583e7044a081401081a303c60a3a02ec03503f60b0416384db02620f6432a85970e7a2484003813107b232043f996df0f4a081c0f083b2806b001c30684db289e002401a805d0b2625ec288851300de1cfc3c286ff17ae1a3a037c00707b258ec4a381e11e46091c6f5405da9964b1c01a944f006e0024306840f09b6165c02e84e5111e02a4a6286e700e2018412c820d00de38d473086b11cd101c600394cb006a165ca27800900ba1394a6286e70faa086403781e11bd501be00382471d6e0c6c76240618c2a271c1238d8f093a406202ed2c7006a165c306873f08961a3c3858047800e1b9c3c28359151100d6070801d8e7e08d200ac949094d003600381f103ea0032003c007003a018400a40299cca09247194007802a007402e834b008e50ac2ea800723b63d0c1498312800f005402392c7006a03640378079000e007402e834b0052048401e83851f2e0e7a023c01500de001c00e805d069600a408e81f1044e00d406c801d00ba0d2c00a83a10572476c1894035802a01bc03c8007003a01741a58029024200d4023824b0572183c9038313151211148ed4047806a00540378007003a01741a58029023a07c4113403580e21bc42708007014602f4023801d11ce00d48f140bd80de001c00a801d00ba0d2c01484e1014601c403c81211fde0ab440b4079800e007402e834b005204740f88a93044e49b2038c4e100de001c00e805d069600a408e801503e21cb4051847b044a50ac6ae926d040e17541b6837280df001c00e805d069600a408a80150422080413482710cb6476c3658b9b0c364294ad286a480d309641d8405781d206140e84015802a00764428006802b07ac02e8057002a01a400e946280d3017402b80150e5a21ec77992172e0e01a41ba8685057a1d22034c37100e20b3202bd73f000d005602e834b05ba017400a80570052001c1b88071240e2a2403c82b3153a3bcc0b484f324f2460202bc56101b621c4ac3946709fa03bc02b402980520dda02cc03101b5005600a8bb7168e25bc57681471515005602e806906ea01c49038001002a2b3453880352276) (q (ReplayFast.packedGroup 6 0x2c3213cc00717150996003878484c7001c5684251800e2d7a127c00716c1092e0038a74848b001c1af4239800e2e3a116c007178908863be874c8177088445b8697017603c6108826c8177182c0ab88b7046a1a5c25781f1007a03c400b80e70175055e25782210da21b1420880e702ad089e82183d1208d08863be946a84170a244484209937e0f4c09b41eb83e22abc394859112421d2a0aec15d003504e609c9706827719cc09d857b041244e477984b703d64b1a0f9c00703e5082609d8201251a182c104800703c246cc0d3857112c1082661582018276023c01f80b9000e4b1c09d808f086a0804946857b0af2182c104868b04160e0412f81a90c9a2af2105c007251a182c3268cfc84131b6c5a2921708250806315844109b507ce0f08c2a827719cc09d417b800e4b1c0bd8c81087906e625487f683671984879413b800e06cc96381b9096e04ec25f843102f63204212857d07b21f0430792c70dae1b3c11a81f111b61ce427d8207228e089433082c522ed06e609d913503664b1c0dc864703d7485c3e041b9827644d436d81b3258e489438080b2836704ec77941998da200c209dc13b033207c430788db0d2218f421a84410db5066609d844102d3061c04884fa827704ec0b4817b89b200ac3e04169888211ba09dc441085a10fc2be800719024b1c66240fb800e03b407d801a8033001c79880191dea0aa400f827b0f1604ec75081690dea155c5c58b3d0a6e16141c891c702f6028406280f900ce049450e413b800e006477a82a9003e1e2c13d83db028a450c0c283551712358c37a8b8b08ce047c0418f3f092a006a00cc0070032051415583db04f61e2c1aa818524da358c7a4821b0be9006600380191d4205a4410880900821bd4010813b1e4e0a6c2ab801f04f61e2c5c58b3d05ae494a0bec17d03130fcc00d4175800e2d541af82e882db001c57c832f177d058e2b285770e9905767a28f3f079e3cea0acd4bb071e1dcc302872e82af001c3be837f1a89051e6908f22818f24840d0404dae3e24dc23d4043800e0132011c007225d00160038005018e006c01180f5250a076402186790e3a1efa021c007000a051c021835d018e006c29c928503b218dc393876f0e1a1c3c0ab92912192222445191c10e2a0b94378848902ee26840764157800e4a1401180c7028e0014021801b01ea076416d87be828f001c00d8005018e008c07a83af250a032c1ae81d90e4e038c3df8edb03e60bbcb5281730e3a1f5c45191f10cf20e2486491c90ede233490c85950a221494387820500ce13dc300895302c6010449840058642001206ac007250a031c393800505fa006c0a3859523ae03542ab8291063e076413f86372055051e0028321000e4a1406a80c7000a0bf400d81d90c6e051c006894f1061051e003801b2cbe03b482b80fba0b20e2c35f40d58e4e4674b5d40c78ee6413c00380c70ee603548e494bb071e1814002801b0086256c00388e912260034bcc891e81ab52ec1c786050ee61c9c8eb801912b5031ea5d838f0c0a1bc43b992850e4e006c4ad8007065e0064499800d123e475ca008926800b03ec0a380fb06b65c7c0668005018e0bb400d88e72382228c445863701f6069c3998023034609d4065915c818f03ec06396f3000e03ec00285a9128e149406a81358656007a063c0050b5203ec00d832f028e04d45078495018d04d607d85a90036125c063c00706b64d64b8f8e8b034e4a14011815d04be133c06385050c22182409e40fb800e001419780fb246a04d420d9285031104d6197890f026903ee002832f01f6008c57c40fb800e00141978a5f05ee006c07d841b08fa1c8c431928515fe18dc96940fb865e075c22f928b0f222be457f8f6114bd0016003801b000a010c07d8af3021a106c0eb845f29761dcc37a8823177e1bc454891c902da2ef207dd69f028e03ec3518007003603ec33c81d90f7e1c7407a40fb834e1ccc0d14005800e0c7400d800501f503d600380f5160d051e1ad9236800b001400380cd0f7d001600380f7000a03340038879161503ee0038af3021a106ca5d86f1152203ec9d28bc50f3618dc453871881f7001c54886930eee2efc92e839c81875e74615402381e6051a00dc0070036030c07d928515a5006e00d91c5004503ee00d8023065e2c6401180fb000e06cc06181570036008c197877712322bd49328a63162a0bc40ac40c38186088401141598d1a0f6a0abc01b0186008c1978b1916365a8c105401b800e030c011832f163605645698157003605d419b8ab715e905d60038023003648a40ab8d4d040105660038157003648a4100849b004609e444995d482af001c011801b245209e40ab80c300460cbc58d8919297603343788af505da5b0a0abc00715a6030c011832f1636246409ad4bb0b221dcc3b2922c8037001c011801b15a6030c1978b1b123204d457a80cd01f504d6190802281f70674100401b8046030c1978b1b0d4e03ec00d8201003e14d41ae80e314c6051c06597330b662c54431831f0b2a0ce45b48af48037001c01180c3065e2c6c39380fb040214d400d8a63026a16cc431885b232a0d740718edb2d0e356c3788145291a055c0ac80d52e250566003835d0a4a1d7c8cf91a682af0d74433876f04e208342f44147897606e43518156826b001c0618023065e) (ReplayFast.packedGroup 6 0x110e298893507a2006c31f83f2887f047461543edabae09241f644318a2a00acacf43edabae09047c141e987a607a411982491f910f061e183c108ea0fb211fc3d5079e368411f8d78883b0fcc00d8d4b07aa0f3c6a441898a9e062220dc5350a5e2cba20ccd9b2025053e0a78d74882740041e990088823534c779873b2dbd102e2df8264881315440068403880618fc46d44038b7a43cc46d42e79b4e0b9a1fec9bd11b60f3213fc13904fd0fde3a181f707ee04b421d8a7f01821cec41a819a87df10bc05b8655221e07d42fe80ef21f20c344c684d1247e2102093c12706c211e41f6c2b3065e2ca2144c5b7234109fe39f88c305a20a24755407f80a609cc13b827f00fe02a21eec65704d90ed62b582f90ab90ebe465821e85b3476c767427d807e43c413e414b84be03ac0f0812480f3534c3e092c7008a318426d83af029601e416c88a0875f14fc0f04231a9a6182426d866d025204bc68f83b311aa078411880eb0edd0dfe26d843d04460114476436f8c12195411796df00120be40ff418f8b7e12f42da91e50ee6063a1aed1e528cd0d2e094825f0dbd0d0e32a85fd09b623541d18747173604a419fc5fd0da612e433b43398b2e13ec3a74337a7c2099218fc1e7051d06ce09483e50c0e1b1c39f831f02520f9404b963b0caa136c22381b30bde1cd474a432d98ae15f218fd0f104450bee16383b485d30c7c0a442db8d3211c2092c12505b50b86283825705b730d402942cf8b7a221a165c6d10bfa43aa148c04311c909f69678186849f4b3c0608743197a2784280422d8492357a0f4c8392009076631e85ee83371e5450f4101803618dc029849906a61b040ac810109465a1479e418f8152431c00d8637137a5a1496841738b4e07dc4d3408987a6006a039c4d9181501561a5824512c1014e02a805305220ca416d405580a601cc0f4829080a70764197805500a6284202ac32f118203340c740538112063c02981732c3e0ce43ea827500a9063e127819b00e60cbc5068535045a284404481e72dc20ce41ab87d51e520cfc0c782b904823ba2127c19b026a01ca116c34303360c84039419b83360cbc3c181d986420d0a0cdc19b06fe49340b9419d9b820bf20b9c0270659056615e832f15ad03461ae9237004f03440bc82e911ce160c05485350b5e218c8ca885b10be47d40ac832f02e62bfc07b819d066e5a1c766824f0be600141e183c72f2e135c0138ab082e7034447380a90a6a05640bc82e90b0603dc116824f000a316c1e183c704fa0bdc2d7885f10c647d442d919523d605ccbcb968709ae0764170422d81a2239c0ce815883b317cc013415983b20346054836f02b20cd43b9859123b2006c1e383ed049e52ec378872702f20ba417780d1065e033457f91651daa1f641ed90b723ae5b148d840d1878e093c13f80d121aa1c1c1ed4179815205e42c783ed049e0b3c17d83c706de1dcca5d82cb0fba14448d8822d256e211c48683da845b09fc194822c86db1dcc054424fa4f6093a167c0a902f20dbc066417982f207660ec805d049d05e6197836d065e0b3c56e81790152316c1d791b122ea58a4a8f43af91ce0f1c1b780a92e6625e41ed42cf833a239a0bcc17901520fbc1ee88e7015200141978add003614cc59580cb0b66217c86e88370a8e156c22b417987de239c00d8533015200142cc827f049e56ac42f8863106e0ff40bc86a3059e0ebc22b8553103d0ff613f88e7003614cc054800507fa093a1f7c8e7003614cc054800507de093c33c827f11ce0ff6ad5885f21ba218c42d88e706de02a49d7822d19ca4f9c399870d12f205dc1ed86f10fd50fbe47380a9000a0cbc0ce8adc87db4ddc00243eb865a1234174cb23065e0ba2150c00501510426532832f054103f641f83eb01fa042474343eba6d63a321f3cb2d065e0b220abc54307dd02ee45b80bb02ae061a1f2c6db04be08d2003c0070b910b0e00382c280ff001c03f4387800e0e1a1f0c0070dd50f5e003864c879b001c38443c1800e18d21dec00708c506de00381b68767001cb954243800e090a007c007001d0eb600391b28753001c2f243a1800e1efa068c00701a10abe00382ae873f001c691416b800e05aa1cec0070b150e6e00385868267001c099438b800e11a2039c00700e50c0e003830286ff001c1fe419b800e066a13dc00704f50dee00387ce86f3001c4984377800e24fa1bac00710610dce003865886e3001c947436f800e24ca1b6c00708390d9e00385aa824f001c0934361800e2c821afc0071c0d0d6e0038e4c86ab001c7634353800e2d8a045c00701150d460039142869b001c902434b800e2d521a2c00715290d0e00392348673001c4fe4231800e08c2196c00711550c9e0038b4c864b001c82c4323800e3ee218fc0071ea90c760038f508637001c3f74313800e43ba187c0070ccd0c2e0038bfc85ff001c45d42fd800e4d6217dc0072e850be60038c8085e7001c3b041e1800e07820eec00703b9079600381e485e3001c17d42eb800e2fd2174c00717f50b760038bf885b7001c51642d7800e2c1a16ac007170d0b3e0038c028593001c60242bf800e2a8a15ec00716b50ace0038c00855b001c60342a9800e2692150c00715410a7e0038aaa853b001c5854293800e2c12148c00714050a2e0038a608507001c587427f800e))) (q (ReplayFast.packedGroup 6 0x19043318121008609444728373150e0af2025c0bf0a7a036c2b081170caa0cfc11182590622051a009c05d0b2216542cb804b017a01d47798741276e00a40688013004e035c71783550cca03b41b9829303f2139ca8640d7809602f42ca8597027a01742c8857f0492035c5848293053a06f4a20801b10c212b4417926b05ad035e05e804b01ae052414740d7817a165c2ca859100ba3bcc9db80d10026012c013833100ea1d04014823509b615fc14c84e309ce057c086827901ae07f42688264821b0434a208391110221841b9855b105e2492068ce290492394a009c5910b2a012c05e813d098a516c00d805d0b2e15fc07d8325064616b40218861002605243e88145037a54dc14940bd809616542cb87430e8a396c0989467005e4edc8f28e611caa131400d87f707a6085c6a1404b8b2a165c05e8e351cb60f6409894670e8a00bc9db91e51cd6398472a86c90be639a43fb8217041a350c70583d3009654e442c9546817b164405e405d8b22165c02e8053017e09cc71a80bd8e860c7a044ce4f1a7a395c1f9808880bb017405e802704ea06ec197826b017a009c13a859723b60344154c4211f9d02f62cb82a900b202f48ed87451d9d0aa619785970e860aa48ed826b80aa09aa154c0d10213201c7e740d1824233f205ec5950b2e01643a493b723b61c0c00d839702422404037c6d30149017608484db00ba1dc4068874507b101762c8857f0b2a0cbc084841b00ba16b442f914900de378c021832f0b2a165c26284b3003602f415481bd166656c4b798afa85530cbc59295b12de62bda0ded3cb169605143788298817b23941b9930315ad01be037805d8212164419780bd00ba2b6a068c7710bf6396c3648992817b164435380bd01a22cda084c5910b2e009c13a810906aa06f469087431c5d06f66f381bb8e86051a084c02700de09d46ed406f8292510443191950a56004c0a285970376009c0378108837751044319195260a0e2429585971252006c9e58109a5da04220a4c013028a16442ca857f02922cbc58485b110c646543ef926725d9052619782ad021a543447240138b22165416c814900260cbc08682ac802705242ca859705b207e400985910afe15a42b38b2f161216c49338861105e01bc8d881bb0e9234840988663037a0d9420f9745166506ee2c8857f0b2a2cbc2d88b090fbe1dc4599832b037501be2bf85b110ca222c33282752d6a01bc33f41498b2a0b644728149055101be0a386790c5e1d0c03742a98b2a164432141498b2a23942c8857f065e065415685b110be4374198814900d6165415488e50b2218cc34d85f685b3004c14cc5950b2e0a643a18ef3276e26b214cd467276e1762009c5970e8a1d04690801305b21eb2137c115046909ae195827a849b1db41328e42844f091c1268f6284270f6c2478b6a841717bc468820a83e7089c6ce40ad84da09ac0718244814b25946b1403b80760a640c386510ca602b42f185e70bb6174ca6982f5072a0ef401385e1197a029498c880f085216449c7968503e64764863937720ea1cfc08a81ad04da09bc183821305a60d148374429830e02944618126877b19a40c343958532534c090861c85eb061c2f185e70bb6534c4618f428077534c01d81870bc6179c2ed88c3049f093c2b042cd8926121c58e4299830e534c142c5e30bb6266a0f9c1870ca2194c2ed85d30bc232f42be4171804e010c1de40559de6061c02a8935012210fc0c84069830e01a411140c3834e0f8202ac1871de6024427d921700aa05c4061801b050a0fb41e983d110de14c40f987050e0214241d1845704c216fc61541f3830e3bcc04884fb08de469424f922305ea445cbce811705a60c1484581f2850b09f49e79222818705c402a81871de6024427d806708de18ac17c80c3007e03042cb8395085a4a5c186934b035225e431581871de602446d384fb0182488c3808ba50b2e115c8639433022a0a6428482cd04e2188414240c380aa061c779809100ce18ac2149117235a030c1f9822b11bd030e0618ef28853061c779809109f611bc17c92230e0a1c041d28429096a12e4ad383e0874b165c1f6846f0c56456c221896c82e301540c38ef3012213ec033862b02e204ec8a2922507da1c143808297003612dc2768954852f0f4c1e8886f0dae14c20b8cef30186019c77981870122030401f83ed00aa445c8d6862b0a620f4400d83f3045618ea02ac067030e3bcc04892c900aa05c4060803f07da0a5c29886db07a2191c00d429780ce3bcc0c3809102e2030401f83ed017e0154262801b07a621bc36b80da82e3019c0c3805502e2176c2e990e508de18ac17c813b02a614ec8ad83ed130e1b5c00d83d310dd04e62c8822080ab04e402a845702e202a41d2818721ca3bcc2298297017d115e13280da852f061c77980910b22098414b90c688a705c405483a50bb6174c0c390e50c56165c0a98265052e49621d2c01b1bbe18dc43742978b7e075c2aa41399de6061c04884fb0272488c88b8f43052e0b4a09cc38f01b605c42f18ef3030e024427d921708de0be43a0854d074a1af461580db1de6061c04892c905e604e40e0811507c10bce1d6876c82730bcc138821302720b321d2cef3030e439404892c90446095c12a876f0a2214842388c2b074a1554227c3b1004d0e9609083a50f45) (q (ReplayFast.packedGroup 6 0x4c30e81f1007a49b4381802b0256086431f82f9016a43e41c9815307ee09fa025c00b07e610ec26289bd095a25f4025812f0e76378446d412f801610ec009861d025700ac0b8404b87e610ec23980a10026476c048865509f6173c88b804b0e7e324409587f105a60de2095c0031da214541fa40a7a39a029c1208d5307a63baa053ceef04823c6a052cf8704824022005c28f0cc623d400981f90016246c86381510152006c31b804306a60064b7684bd014e186442e815907f611fc33e95bc803318248f286771bbe0ac2005cc530c960aec05288f50c12004c396812b024a097c1d1825b05c204bc26d80f70426002c02281fb008204d400c8219047e11848f2934b0d4e267c36a80010036053c6d881db21ea364a11fc8f509b61cb41098045081e19cc1328060803304bc11286d304ca0062109d4c310f6242a095c22909b600dc3f094fb126e23b4143887b29d204ac35a91e508ba335a052c8f509b6004cb6f963b0e761cf40048017014a242a0fcc8f50c12136c00985a701c65bcc0958125041e086c01b89570b96009428c85230a4a293c316836b04d9078ea33826519ca078a0f9c2e10445078e779801b2d0a18dc96841cb88665ca20dec3f302aa006a0ddc43521c506de31b802683070014012417f8382070c4464171807a49b417c884c82cf169c17e802309aa1464560415582aa022411e8d7a82bf039c25680ae828f1dcc0a341559cae08f47e641498582513a0a3c637015104ce009874f2136236c0fe8374822f014c240848d09320fac05d8e9f05d504463e08707258d0436bc9840527ad04262d085a305f204d4084833105aa120c13c410985ae120c14e40fd82fe0cc415740fb857a0d2416440c991be18fc26e8902816302c4064832b07b6084c46340c986ce120c23c82dc816302c4195836705d6123c15940b184262ea2057d651137a53941db8013218211ac9d591110d4615dc303860502ae04ca03ac48709260b3419782ea805f07c49db92c70c1e100c90b401380ea16542cb802f276e004c06480af0162006c07c83cf01a103e64f1884e815f01d42cb8013005e16549db80c901da02bc8ed811d19f903b623983f3003603648ed823f10a1032605780750b2a165c01793b70026164410d80b1003600b401380c901b303441e880d78306108c21b40d181a2091c12990048193086c239803d23b6051406086cb1cfe5c32058c02f015e01d42ca8597276e004c23985910aca24a4013812727be4cbc8bc825f04de05c2057c0750b2e164405f831e80eb165c01780130b221d0c03a8053017e02bc00d805308e604c48f291310262097c07e40af892e12341b04075805e1d143a185950b2e4edc00985910aca01d405780a50036182409891e508e604a412f88552c3a038c12d83c103e60dcc1a4830a815f165c017874300ea04c48f28595276e24a203ac02f0c121d0c2ca8597276e004c2c88565007a476c98d805d0e06006c23984910436101a02ec473004e4eac2368126805f004c2c885970aca00bc02e874300ea519c08a8031004e049c997802c80eb02fca33405d8b22165c02e80bf0605017601780130b22165c2b28ef30c56061c7a18a7f022a04740488021126a00fc1f683d100364cbc0938929004d00be615801308e616442cb87430062519c2b080bf0d3a009c98b8126805b006c06c848b06c1004e00980a1005e3bcc009802f00ba1644016807502460284147402d8026028401783d90e8216542cb93b7015e00b414740af848e094c80e9005014208d44d68ec1035e0ad4692827b16123f9419082b915f60f8c1828363019100b62cb8591002600b419780b101da0782016c0130142164401783d90e82091c129901d0b2a057c7f282a500ba159c2b48597015e046c74180870306035c9db900504f60b141f1802d05da2c22016c02701ee17e40098253048e16442cb84e3005a0bb43c7829c805b0d8401683d30cfd02be05082470306094c9db8053063a0e2cbac80af01f20cac19089ad15ce2bdc78e8e83061e554206bc0130142164401783d90e8216542cb93b700ba1b5c06b824704a6106400d84c503ce3c7206bc0a107b21b5c1298247042e044203ac0a1063d00be00980a10e861d1403a802f28ce029610d8217037101d63a18013014216542cb93b728cd00be00987430142519c00982470e8601740508597200e01d4017813080eb004c123874300ba02842c885970262363c80c91e507a6006c262816700a50176009805d0e86091c808405d8026028409e40138b2e01740098075014a02f402e801300ea02942cb8743021902962cb80bf0b2216542b48121023e045c0e580a50e861d140f183ab074245fc1e2856101f63b4c8e4821905de40f2052c59701ad01d62cb8013017e017403a8109021a048408f80a5028b055476740a58b2e16549e9801b028a476c32a80590cee467405241458b2e16549e980bf078a010c191410d872e476c29e41098b2e004c05f87430212047c05e41098e86165c009807500ba02f43a18597017e16540908cfd017e4f4c00d91db126a01541f6829705d2009c19881b680eb165c00980bf00ea1d0c05e812101af053467e40bd8a62476c08440758026165c05f80bd00ea047c34e8396817b16542cb91f680eb004c2cb80bf00ba16442ca804b007a476c0608ecf072e) (ReplayFast.packedGroup 6 0x1b5c13284c927c60b6c034c3a321c9011e39c83d8802f010c01682351de618ac00180130e9e1d2439384fb0012025c02380d1002e006c02b80f90c06086c46d81290c7a102a02bc3cf07a604f409180d6802f004c3a787290e56426c31588df06ea000c0168235234a1d24009874f0e561c9c39484fb0012005c02b862b1de6010c023878d077207f446d40578c56144c2a181e104ca2504262863b0c71012e2a082a2808f1ca439580130c1e4edc1d392c711b60bec46f808328d1010e0168ef30006004c021874f0e4e44d401284bd03c1010e11a8ef30c56010c32f8163008e43a44ce801c808f000c212811102764b1c00e87011242020c2de88df21e5010e779801308965dac088402d800604740168047030e012c02b8797058e08947678739030e532c05b81490f2e18ac103820512422514021954b25d624340ba4057805a011c0c380130e9e426c393802502e9012e02381870006045431580130c060844025874f0e520f72025c04b008e061c3da8211000604543158a971241012e0238003023a061c10c80e90f6a00b431585db0e56552c09980eb2996063402b8679121a0bb4145829f062a092a023c02d016a000c090862b00260ce40238d5d0e02012c034813b0016197c2224069805a000c0908115016a0ce40238d5d0e02183402585091002047431580b7042216dc31784fb242e052400983b50e9a1bc40138069088a456c32f90e5151225b41d188df066a099400d85bd0a72531c0b7808d04ea34a2046c53923921c54269889b113a47bc85b82bf0f420b5a034c02d0006048408a80b50672011c6ae87010c1a012c284811d0c5602dc10885b70c5e13ec90b8013076a1bc41c48111252e237c1158271066a070c0f0838f00d2472429796b90e2a162444d828304c657a41454069865e0c845678b012cb2297a025c02d016a0ce40238d5d058e000c090811d044a0964702844e808f00b4001811d0242011c111806904b2381401340478006047402a8375198a11bc01680b509f602dc3158047252e23b402a82f12849011e01680b5067217fc001811d00aa0dd449a81210a62331431583ed22b60f4400d8683074a1bfc373957b13562512016c003023a04540908013017a00b404884fb23b6030488b874d0e9e11bc02a8cc5126a00fc09a83ed07a2006c3cc8047044200042558331053a0b5c23b8292808f000c090811d07e63b9c2ff870b026a0dd437881150026012c1d98047267a02c2025c0a12d424724768839d0736064c33d402d8006048405e8a7f023a04543158013030e28a401e804306ea0be4426872b0e5200b402580271d9e0234053826701d9029e017827c811b061c07883b0809718ac3be800b0dc100b60098187007a28a4001811d14fe010c1ba82f9109a1ca439580c1024202f43158145005a1ce4013800b01da0e6417d93b68017180c0ec40038006002c67e4043830e18ac009872d21360524448402d805a1904093400b8006002c0a68003001602d40258055014e010c25c818302260ce416394cb011a08b437d4043814e04b4001862b001602dc56280030096015400580a7025a02dc05a811309f60ce416386f704b621ec7948043064e0ca41314113800633f2053c0030096015400580b7016a18ac08f821b126e020c1078cfd09be01540fe82f90c56004c27d8339242e052438094cb022221b48ad887b12da050c12e81ec8097002c05b8003016a029c0258338814f000c00981870f2e01de84d83748097513c61540038016004c0378003009602d4053963b09f601dc08984df0352324487c4113816a01bc49b410f85f2137c0d4851f10f501de05a963b085e00cc08f926d076a01dc49b887b11da137c28f40a7809619cc00584410cea02d40018033023e01bc009806324da0ed410d8217126e020c00d84070127137c39f884b1065012e0058003023e00cc06092cf00961824041821b042e54d493682f9011e024c53f8f43022601bc009815d0e761cfc83a83cd0a325c1c0cd81cd0521012e0098cbd13c241d439d85608007002c03780a10026012c00d8003012258ecb79810f222e476c053891b08ba0164021873f06e205641b98f7326062392053c00b00de000c08791db0caa012c462801b0cee17f4053410f801601bc001809109f658ec21d867302f202dc0968ac504b6137c0d4887b21f2530c084c109194501be0068fbc8007002c02588c5000601bc33980c1007a016436886d502f901be005804b118a006c037843b0982012c00d802700de018c31b800b016e004c21d83b524da19d4462873b0e7e0fdc08789af058a009c046812b04ea0bdc7f68feb07a2360a095c04304c60ca419389851121043e0218f7311ca02341c6821919ba08cc784408d86ee0cbc1a6406f8006002c060803d0c39000e0058009016a093c00580b500de26f4b86808f011a024c025801b002649b430482f91e8e293c46d90f70006080c2188233021e051c6ef885680df5c34005804b118a006c36a806e8097002c0258441075600fc3038fbd01824b3c049808f2e1a13141fe404b8026431c005804b0bfa04ac0fa80910caa58ec27d833f025a44ac12f80df074604bc048963b0caa07d42fe89290c7e0ecc33b823b2b0e0df487c412fa4da18fc1a388de8257012c095872b0e521cec2b081f111bd04ae02585fd0016)))) (q (q (ReplayFast.packedGroup 6 0x1261f980490035013600a80170006048408e804d02fa49b439f873b07e6006c08a801300a208cc1018171081e01ac032826d044a1d8c16282b904ca019c7db8fc71faa5a0c7584065802e49b417c860903e20834102806480a3005400b800302420474026817d24da0be401e873b07e6006c08a801300a2193c336826d109a0834681932719f1014600a80170006048408e804d02fa07c408a8f4700a201ac0468945040a59040758086811b49b417c860903ee024c1068087ace20912035c01724da0be430481f1000604541348197041a0196049894480a3005400b800302420474026817d24da3d1c17c803d03e21cec1f9801b022a01940cb926d040a0894162873f03e259047a38979070e0144189806b00ce3372032c94508b22242028d26d1e8e02d417c803d03e21cfc10296410b6e08941898309058a019c7f190172006349475f404d802e1cfc39d8003002a047409083f30036045400981f50122443c023803d24da18248f2817305f225e42178387004e043c4a28973040a16dc112828901de0c3417282c50a5209940c4862500ce01940b7804d06ca0cf466e88e4809b47248f880fa808f0fcc00d8047014a01341e88d8b048235b2026c9092005011e1f9801b008e23f41ea88f90825011e1e783d32231005600b8003002a534c9688655008e006ca33804d02461b54028805707a6021c3ae40518c0e10cc33b404d802e0054a698c570026060402694670e765b7c023801b25a214141e7805700a204a412b80e701be0dfc0d989f8810f09041238d3480af089c4598e2880a30054026801729a6315c009818128ce1cecb6f807d001d0136023801b002a4b440339466808f01442618015002e534c0288655008e0132028c083002a534c0f78128809b12e42628676808f020c00a94d30026005c62b818128ce1cecb6f80030cde19d4303815f07e63b4c66b811b268a062a007d4d303160d5c0074015802a020c00a8017009a04c402384b9098a4792023c047009a04c400a834b088e04a412f802704b60932026c047002a00ac00b84db0006004c39d804d0ce613142c683f30252530c9db82f9011a46fc2a0857d013230ca026c017008e005401586090006004c02684b9095a293c8f2867718c243dc028948905e60992028c01709724794630802b0026182433b90f7149e136c001804503964b1c8df83ad17c1013600b873b008e005401586090006004c2c683f30252530c17c808d02f61bca023c0150056005c26d8003002616840eb84c3247a150c8ec858d0e761cfca61808307760fcc223812921e600bc1fc88c3012a220c1be81ac805f530c30493b70cee0bec41d90f6802b005c00d8015005e013402384c70ce60d2c87880510561011e026802f002a005c0138057097a479402382b080af006c45087c10c6e0282026c02f002a006c00b84db0006048c01b81310caa013401380438c6e010a026c6090dbe1f240f59032805f005400d801709b6000c0f0813100860354012865521e2479401781230fc2085c3e48921037100be30a83d3005d005600d8017009a005436a81b6808f006c87891e50411005602680170e7e011c70f8057042e1c4c00a4071837e05fa033c77d028d015e026804718c2005c39d801b0006004c09489bf07aa06f402290f107f204ec0e0814703c101460aa83cf026d011e00b873b09b6000c00980510efa011c02b4051809a006c00b91e5028e0272026c0170e7e1cec00d800300260ac403885a1297616fc3be80a923ca021c028842b02f6011406992c70f82026cb6f830d021e442c162804c80a314e400b82b10efa479400185bf0e76136c33180f70026217414a90e50142019c08c87e1126e21ec12e8051048e397c3598e5680a338b44138f991d02014480a40a18142091c024d0090092362a050c0890ffe34fa043c257236d01c6001808700e1022e1d1808a813b000c043c18303c101c60098003002e136c39d82b1008e479436a80578252038c0f0404987a2400a023c6550fc200dc10782f903c2001401280470f4a08ba023c1a50059010e3139018805f363c1238d42805b182432a91e5013a1b1c0d84017805a011c0178017098a0f94b3e401780ae00b40178047002e010c0018013004e0f641e18ef3299608d407b808301ae028408d84ad014e01c412381d504a6341c7608e83035e012404394d90f3a1e7c3f287ab100a55147cd8255041a0f241f1836305560a7416b8333019e14d422a859e814f08d4779804f04b20894163837504ca57f40f040a1846a34741d84057805e005c016804707b21ce411a81390986009c1d8825f2cf900be00b8013005a011c1ec87391de6532c3788043000618bc10d80d700ae04e426185bd027a04a401784f701ce08641f182ed07360e740c2828080af005c016804707b23bcca65800300ae513c1ba87990766434c62d81e080af00b4779821b002e004c1ec8739008608d4027800305f2015c09480e70b9e15f4046c1c103c1015e01682351de6005c30687010a120be4009804707b21ce4021804f0006046c25685cf0afa08441d68270808f00b477980170c1a010c11a8003003643c4068805701f2086c06c813d023602340238374811b004c396874d0b7e1b5c13290db0745011e00d8ef321e2086c06c813d0c1a08d431580130e021424023874d0b7e) (q (ReplayFast.packedGroup 6 0x1d24394860d05c62932007c77d000e000c18f40078006014c339800700b21b4436a801729a607bc41e40078cde19cc00180530026003c00a926d0002530c963947506620cac004802508e61b5400380e101fe095c27d822500c21d2c172829d0de224aa003c00106560cc43398003247a02ec60f801b00a60b5c149800707162c240cf852c804b000419592c70006014c0138049183e0c6c0824015801e19cc0018053002a1cec3be86d5004a13ac013804521e24edc2a083bb03ce00bc15d402780a60fcc0248273048e0b0c04440258ce6005e00180be802b19cc00180bf001e07c40098015002e24e200fc09701fd006600984fb00a1005e0018053002604c407f8207012e13ec258400f83e2004c026800e802b177438081a0801f1b4c36881f10cd219bc0018053002649b400092c7043251d4323863d003617bc0d086e71d6e041412382ab001d000e0098017002a17f401884db000619cc33486d10da6191c31e804d003617bc0d0800120a61b9c3ac93f50032007c10c8eb7048e003c14d82ab1b8d007e00a80170332000a00cc21b043a2a72007ce411c7e0f4469d40038062136c00b80150bfa003c10d801f003219548f2802503fe000c008822f12f2037c132818f0251009600b800f0032479432a801f0e7e005410c8027006217f40098009008a01045a181fb045e29e409a802504be0e8c8e4805d04f61fb4145405d86620d4411c82d50cfa37441238ec2804b195411791e5043604a425e834304c9000e00b800f0032479400f873b002a086c01885fd000607fc0178129097a009201dc229021e0082017c655012e0e0c12d887b045d009626d81e102960f5c03881a28033005c00f873f002a003c10c821b0062000c0098019007607840178024807700640188015001e084410d800303c203743fd859b0252060c1df4025803200c44bf8c61002e007c39d8015001e086c26d85fd0006004c03890f70cee1ad40c1817b04610066018897f18c2005c00f873f002a003c10882190436136c2fe80030026075c3b985bf0252006431f802f03fe009407380df107642fc0564025802e00542fe800f002600c410d8219003e1cfc01781ff003218fc4bf8c6109b60094abd803991da43dc105402f808a01045a189a913821f7a012c019002a003c10d8031003e000c2df81290b7a075c4bf8c61002e1cfc39d84db0026148c02f83f1008a00bc47683f880330054007821b0062007c00185bf025216f43b981d712fe31841088219002e17f43178019173659ac02f807910ba15e4056813f0829007e0188131002a003c108803109b6005c2fe80130caa479400f801d0e9630fc393872d0cae009412295fa803f005410d8031002647643ee84bd0f8204a43bd885d04b6434c21c400f8062519c00b80150bfa00c4a6986550cee004c62b8181004e136c001873b0e7e5b7c007801f043e0b9401c85050252031412f80e304b6039c06f83a304ca16f401d88df09ea0df44658316807718bc00d966b0a7211fc0b7815907ce1c6c44d90dd26aa06d41a0819505ad00e601384bd0972078a00fc0170062534c62b801303021cecb6f80150bfa195433b825704b204a41d184bd04c9003e04f818109b6048c041821d126e01f4282801b13ae003c4c6847f12e2007c16a4031802e00542fe803124da0be400981f1009a00ec39f873b042200f401c8003023a04545cd8649137a02d42db83ef04d900ee0098017002a00c40f8926d009a0be401e8039118a006c0018115023a0484b4289bd016a10bc260803b221d013633486d10c7a031a018c039000604540908015002e0134035805d0b4232f465182cb0062032a02ec017002a013402e8199137901760378017002a000c0908115009a01ac2fe80130bc2236c02e9075004e019433486d1034224841ba406ba22217f42368653033219da032c06f009a00e400b80150bfa18bc009805d004e19a436881a11272414c15b86f1026a0f6c198839e80bb005c00a80390d4e5a12026c0390006047408a8121002e0054009800d016a19cc21780b700c605e488781092d0a00ee310861b051100e600a863f000604740908017002a17f40098039001a02d42208673085e19b405b912b007649b410c8211025e0ed4064815301260b9c0d6403b8072000c08e801708821a0c3398179002a17f400688db00760484031910f021243e4abd837c8073005c00a85fd0076013401c82f924da32f41659586807700ac2f040398006045400b8015222259e409085fd002641d401c9519007a017416586d1007619da02ed1d900b2017429e404d802e00542fe872b0e76236c33b81f100b100e6009884c802b005c00180150242047402688c5088200fc303894d0072146c1dc8fbd0026236c426404d8006005408e8121002e0fcc00d804904660134035808703ea0192043cd7b079e0f546bc406b809208cc1f9801b12fa01947e68fc707a235f2032c0130122195427d80470e9649b44908051840e12c2026c003002a04740908049048208cc1f9801b002e013433986c700a2019403583d1014a476c7e6406b9f02476c7e34065823a09041198d6d23b635f2028c11d048208cc09083f30036045420e8051079e0f546b491db1af1014608e81211b5235ec6b5823723b63dfa024c3f30036012402884131b1101461e783d51b0d) (ReplayFast.packedGroup 6 0x2a424c8bcd201e33fc8008ebd01de056c7f0400d8046001c220843b000a018c00680190e7e1cec00585a100061544167912b0a2a0ee407786ef02ed008e00580190ee6001c00280010006014c02a81870122008c05c80a9026a00fc94e8025096a03f429840258026001400389c50016006402a8003030e024405c803f0e7216842378d132aa62b0c000801b211e051c4374023802e001a00cc007000a004c00c81690e99006600280130802002c0038003002602fc21d842f1e16171c28582428017001c00280010006014c009800b0ac213fc06d887103ea1cb43a58605017e223c21795a703ca536c054400b800e001400080030026002c00c873f004602fc00680630cea10bc13285a519ca13443f887bc8047001c00182848033002c39680050006004c2378187198a006432f80c30af900660038005030e02440058013213600040018019030e0f8411181a706ae095c0114019830e0994672835901861bb2005c007000a000c005910f00c602fa005c05506e9001e00280010006004c779818118ae534c32a80070cee17f4303804700163b2c26694670a22099439d94bf2dbd002e0028ef329a6195400080070cee17f43038047001616fc0f94007800a3bcca698c570302004c00396df0e761002003c0051de6001c21381810006569c252800b001f16fc47a400b800a519a003c0051de619d4a6980010006014c41e809704be4ad41d1800704ca003a003c0051de6001c21594d30006014c41e825b087219d404b92b504be0e8c12b85050caa136c00080a900fe12640229467006a006c1c382cf07720ebc2f74007800a3bcc33a94d30006014c41e8097256a097c1d1825b0a0a060400095a7015209dc0244005800a002c00380010006014c0548277004a08d44df873b004e006402084eb008a0da401e81c7090e041c18c81d302da0c047064041800e002c01280050002102c15d4019804e001c0058025046a1cec00c897f0006014c0028001015209dcbc9803d0946099201ec4eb03820112013c0250016001c00180050002028c0138053015209dc02640258032002c003800300a6004c0128041007a1d3c01884eb0892113412d90e515120b0496340418082001c012800300a6001400080a904ee00640058043009b077402240498152014c24c8487003612841f3815906923612021c60900a602a413b84b5094616fc092809704be58ec78f825b02023564908833d0115010601280190016001c00980410e76010c21385bf024a025cb1d825b0391010e00380410e7e1cec00c866d004a16840018053000a000405482770016004c78a836f03561f540bd8073135e010c022cd571892041c6ed404380a609dc02484eb01e63c5430485a103e207142de966b0c7e44ac2f782190e6a0d1409a95e71d720c6c1574041800e009400c800b0006014c009803d0e9e00c414784eb089244e422681c721ca01140a48316807b00640058007226a13ec2df80970249009601280058032002c00381f10002000c00987270ee600743a786090cda235400280a303ca1d1c092400583e2182446a80050056007c0ce836e803f079c15d4019803e006400086090cee194c9d58003007a010426680f316f5010600c800b0002479400f8027000d00f600c800b0002479400380030146009e2df82ba803f0064005800123ca31844bf80130c1219dc87b800300a613acbaa81c103b9006600580010006014c11a80d70032097c00f8027027a041c0858e2f1c621aac05440278016001c01380318b7e0a3a013c01f004b001c0008264803f002c00c800100060e3c0b080f303c20a3a00cc00b000e00040018053002613ac61a85bf0032183419b40198016000c000800700a613ac61a85bf02c2007c2bc8b7b0d46006200fc00b0006014c2758001000e30d42df81610b46013c11a801300321c9c35180690af90066005800300a613ac0008007081630d2005c003017e00f400380010006014c005801905f2007c39d843b01724fac0a0808f021a00ac3d9801b019612641b6401f80320be400580070006004c514801f0e72263a00fc0010006014c009874f0e4e007c13b80a8803f004c3a78727000e000400f801b22ea00941c284b504c90096393803d000e0004001860f03761024132401f80160744000800300a601b400f8435055212641e3401f80261d3c393800b000e00041c282650b7e520200cc1f124da50ac6ae85d1026500566ae874e8017000c8b140078006001c8b180070002000c0298013001647943a6801f09f5002e003800f213a001c00781f10002004c00d800b258e2abc60f9155001258ec27d80cd0e9602a4a6880428017001c005800f8002000c0298013003a03fc3a5809709f5002e0f881fd02a607ec00380010006014c07f809704be0984b1d801909f621543d2821904b601fc1a78e351fe60d8c05583a8800f04c401e8aaf03e2000c0fe8ecf017e10ec220866d02a613042ee801b11be0fca000c013000e003c000874d0e561cb41c08ece8003003c0018001017e458c000800f000e18ac00981d100161d3c6ae860d0e020b1c05988750ac500063be800f000e0154000832b066211bc0018053017e0d6c1f0829d02764264ad380f515761214298400b8c561ca4395800b10a215dc100898703d2006a007c0071de618ac009800f0e9a))) (q (q (ReplayFast.packedGroup 5 0x4d2c3a582d1070e47ca00cc001000a136c00587e1006e000c396800f0f4a07740068007019a006433984b500fe02a400d86371e35006632a800d00161824000820f0fc2001c00284db0026479452783cb25061984490400f801a000400587e105f2182401b8007000a136c001801312fe0ac400f81310efa019c00d84b500f626f401c400d800a000c007867300420064006801e8043003c00b800b000200dc3f0872d000a000c9c087a50006014c1af8102802f19a4339800100161f8401b872d000a136c009807b007600bc11484ab0819003e000800b0fc200dc39680050006014c0078017003601ec0f3801f005e040a00cc369048e08cc70b4017801e0f0c000800b0fc200dc39680050006014c3d281e52702040a007c00f0002002c3f080370e5a000c00b92590f4a077200bc00300fe003c000800b0fc2001c00284db00a6006c00b9009093225e405440178036000c00981470c6e0a841bd400f8002002c3f082f90c1200dc003800509b6000c00991e50cee26f44bf82b121ee00e40d382ff00f6051c00d400b8e5a001c00284db0006014ca6992d10caa002c2828017001e033400c86770c0e181402b959d079e006c4e5807501510066009800509b6003c066800b002e1414003872d0006014c00c80530152126400d81dd24b1006628292d129a6315c0c081ab179602a421e84990d5e006c0ab8aad11e20b7a007c017000a002c28294d30caa136c001800f28ce006433a826511aa067200cc00313b2105c07980ae802f0014005850529a6004c1148c5703021cb40018673001a003c0d583570d9a185a006d23d022e006a005c0050a920014a6980130006002c00684cd001e0d5c0798166801f00140c5400d8e5a004c00294d30caa002c33b8605001e1d2a005c007000a4b440c084db0006109cad384a5019a12d405486370035001e00284db0002000c00985fd0436060462b94d30caa002c3698677084e001c114830d2b4e12940008003094603343d4923f0429002e000821b03320014000821b006a0014000821b0006002c0f388f48017001c39680130e960014000821b29a619542fe86770a0a000c02987730152126400d925901021cb400280010436534c11484db000618fc0bb807b03ba008414687d4800f0014000821b18ae0604009841128cd0016000800302ca0004019800300a6004c00b867300c610ec220842f0436085c1da8005017205040478a5500b61c9c05482770a89001610d802b0406006c11985750ae633e467f83cf10ad00060038003017e0064011873f0e76002c3b98007000a000400180630ed6003400d844108761684029936300fe) (ReplayFast.packedGroup 4 0x77c0018013001a4534225874f21ca513c3d281dd051d0036000800500123bcc10d80070006014c009800d001e012c18f838f0efa51540548075006204f2007c00500123bcc000821b01f2001c001801b00ce0c7a006c00500123bcc30681fd000a004c03b400b8052094c80e4009801202440008003032100260038001000a077c0018013030e28a410d8009017241d439c82170731002600280130ada0be400a4007800a004c3a6872d000e13fc767400787b200160008005000e519c10b8016800f0024006800b0caa08bc04d90e5000e001426d80010006004c39d80110fc20dbc17c800f0a2e1144339833b054d00460c0832c801f026c3f0820f05f200b2004c00d00160014000800300261684004873b0efa5b7c26e8181042e083c0e7807f19a1002600180010016003432a822f001e002400880052f36021491e84b506b9005e006800b000e001400994670fe606e439e836e801f150c8a3400d800a04c40028003001a1df400f400d8e7e0014a698001042e001c1588003001a387c03f83ff0e2608f4253400d800a000c00f400b8002002c3f080370e5a001400787a5001a000c02981dd0032479436a8017173d006600c80030002002c3f080370e5a001426d800f0f4a0774325800d05f2085c00986730866109c00e89790076)) (q (ReplayFast.packedGroup 2 0x4002800700123bcc10d80f9001a4b1c10b83e3063e003c3be807f276e1c1c389800a801f003409d800500123bcc000821707c64b1c17c821b01f2013c11a800703be18ac0018013063e0e3c033807f0152006c38984b524b20fa41ef80e5226a0ec40b587010f0e4ba44c4400d800a002411a8ef30002) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43906 : (runProg 6 (evenMask 217) (s43906,get4 s43906 0) p43906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h76 h78 h84 h87 h88 h91 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s43906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R Z7667 u88 88),(R u1 Z3 1)⟩,⟨Z936,(R Z4757 u78 78),Z936,Z936⟩,⟨(R u45 Z1899 45),Z5769,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2551 113),Z6944,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3823,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u27 Z1266 27),(R Z4981 u76 76),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2056,(R Z6172 u16 16),Z2056,Z2056⟩,⟨Z2804,(R Z7113 u88 88),Z2804,Z2804⟩⟩,⟨⟨Z360,(R Z4118 u76 76),Z360,Z360⟩,⟨(R u30 Z1468 30),(R Z5147 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2212 43),(R Z6472 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2979 126),(R Z7321 u16 16),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z567,Z4514,Z567,Z567⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5607,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2330 45),(R Z6817 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3306 126),Z7469,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R (R Z7686 u64 64) u88 88),(R u65 Z34 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4830,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1968,Z5803,Z1968,Z1968⟩,⟨(R u113 Z2605 113),(R Z6970 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u30 Z1312 30),(R Z5013 u76 76),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2076,(R Z6252 u16 16),Z2076,Z2076⟩,⟨(R u87 Z2832 87),(R (R Z7187 u16 16) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z394,(R Z4160 u78 78),Z394,Z394⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z5167 u78 78),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u107 Z2238 107),(R Z6625 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3117 45),(R (R Z7341 u16 16) u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z634 45),Z4564,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1775,Z5627,Z1775,Z1775⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6865,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3353,(R Z7560 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,Z7798,(R u65 Z69 65)⟩,⟨(R u30 (R u22 Z1106 22) 30),Z4864,(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1988,Z5856,Z1988,Z1988⟩,⟨Z2666,Z6995,Z2666,Z2666⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z3978 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1342,(R Z5042 u76 76),Z1342,Z1342⟩,⟨Z2092,(R Z6302 u88 88),Z2092,Z2092⟩,⟨(R Z2865 u64 64),(R Z7234 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z4212,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1582,Z5239,Z1582,Z1582⟩,⟨(R u107 Z2270 107),Z6727,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3196 126),(R Z7388 u16 16),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z752,Z4620,Z752,Z752⟩,⟨Z1833,Z5711,Z1833,Z1833⟩,⟨Z2482,Z6902,Z2482,Z2482⟩,⟨Z3418,Z7608,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7837,(R u65 Z126 65)⟩,⟨(R u87 Z1191 87),(R (R Z4911 u76 76) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2026,(R Z6056 u88 88),Z2026,Z2026⟩,⟨Z2731,(R Z7030 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z333,(R Z4070 u76 76),Z333,Z333⟩,⟨(R (R u27 Z1384 27) u59 59),(R Z5116 u78 78),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2155,Z6422,Z2155,Z2155⟩,⟨(R Z2892 u88 88),(R Z7291 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z495,Z4438,Z495,Z495⟩,⟨Z1625,Z5273,Z1625,Z1625⟩,⟨(R u109 Z2313 109),(R Z6777 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3244,(R Z7426 u88 88),Z3244,Z3244⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4708,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1869,Z5742,Z1869,Z1869⟩,⟨(R u113 Z2514 113),(R Z6925 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R Z7637 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7673 u88 88),(R u65 Z20 65)⟩,⟨(R u84 Z972 84),(R Z4761 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u109 Z1925 109),Z5775,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2555 113),Z6955,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3828,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1287,(R Z4985 u76 76),Z1287,Z1287⟩,⟨Z2060,Z6218,Z2060,Z2060⟩,⟨Z2815,Z7152,Z2815,Z2815⟩⟩,⟨⟨Z369,(R Z4137 u78 78),Z369,Z369⟩,⟨Z1505,(R Z5151 u78 78),Z1505,Z1505⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z6478 u88 88),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨Z2992,(R Z7327 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R Z587 u16 16),Z4528,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1731,Z5611,Z1731,Z1731⟩,⟨(R u45 Z2336 45),(R Z6823 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,Z7475,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,Z7710,(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),Z4834,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1973,Z5813,Z1973,Z1973⟩,⟨(R u113 Z2616 113),(R Z6975 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z258,Z3866,Z258,Z258⟩,⟨(R u30 Z1318 30),(R Z5017 u76 76),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2080,(R Z6266 u16 16),Z2080,Z2080⟩,⟨Z2841,Z7198,Z2841,Z2841⟩⟩,⟨⟨(R Z402 u88 88),(R Z4167 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z5173 u78 78),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨Z2242,(R Z6685 u64 64),Z2242,Z2242⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7354 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4568,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1781,Z5633,Z1781,Z1781⟩,⟨Z2435,Z6871,Z2435,Z2435⟩,⟨Z3375,(R Z7571 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,Z7808,(R u1 Z89 1)⟩,⟨(R u30 (R u22 Z1110 22) 30),Z4872,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1993,(R Z5981 u88 88),Z1993,Z1993⟩,⟨(R Z2675 u124 124),Z7010,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z304,Z3998,Z304,Z304⟩,⟨Z1349,(R Z5050 u76 76),Z1349,Z1349⟩,⟨Z2096,Z6336,Z2096,Z2096⟩,⟨Z2869,Z7246,Z2869,Z2869⟩⟩,⟨⟨Z463,Z4224,Z463,Z463⟩,⟨(R u27 Z1591 27),Z5243,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2298 45),Z6741,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R Z3206 u94 94) 126),(R (R Z7394 u16 16) u64 64),(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩,⟨⟨Z761,Z4636,Z761,Z761⟩,⟨Z1841,Z5718,Z1841,Z1841⟩,⟨Z2486,Z6907,Z2486,Z2486⟩,⟨Z3436,Z7614,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z146,Z3763,(R Z7845 u64 64),Z146⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z4915 u76 76) u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2043,Z6070,Z2043,Z2043⟩,⟨(R u126 Z2762 126),(R Z7035 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4082 u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5120 u78 78),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨Z2176,Z6440,Z2176,Z2176⟩,⟨(R u113 Z2930 113),(R Z7299 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4446,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5298,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2317 109),Z6786,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3260,(R Z7430 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4738 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1878,Z5753,Z1878,Z1878⟩,⟨(R u113 Z2518 113),(R Z6930 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,(R Z7644 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R (R Z7677 u64 64) u88 88),(R u65 Z24 65)⟩,⟨(R u84 Z1019 84),(R Z4767 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1950,Z5785,Z1950,Z1950⟩,⟨(R u49 Z2576 49),Z6961,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1302 u91 91),(R Z5002 u76 76),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2064,(R Z6236 u16 16),Z2064,Z2064⟩,⟨(R u87 Z2820 87),(R Z7175 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4148 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1510,(R Z5157 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2229 107),(R Z6488 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7332 u16 16) u88 88),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4540,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1756,Z5617,Z1756,Z1756⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6833,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3324,(R Z7485 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,Z7748,(R u1 Z45 1)⟩,⟨(R u22 Z1096 22),Z4853,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1980,Z5823,Z1980,Z1980⟩,⟨(R u60 Z2633 60),(R Z6979 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u22 Z267 22),Z3881,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u30 Z1324 30),(R Z5025 u76 76),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2084,(R Z6280 u16 16),Z2084,Z2084⟩,⟨Z2847,Z7222,Z2847,Z2847⟩⟩,⟨⟨Z406,(R Z4173 u78 78),Z406,Z406⟩,⟨(R u30 (R u22 Z1536 22) 30),(R Z5179 u78 78),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u43 Z2246 43),Z6714,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),(R (R Z7361 u16 16) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4574,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1792 43),Z5639,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6882 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3390,(R Z7575 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R Z7817 u64 64),(R u1 Z100 1)⟩,⟨(R u22 Z1114 22),Z4884,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2006,(R Z6038 u16 16),Z2006,Z2006⟩,⟨(R u113 Z2712 113),Z7017,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4012,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1356 u94 94),(R Z5063 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2101,(R Z6354 u88 88),Z2101,Z2101⟩,⟨Z2877,(R Z7256 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z472,Z4240,Z472,Z472⟩,⟨(R u87 Z1606 87),Z5263,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2303 45),(R Z6763 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7412,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z775,Z4672,Z775,Z775⟩,⟨Z1850,Z5724,Z1850,Z1850⟩,⟨(R u113 Z2506 113),Z6914,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,(R Z7622 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z163,Z3771,Z163,Z163⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4924 u76 76),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2048,Z6080,Z2048,Z2048⟩,⟨Z2772,(R Z7060 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z345 87),(R Z4092 u76 76),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1425,(R Z5126 u78 78),Z1425,Z1425⟩,⟨Z2196,(R Z6450 u88 88),Z2196,Z2196⟩,⟨Z2946,(R Z7303 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z519 43),Z4450,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1670,Z5306,Z1670,Z1670⟩,⟨(R u109 Z2322 109),(R Z6792 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3292 126),Z7434,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4743 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1885,Z5757,Z1885,Z1885⟩,⟨Z2522,Z6935,Z2522,Z2522⟩,⟨Z3547,(R Z7648 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,(R (R Z7681 u64 64) u88 88),(R u65 Z29 65)⟩,⟨(R u84 Z1030 84),Z4783,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1964,Z5792,Z1964,Z1964⟩,⟨(R u49 Z2591 49),Z6966,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R Z5007 u76 76),Z1307,Z1307⟩,⟨Z2068,(R (R Z6245 u16 16) u88 88),Z2068,Z2068⟩,⟨Z2827,(R Z7181 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z384,(R Z4154 u78 78),Z384,Z384⟩,⟨(R Z1516 u94 94),(R Z5161 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2234 107),Z6518,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u60 (R Z3076 u59 59) 60),(R (R Z7337 u16 16) u88 88),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨(R u45 Z627 45),Z4555,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1771,Z5621,Z1771,Z1771⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6857,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3337,(R Z7507 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,(R Z7758 u64 64),(R u65 Z65 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),Z4860,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1984,Z5838,Z1984,Z1984⟩,⟨(R Z2651 u20 20),Z6990,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3885,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1335,(R Z5032 u76 76),Z1335,Z1335⟩,⟨Z2088,(R (R Z6292 u16 16) u64 64),Z2088,Z2088⟩,⟨Z2856,(R Z7228 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z437 65),(R Z4188 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1575,(R Z5189 u78 78),Z1575,Z1575⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6719 u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u126 Z3185 126),(R Z7378 u16 16),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4596,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),Z5649,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2477,Z6895,Z2477,Z2477⟩,⟨Z3399,Z7589,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7831 u64 64),(R u65 Z116 65)⟩,⟨(R u87 Z1187 87),Z4897,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2018,Z6046,Z2018,Z2018⟩,⟨(R u113 Z2719 113),Z7023,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4036,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u27 Z1362 27),(R Z5067 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6406,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2888 u88 88),(R Z7277 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z478,Z4429,Z478,Z478⟩,⟨(R u87 Z1613 87),Z5269,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2309 45),(R Z6771 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3236 u59 59) u64 64),Z7419,(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨Z813,Z4692,Z813,Z813⟩,⟨Z1859,Z5733,Z1859,Z1859⟩,⟨(R u113 Z2510 113),(R Z6919 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,Z7628,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z174,Z3799,Z174,Z174⟩,⟨Z1221,(R Z4931 u76 76),Z1221,Z1221⟩,⟨Z2052,(R Z6098 u64 64),Z2052,Z2052⟩,⟨Z2787,(R Z7070 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z354,(R Z4105 u76 76),Z354,Z354⟩,⟨(R u84 Z1450 84),(R Z5141 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2204,(R Z6466 u88 88),Z2204,Z2204⟩,⟨(R u60 Z2961 60),(R (R Z7308 u16 16) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4465,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1676 u88 88),Z5601,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u109 Z2326 109),Z6811,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3299,Z7451,Z3299,Z3299⟩⟩,⟨⟨(R Z907 u20 20),(R Z4747 u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1889,Z5763,Z1889,Z1889⟩,⟨(R u49 Z2530 49),Z6940,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3559,(R Z7663 u88 88),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7668 u88 88),(R u1 Z4 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z4758 u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u45 Z1905 45),Z5770,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2552 113),(R Z6945 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3824,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u27 Z1267 27),(R Z4982 u76 76),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2057,Z6182,Z2057,Z2057⟩,⟨(R Z2810 u23 23),(R Z7114 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z363,(R Z4120 u76 76),Z363,Z363⟩,⟨(R u30 Z1471 30),(R Z5148 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2214 43),(R Z6474 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2989 126),(R Z7322 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z573,Z4516,Z573,Z573⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5608,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2331 45),(R Z6819 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3310,Z7470,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z35,Z3652,(R (R Z7687 u64 64) u88 88),Z35⟩,⟨(R (R u84 Z1038 84) u88 88),Z4831,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1969,Z5806,Z1969,Z1969⟩,⟨(R u113 Z2612 113),(R Z6971 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z249,Z3862,Z249,Z249⟩,⟨(R u30 Z1313 30),(R Z5014 u76 76),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2077,(R Z6256 u16 16),Z2077,Z2077⟩,⟨(R u87 Z2833 87),(R Z7190 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z397,(R Z4164 u78 78),Z397,Z397⟩,⟨(R u30 Z1522 30),(R Z5168 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2239 107),Z6629,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3119 45),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4565,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,Z5628,Z1778,Z1778⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6868 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3357,(R Z7567 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,(R Z7802 u64 64),(R u65 Z70 65)⟩,⟨(R u22 Z1107 22),Z4867,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1989,Z5859,Z1989,Z1989⟩,⟨(R u84 Z2667 84),Z6997,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z3980 u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1343,(R Z5043 u76 76),Z1343,Z1343⟩,⟨Z2093,(R Z6304 u88 88),Z2093,Z2093⟩,⟨(R Z2866 u64 64),(R Z7235 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z455,Z4214,Z455,Z455⟩,⟨(R u27 Z1584 27),Z5240,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u107 Z2273 107),(R Z6730 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3198 126),(R Z7389 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z753,Z4624,Z753,Z753⟩,⟨Z1837,Z5712,Z1837,Z1837⟩,⟨Z2483,Z6904,Z2483,Z2483⟩,⟨Z3432,Z7610,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7839 u64 64),(R u65 Z130 65)⟩,⟨(R u87 Z1192 87),(R (R Z4912 u76 76) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2034,Z6058,Z2034,Z2034⟩,⟨Z2734,Z7031,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z334 87),(R Z4072 u76 76),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z5117 u78 78),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨Z2169,Z6428,Z2169,Z2169⟩,⟨(R u49 Z2902 49),(R Z7294 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z505,Z4440,Z505,Z505⟩,⟨(R u30 Z1626 30),Z5276,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2314 109),(R (R Z6778 u16 16) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3246,(R Z7427 u88 88),Z3246,Z3246⟩⟩,⟨⟨(R Z827 u78 78),Z4720,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1873,Z5743,Z1873,Z1873⟩,⟨(R u113 Z2515 113),(R Z6926 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,(R Z7638 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7674 u88 88),(R u65 Z21 65)⟩,⟨(R u87 Z981 87),(R Z4762 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1931 109),Z5778,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2556 113),(R Z6958 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1290,(R Z4986 u76 76),Z1290,Z1290⟩,⟨Z2061,Z6226,Z2061,Z2061⟩,⟨(R u87 Z2817 87),Z7158,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z372,(R Z4138 u78 78),Z372,Z372⟩,⟨Z1506,(R Z5152 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2226 107),(R Z6480 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2996 u124 124),(R Z7328 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4532,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1742,Z5612,Z1742,Z1742⟩,⟨(R u45 Z2338 45),(R Z6824 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,(R Z7478 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3660,(R Z7726 u64 64),(R u1 Z40 1)⟩,⟨(R u87 Z1083 87),Z4837,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1975,Z5817,Z1975,Z1975⟩,⟨(R u113 Z2617 113),(R Z6976 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3868,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u30 Z1319 30),(R Z5020 u76 76),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2081,(R Z6268 u16 16),Z2081,Z2081⟩,⟨Z2843,Z7200,Z2843,Z2843⟩⟩,⟨⟨(R Z403 u88 88),(R Z4168 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u30 (R u22 Z1530 22) 30),(R Z5174 u78 78),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u43 Z2243 43),(R Z6687 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7355 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4570,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1782,Z5634,Z1782,Z1782⟩,⟨(R Z2456 u64 64),Z6872,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3382,(R Z7572 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,Z7809,(R u1 Z91 1)⟩,⟨(R u22 Z1111 22),Z4876,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1994,(R Z5982 u88 88),Z1994,Z1994⟩,⟨(R u49 Z2682 49),Z7012,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z305,Z4000,Z305,Z305⟩,⟨Z1353,(R Z5053 u76 76),Z1353,Z1353⟩,⟨Z2097,(R Z6346 u64 64),Z2097,Z2097⟩,⟨Z2871,(R Z7247 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z466,Z4228,Z466,Z466⟩,⟨(R u87 Z1600 87),Z5246,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2299 45),Z6742,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R Z3207 u94 94) 126),(R (R Z7396 u16 16) u64 64),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨Z772,Z4648,Z772,Z772⟩,⟨Z1843,Z5719,Z1843,Z1843⟩,⟨(R u49 Z2490 49),Z6910,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3437,(R Z7617 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z156,Z3764,(R Z7847 u64 64),Z156⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z4916 u76 76) u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2044,Z6072,Z2044,Z2044⟩,⟨Z2763,(R Z7036 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z341,(R Z4083 u76 76),Z341,Z341⟩,⟨(R u27 Z1419 27),(R Z5121 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2177,Z6442,Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R Z7300 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4447,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1657,Z5299,Z1657,Z1657⟩,⟨(R u109 Z2319 109),Z6787,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R Z7431 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4740 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1880,Z5754,Z1880,Z1880⟩,⟨(R u113 Z2519 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3505,(R Z7645 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7678 u88 88),(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),Z4771,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1955,Z5789,Z1955,Z1955⟩,⟨(R u49 Z2578 49),Z6963,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3843,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1304 u91 91),(R Z5003 u76 76),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2065,(R Z6240 u16 16),Z2065,Z2065⟩,⟨Z2821,(R (R Z7176 u16 16) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z380,(R Z4150 u78 78),Z380,Z380⟩,⟨(R Z1513 u94 94),(R Z5158 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z6489 u64 64) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u60 Z3067 60),(R (R Z7333 u16 16) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z618,Z4552,Z618,Z618⟩,⟨Z1768,Z5618,Z1768,Z1768⟩,⟨(R u109 Z2360 109),(R Z6838 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,(R Z7487 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R Z7753 u64 64),(R u65 Z62 65)⟩,⟨(R u30 (R u22 Z1097 22) 30),Z4854,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z1981,Z5824,Z1981,Z1981⟩,⟨(R u60 Z2639 60),(R Z6980 u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z269,Z3882,Z269,Z269⟩,⟨(R u30 Z1325 30),(R Z5028 u76 76),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2085,(R Z6286 u16 16),Z2085,Z2085⟩,⟨Z2850,Z7223,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z414 1),(R Z4174 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u30 Z1542 30) u62 62),(R Z5182 u78 78),(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u43 Z2247 43),(R Z6715 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),(R Z7373 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z724,Z4576,Z724,Z724⟩,⟨(R u43 Z1793 43),Z5642,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6883 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3392,(R Z7576 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,Z7820,(R u1 Z101 1)⟩,⟨(R u30 (R u22 Z1115 22) 30),Z4885,(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z2008,(R Z6040 u16 16),Z2008,Z2008⟩,⟨(R u113 Z2713 113),Z7018,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z324 u23 23),Z4016,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1358 u94 94),(R Z5064 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6386,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,Z7268,Z2878,Z2878⟩⟩,⟨⟨Z474,Z4252,Z474,Z474⟩,⟨(R u87 Z1607 87),Z5264,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2306 45),(R Z6764 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z7413,Z3211,Z3211⟩⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨Z1853,Z5726,Z1853,Z1853⟩,⟨(R u113 Z2507 113),Z6915,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,Z7623,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3773,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u22 Z1215 22),(R Z4926 u76 76),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2049,Z6086,Z2049,Z2049⟩,⟨(R u126 Z2774 126),(R Z7062 u16 16),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4096 u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u60 Z1426 60),(R Z5138 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2201,(R Z6454 u88 88),Z2201,Z2201⟩,⟨(R u60 Z2949 60),(R Z7305 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4452,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5598,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u109 Z2323 109),Z6800,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3293 126),Z7442,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4744 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1886,Z5760,Z1886,Z1886⟩,⟨(R u49 Z2524 49),Z6936,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3553,(R (R Z7651 u64 64) u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3637,(R Z7682 u88 88),(R u65 Z30 65)⟩,⟨(R u84 Z1031 84),Z4827,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1965,Z5797,Z1965,Z1965⟩,⟨(R u113 Z2602 113),Z6967,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1308 30),(R Z5008 u76 76),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2069,(R (R Z6246 u16 16) u88 88),Z2069,Z2069⟩,⟨(R u87 Z2828 87),(R Z7182 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z388,(R Z4155 u78 78),Z388,Z388⟩,⟨(R Z1517 u94 94),(R Z5164 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2235 107),Z6554,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z7338 u16 16) u88 88),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4556,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1772,Z5624,Z1772,Z1772⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6858,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3339,(R Z7508 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,Z7759,(R u65 Z66 65)⟩,⟨(R u22 Z1102 22),Z4861,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1985,Z5839,Z1985,Z1985⟩,⟨Z2660,(R Z6991 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R Z295 u78 78),Z3886,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1336,(R Z5036 u76 76),Z1336,Z1336⟩,⟨Z2089,Z6298,Z2089,Z2089⟩,⟨Z2859,(R Z7230 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z4201,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1576,Z5236,Z1576,Z1576⟩,⟨(R u43 Z2251 43),Z6721,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3186 126),(R (R Z7382 u16 16) u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4600,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),Z5708,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2479,Z6897,Z2479,Z2479⟩,⟨Z3403,Z7593,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z7833,(R u65 Z117 65)⟩,⟨(R u87 Z1188 87),(R (R Z4904 u76 76) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2020,Z6050,Z2020,Z2020⟩,⟨(R u113 Z2720 113),(R Z7026 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z330,Z4048,Z330,Z330⟩,⟨(R u27 Z1365 27),(R Z5068 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6410,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2889 u88 88),Z7280,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z483,Z4430,Z483,Z483⟩,⟨Z1614,Z5270,Z1614,Z1614⟩,⟨(R u45 Z2310 45),(R Z6772 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3237 u59 59),Z7420,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z823,Z4693,Z823,Z823⟩,⟨Z1862,Z5734,Z1862,Z1862⟩,⟨(R u113 Z2511 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,(R Z7629 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3800,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z4933 u76 76),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2053,(R Z6100 u64 64),Z2053,Z2053⟩,⟨Z2789,(R Z7081 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z356,(R Z4106 u76 76),Z356,Z356⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),(R Z5142 u78 78),(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨Z2205,(R Z6468 u88 88),Z2205,Z2205⟩,⟨(R u60 Z2962 60),(R Z7316 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4466,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5602,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 Z2327 109),Z6812,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3300,Z7464,Z3300,Z3300⟩⟩,⟨⟨(R u84 Z923 84),(R Z4750 u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1890,Z5764,Z1890,Z1890⟩,⟨(R u49 Z2532 49),Z6941,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3560,(R Z7664 u88 88),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3599,(R Z7669 u88 88),(R u1 Z18 1)⟩,⟨(R u87 (R u84 Z968 84) 87),(R Z4759 u78 78),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u109 Z1918 109),Z5773,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2553 113),Z6946,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3825,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1279,(R Z4983 u76 76),Z1279,Z1279⟩,⟨Z2058,(R Z6186 u88 88),Z2058,Z2058⟩,⟨(R Z2811 u23 23),(R Z7116 u88 88),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z365,(R Z4121 u78 78),Z365,Z365⟩,⟨Z1503,(R Z5149 u78 78),Z1503,Z1503⟩,⟨(R u43 Z2216 43),(R Z6476 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z2990 126),(R Z7325 u16 16),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z579,Z4520,Z579,Z579⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5609,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2333 45),(R Z6821 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3315 u124 124),(R Z7473 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3653,Z7693,(R u1 Z36 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4832,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1970,Z5807,Z1970,Z1970⟩,⟨(R u113 Z2613 113),(R Z6972 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z251,Z3863,Z251,Z251⟩,⟨(R u30 Z1314 30),(R Z5015 u76 76),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2078,(R Z6261 u16 16),Z2078,Z2078⟩,⟨Z2834,Z7191,Z2834,Z2834⟩⟩,⟨⟨(R Z400 u88 88),(R Z4165 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u30 (R u22 Z1524 22) 30),(R Z5171 u78 78),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u107 Z2240 107),Z6653,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3121 45),(R Z7351 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z659 109),Z4566,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,Z5631,Z1779,Z1779⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6869,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3359,(R Z7568 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z7803,(R u65 Z71 65)⟩,⟨(R u22 Z1108 22),Z4868,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1990,Z5865,Z1990,Z1990⟩,⟨(R u84 Z2670 84),Z6999,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z300,Z3984,Z300,Z300⟩,⟨Z1347,(R Z5046 u76 76),Z1347,Z1347⟩,⟨Z2094,Z6328,Z2094,Z2094⟩,⟨Z2867,(R (R Z7237 u64 64) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨(R u27 Z1585 27),Z5241,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6732 u16 16),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u126 Z3201 126),(R (R Z7391 u16 16) u64 64),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z755,Z4628,Z755,Z755⟩,⟨Z1838,Z5713,Z1838,Z1838⟩,⟨Z2484,(R Z6905 u88 88),Z2484,Z2484⟩,⟨Z3433,Z7612,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R Z7841 u64 64),Z139⟩,⟨(R u87 Z1193 87),(R (R Z4913 u76 76) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2035,Z6061,Z2035,Z2035⟩,⟨(R u22 Z2750 22),Z7032,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z335,(R Z4080 u76 76),Z335,Z335⟩,⟨Z1413,(R Z5118 u78 78),Z1413,Z1413⟩,⟨Z2173,Z6430,Z2173,Z2173⟩,⟨(R u113 Z2921 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4444,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u30 Z1627 30),Z5279,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2315 109),Z6780,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3255,(R Z7428 u88 88),Z3255,Z3255⟩⟩,⟨⟨(R Z828 u76 76),(R (R Z4733 u76 76) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1875,Z5746,Z1875,Z1875⟩,⟨(R u113 Z2516 113),(R Z6927 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,(R Z7639 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7675 u88 88),(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),(R Z4763 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1939,Z5779,Z1939,Z1939⟩,⟨(R u113 Z2557 113),(R Z6959 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1299,(R Z4987 u76 76),Z1299,Z1299⟩,⟨Z2062,(R Z6229 u64 64),Z2062,Z2062⟩,⟨Z2818,(R Z7162 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R Z375 u16 16),(R Z4140 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1507,(R Z5153 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2227 107),(R Z6484 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),(R Z7329 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z589,Z4536,Z589,Z589⟩,⟨Z1754,Z5613,Z1754,Z1754⟩,⟨(R u109 Z2356 109),(R Z6825 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3322,Z7479,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R Z7732 u64 64),(R u1 Z42 1)⟩,⟨(R u87 Z1084 87),Z4849,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1976,Z5818,Z1976,Z1976⟩,⟨Z2626,(R Z6977 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,⟨(R u30 Z1320 30),(R Z5023 u76 76),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2082,(R Z6276 u16 16),Z2082,Z2082⟩,⟨Z2844,(R Z7201 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z404 u88 88),(R Z4170 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u30 Z1531 30),(R Z5177 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u43 Z2244 43),Z6694,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7358 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z665 u78 78),Z4572,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1784,Z5637,Z1784,Z1784⟩,⟨(R Z2457 u16 16),(R Z6873 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3384,(R Z7573 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,Z7812,(R u1 Z92 1)⟩,⟨(R u30 (R u22 Z1112 22) 30),Z4878,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1995,Z6034,Z1995,Z1995⟩,⟨(R u49 Z2692 49),(R Z7015 u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z309,Z4008,Z309,Z309⟩,⟨(R Z1354 u94 94),(R Z5060 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2099,(R Z6348 u64 64),Z2099,Z2099⟩,⟨Z2872,Z7251,Z2872,Z2872⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨Z1601,Z5258,Z1601,Z1601⟩,⟨(R u45 Z2300 45),(R Z6747 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R Z3208 u94 94) 126),(R Z7410 u64 64),(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩,⟨⟨Z773,Z4652,Z773,Z773⟩,⟨Z1847,Z5720,Z1847,Z1847⟩,⟨(R u49 Z2495 49),Z6911,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3439,Z7618,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z159,Z3765,(R Z7850 u64 64),Z159⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z4917 u76 76) u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2046,Z6074,Z2046,Z2046⟩,⟨(R u126 Z2768 126),(R Z7041 u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4084 u76 76),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z5122 u78 78),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨Z2178,(R Z6446 u64 64),Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R Z7301 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4448,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1658,Z5302,Z1658,Z1658⟩,⟨(R u109 Z2320 109),Z6788,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3262,(R Z7432 u88 88),Z3262,Z3262⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4741 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1883,Z5755,Z1883,Z1883⟩,⟨(R u113 Z2520 113),Z6933,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3506,(R Z7646 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R Z7679 u88 88),(R u65 Z27 65)⟩,⟨(R u84 Z1025 84),Z4774,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1956,Z5790,Z1956,Z1956⟩,⟨(R u49 Z2579 49),Z6964,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3847,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1305,(R Z5004 u76 76),Z1305,Z1305⟩,⟨Z2066,(R Z6242 u16 16),Z2066,Z2066⟩,⟨(R u87 Z2822 87),(R Z7177 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z381,(R Z4152 u78 78),Z381,Z381⟩,⟨(R Z1514 u94 94),(R Z5159 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2232 107),(R (R Z6490 u64 64) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7335 u16 16) u88 88),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4553,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1769,Z5619,Z1769,Z1769⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6842,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3326,(R Z7488 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z7754,(R u65 Z63 65)⟩,⟨(R u22 Z1098 22),Z4855,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1982,Z5827,Z1982,Z1982⟩,⟨(R u60 Z2642 60),(R (R Z6981 u64 64) u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z277,Z3883,Z277,Z277⟩,⟨(R u30 Z1326 30),(R Z5030 u76 76),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2086,(R Z6288 u16 16),Z2086,Z2086⟩,⟨Z2852,(R Z7226 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z429,(R Z4175 u78 78),Z429,Z429⟩,⟨Z1572,(R Z5183 u78 78),Z1572,Z1572⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6716,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3150 109),(R (R Z7376 u16 16) u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4588,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1807,Z5643,Z1807,Z1807⟩,⟨Z2475,(R Z6885 u16 16),Z2475,Z2475⟩,⟨Z3394,(R (R Z7577 u64 64) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7822 u64 64),(R u1 Z104 1)⟩,⟨(R u87 Z1185 87),Z4889,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2015,Z6042,Z2015,Z2015⟩,⟨(R u113 Z2714 113),(R Z7021 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z325 u23 23),Z4020,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1359 u94 94),(R Z5065 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6402 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2880,Z7270,Z2880,Z2880⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨Z1608,Z5267,Z1608,Z1608⟩,⟨(R u45 Z2307 45),(R Z6766 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3232 u59 59) u64 64),Z7417,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z811,Z4680,Z811,Z811⟩,⟨Z1856,Z5727,Z1856,Z1856⟩,⟨(R u113 Z2508 113),(R Z6916 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,Z7625,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3793,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u22 Z1216 22),(R Z4927 u76 76),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2050,Z6094,Z2050,Z2050⟩,⟨(R u126 Z2777 126),(R Z7064 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z348,(R Z4100 u76 76),Z348,Z348⟩,⟨(R u60 Z1429 60),(R Z5139 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2202,(R Z6462 u88 88),Z2202,Z2202⟩,⟨(R u60 Z2950 60),(R (R Z7306 u16 16) u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u43 Z525 43),Z4454,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5599,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 Z2324 109),(R Z6805 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 Z3294 126),(R Z7443 u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4745 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,Z5761,Z1887,Z1887⟩,⟨(R u49 Z2525 49),Z6938,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3555,(R Z7661 u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R Z7683 u88 88),(R u65 Z31 65)⟩,⟨(R u84 Z1035 84),Z4828,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1966,Z5798,Z1966,Z1966⟩,⟨(R u113 Z2603 113),Z6968,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1310,(R Z5011 u76 76),Z1310,Z1310⟩,⟨Z2072,(R (R Z6248 u16 16) u88 88),Z2072,Z2072⟩,⟨Z2830,(R Z7184 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z390,(R Z4156 u78 78),Z390,Z390⟩,⟨Z1518,(R Z5165 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2236 107),(R Z6565 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7339 u16 16) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4558,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1773,Z5625,Z1773,Z1773⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6862 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3351,(R (R Z7511 u64 64) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,(R Z7768 u64 64),(R u65 Z67 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),Z4862,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1986,Z5843,Z1986,Z1986⟩,⟨(R u84 Z2661 84),Z6993,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z296 u86 86),(R Z3974 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1337,(R Z5037 u76 76),Z1337,Z1337⟩,⟨Z2090,Z6300,Z2090,Z2090⟩,⟨(R Z2861 u64 64),(R Z7232 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z443 65),Z4202,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1578 27),Z5237,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6725,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u126 Z3189 126),(R Z7383 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z750,Z4604,Z750,Z750⟩,⟨(R u107 Z1827 107),Z5709,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2480,(R Z6900 u64 64),Z2480,Z2480⟩,⟨Z3412,(R Z7596 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7834,(R u65 Z118 65)⟩,⟨(R u87 Z1189 87),(R (R Z4908 u76 76) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2021,Z6052,Z2021,Z2021⟩,⟨(R u113 Z2725 113),Z7027,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z331,(R (R Z4052 u76 76) u78 78),Z331,Z331⟩,⟨(R u27 Z1371 27),(R Z5069 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6418,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2890 u88 88),(R Z7282 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z484,Z4431,Z484,Z484⟩,⟨(R u87 Z1618 87),Z5271,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2311 45),(R Z6773 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3238,(R Z7422 u64 64),Z3238,Z3238⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4694,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1863,Z5738,Z1863,Z1863⟩,⟨(R u113 Z2512 113),(R Z6922 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,(R Z7631 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3811,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1254,(R Z4936 u76 76),Z1254,Z1254⟩,⟨Z2054,(R Z6122 u88 88),Z2054,Z2054⟩,⟨Z2795,(R Z7111 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z357,(R Z4107 u76 76),Z357,Z357⟩,⟨Z1466,(R Z5143 u78 78),Z1466,Z1466⟩,⟨Z2206,(R Z6469 u88 88),Z2206,Z2206⟩,⟨(R Z2971 u62 62),(R (R Z7319 u16 16) u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4467,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5603,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2328 109),Z6813,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u126 Z3304 126),(R Z7467 u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4751 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u45 Z1892 45),Z5767,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2549 113),Z6942,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3572,(R Z7665 u88 88),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3601,(R (R Z7672 u64 64) u88 88),(R u65 Z19 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z4760 u78 78),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u109 Z1924 109),Z5774,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2554 113),(R Z6947 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1286,(R Z4984 u76 76),Z1286,Z1286⟩,⟨Z2059,(R Z6188 u88 88),Z2059,Z2059⟩,⟨(R Z2812 u23 23),(R (R Z7117 u64 64) u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z366,(R Z4124 u78 78),Z366,Z366⟩,⟨Z1504,(R Z5150 u78 78),Z1504,Z1504⟩,⟨(R u43 Z2223 43),(R Z6477 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2991 126),(R Z7326 u16 16),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4524,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5610,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2334 45),(R Z6822 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,Z7474,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,Z7695,(R u1 Z37 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4833,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1972,Z5810,Z1972,Z1972⟩,⟨(R u113 Z2614 113),(R Z6974 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z256,Z3864,Z256,Z256⟩,⟨Z1317,(R Z5016 u76 76),Z1317,Z1317⟩,⟨Z2079,(R Z6264 u16 16),Z2079,Z2079⟩,⟨Z2840,Z7192,Z2840,Z2840⟩⟩,⟨⟨Z401,(R Z4166 u78 78),Z401,Z401⟩,⟨(R u30 Z1525 30),(R Z5172 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2241 107),Z6677,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7352 u16 16) u64 64),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4567,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1780,Z5632,Z1780,Z1780⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6870,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3373,(R Z7570 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3708,(R Z7807 u64 64),Z87⟩,⟨(R u30 (R u22 Z1109 22) 30),Z4871,(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1991,Z5978,Z1991,Z1991⟩,⟨(R u84 Z2673 84),(R Z7000 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z302,Z3997,Z302,Z302⟩,⟨Z1348,(R Z5047 u76 76),Z1348,Z1348⟩,⟨Z2095,Z6334,Z2095,Z2095⟩,⟨Z2868,Z7238,Z2868,Z2868⟩⟩,⟨⟨Z460,Z4220,Z460,Z460⟩,⟨Z1588,Z5242,Z1588,Z1588⟩,⟨(R u45 Z2297 45),(R Z6736 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 Z3205 126),(R Z7392 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨Z1840,Z5716,Z1840,Z1840⟩,⟨Z2485,Z6906,Z2485,Z2485⟩,⟨Z3434,Z7613,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7843,Z141⟩,⟨(R u87 Z1194 87),(R (R Z4914 u76 76) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2038,Z6062,Z2038,Z2038⟩,⟨(R Z2755 u62 62),(R Z7033 u64 64),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4081 u76 76),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u27 Z1416 27),(R Z5119 u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2175,Z6434,Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R Z7296 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4445,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u30 Z1636 30),Z5286,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2316 109),(R Z6781 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,(R Z7429 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z4734 u76 76),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1876,Z5749,Z1876,Z1876⟩,⟨(R u113 Z2517 113),(R Z6928 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,(R (R Z7642 u64 64) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7676 u88 88),(R u65 Z23 65)⟩,⟨(R u84 Z1018 84),(R Z4764 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1943,Z5782,Z1943,Z1943⟩,⟨(R u113 Z2558 113),Z6960,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3831,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1301 u91 91),(R Z4990 u76 76),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2063,(R Z6234 u16 16),Z2063,Z2063⟩,⟨Z2819,(R Z7173 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z377 u16 16),(R Z4146 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1509,(R Z5156 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2228 107),(R Z6486 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),(R (R Z7331 u16 16) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4537,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1755,Z5616,Z1755,Z1755⟩,⟨(R u109 Z2357 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3323,(R Z7482 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z7745,(R u1 Z44 1)⟩,⟨(R Z1093 u86 86),Z4851,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1979,Z5819,Z1979,Z1979⟩,⟨Z2628,(R Z6978 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u22 Z263 22),Z3880,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1323,(R Z5024 u76 76),Z1323,Z1323⟩,⟨Z2083,(R Z6278 u16 16),Z2083,Z2083⟩,⟨Z2846,(R Z7215 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R Z405 u88 88),(R Z4172 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u30 (R u22 Z1533 22) 30),(R Z5178 u78 78),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6713,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3143 109),(R Z7360 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u30 Z688 30),Z4573,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u43 Z1789 43),Z5638,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6877 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3388,(R Z7574 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,(R Z7816 u64 64),(R u1 Z99 1)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z4879,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z2003,Z6036,Z2003,Z2003⟩,⟨(R u113 Z2708 113),Z7016,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4010,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1355 u94 94),(R Z5062 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2100,Z6350,Z2100,Z2100⟩,⟨Z2874,Z7255,Z2874,Z2874⟩⟩,⟨⟨Z471,Z4236,Z471,Z471⟩,⟨Z1602,Z5262,Z1602,Z1602⟩,⟨(R u45 Z2301 45),Z6758,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7411 u88 88),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z774,Z4656,Z774,Z774⟩,⟨Z1849,Z5721,Z1849,Z1849⟩,⟨(R u49 Z2505 49),Z6913,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,Z7619,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3767,(R Z7852 u64 64),(R Z162 u20 20)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z4920 u76 76) u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2047,Z6076,Z2047,Z2047⟩,⟨(R u126 Z2771 126),(R (R Z7056 u16 16) u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4088 u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z5123 u78 78),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨Z2179,(R Z6448 u64 64),Z2179,Z2179⟩,⟨Z2942,(R Z7302 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z512,Z4449,Z512,Z512⟩,⟨Z1661,Z5303,Z1661,Z1661⟩,⟨(R u109 Z2321 109),Z6789,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R (R Z7433 u64 64) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4742 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1884,Z5756,Z1884,Z1884⟩,⟨(R u113 Z2521 113),(R Z6934 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,(R Z7647 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7680 u88 88),(R u65 Z28 65)⟩,⟨(R u84 Z1029 84),Z4779,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1959,Z5791,Z1959,Z1959⟩,⟨(R u49 Z2588 49),Z6965,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1306 u91 91),(R Z5006 u76 76),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2067,(R Z6244 u16 16),Z2067,Z2067⟩,⟨(R u87 Z2823 87),(R Z7180 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z383,(R Z4153 u78 78),Z383,Z383⟩,⟨(R Z1515 u94 94),(R Z5160 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2233 107),(R (R Z6492 u64 64) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z7336 u16 16) u88 88),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4554,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1770,Z5620,Z1770,Z1770⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6856,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3335,(R Z7489 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,Z7755,(R u65 Z64 65)⟩,⟨(R u22 Z1099 22),Z4859,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1983,Z5828,Z1983,Z1983⟩,⟨(R u60 Z2645 60),Z6982,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z286,Z3884,Z286,Z286⟩,⟨Z1327,(R Z5031 u76 76),Z1327,Z1327⟩,⟨Z2087,(R (R Z6289 u16 16) u64 64),Z2087,Z2087⟩,⟨Z2853,(R Z7227 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z434 65),(R Z4176 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1573 27),(R Z5186 u78 78),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u43 Z2249 43),Z6718,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),(R Z7377 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4592,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),Z5646,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2476,(R Z6889 u88 88),Z2476,Z2476⟩,⟨Z3395,Z7583,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R Z7826 u64 64),(R u65 Z115 65)⟩,⟨(R u87 Z1186 87),Z4894,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2017,Z6044,Z2017,Z2017⟩,⟨(R u113 Z2718 113),Z7022,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z328,Z4032,Z328,Z328⟩,⟨(R u27 Z1361 27),(R Z5066 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6404 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2883,(R Z7271 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z477,Z4428,Z477,Z477⟩,⟨(R u87 Z1612 87),Z5268,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2308 45),(R (R Z6767 u16 16) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3234 u59 59) u64 64),Z7418,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z812,Z4690,Z812,Z812⟩,⟨Z1858,Z5732,Z1858,Z1858⟩,⟨(R u113 Z2509 113),(R Z6917 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R Z7626 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3794,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u22 Z1217 22),(R Z4928 u76 76),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2051,Z6096,Z2051,Z2051⟩,⟨(R Z2783 u86 86),(R (R Z7067 u16 16) u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z353,(R Z4104 u76 76),Z353,Z353⟩,⟨(R u60 Z1432 60),(R Z5140 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2203,(R Z6464 u88 88),Z2203,Z2203⟩,⟨(R u60 Z2960 60),(R Z7307 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u43 Z530 43),Z4456,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5600,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 Z2325 109),(R Z6806 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3298,Z7449,Z3298,Z3298⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4746 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1888,Z5762,Z1888,Z1888⟩,⟨(R u49 Z2528 49),Z6939,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3557,(R Z7662 u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z7684 u64 64) u88 88),(R u65 Z32 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4829,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1967,Z5802,Z1967,Z1967⟩,⟨(R u113 Z2604 113),Z6969,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨Z1311,(R Z5012 u76 76),Z1311,Z1311⟩,⟨Z2073,(R Z6249 u16 16),Z2073,Z2073⟩,⟨(R u87 Z2831 87),(R Z7185 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z392,(R Z4158 u78 78),Z392,Z392⟩,⟨(R u30 Z1520 30),(R Z5166 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2237 107),Z6616,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3105,(R (R Z7340 u16 16) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z633 45),Z4560,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1774,Z5626,Z1774,Z1774⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6863,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3352,(R Z7551 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,Z7797,(R u65 Z68 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),Z4863,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1987,Z5853,Z1987,Z1987⟩,⟨(R u84 Z2664 84),Z6994,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z3976 u76 76),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1341,(R Z5038 u76 76),Z1341,Z1341⟩,⟨Z2091,(R Z6301 u88 88),Z2091,Z2091⟩,⟨(R Z2864 u64 64),(R Z7233 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4204,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1579 27),Z5238,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u107 Z2269 107),Z6726,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3195 126),(R (R Z7387 u16 16) u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z751,Z4608,Z751,Z751⟩,⟨(R u107 Z1828 107),Z5710,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2481,(R Z6901 u16 16),Z2481,Z2481⟩,⟨Z3417,Z7607,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R Z7836 u64 64),(R u65 Z125 65)⟩,⟨(R u87 Z1190 87),(R (R Z4910 u76 76) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2022,(R Z6054 u88 88),Z2022,Z2022⟩,⟨(R u113 Z2726 113),Z7028,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4056 u76 76),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z5072 u78 78),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6420,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2891 u88 88),(R Z7286 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z485,Z4432,Z485,Z485⟩,⟨(R Z1621 u91 91),Z5272,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 Z2312 45),(R Z6775 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3242,(R Z7424 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4696,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1867,Z5739,Z1867,Z1867⟩,⟨(R u113 Z2513 113),(R Z6924 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R Z7633 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z180,Z3820,Z180,Z180⟩,⟨(R u27 Z1255 27),(R Z4980 u76 76),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2055,(R Z6170 u16 16),Z2055,Z2055⟩,⟨Z2801,(R Z7112 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z359,(R Z4108 u76 76),Z359,Z359⟩,⟨(R u30 Z1467 30),(R Z5144 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2211 43),(R Z6470 u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u126 Z2978 126),(R (R Z7320 u16 16) u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4468,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5604,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2329,Z6814,Z2329,Z2329⟩,⟨(R u126 Z3305 126),Z7468,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z934 u86 86),(R Z4755 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u45 Z1898 45),Z5768,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2550 113),Z6943,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3575,(R (R Z7666 u64 64) u88 88),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43906 ok43906)
