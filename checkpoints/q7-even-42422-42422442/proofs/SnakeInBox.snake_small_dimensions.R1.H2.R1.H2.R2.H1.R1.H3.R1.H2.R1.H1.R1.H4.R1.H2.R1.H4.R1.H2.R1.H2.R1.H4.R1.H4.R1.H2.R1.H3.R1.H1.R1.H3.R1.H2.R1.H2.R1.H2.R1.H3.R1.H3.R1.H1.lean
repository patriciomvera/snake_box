import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s40245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 1153055656971763762) (lf 57349)) (node (lf 15033680016) (lf 112155286855744) (lf 15033680016) (lf 15033680016)) (node (lf 97926681079912863791333380) (lf 139646433460252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 1071972721737187378) (lf 876647) (lf 876647))) (node (node (lf 13490004103) (lf 3375457) (lf 1153052362329145452) (lf 13490004103)) (node (lf 26941055082509) (lf 86871082795038) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9371783753541599313964) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 8707691939896383438856) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480967) (lf 10939924604) (lf 10671480967) (lf 10671480967)) (node (lf 102816485367955) (lf 83567178907672) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085524113) (lf 1144016568390221882) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566517) (lf 1153051256509267982) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080563207) (lf 107212987432990) (lf 2080563207) (lf 2080563207)) (node (lf 12416622745) (lf 810734797835190300) (lf 12416622745) (lf 12416622745)) (node (lf 15101272277) (lf 950360685974847502) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099197104318) (lf 127555966140454) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597579) (lf 3522869) (lf 1153049060304551992) (lf 1597579)) (node (lf 12148121765) (lf 954873085252239432) (lf 12148121765) (lf 12148121765)) (node (lf 5302198343) (lf 810734802667208734) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 129756533588076) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 98965710700596) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1008900882853265452) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 1153055654153191432) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697043081) (lf 83567380529176) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 711652312329994264) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 1008922871206674496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040503) (lf 140750106034196) (lf 1040503) (lf 1040503))) (node (node (lf 10330573028832560988180) (lf 918828892922937388) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001394393267) (lf 954857684640038940) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056413) (lf 140752454844436) (lf 2056413) (lf 2056413)) (node (lf 3318163) (lf 882808892466692138) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 1098992670905106512) (lf 10000343173)) (node (lf 15637880997) (lf 123153624596515) (lf 15637880997) (lf 15637880997)) (node (lf 99135754527527676485877768) (lf 7600959365160463040542) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 1062965524495695952) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121271134789642) (lf 3416479) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879669903) (lf 109960827043904) (lf 11879669903) (lf 11879669903)) (node (lf 100948774286038799349235726) (lf 1144013269854847028) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 8707628891700623392780) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 107212987154460) (lf 12013756563) (lf 12013756563)) (node (lf 134702859493557) (lf 9371756720948718764056) (lf 134702859493557) (lf 134702859493557)) (node (lf 680007) (lf 9371900864724097204300) (lf 680007) (lf 680007)) (node (lf 8523849851) (lf 6789167521225479897124) (lf 8523849851) (lf 8523849851))) (node (node (lf 3959660571) (lf 927848737702264884) (lf 3959660571) (lf 3959660571)) (node (lf 12685099180) (lf 927843783054671900) (lf 12685099180) (lf 12685099180)) (node (lf 8389369941) (lf 116010422517798) (lf 8389369941) (lf 8389369941)) (node (lf 3293455) (lf 8707691961886615994416) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 1153051260133146692) (lf 10134610055)) (node (lf 10994736873683535806474) (lf 83572548403224) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560226109437932765320) (lf 9371954882630858309662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 6789032397843495747592) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 13087408156) (lf 1171471) (lf 1171471)) (node (lf 4362477613) (lf 112159850725452) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412361) (lf 927843783054721082) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385142991847472) (lf 1071960074803331084) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 117108257235091) (lf 113254932701212) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577405107) (lf 7822320290746845429784) (lf 16577405107) (lf 16577405107)) (node (lf 1826967) (lf 950373879711924232) (lf 1826967) (lf 1826967)) (node (lf 14020088513050675347548) (lf 1062952877159186468) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960965571011592206) (lf 918841538850160698) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564831) (lf 109959484866588) (lf 1564831) (lf 1564831)) (node (lf 1826975) (lf 1044951123436044330) (lf 1826975) (lf 1826975)) (node (lf 3408159) (lf 8707908134668730171440) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3457325) (lf 1044938479991849016) (lf 155655)) (node (lf 319523) (lf 113254932701248) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 7379472335485979164702) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 950373882933149752) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490004101) (lf 3490145) (lf 13490004101) (lf 13490004101)) (node (lf 11068532859376786292748) (lf 954849992085504030) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939109294114947084) (lf 954857684640202796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1044938476770623496) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 139651064135806) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308920467) (lf 954846689523630104) (lf 16308920467) (lf 16308920467)) (node (lf 1008921229322158224) (lf 1008916274136809536) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 68727329300533) (lf 1153011674492731412) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1253527) (lf 927848736225869854) (lf 1253527) (lf 1253527)) (node (lf 34638576115755) (lf 918821190502694940) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 116008409153556) (lf 15101272217) (lf 15101272217)) (node (lf 17249059040) (lf 140753326932006) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 1089541) (lf 3440955) (lf 936853188714823742) (lf 1089541)) (node (lf 15369412773) (lf 954875284275494988) (lf 15369412773) (lf 15369412773)) (node (lf 13893165191) (lf 7527109338470707314718) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 134154580099188) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 954862086713409588) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 7527109350565335220276) (lf 130306960629901) (lf 130306960629901)) (node (lf 1067481769849749676) (lf 6272631652368769122316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11879456905) (lf 918841536568459288) (lf 11879456905) (lf 11879456905)) (node (lf 103916265447603) (lf 774702703086764056) (lf 103916265447603) (lf 103916265447603)) (node (lf 134705007206597) (lf 1144037459110920256) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023667) (lf 8781587009179482718228) (lf 2023667) (lf 2023667))) (node (node (lf 10268893333) (lf 1008913530458210348) (lf 10268893333) (lf 10268893333)) (node (lf 138001528610987) (lf 837768490630152220) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 950360687451242532) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 1071960076816597034) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 1099005865044639848) (lf 11074117765)) (node (lf 15637815433) (lf 1144037463741677664) (lf 15637815433) (lf 15637815433)) (node (lf 110514274869385) (lf 9371846796239801221150) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 140752455336016) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 3539325) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040468623) (lf 123154966773824) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967695) (lf 918833288352202804) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976913) (lf 8707655913298387664908) (lf 7449976913) (lf 7449976913))) (node (node (lf 29138736029715) (lf 107214463729692) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915996881045) (lf 7600896311467144855576) (lf 103915996881045) (lf 103915996881045)) (node (lf 581655) (lf 1008919574550937678) (lf 581655) (lf 581655)) (node (lf 8255332411) (lf 846773497975144484) (lf 8255332411) (lf 8255332411))) (node (node (lf 10671579283) (lf 1008913530995081268) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956091) (lf 1144016568389681180) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369885) (lf 116011630624806) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 1044938479454978096) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852209159) (lf 3375445) (lf 8781695128555888640080) (lf 40133852209159)) (node (lf 15772000427) (lf 98965710602268) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 7527082324569524437036) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 846766899026231304) (lf 860233) (lf 860233))) (node (node (lf 1216014782356905990) (lf 10939924544) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1450129) (lf 113259362353230) (lf 1450129) (lf 1450129)) (node (lf 5436448841) (lf 1144016568389730362) (lf 5436448841) (lf 5436448841)) (node (lf 8255365235) (lf 1153035863212032012) (lf 8255365235) (lf 8255365235))) (node (node (lf 117110136316053) (lf 116553870237724) (lf 117110136316053) (lf 117110136316053)) (node (lf 135252682408114) (lf 918817895189413912) (lf 135252682408114) (lf 135252682408114)) (node (lf 9076798002143725928598) (lf 950340894631034892) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14093884496544902398014) (lf 7674728330355460833316) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579279) (lf 954865386523361338) (lf 10671579279) (lf 10671579279)) (node (lf 35738356228145) (lf 1008918473160097820) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348696) (lf 140751649718314) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 1153051258790969392) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 140750106329144) (lf 1138821)) (node (lf 1400995) (lf 123156241842240) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 9371720695450234617886) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1098994319904112696) (lf 1876163) (lf 1876163))) (node (node (lf 13490135177) (lf 3195235) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577771) (lf 810742500590780460) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 7527172396562072010796) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 7674701293364533772296) (lf 1941613) (lf 1941613))) (node (node (lf 9731956873) (lf 878288798956634136) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579221) (lf 6346391613663047041048) (lf 31339638579221) (lf 31339638579221)) (node (lf 1745107) (lf 954875276826345536) (lf 1745107) (lf 1745107)) (node (lf 134706416615636) (lf 1153018271562596372) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302679) (lf 89620801880094) (lf 1302679) (lf 1302679)) (node (lf 11585104751532957843482) (lf 86869740339228) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761883) (lf 950360686377500692) (lf 761883) (lf 761883)) (node (lf 3162371) (lf 8707655929791062081578) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3244351) (lf 936856487249707076) (lf 4630585349)) (node (lf 161635054706722) (lf 954876383787122766) (lf 161635054706722) (lf 161635054706722)) (node (lf 57729259986953) (lf 9371783745845017919518) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 17181409375) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 102264245583930) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 837768495059386420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 7674584201973245181964) (lf 1957999) (lf 1957999))) (node (node (lf 7674638247921714299016) (lf 1008895936929988632) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103915996995749) (lf 6862999526919656341528) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 9371864833728054919240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913337) (lf 1153049057888632852) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094446217) (lf 837768497676632116) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150620029082) (lf 927840484519739420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056347) (lf 950373881590972452) (lf 2056347) (lf 2056347)) (node (lf 3326217) (lf 1153049059365027882) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 140753327587436) (lf 13221798021)) (node (lf 127555161325704) (lf 774702708455473176) (lf 127555161325704) (lf 127555161325704)) (node (lf 114912455598217) (lf 9371864810638310735902) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 1099008065611399276) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583311) (lf 927851484065415240) (lf 16040583311) (lf 16040583311)) (node (lf 8191291231262545068174) (lf 8265096207105371308084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449747505) (lf 7231952416195958210572) (lf 7449747505) (lf 7449747505))) (node (node (lf 29139004497941) (lf 13086752796) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 9371783742546483036184) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827033) (lf 1144037459111149664) (lf 1827033) (lf 1827033)) (node (lf 17114816699) (lf 8707664933691781955620) (lf 17114816699) (lf 17114816699))) (node (node (lf 12550627467) (lf 1144013272338382900) (lf 12550627467) (lf 12550627467)) (node (lf 1432213955031851066) (lf 116553870213148) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 123160135106764) (lf 134154579509286) (lf 123160135106764) (lf 123160135106764)) (node (lf 3522841) (lf 140750106263600) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205143286557491204) (lf 3490133) (lf 9003074071839315427408) (lf 9740205143286557491204)) (node (lf 8633913990596238000266) (lf 112159850332188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980235) (lf 9371756731943835041836) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 6789167505832317108232) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365063) (lf 112163273441356) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289668610479358230546) (lf 1144030863249358932) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 123709085573325) (lf 918836586887086138) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846315699) (lf 1153055654421626892) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087250813074) (lf 10939760668) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135252682358934) (lf 9371873814539030609944) (lf 135252682358934) (lf 135252682358934)) (node (lf 729173) (lf 122608164110348) (lf 729173) (lf 729173)) (node (lf 141304358985967) (lf 1153051257985663012) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8191210140077751713934) (lf 1008913531397734458) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1597507) (lf 1008919572671741980) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 1098994319367241776) (lf 17248821469) (lf 17248821469)) (node (lf 3326245) (lf 8707691962986127622194) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 8560226100085774745656) (lf 1138823)) (node (lf 10773348927599370608674) (lf 139648916504640) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412634141899923931268) (lf 7527082316872943042590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 116012436914256) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059277) (lf 954857688666898476) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 9371864818334892130348) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 8781587002582412951560) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940559) (lf 837759151089598488) (lf 14026940559) (lf 14026940559)) (node (lf 64324987412501) (lf 7379409281792660979736) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 954876376337989696) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 8707691946493453205524) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301641) (lf 810742495423397932) (lf 31337759301641) (lf 31337759301641)) (node (lf 105016045559963) (lf 94562295316508) (lf 105016045559963) (lf 105016045559963)) (node (lf 1007643) (lf 1044951121959649300) (lf 1007643) (lf 1007643)) (node (lf 3227907) (lf 7231952432688632627242) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 140750643232836) (lf 2483200005)) (node (lf 12416589989) (lf 1008922877850550356) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 954849988058808350) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 1062965523690389572) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 954865385248292922) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139599) (lf 927840484519837748) (lf 44535523139599) (lf 44535523139599)) (node (lf 140203773485263) (lf 103363488563212) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10134659219) (lf 83571205759000) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 7600869289869380583448) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 8265069198701746569292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862694456) (lf 1153055654958497812) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7969822186296669536392) (lf 98966985769012) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916399665325) (lf 1144013269854748700) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321741) (lf 1098994318561935396) (lf 6510321741) (lf 6510321741)) (node (lf 3293453) (lf 1153019372953288752) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 1153051259730493502) (lf 2617368583)) (node (lf 1400875) (lf 900803498022076440) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 8265096195010743402526) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 140753461166163) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 107212584542232) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176731369614) (lf 1144024266179592264) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1712209) (lf 9371954894725486215220) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 882808890453426188) (lf 7047094321) (lf 7047094321))) (node (node (lf 46731190509573) (lf 112155286855708) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857884217955877012) (lf 954846689523925016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728711) (lf 792708306778325000) (lf 1728711) (lf 1728711)) (node (lf 14020088513050675347548) (lf 1153022670682914852) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279072873654468628) (lf 102259078201402) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17114325179) (lf 918844280247222300) (lf 17114325179) (lf 17114325179)) (node (lf 778271) (lf 116011094589482) (lf 778271) (lf 778271)) (node (lf 3473693) (lf 8707800048277673082928) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9731907719) (lf 3359067) (lf 8781713156148537688168) (lf 9731907719)) (node (lf 59926672416811) (lf 9664692252) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 7600896322462261133356) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 7674638242969750470664) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124972175) (lf 116557896908867) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920815357025861650) (lf 711652306021744664) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573265) (lf 954865383906115642) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679221) (lf 936852086116188174) (lf 7852679221) (lf 7852679221))) (node (node (lf 1677910035) (lf 878300893987373086) (lf 1677910035) (lf 1677910035)) (node (lf 3825639449) (lf 1008889887736987672) (lf 3825639449) (lf 3825639449)) (node (lf 6510288921) (lf 950349690858405902) (lf 6510288921) (lf 6510288921)) (node (lf 140204578889967) (lf 103365904564262) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 15100747921) (lf 109962102112320) (lf 15100747921) (lf 15100747921)) (node (lf 1630403) (lf 116556554731548) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 950367285460631602) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 140750106279986) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3260715) (lf 855787295641944120) (lf 90117)) (node (lf 123155906756752) (lf 112163272884288) (lf 123155906756752) (lf 123155906756752)) (node (lf 97926681115941660810297348) (lf 6641602572536254922782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 1098994319501459506) (lf 942183) (lf 942183))) (node (node (lf 84122371432581) (lf 3408225) (lf 1153055660864077932) (lf 84122371432581)) (node (lf 59926672416805) (lf 900806796556959774) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 900814488306450476) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1153022668803866632) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955783) (lf 9664692291) (lf 113810124955783) (lf 113810124955783)) (node (lf 133603213615283) (lf 900803493189877784) (lf 133603213615283) (lf 133603213615283)) (node (lf 1008921229322191048) (lf 918844280247222336) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852564565) (lf 1153052356020912142) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893331) (lf 900809546275553310) (lf 10268893331) (lf 10268893331)) (node (lf 1515673) (lf 837756396002066460) (lf 1515673) (lf 1515673)) (node (lf 14564368585) (lf 116011094360078) (lf 14564368585) (lf 14564368585)) (node (lf 9445881518900173848766) (lf 129754989428774) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1335443) (lf 3277113) (lf 8781713129760258621496) (lf 1335443)) (node (lf 11611185285) (lf 1008916280780783688) (lf 11611185285) (lf 11611185285)) (node (lf 13893181639) (lf 9371756724247253647390) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 129757338894444) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 900818891184865332) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 1144008871808827436) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 846754804666581004) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879456909) (lf 107212584779800) (lf 11879456909) (lf 11879456909)) (node (lf 11363446580124630417428) (lf 9371657641756916432920) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 134704738771141) (lf 116556554731584) (lf 134704738771141) (lf 134704738771141)) (node (lf 974951) (lf 9002866873271107174420) (lf 974951) (lf 974951))) (node (node (lf 84628054252196339615170568) (lf 918828887084392492) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916399583387) (lf 1008900880973791260) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810587) (lf 116009482895396) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 936852087995236394) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 140751448539216) (lf 11074084997)) (node (lf 15637717129) (lf 123153624596547) (lf 15637717129) (lf 15637717129)) (node (lf 99135754527527676485861384) (lf 7822320294045380313118) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 1071972723750453328) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040468651) (lf 112159850332224) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465358) (lf 7822320306140008218676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 1153014972490792972) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 94568939094044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 837753097870065688) (lf 101716973625493) (lf 101716973625493)) (node (lf 679959) (lf 1008918475039309900) (lf 679959) (lf 679959)) (node (lf 8389615675) (lf 846770199440212004) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080595987) (lf 954862087988478004) (lf 2080595987) (lf 2080595987)) (node (lf 12685050028) (lf 954865381221548060) (lf 12685050028) (lf 12685050028)) (node (lf 6241820701) (lf 116010825220134) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 1153022671488221232) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 1153052359644790852) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 1143997877900525592) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262138234951729288) (lf 1144001175227432990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 7674476113383164837896) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789794823) (lf 98966986424372) (lf 43432789794823) (lf 43432789794823)) (node (lf 167130062790700) (lf 1144026465202847820) (lf 167130062790700) (lf 167130062790700)) (node (lf 5436465225) (lf 954865381221597242) (lf 5436465225) (lf 5436465225)) (node (lf 1657384043480219696) (lf 1098981672567603212) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 117110136283283) (lf 113262784528412) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819308695) (lf 900803496679899160) (lf 12819308695) (lf 12819308695)) (node (lf 2023623) (lf 1004417075240370184) (lf 2023623) (lf 2023623)) (node (lf 1711436585663037532) (lf 1098981674178215972) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10551960982613777399830) (lf 927843788759089210) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2089151) (lf 1144024264971190300) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 1062965521945559082) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 8781695110963702595632) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 1062952878501363768) (lf 155659)) (node (lf 352291) (lf 113262784528448) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 7527046288075924013086) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1044951124375568440) (lf 1892581) (lf 1892581))) (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292645) (lf 1008893187614048286) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 1008900880973955116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846250155) (lf 1062952875280138248) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956877) (lf 89620398440472) (lf 9731956877) (lf 9731956877)) (node (lf 8929061900174174208146) (lf 1008889885857382424) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1008921229187940496) (lf 109959484866624) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68727329169461) (lf 846770198366470164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546515) (lf 954852741804097566) (lf 10671546515) (lf 10671546515)) (node (lf 11584834533905444192282) (lf 927828389891653660) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14564270233) (lf 950352989795991572) (lf 14564270233) (lf 14564270233)) (node (lf 17249059040) (lf 140753461166118) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 872488965) (lf 3506491) (lf 1062953978281427006) (lf 872488965)) (node (lf 15369281669) (lf 1008918479804039244) (lf 15369281669) (lf 15369281669)) (node (lf 8486430125394151096454) (lf 7822257243650597011486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 134153036005471) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 1008905282241953844) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 7600896326860307644468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833036972) (lf 6493992581253686394892) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 14026940553) (lf 927848735823216664) (lf 14026940553) (lf 14026940553)) (node (lf 101716973740197) (lf 7822194189957278826520) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 139646433460288) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 9002947938064399990804) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094462613) (lf 1144008871808360492) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260109995) (lf 98960341893148) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728667) (lf 116011094540324) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 1098981674580869162) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 140753059151976) (lf 13221601413)) (node (lf 15637880969) (lf 139651063988348) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035271) (lf 7822338308443889827870) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 1071984268823871592) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819193999) (lf 9664692288) (lf 12819193999) (lf 12819193999)) (node (lf 131405532717199) (lf 9371864822732938641460) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449976881) (lf 1153018271025725452) (lf 7449976881) (lf 7449976881))) (node (node (lf 29139004465171) (lf 102265520603164) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702859460773) (lf 7822257240352062128152) (lf 134702859460773) (lf 134702859460773)) (node (lf 974871) (lf 1008922873085821012) (lf 974871) (lf 974871)) (node (lf 8255266875) (lf 8707655926492527198244) (lf 8255266875) (lf 8255266875))) (node (node (lf 10671579275) (lf 98966986260532) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 109955995140124) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 116012436029478) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 1062952877964492848) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852209157) (lf 3391829) (lf 9003056057440805912656) (lf 40133852209157)) (node (lf 129205167038635) (lf 102264245534748) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302231115) (lf 7822230229749414133804) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 7674584199774221926408) (lf 15638257865) (lf 15638257865))) (node (node (lf 87420906365067) (lf 9664225344) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879686289) (lf 1144027564714475598) (lf 11879686289) (lf 11879686289)) (node (lf 6510223437) (lf 8265042167208377647162) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 1153049057351761932) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 116561319460892) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974287270038) (lf 9371864807339775852568) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777753) (lf 950352989259120652) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 1153029267752779812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671546511) (lf 954865381221621818) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028280) (lf 112158508154908) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 950360688256548912) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 1153052358302613552) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 1153025970560024632) (lf 1204357)) (node (lf 1466531) (lf 123158389325888) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 6862999530218191224862) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 140751649833016) (lf 1876131) (lf 1876131))) (node (node (lf 7379382255801213173892) (lf 3228003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460059301) (lf 837764098355052588) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871749) (lf 900814491796176940) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501035) (lf 7674728314962298044424) (lf 8389501035) (lf 8389501035))) (node (node (lf 97316511015049) (lf 878296495538143256) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864371) (lf 6641539518842936737816) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728707) (lf 1008918473160097856) (lf 1728707) (lf 1728707)) (node (lf 134706416615604) (lf 846774596413046804) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237127) (lf 86869740642334) (lf 1237127) (lf 1237127)) (node (lf 11585104749883086422042) (lf 1144001175226662940) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007699) (lf 116011094409236) (lf 1007699) (lf 1007699)) (node (lf 3187075) (lf 1153018273038991402) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1044942878306795588) (lf 1409392645)) (node (lf 1324114368157466630) (lf 1008919579315667022) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729796874309) (lf 900806791725056030) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 17181696188) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 900822189719748666) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 9371783757939645825076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735147) (lf 8707601870102859120652) (lf 8523735147) (lf 8523735147))) (node (node (lf 1204243) (lf 1008913529116033048) (lf 1204243) (lf 1204243)) (node (lf 103915996995733) (lf 810731500105793560) (lf 103915996995733) (lf 103915996995733)) (node (lf 8117540287063797563540) (lf 8265069196502723313736) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597305) (lf 9003074038853966594068) (lf 7852597305) (lf 7852597305))) (node (node (lf 12416393353) (lf 837768491234181172) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150619963546) (lf 954862082686615580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956932425629850) (lf 1044951123033391140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 1153051258388316202) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 1099009163579523182) (lf 7231862348606289805445)) (node (lf 127555698196616) (lf 810731505474502680) (lf 127555698196616) (lf 127555698196616)) (node (lf 128107668906181) (lf 7822347315643144585246) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 140753326932051) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (node (lf 104465417191566) (lf 954873081829687368) (lf 104465417191566) (lf 104465417191566)) (node (lf 8781650092566125297806) (lf 954862085371232308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726417) (lf 8560117989505461846028) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190542357) (lf 109964249595932) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 900803493190172696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777863) (lf 950340894362599432) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 1153019372147982372) (lf 16846315707) (lf 16846315707))) (node (node (lf 837756402512576650) (lf 1144013269854871604) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1432213954964701214) (lf 123151745286172) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 794719) (lf 950356289807319082) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 8707746005082144538672) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188989885655097350) (lf 3539285) (lf 1153051260938453072) (lf 1188989885655097350)) (node (lf 1417261) (lf 113259361976348) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 837764092986343468) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 846770197561163784) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956871) (lf 113262785069134) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357093109794) (lf 123154967003232) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 114912858316945) (lf 9371864826031473524794) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056519836713138) (lf 7674584203072756809742) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087049461892) (lf 13087244316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 8265096191712208519192) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 1098994316951322636) (lf 5973385241) (lf 5973385241)) (node (lf 141304358985919) (lf 1153052357497307172) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10671562897) (lf 102265521143866) (lf 10671562897) (lf 10671562897)) (node (lf 565315) (lf 113258019799068) (lf 565315) (lf 565315)) (node (lf 17248821465) (lf 140751649767472) (lf 17248821465) (lf 17248821465)) (node (lf 3162407) (lf 1153022671622438962) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 8707800052675719594040) (lf 1204359)) (node (lf 10773348923200854310916) (lf 139651063988288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 7600869293167915466782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 127555966140499) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884139) (lf 94567664681004) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912724033677) (lf 927836089560449068) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 9002947931467330224136) (lf 8389500973) (lf 8389500973))) (node (node (lf 114910844559503) (lf 878304192119652376) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339638464533) (lf 7526983234382605828120) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1008919572671742016) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705476960436) (lf 1153022669609173012) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 31337759285257) (lf 94568939257900) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001528627387) (lf 900814488306286620) (lf 138001528627387) (lf 138001528627387)) (node (lf 104576584825608356753915930) (lf 1062965520469164052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3252619) (lf 8560118005998136262698) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 1044949475376562256) (lf 4630683653)) (node (lf 11879620745) (lf 116561319788628) (lf 11879620745) (lf 11879620745)) (node (lf 99135754527527676485877828) (lf 1008893184392560670) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564517) (lf 140751649931332) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707709974640019669132) (lf 1008908580776837178) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 954862082686713908) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718443) (lf 6494019602851450667020) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403094675) (lf 107212585271320) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 7822230218754297856024) (lf 134702322573461) (lf 134702322573461)) (node (lf 729159) (lf 927853681746493516) (lf 729159) (lf 729159)) (node (lf 1693418338057388088) (lf 936838887815561252) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1269787) (lf 98960543318068) (lf 1269787) (lf 1269787)) (node (lf 103916332548268) (lf 102258876825628) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389402717) (lf 140751649669156) (lf 8389402717) (lf 8389402717)) (node (lf 3326221) (lf 846777896827027504) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9002947964452679057476) (lf 9597689991)) (node (lf 58827831861259) (lf 918817896531591192) (lf 58827831861259) (lf 58827831861259)) (node (lf 128107132035209) (lf 954849990743326750) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 140753461993582) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891648401546) (lf 107212585435160) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130854635831438) (lf 927853683088670796) (lf 130854635831438) (lf 130854635831438)) (node (lf 44535523156041) (lf 1144013269855338548) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260479568) (lf 936852085981970444) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46732801187861) (lf 112163272884252) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 1008889885857677336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2023635) (lf 950357387037261832) (lf 2023635) (lf 2023635)) (node (lf 1711436586065756268) (lf 882808892064038948) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1279072873654468620) (lf 107214866481210) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12819325087) (lf 927851479636181020) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 122608164356138) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 8781587024572645507120) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110510650499207) (lf 3391835) (lf 1153051262549065832) (lf 110510650499207)) (node (lf 24741897609229) (lf 139647641436188) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 7822257251347178405932) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 1153018270757289992) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 116561319952468) (lf 13892722831) (lf 13892722831)) (node (lf 12550840499) (lf 774702701744455704) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556937) (lf 9371900854828492554298) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415221) (lf 1062952875682791438) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2080579607) (lf 837759151492251678) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 9371954879332323426328) (lf 4362543129) (lf 4362543129)) (node (lf 729161) (lf 116008006500366) (lf 729161) (lf 729161)) (node (lf 140204578824383) (lf 140749299908646) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10604445840) (lf 109964249595968) (lf 10604445840) (lf 10604445840)) (node (lf 1663171) (lf 1144030862041055260) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 950373882530496562) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 1153025970157371442) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 882808893406216248) (lf 155653)) (node (lf 15033630864) (lf 113254932676643) (lf 15033630864) (lf 15033630864)) (node (lf 97926681115943859833552900) (lf 6862963501421172195358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 140752455090226) (lf 843843) (lf 843843))) (node (node (lf 9731907717) (lf 3440993) (lf 1153055660998295662) (lf 9731907717)) (node (lf 59926672416781) (lf 918821195066474526) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 918828887084367916) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 882808890184990728) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892837519) (lf 13087408252) (lf 13892837519) (lf 13892837519)) (node (lf 12550824083) (lf 918817891967795224) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 927851479636181056) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564533) (lf 846766899831537684) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671562903) (lf 900827138461597726) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 86865713807388) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 1098994317085540366) (lf 14564368537) (lf 14564368537)) (node (lf 9408965512754617893054) (lf 17181409318) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1153051259327840312) (lf 1597587)) (node (lf 15369347237) (lf 109964250021960) (lf 15369347237) (lf 15369347237)) (node (lf 15503794375) (lf 837756396404949022) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 130854501072979) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 918833289694380084) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 837768491032854580) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307833233612) (lf 846758103201513484) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14026940557) (lf 900809545872900120) (lf 14026940557) (lf 14026940557)) (node (lf 11363716797751741530132) (lf 6641602569237720039448) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311307415701) (lf 1144030862041055296) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 8560226080294565445652) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028832560988168) (lf 918841537910636588) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001394393259) (lf 94566321848348) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056415) (lf 950352990869733412) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 1044938479052324906) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 1062977068025610344) (lf 13221568645)) (node (lf 12416589961) (lf 123158389555296) (lf 12416589961) (lf 12416589961)) (node (lf 114912455614661) (lf 8265042151815214858270) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 1098994321514725456) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121271134789636) (lf 3473789) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12819243151) (lf 113259361976384) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929432590) (lf 9371846808334429126708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983758) (lf 6789194529629104635916) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 107213926793244) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 7379535382582227583000) (lf 134702591025317) (lf 134702591025317)) (node (lf 778263) (lf 9371954907919625748556) (lf 778263) (lf 778263)) (node (lf 8523833451) (lf 8707628904894762926116) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080595979) (lf 954870335466537012) (lf 2080595979) (lf 2080595979)) (node (lf 1564735) (lf 1008908577555300380) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 14161510438) (lf 8389369933) (lf 8389369933)) (node (lf 3293461) (lf 882808892869345328) (lf 3293461) (lf 3293461)))) (node (node (node (lf 891795199122014343) (lf 3457359) (lf 1153055658179723332) (lf 891795199122014343)) (node (lf 12550774955) (lf 86871082516508) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769480) (lf 6862999537914772619308) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1108016365787996358) (lf 7674485120582419595272) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1215988393071165446) (lf 107214464483380) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1450157) (lf 954876380364570702) (lf 1450157) (lf 1450157)) (node (lf 6510223439) (lf 1008908577555349562) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 140750105968652) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190661) (lf 116553869975580) (lf 99516071190661) (lf 99516071190661)) (node (lf 16577454265) (lf 9371846792941266337816) (lf 16577454265) (lf 16577454265)) (node (lf 1630359) (lf 1062965519663857672) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 140750106165284) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399822) (lf 927848738104918074) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 927853678659469340) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 1071972721200316458) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 1153049059767681072) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 1071960077756121144) (lf 77978150488493595035746308)) (node (lf 417827) (lf 116559171977280) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 7822194193255813709854) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1062965522885083192) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511147) (lf 86871083286558) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114897932) (lf 94566322012204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 1098981672299167752) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015053) (lf 107212584484888) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 83571205439512) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 1144024264971190336) (lf 696403) (lf 696403)) (node (lf 134706483601589) (lf 846773496901402644) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237139) (lf 954870333990141982) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957909034) (lf 954849988058529820) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008925627771322520) (lf 950356288330924052) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17249059040) (lf 6789194546121779052586) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 1071961177536184382) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1144026463994478627) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 8264979101420431556638) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 17181409363) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 98965711192116) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 7822257255745224917044) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 6789140486433576091660) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114910844559497) (lf 954852741401444376) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973740181) (lf 774702707113295896) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206549) (lf 7600977402648716738632) (lf 134705007206549) (lf 134705007206549)) (node (lf 2089207) (lf 1153035863748902932) (lf 2089207) (lf 2089207))) (node (node (lf 10268876937) (lf 1144021519279570988) (lf 10268876937) (lf 10268876937)) (node (lf 7010609527555859234970) (lf 900818886352863260) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056395) (lf 950363985986175012) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 140750106214442) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 1071986466303623276) (lf 11074183301)) (node (lf 101166882259080) (lf 83572547616792) (lf 101166882259080) (lf 101166882259080)) (node (lf 128106595147913) (lf 8265060166213724373022) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 140753059340392) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583339) (lf 139647641436224) (lf 16040583339) (lf 16040583339)) (node (lf 131405532684431) (lf 7822347327737772490804) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449944145) (lf 1153019370537369612) (lf 7449944145) (lf 7449944145))) (node (node (lf 46731190509587) (lf 107214866432028) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460757) (lf 8264979098121896673304) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038938879508502) (lf 9371954912317672259668) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816755) (lf 1153018272636338212) (lf 17114816755) (lf 17114816755))) (node (node (lf 12550660251) (lf 107214464319540) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705567) (lf 112155286831132) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 129756532932646) (lf 15101305037) (lf 15101305037)) (node (lf 3473689) (lf 1071960077219250224) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1188963496369373188) (lf 3424597) (lf 1153049061915164752) (lf 1188963496369373188)) (node (lf 12550758539) (lf 9664200732) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 8264952087519248678956) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 1153011673687425032) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956875) (lf 13087408192) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 1008922874427998292) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 900822188377571386) (lf 6510223433) (lf 6510223433)) (node (lf 16846332147) (lf 1153051256375050252) (lf 16846332147) (lf 16846332147))) (node (node (lf 810731505810817156) (lf 123156241842204) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135252279705750) (lf 7822347312344609701912) (lf 135252279705750) (lf 135252279705750)) (node (lf 6510288981) (lf 950360685840629772) (lf 6510288981) (lf 6510288981)) (node (lf 14093884494345342271550) (lf 1153035864822644772) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12819095695) (lf 954870335869190202) (lf 12819095695) (lf 12819095695)) (node (lf 175926223028272) (lf 1144026463994478620) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 116011094638640) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 1153055656837546032) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 8707746009480191049784) (lf 1335429)) (node (lf 1351717) (lf 10939760704) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 810734798640676894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 140752455139384) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3260771) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 94567664189484) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 7822338316140471222316) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930564993069) (lf 8560226073697495678984) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 114908697059465) (lf 810737553325326360) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 6862900447727854010392) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 112158508154944) (lf 1990867) (lf 1990867)) (node (lf 134706416484532) (lf 1153019371074240532) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1253401) (lf 107212987924510) (lf 1253401) (lf 1253401)) (node (lf 105016045559987) (lf 810742494416699420) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007691) (lf 936830091924209684) (lf 1007691) (lf 1007691)) (node (lf 3195139) (lf 1153019372550635562) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 1062957276816310340) (lf 2483134469)) (node (lf 1324114368157466630) (lf 113262784905294) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535120437257) (lf 918821190502973470) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 1062965523287736382) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888523) (lf 3506553) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488486564) (lf 918836588229263418) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 900818886352961588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 1153011673955860492) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 83571205496856) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460787) (lf 7379508360984463310872) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406036) (lf 8265096218100487585864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338862825560) (lf 1153051256911921172) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 14563877001) (lf 878304193998700596) (lf 14563877001) (lf 14563877001)) (node (lf 9224218816401005428890) (lf 1008905279020367900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810525) (lf 1062965521542905892) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 1153055656434892842) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3490121) (lf 140753461805166) (lf 1006706695)) (node (lf 127555698294920) (lf 837753103238774808) (lf 127555698294920) (lf 127555698294920)) (node (lf 128106595131529) (lf 8265069173412979130398) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 140753327775852) (lf 7449944167) (lf 7449944167))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130854635831466) (lf 1008916277358231624) (lf 130854635831466) (lf 130854635831466)) (node (lf 8781650092566125265038) (lf 9371900851529957670964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315726385) (lf 8707691942095406694412) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801155093) (lf 112155286593564) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 918817891968090136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2023641) (lf 116007603847176) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 846777896021721124) (lf 16846250171) (lf 16846250171))) (node (node (lf 1279038238836817932) (lf 102258876825635) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564859) (lf 8322023452) (lf 1564859) (lf 1564859)) (node (lf 778319) (lf 950357389318963242) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 1153029268558086192) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989885655097348) (lf 3359063) (lf 1153052360450097232) (lf 1188989885655097348)) (node (lf 26941055131685) (lf 116557896908828) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 7379535393577343860780) (lf 13893197963) (lf 13893197963)) (node (lf 8255283307) (lf 7674611221371986198536) (lf 8255283307) (lf 8255283307))) (node (node (lf 113809185431687) (lf 116557896908835) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920812058490978322) (lf 1144037460319125600) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709085573321) (lf 927843786141843514) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 103363622780942) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813060) (lf 139648916504604) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953542169) (lf 954846692208443416) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288969) (lf 140751649472524) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953199) (lf 1153055656032239652) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15100797081) (lf 107214866972730) (lf 15100797081) (lf 15100797081)) (node (lf 614467) (lf 1144027563506122780) (lf 614467) (lf 614467)) (node (lf 17248821457) (lf 950360688390766642) (lf 17248821457) (lf 17248821457)) (node (lf 3211559) (lf 1062952878098710578) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1153035866164822072) (lf 1597575)) (node (lf 10773348927598900822020) (lf 918844288233209928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 7822230222052832739358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 127557510332520) (lf 1990891) (lf 1990891))) (node (node (lf 5033287691) (lf 3375473) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125901) (lf 1144008873016803372) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960662733) (lf 8265096202707324796972) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315497005) (lf 1153035862943596552) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731940489) (lf 83567178965016) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 7600770210677578252312) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 113258019799104) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 1062952876085444628) (lf 2023543) (lf 2023543))) (node (node (lf 10330428896601853558792) (lf 107213926957100) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399648939) (lf 918828887084204060) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810643) (lf 1071972719723921428) (lf 1810643) (lf 1810643)) (node (lf 3285391) (lf 8707691958588081111082) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 1062963873886077008) (lf 4630814725)) (node (lf 15637815461) (lf 1144030862041055299) (lf 15637815461) (lf 15637815461)) (node (lf 99135164195684672269221896) (lf 86869740617758) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6778560549) (lf 1044951125986181200) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474035109892) (lf 3375485) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8707709976289488437388) (lf 102264246075450) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197556239) (lf 1008905279020466228) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452495) (lf 6789167508031340363788) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 1144021517937393688) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 8264952076524132401176) (lf 103916265447589) (lf 103916265447589)) (node (lf 974937) (lf 8265096220299510841420) (lf 974937) (lf 974937)) (node (lf 1693417238545760312) (lf 140748494520356) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 2080612379) (lf 107214463828020) (lf 2080612379) (lf 2080612379)) (node (lf 103916332548268) (lf 900822184887795740) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510321693) (lf 140752454975524) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 7674674293757002055728) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 1153035866970128452) (lf 10134560903)) (node (lf 10994520700901422022666) (lf 927825095786348568) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262142083443769540) (lf 9371900839435329765406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 140753864646772) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 10939924508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130854635782286) (lf 954875280852942924) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750412365) (lf 900822184887844922) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260479536) (lf 1044938477039058956) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 83418980840614172431630340) (lf 113254932439068) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819308723) (lf 83571205734424) (lf 12819308723) (lf 12819308723)) (node (lf 1728663) (lf 950360685572194312) (lf 1728663) (lf 1728663)) (node (lf 1711436586065756252) (lf 936852087592583204) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279072873654419468) (lf 900822190994817082) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17114325179) (lf 954873077803057180) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 950367284923760682) (lf 1827023) (lf 1827023)) (node (lf 3522845) (lf 9002947953457562779696) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10268778631) (lf 3490139) (lf 1153052362060709992) (lf 10268778631)) (node (lf 59926403964965) (lf 810734804009386014) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 8264979109117012951084) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 7674647250169005228040) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480971) (lf 123158389719136) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 810731499300290584) (lf 12148170899) (lf 12148170899)) (node (lf 114912724066449) (lf 1008908579434659898) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389566565) (lf 140750105985038) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910023) (lf 878304192522305566) (lf 1677910023) (lf 1677910023)) (node (lf 1405158271937314840) (lf 1143997876692549656) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5973286937) (lf 950352989393338382) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099734106334) (lf 1062950674377408550) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123155906756752) (lf 112155286831139) (lf 123155906756752) (lf 123155906756752)) (node (lf 1613893) (lf 123153624596508) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 1044951123972915250) (lf 942181) (lf 942181)) (node (lf 3162411) (lf 1153035865762168882) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3326251) (lf 936852088934760504) (lf 90119)) (node (lf 303139) (lf 113260637044800) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 774706001621647390) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 116011094704184) (lf 942187) (lf 942187))) (node (node (lf 10268778629) (lf 3473761) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 927828394321231902) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 927836086473326636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 936852085713534984) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600770206283894702214) (lf 139648916652158) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16308986035) (lf 927825091356753944) (lf 16308986035) (lf 16308986035)) (node (lf 1008921229322190992) (lf 954873077803057216) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7852433461) (lf 9002749779680795328532) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893319) (lf 927831144039825438) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 900806791724777500) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 950349691261059092) (lf 15101272265) (lf 15101272265)) (node (lf 2105598) (lf 140753058463782) (lf 2105598) (lf 2105598)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 1153055657374416952) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 927853686511222860) (lf 12148056197) (lf 12148056197)) (node (lf 13490512007) (lf 7379535385880762466334) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 130856045215854) (lf 1597603) (lf 1597603))) (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 927840488949137460) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886822541) (lf 7379535397975390371892) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233580) (lf 1153002877862707212) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114910844559501) (lf 900827138058944536) (lf 114910844559501) (lf 114910844559501)) (node (lf 11363716797751741415444) (lf 6862963498122637312024) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134704738771093) (lf 123153624596544) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783987) (lf 8707800032884510294036) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560971784) (lf 954870334929666092) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911211163) (lf 1144008871808172060) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 950357388916310052) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 1062952877561839658) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 1071984267280367720) (lf 10000375941)) (node (lf 15637881009) (lf 1144037461594194016) (lf 15637881009) (lf 15637881009)) (node (lf 128106595147973) (lf 900806795214782494) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 140751447679056) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3506557) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040583345) (lf 116557896908864) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967751) (lf 7822338320538517733428) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976937) (lf 846773496364531724) (lf 7449976937) (lf 7449976937))) (node (node (lf 15944596496403) (lf 98966985670684) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025301) (lf 7527109335172172431384) (lf 134702591025301) (lf 134702591025301)) (node (lf 974919) (lf 1144026463994871884) (lf 974919) (lf 974919)) (node (lf 8523833403) (lf 1153014974101405732) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959676955) (lf 1008905283517022260) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244511) (lf 102262903357468) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241755165) (lf 116011227922470) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 936852088397889584) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3490127) (lf 8707908152260916215888) (lf 1122313)) (node (lf 11611234443) (lf 94567664025628) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 810742495222071340) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 7674512142180183867400) (lf 1908841) (lf 1908841))) (node (node (lf 1216014781350232070) (lf 107214867136570) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11879686289) (lf 1008919575893114958) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 102262903406650) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 8560226075896518934540) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235077) (lf 116559171977244) (lf 117108257235077) (lf 117108257235077)) (node (lf 104465954128022) (lf 7822338305145354944536) (lf 104465954128022) (lf 104465954128022)) (node (lf 2023575) (lf 1071972718918615048) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902529118) (lf 1153025969217847332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613777367054) (lf 954865381221548067) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 954875276826345500) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 1098994318964588586) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522847) (lf 8781713125362212110384) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1098981675520393272) (lf 1106053)) (node (lf 1351843) (lf 116561319460928) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 774706005648179230) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1071972722139840568) (lf 1990885) (lf 1990885))) (node (node (lf 13490069641) (lf 3162467) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 1144001176435408926) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 1144008871808335916) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 140750105935880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059469) (lf 734173610880778264) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579237) (lf 1143997876691763224) (lf 31339638579237) (lf 31339638579237)) (node (lf 680003) (lf 927853678659469376) (lf 680003) (lf 680003)) (node (lf 134705544077493) (lf 9002803822876323872788) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751532957909018) (lf 1008893184392282140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007709) (lf 950357387842568212) (lf 1007709) (lf 1007709)) (node (lf 2105568) (lf 846773498377797674) (lf 2105568) (lf 2105568)))) (node (node (node (lf 2483101701) (lf 3211583) (lf 140750240579646) (lf 2483101701)) (node (lf 161630826807302) (lf 1144026463994478659) (lf 161630826807302) (lf 161630826807302)) (node (lf 40136939708425) (lf 837756400431480862) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 17181597884) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 1144013271063314484) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 8264979113515059462196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307430383788) (lf 846766899294666764) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14027202705) (lf 954870333587488792) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025331) (lf 9371720692151699734552) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 8265060189303468556360) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023655) (lf 9003056024455457079316) (lf 2023655) (lf 2023655))) (node (node (lf 12416393365) (lf 837768490630152227) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 918833285130780700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1663131) (lf 950367284521107492) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 1153035865225297962) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 1099008064067895404) (lf 13221666949)) (node (lf 127555698294948) (lf 711652313672171544) (lf 127555698294948) (lf 127555698294948)) (node (lf 128107132035269) (lf 918821193724297246) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 1071986467847127148) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040419471) (lf 918844284810657864) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 927840487606960180) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449944113) (lf 846777894411108364) (lf 7449944113) (lf 7449944113))) (node (node (lf 15944596496389) (lf 10939269148) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322458773) (lf 837753101896597528) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 1144030862041382996) (lf 1777875) (lf 1777875)) (node (lf 17114816747) (lf 846774597486788644) (lf 17114816747) (lf 17114816747))) (node (node (lf 12550627475) (lf 1144013269854748707) (lf 12550627475) (lf 12550627475)) (node (lf 1432179870104240158) (lf 113254932676636) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 14832804045) (lf 130856044576806) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 1098981674983522352) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188989884648439812) (lf 3473749) (lf 8781713142954398154832) (lf 1188989884648439812)) (node (lf 15772115115) (lf 109960827043868) (lf 15772115115) (lf 15772115115)) (node (lf 15772262603) (lf 810742499248603180) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 936823494652772360) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113809185431691) (lf 109964250185800) (lf 113809185431691) (lf 113809185431691)) (node (lf 32439150206995) (lf 116557897236564) (lf 32439150206995) (lf 32439150206995)) (node (lf 114912858317001) (lf 7822338323837052616762) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 1153052355886694412) (lf 16443662515) (lf 16443662515))) (node (node (lf 954846693886673028) (lf 123158389325852) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135252682408086) (lf 927825094444171288) (lf 135252682408086) (lf 135252682408086)) (node (lf 5973385289) (lf 116011094343692) (lf 5973385289) (lf 5973385289)) (node (lf 141304358985975) (lf 1153049058962374692) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 105014032031887) (lf 1008908582051905594) (lf 105014032031887) (lf 105014032031887)) (node (lf 175926222979120) (lf 954876376337989660) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305041) (lf 122608164405296) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 846777896961245234) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 1153029269094957112) (lf 1597573)) (node (lf 10773132750418740527108) (lf 13087244352) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7822338331541218279556) (lf 7379508364282998194206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 116011631607876) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 918828891647868972) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 8265060173910305767468) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501029) (lf 8707800026287440527368) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456911) (lf 878300893584719896) (lf 11879456911) (lf 11879456911)) (node (lf 64324987412517) (lf 711652308303462424) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 1144026463994478656) (lf 1728659) (lf 1728659)) (node (lf 1103514964915290292) (lf 846777894947979284) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 13745439023113) (lf 1144021518340046878) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 837764092583575580) (lf 105016045559979) (lf 105016045559979)) (node (lf 614427) (lf 950373880517230612) (lf 614427) (lf 614427)) (node (lf 3219847) (lf 846777896424374314) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 1098986073835339844) (lf 4630618117)) (node (lf 1324114368157466630) (lf 1144027568137027662) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729259970569) (lf 927828389891932190) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 1044951125180874820) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932939) (lf 3539321) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707655931444491223180) (lf 927843787484020794) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 918833285130879028) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 828739301008523276) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422724115) (lf 89620399226904) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 7527082313574408159256) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1008916276016054344) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693418338862825528) (lf 1153052356423565332) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428007049) (lf 98960341893155) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224227823600260169882) (lf 98964368424988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321749) (lf 1071972720797663268) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 846774598292095024) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 140753864458356) (lf 2617319431)) (node (lf 1044936280432214152) (lf 83572547911704) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107668971721) (lf 927828392979054622) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 140753327874156) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130853696258190) (lf 109960827469896) (lf 130853696258190) (lf 130853696258190)) (node (lf 8781650092016033906830) (lf 1008905280899776564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315529777) (lf 1153022669072302092) (lf 7315529777) (lf 7315529777))) (node (node (lf 29139004465157) (lf 112161125400604) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 927825091357048856) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777815) (lf 950352988990685192) (lf 1777815) (lf 1777815)) (node (lf 1144052310303654074) (lf 8707691955289546227748) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10478164980977407000588) (lf 102265520652346) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325087) (lf 139646432968732) (lf 12819325087) (lf 12819325087)) (node (lf 1040479) (lf 950360687853895722) (lf 1040479) (lf 1040479)) (node (lf 3440925) (lf 8560226095687728234544) (lf 3440925) (lf 3440925)))) (node (node (node (lf 84122371432583) (lf 3424599) (lf 1153055658985029712) (lf 84122371432583)) (node (lf 26941055131661) (lf 123154966773788) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 7527109346167288709164) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 846773496096096264) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671497359) (lf 116559172468820) (lf 10671497359) (lf 10671497359)) (node (lf 92487031319405306755432466) (lf 139647641436284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858284177) (lf 8265096210403906191418) (lf 114912858284177) (lf 114912858284177)) (node (lf 8389566579) (lf 1153018271159943182) (lf 8389566579) (lf 8389566579))) (node (node (lf 1237015) (lf 139651063988252) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 9371900836136794882072) (lf 4362543157) (lf 4362543157)) (node (lf 794713) (lf 950340894765252622) (lf 794713) (lf 794713)) (node (lf 141304358887615) (lf 828755793682972710) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15100797073) (lf 1144021520219095098) (lf 15100797073) (lf 15100797073)) (node (lf 1614019) (lf 1008922871206674460) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 116011094655026) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227943) (lf 1098981675117740082) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 8707908139066776682552) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 927851487487967304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 8264952079822667284510) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 129754989428819) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 837768496401563700) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 9371900847131911159852) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792233005) (lf 1153051256106614792) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316510998665) (lf 89620398735384) (lf 97316510998665) (lf 97316510998665)) (node (lf 64325255864341) (lf 7822131139562495524888) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 1144027563506122816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974963) (lf 1098981673104474132) (lf 974963) (lf 974963))) (node (node (lf 10330573011789929414664) (lf 918828887084204067) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399648923) (lf 927836086473162780) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810635) (lf 140751649538068) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 1153022671085568042) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 1071971073140834384) (lf 9463472261)) (node (lf 12416491657) (lf 1144030866671910996) (lf 12416491657) (lf 12416491657)) (node (lf 99135754527523827993837576) (lf 1144001175226941470) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906709733) (lf 1062963868517163088) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819243179) (lf 1144016569598197818) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465414) (lf 98964368523316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 846770197829599244) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 89620801110044) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 810731504132325400) (lf 103916265447573) (lf 103916265447573)) (node (lf 729111) (lf 954875279510765644) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 6494019616045590200356) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 900827139937992756) (lf 1946378251) (lf 1946378251)) (node (lf 12685099188) (lf 918836583665713180) (lf 12685099188) (lf 12685099188)) (node (lf 6241820749) (lf 116009885581350) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 8560118009296671146032) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 1153049061109858372) (lf 13355786375)) (node (lf 10994736881380184383522) (lf 954846693550620696) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7969930299079227113608) (lf 1008893186271871006) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 140753864745076) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401540) (lf 9664225308) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 1008918476381487180) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 918836583665762362) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260282928) (lf 1062952875548573708) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 99516071190675) (lf 113260637044764) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416606359) (lf 1143997876692058136) (lf 12416606359) (lf 12416606359)) (node (lf 2023647) (lf 116011094310920) (lf 2023647) (lf 2023647)) (node (lf 1711436586065690716) (lf 1044938478649671716) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1302559) (lf 900827140340645946) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 1008916274136809500) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 950373881993625642) (lf 2089183) (lf 2089183)) (node (lf 3359007) (lf 1153035865627951152) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 1153055660595642472) (lf 110511187370119)) (node (lf 59926403964941) (lf 837756401773658142) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 837764097012875308) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 7674674271766769500168) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124955787) (lf 9664692259) (lf 113810124955787) (lf 113810124955787)) (node (lf 16308936883) (lf 837753097467166744) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556881) (lf 9371954898024021098554) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566549) (lf 1153035863346249742) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080563219) (lf 89620801388574) (lf 2080563219) (lf 2080563219)) (node (lf 1515701) (lf 774706000279355420) (lf 1515701) (lf 1515701)) (node (lf 729113) (lf 950357387439915022) (lf 729113) (lf 729113)) (node (lf 9445881521099733975230) (lf 114361826410534) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15033680024) (lf 112161125400640) (lf 15033680024) (lf 15033680024)) (node (lf 46734412161093) (lf 1144037459110920220) (lf 46734412161093) (lf 46734412161093)) (node (lf 827459) (lf 1062965522482430002) (lf 827459) (lf 827459)) (node (lf 3195179) (lf 1153052358436831282) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p40245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a5473783d11cfa0c34874802900920144115804d1cce0c6474d899f21ea39d24cfc1371d2618c41f98657133e1a0c356847904621fcc3fa87930f2e210c40a840505f214643728716933f3a4c7318e97095e12144cf50e984823a5418684b51cf2083c87451318f361fda876c20f045a1944749864b1d2e12d473c8e63095e12148764899a27e19dc40387a38c121e8c44c4695861a12d473c820f04e61a548988e74a28f0124116469584e6090474a8e6f0cae0f4473e830d041e1a5474c9147045a18ac32586510c9e3a5c7498e9b0ce60fcc3738609224222428a3c30d04823a54737865707a239f4115804d1cce0c6409b8e9b0e2608c437287f90f3a0be234ac30d04e639bc1e88e7d041e0b3c7328059045e1fcc3fa87930f2e210c3ca881511221a541168029009201440268e631d26399c04b83f3026e003234ac2411d2a39bc32b83d11cfa18ac32586510c9e3a5c7498e9b07e61b9c30482f90e0e1a540028404a1d70c3410783110626399c8758e9aa28b0c34107831106263a1c7338e9b052643ae026864f045913361fc8063099a198c21543d1861a12d473c820f21d6399c02683d1045a191432589a31d29450e13c9141a1ee39d289fc67704bd0f4689a83d1225e39fa89ec6a5105f19fc34085b287a344d473a84b5225a1ffc3cb882f227639e474383951d220fa41e887650f0e3a72896c273096a44b473c513b861a0efc743512f9cea09cc25a912f1cf144e631480270e5e44de0c9836ea1d743ac73a9133226b0a4c7435133861a083c899860d0c1e3a1c1ce830b003e09c2899c30d041e08b4008801321ee0c2c30e8270a22f0e7488b513184ee09e47318e970092192c1165127855a3a1a875c4b51cf243ac13991271cfe44be1208e6f1d2a195c11887f50f2e1ffc896d0f104be398c33b82af1d2d449e112830d063e3a6c882c6ef0e2543ae18690f51cfe0c7c8758e9aa1eb12d473c820f048239bc74a865704621fd43cb87ff21e2398c024822d0c963a5c33b827904bd43c604c827704b943ae18684b51cf2083c32786ef045a005c014804900a2398c749809904ee09743fe87ff0f261e5c3fa8e6f07e608c42fc86530cb243ac3148e99090a19f474b44b5841e441411c8e7f096a399c87a830d062243c418f8e7d1cea3a6c11e820b0c9e39bc74a822d0cae004c02490ff1cc60e1c118912922471fd4884c8bb0ffd43d625a8e67220a083c737820922123a6c32791231d223a1c1a5822d047a004400980491d2a398c32b912704621fd43cb87ff102a44a473a912b21ea39f2895c13705e144a604c82630ce219dc3538e96a24f0e1c87f8e7d071239d413886830d123a5c3638e98a24b1a0c353479d8f3a2062891d1091d3639bc10484b51cce4414743834b077a08f41c383951d2a39f432b813705e22054890c7970fea08c288fd1130f6544761fb80510ca2106288dc7770f1944661fb80510ca2106a88bc68304e1442611c8e7f047a44223e2c20904611e860ae87a10f8944561988e86a22722e43fe51118d061aa2887c23105e644363fa910b91762052884c7331d29441e00482f4896b12d41a48e86896b013488282391cfe083c11686450c9e3a543998e9a895f12d42cf84aea20b0a7c743510388e212c23dcc87f0f7144063db88479152211a87fc6ef061543f61048236a1f70cf47434c6991521fb24d0c6370072087a4cfcc6913420c4418a8e7f1cd643c41168e790482267c74a50f98d1a02bc13850f58dde0e7418550f1a1e2399c87a82391cfd43de1ce8e86a1eb0c4418f8e871cfa3a6c1ce90f38c9e1bbc1858013045943c6026822d0472183c3278e7f1d360c4c7438e7d073a04f418550ed934243a6116864b13471b5474b499f9cde199c16f825506fe31a432b899f134600a40248051009a398c8748e931cce18c48768e75059e43be3678e98a1db026487587930fe608c2875c7b31086030c0ad840491271e6c4498608a1d30b7c0988a968d571aac30686aea1cf082c02c8232a1cb23343ef50e38c8619ba870c6ef06721c5a86ed0e109d24372870d0dd09be2b4286fc4e90cd2419a86ecadb09c62b3a11ac0570469436e12a824d21b3191433750d7815e16ca86ac6ef0c821c42429c8a510a5434e3348b18a1a319a460b50cf8bb614442c08568a19b176c278846d09a1432e2ee90aea193028c14780d49f7f3efc36c86d7203d3efe7df86d31f81431e34286c48eab1d543a9862888cf425c0f881cb004d08d632b823488c3119c2a984608d0f0fdc297864d08391a1634386850b6543162c581b8a187220c860c8c110d542fe2e1851f217b075c85dc86d11621f5a85cc7d5216f230444148678bbe15a43b785b28f4b1e9443350b5870a05a40dc45458a9615143b450b38bba108c23684ef09a142c613282e505b142be21184d4a15b108c2ed84f509a142ae2ed84fb0b9a17da854c5df0e5a1d443c290a7859e0eca852c7510de20c2a851c7df119a1f1a850c5d9038e1d1c0f2909f8ed242763f2888b11a9426e0e0838ea1331a342d943af874609c41d285b287470e8c0568270875b0ebc2d883aca12f062c0e481f0a12b0894336824ea1271904337509186ee0faa847c6cd0d924112846c3850371422e2e9856d0b6e17a2844ce991d2e1b2c73c40a58af21792050c0a1014a16ca843c2070435) (ReplayFast.packedGroup 6 0x21fc4245159801639ac13d9140a2af43a43f4515581ba454e24b84a90b65452e2128464a26b0a9c1e1512f9d320b2473250eba26a43ac3c9800b1cd6081c74383bb054a0a341538e631cea3a5c303c677013244bc3035147827a450e023816ca26b43ac13983bb1d0d44b632e8628a24f109c01351218132030a88bc3f30a36100a3c9ce79001639ac103879311721fa47438329220e43d410d80290072399c09e9115835e05b287ac329001639ac31d8e9b0dde43d2883c213001639ac139828104ea0a0c7318e751d2e028c88b50f58c561c4a879c00b1cd600a401e80391d26399c297813d02e51076323800b1cd600a401e8039006a3a4c7338e6307ee14bc20e47939cde1e4c73c50eb86523a1a4cfce990cb219e44cf50e1812e02ea3c9c7fd0fe6002c73582070f2608bc3008659000e016474c8e6521d6098487050eb801639ac13a90e1859e39d24ccc7fd0fe6097c12e8601000e08ca3cdc00b1cd609cc13a82711ce91e5e103827504b91e4e0058e6b040e08c473746078132002c7358035040e1fa430382610bf6421a303ce6f0ffe1e5c3fa87e9001639ac01a86068f2318dc8434607801639ac10390870bf208c225ac5830ad1129609e83d1809e14bc0b943af809e1a1a12dc67d0d4d08ae0e881cf004d002e743800b096a096c1208e951cf20ab44d1400b84b6002c19584a51cea082c89390f4801739bc12d82411d2a195c2528e75041639f400591210ffd002e737825b04823a5432b84a51cea0ebc11583d100160e1c743833d0775002e105825f04ba181c003800b0466443417b425b894a12d47378e7504160954322879104b639f411887f50f2e1ffc40a8e8707a2129473a820b075e08ac107914d1cce04dc17a86070dce098474d80990696451c73143d1894a39d41e8913484b71e442528e6f1cea082c1d782310fea1e5c3ff825b1d0e0aac1568e631d2e026433b826084b74454737825b045612d473c84a51cea082c3c882310fe61e4c1d787f50f2e1ffc42182550c8a083c4cc822d05aa00a40248051009a196c7318e931cce436c04c90f1085a09841c385fb21e6100c28d8e9a84b7096c3cd499f84161fcc3fe8233102f001c130479b9d0e0cc41ca83bc84b71e442528e6f1cea082c12d8231094a39d474c867904160ebc3fa87970ffe0f44130425b894a39d41058817225a267c12d879a933f129473a820b102e267a3dac8bb0f69205e3c884a51cde39d43ff87970fea439c875479b894a39d410583af102d1e463c884a51cea1e6c1e8c09907a11e6e73786591d3218042528e7504160ebc13087ff0f2e1fd411780591cca0b4474884a5096a39d410583af0c0209843fe8793101639fc73c83e905c51e4632986050c0217e425a82550c8a129473a820b075e1e44014804900a201347318e931cce02643cd82611cfa1ff43c9884321b610b420185190a36438474d47918c0612d412a8645094a39bc73a820b0456083c1168e870662453473e8e670f3604dc0038790902f098404d90ea8f3712947378e7504160ebc11586010c0609843ff88010f2e1e6c3fa8817220e08ba89ac4a51cea082c4cfc3af04c219dc4cf4a91900244c4873479185ea443411746af8f220032252c22b096a39e43578e7f226a2a44114914307d23a1c748914d06960cc47338e9b1cfa04dc373820d1cde0bd440a87970fea12941185143a2861e4c3f984951cdd451610486590461450e40583af096a0b8c73c4a91a26a12d410791430c8a08b40248a91059e44948444a91875e08ac25a81311521450e35784b504a943ee0e783b08d5f44d435750ef8fe622e4876c80b05c51abe877868921f61abc1c382411d2a0ebc10782710022028c876510f8f2a0032357c6af21df090474a84b521de39e2357c6af1cfa0cac1d7822b059e443c87b8c64a267192c353510f845612d414a826502622a7a357c6af04823a547378209045612d473c820f05e644ac3738e671d3601341a7864f045a0a5c4d146af9cde090474a8657102a1e5c3fa87c4875f08ac25a8e79041e09cc1d7860d0c8a192c3278e951d2e3a6c14282791cc639d40518271070e450c73e820d0dce39bc32b910e875f0ebc74344a58cb2451224ac209046208bc32c80591d320b3c73243af84e612d473c914d1cce125401480330076398c74984a51d2e09e41d78e74894b129c35743af896a083c6b08d630146037425383ae892b09cc8a68e67096a39e4107914b1d2e0a1413c8e631cea0124051822d01ba0cc473e834b1d3611e4051822b096a083c6b08d632266453c74983af894a12541d786892111452e139914d1cce08ac107914b1cc60124116834b06623a6c73e86af08f2129c7499133229d45461fb841d894e10728a7c3f30c72146c202514d841e01341a4822ca29709cc25a8e7904ee449473a47c38f8622a43db51498946124c2d947d19172204a3d3c7a70fa145161668e98a2770fdc20e5133826e1b9c10688430f26204c17a50f3841e43ca893c3870775267e8938e968457267c1158387227544be3c987fd04c143ae1688e64a1d322e43f9499f841639d489a820d1cfa082c8998e7487a3398c1558e8684570c341e88e7d045639fc189914521d63a6c73a8225225a1ffc40087970f361fd440b87131cde1b9434ac2f9001208ba115c22b226a44bc115c6950482)) (q (ReplayFast.packedGroup 6 0x2611880091cdd125645a841d91161f3a1cdc0a301a908c61188e6e87331d943c3423181be39f40058e6b062e3a6c11b8e79040e0e6474a86330cae08c43f988b90fd2086c20e89a28733037c73e800b1cd60c5c74d8641062a399c1868233040e1c4c17786e51d2618f401e821b0fd222e43f988130d290bc613283c28013002c73580df1cfa08cc10383bb0fd222e43f98813045e002417842f38fa21fa2177c64d07310b1e31f86a8846708cc74880df1cfa0e2473a8211070e08dc73c800b1cd6081c73782ef1cca0b3c74c865904621fcc45c87e905e6398c8798e970c6e0a0c16342f3801639ac06f8e7d040e0a0401a83bb04360c3418a83170c5618f4733839b1d350bbe11b8e79001639ac73780df1cfa08cc7488e87071239d41c3820701c2016416d822f0d121fcc3fa88b911761fa43ca82f307760bbc24a8e63006a025c10d85ff0019125610880a3053209c2179c211001639ac140879b0146398a11bc2331d22037c73e800b1cd6081c24a8e9b062e18ec37382f3071239d416082c31cca39bc74c80590cb208dc3f987f5117222ec3f4881505ea001410e42f39cde1fb473a80df1cfa125474d86e7001639ac18b820705e6206444d87f910061fdc73282c91d3219e432c87fc8fef026c02c90eb04c51fb606f8e7d092a3a6c373800b1cd60c5c10382c1058639947378e9900b21964179910d046d12560058e6b092a1fb431586371d2e1fdc14891248fef12543f6800b1cd639d47378817100222a43fb481784663a4406f8e7d0712002c73584950fda18dc74b85f9040e097c13d8e87102e398a3fbc5f9040e1fdc118449584663a4406f8e7d001639ac10386710c0239bc8448e9905860b2424a8e751cca3a5c1c480590136191c11b87f511761ffc12e90f584e61a9a844c6710cf219cc73a8e970522267e32386a68fdb1fb41198e9101be39f40058e6b040e267c74c82c3059239d47378e650712016404d8263100222a43fb822e933f196473747ed8fda3a5c24a899f1d3112561198e9101be39f40058e6b040e0b0c1648e751cde399487a80590929267e3f68e9704663a4406f8e7d001639ac84488bb0fd61ffc40a90f51cea267c1c38e87051a0f024cfc0df1cfa002c735820721ee09cc743899f2256399c1a683c2a1ef037c73e800b1cd643dc1868e87051a0f0a87bc20705e2001410f50f5840e0e2413e913ea1131fd40058e6b0f2639ba4cfc30d0785266608680d48fdb3a1c323841d04663a4406f8e7d001639ac10382a70d4e18743418e750712205c731827b2252200445487ed043e0c343894817854e191c353867d0cfe1a0c3558d611ac612a40508e6f04663a4406f8e7d1cea0e240058e6b040e0b7408680d5008e399c18a912b1032226c3fc88030ffb08dc0038262892b200445487f7046d08ce1198e6e87373a4c1ccc52f0e350b1e06f8e7d001639ac1dd83171d36081c10d841d211108ce0058e6b040e125473a82331d2e18dc33b827d058e22a440082610006001c10d9157045d0b1e10387ed0fee086c000822e84673a1c24a8e75001639ac10387fd070e08cc13a8e79058a0b1c7328e99013619e432c8a9104c508ce74387fd07360e641c384951cea037c73e800b1cd6081c1198999062a0c5c45c8e671d361fa4897841d04351ff63438233061a0efa119c4951cea002c73583bb04661fa473288b905a2267a343c273078112560058e6b04220afc1668e791d3219643e287f311721fa424a82810506398c7438e97072e43ca24ac3bb061a3a1c1cb908905360ef21ddc00b1cd6081c10b8219005200f401c80350c6e18ec7498e671cc63a5c74d84a70d0d037e73783bb22ce037c87b87e911721ff43f9800b1cd6081c24a8231045e39d4300881681bf037c73c91071d0d43ce34180a3053a09c21ddc3bb22811e4e32c90f487773a1c1dd8e9101be39e40058e6b04ea1e4c73f83e9070e0e841cf90f321ee1fac8b4c8bb101a0b8a879c0df1cf2002c73582750f2639fc1038d611ac60c3418d831d1cce3a6c879912f04361fa445c87fd21e244fc12f8e631d2e19c48a982b122b3191c356512f801639ac6b08d6322d543de7439169225d181e05685b287770e5474340df877643dc8ac8e630c0e002c7358d611ac63a1c1ce83a1073e39d413e8e9722a6048c06dc0db0022037a87bc3bb070e1e4c73f800b1cd6081c6b08d6321ee39d4737899911721fa417d912f06360c747338e9b1d0e43cc1d0839f043645ae31e86371d263a5c02791490d0d44be0058e6b040e086410b863b21e63a6a87bd0f7077739bc74391670c0e44bc3f988b90fd245a41dd512f801639ac1038231045e196402c912ea2d3002c7358207066a0ccc74d8e670c7600e410e51678f2639fc0058e6b06360c747338e9b22c7084c8b151658c9a1c4a89ac67922c1181e89a86071ce908ce02c820722ca08cc2fc86010432456c8b05165840e1fcc3fa88b911761fa43ff82190bf64582303ce8704e6002c7358207054e0a9474b86071cc501860308568a2c704f419d90fea2c3026c130515f8b9614d289ac28d1d0d43d610382308f271e4c74350eb8c0208da3c9d0eb05f60e1c3c990f5073a39d48af91351d2e458473182a5078545860058e6b040e44fc40088a90fda00d410d515fa1d60bec8aec2730785456e88987e89093) (q (ReplayFast.packedGroup 6 0x22b446088bf0eb949ce4568734a4e317640bd81e2a4df170c0a99188a4db1384927526b828a465a428c8b110a149a68d6819c8fbb21043ee52678b86054c0ce9183231147762eb874723b9499639d88ab119723342eb88cb0ed1498e2de874703820f348b8d17124c314fc29e909ea3231b6c25f8691232145de2ef872d22ed497e2bb8747079a45c28cdc5e1084613dc8cd42318bc20f9411850af8bc242ba92ec0cf004d42be08290ae8a3f143428f522782a2487691383ee8f97069490e87caa4b705442e192598e0e39d292bc5c302a639d2809c3d5202549562a5873aa4a71f5441b52518b864852927c4210881398e2e18e62a49b0ffc21d524b82b60762924c4eb09da13946428c832166321a923c15b1cc5491640d879f801a21fc3cf47f387b21fca921c5bd037a1f9e2ec87e6a3e30bec1ea91f0a48318fc314523f82f6068240ac5d9102948f61e583eaa47711c42d948158e3a152c40a836aa47302cc0984c8f8e42323c8f0c5df23c148de38e9235831215a2919c8530f994876458921ca46303ec8564871911621c2917c1510339217e466885e834f196c362419d834e14fc0ce522d83ee2a52915c5990b1e0762914c31903b1489e0d091ab10714896286857102b61c1c2e185208a63144429852238a221b92910c5d3238645ae8b59090a43f102425748a3914a228a3f9c2fb0fe5487641c83eea4330f5c0c89218a43706ec0ec5219839a45f62f0917d03e1471e2b991c691132224445883d07dd485e3a18721240948560a981d89007176440147f387021fca29ac5110a69484e3f692118e720da61b488be8ffb0f1c0bd83eb0ffa42da907d09123d248368758836a41717240a891b32413460c0d0520787b2073485491faa40b0f3484fc5d7213d47be2bf91eea40715fc2e4850d02a61bfc290920181061ce2894c5d7225147fe3a091f8a3c714340a991e2a3fb05ac0b18026a3f717840c881cd03e147e63808818a3ef07048d951f58aca158c1b542338bbe08ca8f9c46d0b6508ce1ec878f046547c61c08366a383174c2dd8741238121ae2e0886aa3df068424a8738a3db056c2e187071cc50da646088ac86cf0d9c2b38368a3d71f6c44588c690d71d04390850d0ae21bfc43551e98e86479e380875ca2d346d439a509fa13e078a3ffd1690ffd479628691e38dfe14828f0c3d90465477e2e4857f0dfe45d28eec721079244a28c3c57f0b86054c8c351db8fee0fb28ecc14503b1475e2c29198a2830f648a0486b8a4221ac43888c1111622b446788c70e6a1d9c3638758810743044564077810601dc01351d58e0e1ce28e9c7211d2520662e985770b762062413c8c1104d47464568738a39f1aec8e551cda2b222aa43ac8cd10ea15328e5c7270e5618a241fc841107d47264698865914a21928e3c153034147163808738a38715dc2de85e8a3831da48b385e88a6b05a429a51bf8af646f6334873aa3770c7c0cf45e58aea13b42f251b981f242ca8dbc5150b6546d62a38440a36705440ec4e67837a1d041e6879583b21e5473351b181f642ca897c5bd225d45f607b82048fbf20d441e88cd11161f7c444917d03c5457e288915e8fcf44bc0bd888d03c621043f351af8b7a15e489781a1235b22148d5c8b10f9546a634c9082a34f230445f875ea34b15343e388cd10e9468e41a883d119a222c3ef888903c616442f448039006078a3fbc7f7119546863a7874d0c51467e28a874d0de546762ef875107be1e128cdc0f909a1466628885cf0a69465e28885348a63101c29851958b76174c41a8881117a0fb42f586d70ebd464e31f86a6a32311a4259518f8d321d8a8c6c5110a61462e4458888858f19f41635189838207628c3c1a1230b07648c1c7d50f911e6e0de817b0f36078a851d0a3034146060bd90b6a2ff1f7c466883507d945f629f85e8a2f70f8c3f951798d761afc314517787c61dfa8bac1531cc7143473151738e861d728b8c5d722e1399e2eb8e66a2e317a444088cd1ccf1f7c4658e669cd71724735516f91161f6c0ec4e758ae6143473a516d87d645ae444888b107939e673c886aa2cf22048acc8cd1195450617d836a9cd70f2c735512f8af217a2894c76911962334883c83507d543de2118464a1d7230445f50b78bb20f1c0e381e2a113230c43685209d37220c8454e9990e2222c463875c9d2f110c43588c1109d21b6458886c9d2b14342b685212186422a749c5d70e821fb43b48e91917e39e646088ce9ceb14840d08e6f90d623043e44e6b8bae1d043f688bf11821f844678e6783c6152c3b44e6587b21dfa731c5211ac721b44588d618fae07624d1c65b0ef920663ae85e9102f42dc45f47e591161f9240ac3c503c51f5646087d49027222444588b490070fac3fec7df0fef233441a47f383121cb41b547ed8e821d723cdc1d90fbe1e5646687d2843700f410d46e58b9e101c299469586f615fc0d245ff88ea42b21d1c06f046f1fcc45c87a884671d44118c72d0efd002606f8e7d001639ac1038d611ac608dc73c8233001209cc13a8283050239d474b8e631d0e084434190f301460e8c1d291530462399c01c8315026e17fc10e87e91172204c17b86e722b23a6a2ffcd631ac208dc73c800b1cd600241418e9704ea39d4743827304221a0c1d182811cc643cc1d291530c561ab2118c04701b9) (ReplayFast.packedGroup 6 0x22140bb854b10ee1ce43808c6706fe39fc80e811100f202143c483e508cd03ae6468b99165215fc033924706e6066c0cc837918ce03ac9588c89097b160489f85cb03ee301c0de8c8d0b92266c4ce87870e5a365479487d30fb2439445181e103c63c9407083c5190619a489b91fd22c2321435586991c7e1b6c35884bd0aca0dba8b0c0c9238604c48b08c869e5317240ec4f2582d616040f081e301c20f1479282e905a604c4793c0a301b93c962988407067647d422f4d959b2a14cc8cb83fd0dea3c9c9118c830cd23c94849865b0cbe3ca425e88ab109a4ace9598734897b176487281e103c603841e284d50f0a321c39f84bd10953c9e6468c850d561a6479352b1973207dc60381bd2543477c59440eb9652491c1bc8c6703360dcc6468b991336267464581ff23f6064444187d521824a1c8f18c731912467c1eb82fb01e203ac1b591fd0e5a1e24796524780ce4aec897cb2903ee301c0bd8b99037a32342e4857f225e05140d087c70f9243943ea9246a25f2ca40fb8c0702f62e640de8c8d256232242e585810afe14cc8cb83fd0dea4a8464186690e7a22ac45990e510a6228c0f0843b01c2107c2108c87219a13548978c84a54332345cc8b290afe07dc60381bd02f6482c63392b119121604911837f25414aee6468b991652322c8fd88830faa4aec63391f90b3222ba95ec0e124714aee3c7837f20394ac62e4815323c61bfc8608e75110605ec8fd8c0703ee322a957c877255e4ac41fe86f50a714ae63448270a56f0144328822ca56b204c2f652b38a8e10ea958c6690e794abe42888770cd210ec956c5470e754aae2bf85eca55311ac25f51fb8b7a47ea953c2fb06cd4a9624385950ebd4a8e0278418a543323464286ab0d32406a90bd217017d4a7e07b919ea4bf0f141b3524783c2075c07080b3235d44ae943912aa44f1adc25f5217801a1eda8e1c85f21ca10842cb80e1235f0ba409851a3828a46628c8c041008a14ca8bac19300be15a28b0c5cf08da048c08b84b1095a134c208825aa27f172c2fb512ba33e31ca887c18d004d43c62e784070a6212bc256864708de1a9a85fc4df0d32121c25f885f10ad42d62ea91908b2f17542cb50a986ea489a44cc20b113142862e192469ccf17247334e958ba646ba4d0c5d323451e6e2ec879a919b170c8ba47df8ba61f7a233c5e108cd230628690be9177071c90b48b9838e497a458c5b71d2922be2e491b291530f5485448a5879a428210dc63d0435226e2e991c2912f08248b04895841a44aa448c20b21e1223e105913e9117081c4d048418b0a42d20f2c5d903c908be104822e8bdb174c2f642f9841a0be217ac20d05e90bde10682f684c3082c130425d8416097212fc20b04bd098e105826288030fcc200440387e6100a202c3f3080908661038218843f081c10f44c18baa1302290c50d0a411476286851c8bd7174c2f547698bae1da20f0c5d903c1079e2ec81e68ed7175c3b547678bae1d9a262c5d5098912fe2ea84be89871754261421d840e087210bc207042d20b6420882c90432104410459b9116166a3edc88b0fb521564458854801b22a400647ad91521eb243cc8bb10f121fe45d910e908b22ec42247eb91761faa42dc8a510b5202645288088a9b22c42a64877916222ba40fc8b1103d1e66460879890b3230442c481d91822072425c8cd10ed20964668824906720cc42547c190fe1f023d7c87f0f5d208e44d882290fb22e443e46af91721aba3dec8b90f79182644a860890fb223c304487b912e182243cc8910c11166e43e859a90ef21e42cd479990f6166a2a6c8770a9900363cc800ca53b1c84902c747038e481294dc65721f917962e985e4a533190438941e38bb2078a8fdc5790bcf174c2f345318b06173c298476d8bae1db24d1c5df1345453e01d914ea26b082c89a50ff842643fa852c213214908b6107822c882b0fdc20a441b87ee106a379c5150de5050e28b81428bef176c2fb45398a2214e2299c5110a6514de288853688ef0fec23b441787ee105a20cc3f7083113462ee84d088570fe42154271842209c2269c5dd09a5133e2ee84ce89ab177426a44d78bba135a3c2c5df0f091df62ef877c8f03177c3c04e7d81be39f2185c21306151dfe2ef877e8f07177c3c1519f87ae47ea393c727233d43ce10890f2a1f3084487c50ab8b0e42aa84bc5e1212d4a5e0c883e103e317840f85295884a15a22cbc1e10b2e13028d6d295190e119423184fd07fa46b46425295884613dc232524989ca492407d8c86a35b1a642358486814b15e42e981a5235a0292949c46d09614a468e6873893471cac4d1525982aa4962947c5dd084615a2946c31f06423d52732c70b1cc94a2e0c490c4a25f1a6489752898b92463a943c5c923114a1605984aca45b1f240cf817b245a301a93fc70b24fd4a0e463885d91162172732c50d0b923992940c871118d463e0de81d8a25f1ac436d50898e8217243ae4e658eba056c84448bf8bbe1d4473247cf8ba644ba372d281191214442bf85c90e7a22b445a88c1111622fc3e781a1028a1b948c78c84a50315fc37f91e301061cf28f1c57f0b92478a93fc5c9248d17a62e985e8a4fb1d0c40c521782f6485a24ac1a5092a1cea93dc5cd09e212aa93ac7210e8217243809274a4f31c843a085c924ef15c437f92758e72)))) (q (q (ReplayFast.packedGroup 6 0x212a91bc70b02b63c7a897d30d03c13a7e54a904a9caf1c0482b4a958c82424c416c6170e2510be1c7882d1191002e005842f03f22a52729d18f191b42e42f44c8ba31617a2644c6ed0e25321604f80d4990721dc39c4c738ea21e12633c423099d2e660488383251510be0058c7319163234217814502d22e6463385bb0aee1c042f48883088b1f54875912e885f1e3c6458c8d0b76002c63985850ba615dc2f48883110a221c42c887710a2228c2228c8309da19a49889327190a1aac34c8e5320e6395c36d85030a161ac40458c891d3e48dc08c842f25f2135a993c5cf233214cc37a83fd256511166458c8d0b7615dc2f4888321d62164005878f18e616149118091190a1aac275869920e6111437a8762a64b165424444458016161429b844f088a2a52991c87710a24aca990c8c7231617aa98fc46b10954c760258416a6371084954531981ea009a98bc41b0c9212c298ac1f1261303f40808026a46f002c64481b902ee157491b854c81e303c40324c8f860e1bca644c5530aca06e2639cc8b191a4c2464184ed191215b42db85e7110a21dc3c786690dfe49f439a8c8f18e50296428887701494c4e328913aa6230e0c005530f90ca221a986c54909814c26644930917314c2e27e845f0262102c0648026a613002c048858b191616dc2b68c8d0bd2220c44290c110ee489437f90c318ce14841fe8385028a43142ae85610aca48dc23186670e694c1e33e86a8a60b0ff437a918ca607158c26b530186f21ce274bc3ff0b7e3a5c28f5201a402148297fc3cd24e14bf60258418a39312fc8e48766a5f7027c06c52f988d2121a73fc1551cfe470297bc4890b2a1d628e0c5c102aa1c2c290444383221cb41f2836a887b15f437a853907fa110c8e0843ca5eb1cb41f28784a5e7216c3ec52f180b6024a977c74125c31c8497052ed81264bae00d816ca5d3055473a44418af2055422052e78e821d9a972c37903424b8e2a58738a5c31adc3b352df86fe0dba96ec66708c54b6e1f08366a5b3011c06a52d79cde067296ad2250e0e4802969c3e106dd4b4639482ff0de54b3e2ca8766a59b16643b452cb8112103c22f513f8b0244fa8fac2fb23e94b2646790eb01bd4b162bf92c4a58f1d042e486ff1d32478a962c37924e94b0e3a092c18e421d9a005c00b15294afe0e681f0a577007c0b652a18c82424c935c6170e21492636184d28b2f1f8c4318596a383152439981a4a35f1d1c8b4c7210ed1443e37a926a990f1a142658476980f108c268499d88e212b24cdc721238117fe21084c0814b1bfc33491688017492400580a5190a13a464184df190e17fc2c3808f09b2108c22f81f7180e2e640de899b133a32349508c89081e44fc3c3872d219e43c60c9910e8bff03bc2ff4b29a57a0782052c0a5190e11b492485cd00161364594810b219a134c2a985f7217b1b0c3c34b2988da173425884ad0c921a9c33e86e581f6134a052d24903ee301c5cc81bd165205ec00584d909c6320c05291af01c207843f090c121e10296924808f0b0e07dc6038b99037a2ca40bd800b09b202cc0648c8d1336267485e8c890a62101c91186f5014a117c372842706f247f463350bd8b92054c85e91e2a35f002c2718c83011e13648d750f1991a43c48f18c88a56305ec0de81e0a18716dc37f908b21861472956c5bd0bd206f444090e503c149266459249001549568b385e8a48f216c43744418b6e1c1c220522d81c2130a453c59b11a91e9625f86db0f4a229a8e8c18b004d470e39091ad8e821da28b0c5af09ad44be915875ca257230c3ae4f298c9a106238dc46d099d1c5638d860f0e293a762b986ff0b82148473a90c10a96474273ec46b0981365631990868883179c861852080d7062c0a140698c6631a4843400b965215fc5cc800b025e01a403581f70bea13fc28084f9180e320c64381bd02f619a42108441109a43940f080e31b2901ae034800b025604640ff919f07821e3c7474069801604bc594806b0bea13fc2808c8300d236566428c8d0d561a647f482e3101e44c41178f8880d72ca4035819b001604645cc8c8b03fe16f48fd919f110631cc3ea9188832f0f8416d406b801604bc5cc8b29032e07dc2fa84ff0a02301c641806b0cd22ca40bd81bd190a15fc64686ab0d32482c8128fe920f609041718f71101e31a410b419796522e6464591fb11061f540ff800b023232346ca8197225536565948b99191647ec44291ab03fe002c08c857f03420544633837f233e0f043c7901090f71e7c43d44458b0614dc22291ac85e70bcc17a44bd8e5a1dfa1ddc643083103ae8d588770afe49548e340a58cce19a42308c8280172ca45cc8c8d01d636540fb8c0702f63a7464481bd014a0de463383730afe002c04783bb028a3ca43ea922c8777320c33485810b9606f48cb85330dea0ff4221884d109e439487581e3078a037c9538c7281bf17248b9400b98ce037c73e800b077612f43f481450fa20d4444a8f25870e0f0274ec57f02a6478c73fce6f033d3656052837301d6266c4ce81ff032236543c483e50e5a44dc1b580df1c7f044404284669b2b3a74088919f0782410a0ccc6b105b5029659480eb0afe02940fb8c0702f6069420e88b50f9a214c897808f190619a49568440814b03ac5cc8c8d0b922ca42bf899b133a322c0ff91fb014a) (q (ReplayFast.packedGroup 6 0x15cc466475b8eb6163c3b154ab8b1e16643f35151809619248a854a98932447211ac2090469529e09080d4a94b0844138861f004d15462a8946f1c6551e608e82008ac351e4400455186fe15842a854a383720d2412642f78dce0bdaa50c7ad100152360e392708ac3176c2f0855fa94208022a8c55f0ac21544a4681b906660db2a4fd49f0fdd528604581fea93f1ebc036549d8f5e1fbaa4dc7bd01cd5266199836a85e70a041794c91890a3242a4bc1af03fd17f62fe82f4a92b1fa48899134a9271b9c09b82f485e71b9c09b863b05e5524633b8260a91f04dc179c2f3043d12560bd8494a91b176c2f081fea9170154036548984420acaa43c80f18d25142a42d15728d1520e2dd88b8a9030dfc1b5547fa73e02eaa3ec7b9017551ee4079479a2621f12a3bc19503fd51d602b945ca8e7026c130547180ae43f2a37c5df0bb61e32a36c7e921d21f12a35c67904c151a602c945ca8cf0164117546580b243f2a31c7e928c343a4117545f8cfa1b12a2ec65921f9516e3508628a8b3027c083545786fe093a94dc059253551562bb85eca67f15b499f545381364dbe9b782e2a8a300d410b544fa2b60982a26c31b1ec5512e01b8401220202f2a24c275288f00bc8435445806a421aa21c45122394dbe9b78260a88320cc3d8543f81320982a1ec42109c21302a1dc105233d4ff630b90929fe300fc08493fc9ea33fc418d83111ea13fc67ab83151fe134b62758d2c9a5f137c2718d2e9a5b13942768d2ca87319f43525437822a142aa1acf2d1eda0c6c80e543388aa190c022841a891b15bc24654318276029c013542f8aea17b2469c57b0cd24c8a29dc4e50d6e14ec3b3853d0a8e179c98784be8a77234c46a8865231612fc29d85e6a85b16f48b685e8a8573b1c7a482871f9550a6022864308aa10627ded01b1f7a1b5480c54278d06192c14b86a8a84b0a5402480dca84719a44a95421823a04ac25653e58e424f92a0fc42d0cdd50767e88f6505023b92a0ad41d282a3afc13e8eaea82b09fca0a541d9dbe3d8413d8fa683fb07c40fe4a238cd2288aa0dd41b09da13ac50e541b9446138c519541989e217daa0bcf5d1db60a047e35415850e3d0aa09c1c12141504618b8f38a81f4d3c8fb53c58af24f12a06c0a127ba0352a05c04702e507769cf908683ab07542c881dca8131174125845ea80f15dc2f454058b72179aa01c5b909d6179aa00c10301fe009a9ffc04b27fb027c06b53fb809a014429953f98c260054312816d0e26465a95ac57709da4ad48de53f78afe06829fac595097d4fce37793f18c8e1c4a9f7c5810b964fa68c693e9232d4fb6389864d0a654fae8cb918d027a4fa6027816ca7cf16842d183b2a7cb1ce48e68766831f425c0c781f108ce16bc21484d0831f15940c784d127c711d401353e189aa134c2b285af03e1488e2c19222a7bf1fc410e53dd808e012c29953db8c7e09429ecd1cb0f054f5e07680f3004d4f560428079004d4e160249384a39f46843c0c77f239e1e029e9c5570aca118a07ac42901ea13429e8c08f08bd4f3e319908722ae43f2458c70b11614f363f8840080d7072403553cb8e720da43b153c982f64da29e3c8830f9d4f160a885bd241348248fb53c38992141a9e0c03f01ad4efe23584c2a45b11ac91652d58ae24b529d3c155274d4ef613283aca77716b43c053b98d6e1db28e8c18f23a1489e274846b0842489a9dbc7011e3d4ed6280808f0b0e11929d9c66919894ec60de9270a75f21dc39d53ad8d321d0c3af52038e42480a9d5c4770b6512362df83ff09194ea6380927c8b37166c46353a78b8239d274cce990a414e9613882cf27471d3c3c253a1a0ee3ff418b8f6ca73f31a43db539d8d3e1d7a9cdc7010dfe33429cad395273a4e6c7c7539d84ea0a0475f539b84f63b1a9cacf49272a3d0a9ccc27505063e9a9cbc27d1f954e5613b8eaea72701349c8c64f0459115e2bb8456a14705ec8519270a71f163c2f4538da2ce179a22bc5710afe2dca225c457089615a232ec65f0cba15a29c5c4d105a2133a9c4c64f0e2d4e1e105827504354e1632582af04594e0e38385bf24014e061ff851ea6ff4a043f6537d86d21fb29bdc70715594a46380874125221da29bcc57f10ee46ac39d854b03414dde04d825ca6eb09941d9537384ca0aca9b8c7070e022dd29b7d10910194db60e085c903b54dae2bb8c8ca31f16f48c7534d8b7a4d3444d5349a69211729b4c1511d294d9e0e081da9d371d041e680df1d221da2439d185033d20860e091ec82eb1f5474d417182ea004c0b843258a4221cc4108324a6cb4b443145363820a42ca9b0c6ff0e714d7e2e1934d21154d7637f875ca6b743ac3f053598382477a9abc04901a94d560548026a6a71324284487d90fa210a9a8c3c5254d44ce3419132a69f42e43e7534d91061f548c7534b8b3e17da9a4c04522754d1e1fd85b2a68b1bfc40c53018e024c029a1c17706d54d0628e83fd09594cfe2db85e6a67b159c0f8533ba26e0d9c1828026a673012411653378102022401353358cd619b431453338cfa18a2998c41d03494cbe3a087210eb21cd43638766a65b06441b7532ba1d617043ae52ff838e4bfa994c69917391fc641987f0a64f192420c5311837a078a986c42b0ad14be638a9056a48f22f43ac448d8a3a491c246528b8e86) (ReplayFast.packedGroup 6 0x13d42118587269254eaaf6c6490c7e1172af5c7b50f554c1635882e905b51cf643b88510e7a4c1421d55e98b5a579e39683e30f09569e1bd857f0e420f2cad355e586fe0932a9fd53f1159578e172800aabc30b9416d55df85ca5562aeec2e52a29576e17286672ab15766172955928525452aebc46b09be121a07ac4f901e957561fe95d38dea534274cc1551d31574639683e30f05573e13a8f64ab9b329494e8cc0ab971d043a18ce8ab9318fc33743a3846a015c1d154d986b6191ca6c55c787d6200c41b8599234d57163c7877eab870bac098552ba1ca4564a9555c185d20b4aadfc4f7219556f633484e90dc156eea3087a8ab73023c23255b78db61e944508547275d2196432886e8a8311ac42f884b0a824aa2adad5b519ca0f2c67f55b5878e0f3469455b38c261894389482d8c1620b2ac6c37b0ff910be21791729e67184431187129e5f182cac64f0f9e1e3ccc36a8f2eab63184430c866eab5f197433755ad8dfe335230dc6130c36083c337824ea40315c490055ab83120dbaad4c36f06ce1ca41854da19b7a368418a8e04a6270144989479d88d61e7446755a78e7222ac8729159259a49c2ad2c04d2add568e31f8256ab4304f4185559fa23a5342acec58122be3ca4a56559ba1e215a2accc4270969565e1078211056547368e691be8777113c1dd5595827a0ec28f2c57123c9408e7e090230da2406aac9c47b248d56468b18366ab1f1a0c352558d8c2a1a92ac5c5550aae0daaac4c60d0c3a1c4aac3d57327e1561615786aaab07183430e8710ab030a8c355557f86ce0dbc0c6830aaafb012c89d557b8e5a1e0a923c7432516491aabcc2a90d5555de07082d2aaeb1bbcaaa55738c1e1874352528b8bb24a2a69ac5710af634d2ab8c7012aad55be325822caadb03ec865531981460362077c0ef263155ae37a8352a5231c849485569883a48faab3c26505b155963909204aac7099416a55618b5e1342aafc2b501b1557640b9172aa9f553c45e555b879a46baaacc22128ad555e2bb85e9110a21dc8d592e4aaab193c38955538d861e142d684d309ae108c28555518c8e4e8ea1c93a30d49553e8ac91c2aa9b177c3a890d7076549661bc9258aa9732243898307076155260448227049944e6137826d2271551e2aa8557119955161b48736aa87228c41d520582f64812aa0c3eb100620dc2cc953fa1d6479a9c1d20d0eb549669c1854b24b154f690683ecaa77161c27a90f6aa7317d481451078796441ca96d0e522b254b2a9bc3cb100616648944fdd9fda17d47ee55358bea3f62992c58f264954ce1858370a20f0dec88352598b7e4962a98c7012a5f1a643ad552d879654ae8b4859924e154a67e885f51f8d549e82885f52079549681285f52035548e872915903ca16648b4552187aa4a9aa8fc57f06f61cea24ac57f0929547680385f52021546e17282212a2a116ca2b5519aa321c0437f8cbaaa3332fc3838d22aa2f0b94878826705a554561bf9513844209321c4d02b1f4e0e247fa551184e21834116550f87f2144c2b4550d8d3a1b7aa85c5b90bc9542606380cd004d541e120844f00a5541680b9025090a3b5a180c3012a07060c0a14065830e0192a80c0f329f553fe2ad851506160db2a7ecfc51f9e146c78654fb884e0192a7cc3cb0792304aa7bc643227547562b891d495cf13ac26f8ae6a9eb233c413838e8f3b14342df87988c13259c4b5802680eb1e74304407380e6000403a47378e6e14f439e4e9789d219a474b528b838e4a2aa79c3e329e31cb4a77c18907060dbaa76c72107963a4aa75c0fb180f13dc60354e98d3219a4274846b08421e929c1c57f02aa4e0aa73d2810a39539607d86c309a94e062df93809f7f186c10886210d8a0b527decfbf1f794e9e38593a6a75b17149d653a581524e9273fc5731cfd46f62ba91bc9d2f15bc74b54b18d0652c2a71c277287d34be2728d2ea89b0c7ca26539784ea4e5a965c5832595430e2b690c29cd706f4735438d8c9a0e32a0cc5cd283150960519424a38315cc8e0421b840e086a435c5d710d552b62c094aca7270d3c9c954e18e8e0f248b4430386061c9aa6fc2ed0726096415c8331056d52f62b8927ea6bf056c9af51718e820f2c8b853e3871e20ac41387e5119e52f2214c4d509a610a49f14c878bca13b444388a30dc512d628884b4815716cc0558c86a2831cb48a052138e42484aa6ec18901222102a6dc05f089210aa85fc46b0b8a42faa6cc35b06a21bbc388527fa4fe1664732543d88d650f229dc7470a7552d627b94b4a7a30fdc1fc858327a1535e805904f063a3d82a6ad4d5138a1bfc4e654d58e0e1c0451d4e998e163a624d2c6990d362692a69c8cf21d61d6293dc3f707f649eaa68c5810b964632a67c3fb07f213e407d84d0a99b0fdc1fd85cd09fe12aaa65c3f707f2161c28093d0a9931bfc83f54c789fa52d2a62c3f70c4618442c28533231a05a438954c3a5021d6aa60d0671fae1b2c83454bf8cd2249aa5ec1c729770f34a5cc769296f152c0f143a7874e16ca91ac5df0a260fe4513c72d2469287e51384dd09ce287a513ca2709c22872a5ac3f707f202342c5845e9d8b3b1476a82791d7952ce8fd90b923ed52c614886a8a95f0dec9fb447581de11d426854ad8b9614ca466c3d506dd0e36297841a87170e342cc838a8ec7))) (q (ReplayFast.packedGroup 6 0x134ab97c0e102615cb60bd94aeae571d0c2dd96352e53205c3af5727878e5502b92c5b70a395c8e3a197218d361d7a8e2c377238947ce2ee91f2a25f217c87285990b2a44bab8fc4130a655c762bb86692dd213b44429669255d5c6e026824cae331bfc39a571788da13bc63353a5a74a0b52b8ac3dd0f0146de3148755236d020e383922501061cdab89c65b2b915c463348c86adf75bec4674d0589ca3412729c5bd1ca55c3e35b8bceae1b0f541b8570b82a6148292dc17b06f2496ab84d5f319695b16047837f05d20f8cb6295e6ae0f4f7406e5705814203728e4c5572d09164e27492270d6e11ac21088632392164c2a65703a32e14e42c1911cae0316dc0aa87072aad5bfe174824cadfb1c748df56fb904e0e42b7cc64922755b4e89496d307d55bde0268172aad70884ab556f58cb60b52b79d0e921f95bc6af98b40871b013c1c656ef85c20fb2b76c37706f62bf2b75c7df07d95ba627685ecadcf05148c44f298a663ca48cb556787aa559a9d7d3af07d55b96645883ca75f200c9d78838a4cb1c84932552d878e0f2c5e4443186f605ec2bd85d90e4254b41e5909f11561f1c93885930e761a5421887e2adc70f2cb70d67b07d50c060af8300acf715dcb3d56df8b16059c207537385ce4dcab6ec13d2d695b6e8ec9196acf720d441e9159231659eab6cc30502e55b5e1098370adab0b847e856d3906e1f5491556d18592579ab67c7df07d55b360de8802acb30becb2c56cb8dea457ab64c30726695b1e0c9962cad8b1aec1b3825505fe4cd2b61c42329c95b0603d81932a015afe5dc815517f55af6109821107595aee1739514ad735ae41bd8b02ad732c0c3fe8bbcad6f16843bf532b8e864caa919c6f524664662b5ac72d07b20dc2b59c6490c8e4632919c145231d068e0d19233249d5ac61b9964aad5f011c0b756ad85d6023ca8a56abab9218fcb4956a9a30648fab53c4e3249d10ee271843aad4b192435352f3ad4259d49799324ad47088413283b905695a862e4869f2cea47ac3af569f86f25a76af98cbead3757cc5d5569985ce592ca8a80852a2d5a5e2d095c4ad2b1bd429b534fa69e4db2b49c6150d4d5a4646888770e6939e68e18e7923c95a3e31086a69f1b1a44762827f050a3e32b46c41309595a2e37f927c9d33170474c568989fa101c256406180c60182968c70d25a11f9e2dd87e6ad0f4a2c23484b0ad0b0dfcb25568380b6009a9b0c57126c15a0637f868c80eb01d417a567fa3b65382b3ed1dd169d59ee9c791688603073c1805317a62e12b298ec49b263959e637a86670e6d59dea798786a4a7494cb3ac5c70172076a3a4c79f07220e2c40d874905e950b61e3942c8f8716c4ae2415d82ba1f0c05f5673838e4f8ab38c5c12cdf1bfc8b947458e8a0faa44ac8950f4304dc3d055c58e5a0f8cae2561f8772587ab36c7c70d291bce38686f2acd711b427984b0acd305149bc55f9abf2220ab33d58d17851e863d0881aaccb170437f94ecacc7088457d514186fe4502b30c6b12c2910ee210843aaa7b0f1ca9e564f87b2593ab2fc17706e159661ea9658acbb0b841f7565b8d361d6ab2cc3b9277921961ff88652635595e24395d50eb1103e207919127ba4fec029565586e65942b29c2652b8145fe8bf81e2aca30f64953564f85f657da98dc4db263559368bc95e6ac971cb41f1836ea51348fc8c19288ac6f43c41b854ab8aee0f2c390817b2a5a52ac4409637213d59262bb9634a3cb17048f2529186ee0f2c9485647917a231c945934190e211a49a05645880e160c893807b08bd590e203846086d31cdc1b4875aac8317048b9563f86f6428aa9ec7432a7a1d72b1ed4f3166148ee878822b24754fe601193f8ac771044a68563981c25702b1bc5910bd158d62dd85e8ac6720e4b18c8770e6d53c61ec94f0ac5f055474e562d8e5a0dc2b15c75b07de1b5439b55418e020ddc1f5883910ee4b8caa0859110054b8e29f92e28e8b1d1440156298d86579ab13c37b247d4ebe2a593aea2cb14cc8b29196ac4b05ec0f052a58b8a4a92affd1eb03b5320e13282b68e8b20e429f95fe8e0b19a42bd88770e7a151c8df40b78b8e06f41bb87210796320caf7909122521be4382817f030220d441b88390e8a45643ea88770eda07640ed873b0caa055c05b468d89d21a3205bc0b710f542862b887072141588e0bd8151037a171cb10d185295d587e13293e6a14306f4850561d878e424273ec4dd1cf921964329618ac370ffcb0c468d8b7e0ffc334868cac3315c42df851cac2f22dc41f83eaab33061cacc56098dde0eda9cdd6092736335a94ac72f25295856396961387b231cab08c64908291a362bd868cac1f06241c181b899070f2c390953707d614fc6418838ac1b0e0c12a560b8b8a4e72b04c30d27361c1c6a5560786ee071c1e396070a7e200ab03c3c7038e0ddc84888032bfe20e2b02d1310f6d580e1bb91dcaa1b0b84a86524d8cd213a492655f587c60b6a959c58709ea17da437d11d2bea1062346c51d10de430442988ad256511de3468476ac030f2c8e155ff90ee4b8aa73d4e70eb557f6aea848aa2bf16048af55fb8b0e108c27a845ea24f0fe489355f9a1d61d6aafbc37f06cd10c6218854cabeb192415a55ad8e0256b297bc85921d64bdaaf9c37f2a4157c62c093dd2b3957be3909536a693) (q (ReplayFast.packedGroup 6 0xb4a966c22504a14a36380870718b5440688080c2944f177c51352838cee513c7fb4f3f84fe3cfa940c60b2d25492eac1899ea32b465455452458dfe1c0460e51958dfe4dea84dc72123a93fbe1e090109e9f0f2c0de87412252152c4014f439e863d26847903b0d8e40f27a1d03f208e1b4c8264f239e464e649cb8f8e9e473d247b082791e853c5e37f80df25024792783d0570e66412a578caf11e2d322e6458313063a3d3a645cf55062e3fba578d28d201d2bbe2e1924a95db00bca389157210d2b9631b828728892b7642f91592552151c3b34ad38b925c82563c57f24c91d8624492830ec1205e40b940495731d1c0e383cd27c52aa62618ac695331d0c84d4a898e2a395a4cdc577133523e6b7283ec91eb14f464544c391ea2bc41e984c291eb0f4c5768aef0b7623d455c87430e5a0f8c47c888321d6297c5448a7523d22aa253ac37f11f5297e44090e5038e0f1c85b81772e9923ee1f1872d265923e62f585e5296e13ac56986c32e2e2b7247ac7512b8a0f4e57783d311f62bc2454c0df028a0bb437a835687a722a43a183d315120f1c0e388f511f21c84b00909f119e4f8c452954102fe06043ea90eb14ea4a1c9b680df0066025c92282f491532ae457788fb15e20f4c544874107961c84454912891f70f4c47bd4f303f522a61bb97cc8fef13c4b9843d383ea297c1bd83d315724774578919515dd0f4e5778a5f14ea1fdc578875107ae467c0e6838714be29d40c881df11f623dc45496b5060a0c1c17d93092c9a2aa438a8171078600a4111862b0e0205441398f231e0e0f4c8438c6910611fde1bd92c5155250ecb2c8ae515324bbc3fb965ca32b0e1c0c88a7529e6592c52f837f15520efc0b8871502a24eda217c743085d130e5768aef0b76130c92a8ab889872bb457785bb0986465453a44c387962a248cf943b01c22b94a5b86b709ca130c44051958e82465487291590ed6151435b931115ca50ec54452558aee4954a7049a1906a26843ef91590a7a4b32be6d5f315515f2e390837b2251498693094bb11014cf699e8784af930dec8ee520982a20dd490457c78f3e2012be2c2fb076d5f0e8c88f28af83172c8c8959c81a7032c0698026af7f06448be57bdad7a1d4439683b3226e08aa548ca91112d5eee321841aa8e719dca3957b988fe10d420057b7824e036aabec6432af9222e190888a8f771eec05f5485a90a08727fbc27d11153c4e7898f051ec60c647a74f139fee3c4c18b8f1e9fef0c8418a8ff6af6b047c01f90c885eb1b9c17a57b38c760c8401c821ca93b00c4a4e806eaf63039c3e08804af5f18cc10e57ada1fa001c13057ab832213142d881f0af530f2c3cd57a78a024b5e2c385f6a383055496b91c0af4b02342c585cf080e488c27e96df08be058489380c913395e8ebd1831b062a3fcabd1cf1b061e3c527fccf651e420c547fc57a19d1e10dc81c447388e6135abcfc6cf0daa4202bcec13b03a55e6e44086b7098516e62db85b90b7a2f9aa4ed49d0435180e87487d128e2180c17a54418c6210dc0399441080142e685c9286902715dc33485e510261cd2bccc5170a2205cabcbd7971fca1b347ef57978da21b3c836579580aa5e4e015806eaf2318c411a978f880250ae42287f4a33b47f48af4eafa8563aba853c1cd0ea2429c8ce45358b0a14d2207c583081d5e363458270af173fdc7b1830f201d5e26a2a9787a2ce5382ba6c881111a209441f838f07d60bb4ba648cb8e820f2c0de917f07da152c46544c390be4564261578587961d043b5909d24e14e9e1ba93a6af0715fc1bd8738af0317243ea90eb250e5b2c8b9577f8fa622f4bbcd28701be5b2e0a296caa7db16142e793ed233154461988293073a5de4185801f2a2150aebbf942b05023b7abbfc28705063b1a757cf611d5e50aabbec5d50b724c7abbdcf39204e0c6c7ba5735827605b2967c5112e6913163968784898713142618547259d1df63a8877caef3004c008839d052609c430e830aaeef10dc200577587960dd41f5577382a6428abb8c5bd0bd110f60a2819b08795dbe0a9879aaedb071c1e381e4aed74684b265261838e1d1c93085ecaed31adc67457678b7617aabb2c5bb2e455c9604094faaa03023ca8056a586ea1ff2a81c1cf2a0515b62b69724991f1ca46474d358aee34d29c0c56f27014cee1ea933aa55f15ec957540d8a225032052c56f01494b962bf92e4a2e316ec8b853238af64c8a981d6a509591e0e9818782aabb16ecaae9634aec716ecb9454bb838e4564872874729755d261e586b7271d52de2f5908b2e91232e4658834a71f43948ac876b0eda1664a5b49a1879620d441e89a122b2462c9c785449d5f0a147575761809a08b2bafc39506dd1c663238718aebb099417382b8aeb71d043af51bba3760692bacc6c32e65487e27e921eaeaf09b40584d0589da34120f3c17b03cd5d561bb837b166d5d4e1bb837b16815b0e27b96c2a2730f5417493d7049a0d9c12a82d3060e191489c575199be47a465b574f8b7647a2ba6c37306d55d2e0208130ae93139457253478a264d1aba3c1ad04a95d163288b9908355d0e6349444ae8313b4560573f9e8e3dc413f8eb49f57413c7d582791f9d5cf60c4838306d95cee03e960eae7316ec3f6573787062332b9ac5150e2d540e1829502ae6703ec279973188da) (ReplayFast.packedGroup 6 0x6062c0fc5e10322543ac0ec3f7028a054ca568a308b4b16a42d28568a4db15d4936581b8dfe5fea756cead1d7a09f476a58138b7a52ca974c37925d15fde2bf837924155aa6b5481d4af8b17342fb5719824a036ab83c72d0f195b4e31784370075550e33b94e2aa6f126c06b54af8ade19a4b8c52c9a3861bfc9645167a2ce501a7a8c57b24e91e8e10486590f453c667a88f18a573072c95c53f58d6e2b72932c7472f95473633492648dbf550c36f4ca388ca1184205912689831f4c3eb885f235613042a494ae9943108427186b727ea4b02136c13104da5c1a64dc1510b864802649c67b2fed31fe3828862981f1c841bb96d2965b06f42184a9b8afe48fcb6587388edb1c841bd91cd0ed9068e00581a319461c84c098b2d06f62a6c607817b2a6d31be0a2972c974b467c0e696150ea2481c16797c50785068e5d2800b303a31bcc098b2d02a20de42bf8a9b181e05ec0de87fd2e5a5b348548c7f0f8e1f24c0d82df23c243943ea86c303c2075464d80e10166604c5968c0f02f6607c650857f03f617d40988067011e324c33484e303452a6ec0f8ca103ee2a6ac0ec37f2be631fcc0e800ab03f2e94c098b2d303e303c0bd87cf110243942f1800b248642dc651823318fd607ec0985e3303e486463f581f974a16f4c0f8ca324aa002ac0fcba50b7a604c59687cf11061f548fb8a7518dd1f0e1f281910f8645f2c0ed813165a0decac691dd181e23ec651581b878e0f2c63f96151945604ec098a9ab03305a429b581783be0802c0ac1451ca5604e0058ba5302607e465058138bc607cc607981530260f2c1198ca2b0274884c09581598fe2e942de925529e6328ac03d80728e9604eaf98c6eb023137c34c87412eb61adc56e88bcb01f1bd429a580d8b364eb2c05c3c92cfd60268ab8234b00f455ca23580586f619d2c01c37502aa48fac00c3e52af55ffe37f8864affb4fec9c8577386f65dcabfdc1bd0ec55fe622d850aa13342641db57f7af8e09828c1d183033d4bb602092ecafeb49bcbf9d183238d5dde0189776afe3022c1005773837a15ccbb9576f8b865dba905c1bd02f6482abf7c1bd21455cde18982f4a85b016487380e50f821fea1ddc49b077546f632192fca22f1ea40364e9d833600b40384d47824e126c06d4d458416026c02a86ae9a63047c06d4cf3886e00c434e9790807700ec88b4603826e180a17bc13705ed266604f8998993301149934c51a1d208d2571ca690e0229e2517c2730d5528b613980da8e930d2c9c840b5816a06f41e390b707da060413b8748912b1c7440a47bba612119a0cecd47033a2fb2374c4370d2919d60a98e9c833b06743748b6a833b17240ce8ccb145a05443ea90eb2456479a0cec7bb1a8a226c33a888319e61f549378d41112a06723ddd7ef0f763142516c7c9115a0ddc38086e925c62dac0a894ae8ceb345c5f6819506f645b468b8bed1a8e19d462881cd078a178cbdf46758bc619d244ac0671a2e226c1bd888d107e0fbc16f965d2a2a32620cecd1717da226c1bd8885235621dc2bb81a5033a152c97181450dea22548cb8583237a34c244acbed1a2e226c44291ab06f615dc0d2817b18a20654446883f0bc6168c1f583c52f7d1eee0fb8ae28dd31eec374481583125cda374c67518a207cc57146758dd25fbc6a287890ce91ba6bf781bd0b9214fc2a586e90f0e22546a2889b269a50b44408883110a43943ea887703b647140198814912b5fbc3dd8b6a8dd35fbc5b586e90f7707e457146e986ee332c1b9854b1a8e5fbc5b581890b92077c6a28201269a022c0a290c5108234c46a086ff102519d60de85c91136220c3ea81db111a20fc442887721d62204872934d0aee4ab485b809719e619d41bb95f3199519d60198a2d145e0fbc40a870123ce47143ad87370dd219d439182850c5a1e8c3dd481599e62dac0c48ccb07020bec40a8ff326c22252bf7c1bd1a8e15fc1bd817b2fde482c66557efab1a57cc679538f87964e3abf6c58709ea4d2c6334545919e1f843a38545216d5d360e0974cafd718f420187f18fe2086abf4c2050402061495f479b8b86054c1e3879aa2d30f2c8b4539d8b924e7228fc1530a3d490e1e59242afcf05ec0de83cb213d57f63ec87dd10b623243af875b0b2a57f2bf2c11903e1582eb3a85992c1555c62e481512ae15c2e2e1970aa7c30dec97194aea25721b42cc912aa777041435893e08f074eec3c157e382d6103a0ebc5c302a6075a8b8c1bd22e147ae8f59088afc300343df80e6afbf06141ed92bea35b06f41e581db0fa643948ac93110a9646b2beec08703715f6e04581b8afb345cc45e88c721ca462c85b853f2c691f9e0e387e6ac8b5f5c2d785a309fa488cb4497a502765cd4064964523f95f5e2d785a309fa102c06784acafab126c9ff57d384260d9abbbc6312eed5f460e6875107be0ecabd6c6590cf25eb244bd0e92226439c30088968edb1c843b657cf8c7e1a92be6c4072e4212b433e82b10d4d5c862e784070955135e1f381050f0a16b42d884d70aca07c28edc5c10dfe474a8b4c74123b645a2b72d3950566002a934d2690bd1480638383792401181e87c86830c0e09c28b6d16d0f9d5a4e0a8870125c9560e28385310a1152de0a2915ea7c719dc5728099289d4ede88f8260a733084c10883b6a72f1454185537b8eee))))) (q (q (q (ReplayFast.packedGroup 6 0x5e244bb414d802e0094479853b01d61e7446d808d00420074272857707f217b4bc4888112ee43942ef872d230225040c884b50c12110450e408d8aee532c0e0889b0b7a220c3ea81d9134e47b4937814d011902d60bb90b6811b16f40e0889b11061f540ec81db00660514446883f11022094872925507e2023448b893d11b2023c1bf82e92a2a592c4898191016a2442046c58b011a583a4d3c5bd24aa144c1fc89a7137e515c51f49bf8b7a49544d38a3f125e1394ac689c514ea26324d3c5bd0382226c44187d503b2051492a83f70b0614cc29b85a10dea49f44d348db8a7603ac3ce94cb11e625bc0e088db1472160c9e884fd145611ac2e389bf296624ccac68a23131d26fe29d88f30baa187c30c86c514921e343a394e10d6e233c72c879891b725bc0e085d50a1a170c46d8a490e8e5384be488cf12661e64a63846b1455236e4b781c111b6155c2c589330ec61c1cb4289c891b7236c91a893291b70fdc1fc8a328f3b03ac29d88f307ee0fe44df8a1f11c2070447e85870f3a48d446d8a3386f649bc0a992670fae4de403392dc8f3b17544848a330e8e53843ce88f094471cb4c0f4a1f91c22aa44df88fd07ee52b4a6881450dea258c48249bf81d626fc47085bd1136220c3ea9189028a43ac55483f70b0614dc37a80df120926fe29d80eb11e616dc4df84e50bd6220c875966f12e52876b428948937f16dc44d92552d16220c3ea926f0a260fe452594571275269eae28a4a92c7172494387dd119245ca3b6d403261e4c6a075c6230c2203ac29d878f0eda1c44ad8896314462914a648a3892c7188c30880eb11e614ec3c7876d0e2256c41c383f709ca258c5128a3b0cd24cfc82f906d20fe221428d850929aa2144798926d2096019c19f834904ae0bac1e0496391e614ec075878f0eda139469a95b107ee0fec3a185bb0bce2204441915921d653849d691730ebe5c8c37f8691134e288451f8a290cd241b428480d12d2e12ca3b6d5b107ee1db44b185cf2ab228743a18a1f144624cc825837b297e26fc8108341067e14e250fc5c9113649f444186f50faa5b9c29c4a1d9c3624ea4b1c1c12b6223cc281941b1c8e41b45118669144a28743a189628edb56c43b685cf12de508c50f850320d91db63b694c512191db6ad8876ca97f56c418687011e6641fc40c8a229c370dec522971d144926fe1bd89c92e3a26fa3b6c37b11e625bc4a9942309c241b4b8e85cf0a0503aead8853b11e60fdc00b80250eda609c0758519295a53440b6834f068e0d341868e1b284624341bd90089c37386c1bd958d2a3a138c47781f71309386e0e083f7297e24ec7af90331c36172401e863d20d24f7c20240ebab62188c30887112ba603ac49394bf125e24ec27186ff20d503ae0758669144a601451040eb86f65eac51d926f01d61f5abd5d58d300a2634b20c1f7155141ae83f85f520d5574ea11890d12e625ac1bd86ff2a8a5902834c7430baa11acc06476d8c3e186436295b10a7623ccbd5981d07921adc83481f92ba6254c3b6890caba75f24ae9581d932e563449e81f912115eae30f86190d8a56c447997ab03ee2422bd5c1f720d31adc47784e30cd241f42fa9068af173dc4776827b1f655df61e491daaba724ec2e483f7127a24ec1e4872125923a4cae9892ead633eb47e8827920a155662e794c4a967144c1fc8585144d515e2c58a268a7723b429d892303f2284ca2b81f31301515e4a8926329e6286a9e9c747258114ee47688f30a7610b427195b127a60e1c30f802101ee0ba40fb83e12b82284c4a882710b7a5564a5989bca7a70ba44c081c7032a0fdc9398a1312a2285cbfb91df137a283caac9457251352b49c994d0a4e7178c0ff453b8afe065447689fb299649cc29d81fea4e723cca658a1309ca187c30c8a1b0d8a1e343a386b7258241d446a84fd23165014501453b8322178447988ed2996284c272853b07f21cb425a8951141e47ec0a988852d624de229dc8ed11e60fdc1fc86670cd227eca65808f1426118c9e9846109ca160c27e8a0f140616dc220846b137a14ecb428a1a946f0f94bd54a358eba43ac9394a338f0e42aa4e2c017004a008400e860929662712518cc8b2f15282e35b97fe93cb1d0c2e4936d250e1d7c0198099017e447ca4849c18b825d6a4c4c3c91255258e26e977d11025d9a495c7470d6e1daa479c963146a23cc49589c1303a282c4c489e506f60fdc94386750fae28c443b91ab29a21bd49f04989a5122624479892b14160dec5198a3713821d449a385cb12c628d433a8a30a51323cc495857f14160dec4e08a3512c660749445243837a461491f4a33946a23cc4958a0b248628c4c1488c310ee28cac14d2431462170437f87ec9d3315cc74c524387ee2704a6886f5248623cc495896321121c842bf9210a48723cc495837b141528ce1bd872126c127064e08a3711e624ac5058a3312c61f3c921888113124564c14921913c960a6a708a0a938323cc3e181ff11e7270451981f911e5609e2c49234a6574d8437f932b115927065058963113622048ac89c113ca5384a798a369383258c44d888510ee220c860888122b215dc2f18a35304e26244e08a0b238a489438e8a310b0a607ac13ca35141658041198a36938357cc4e058258b0a14ca9a3c5e1039a4d1ac11c5cb2989608637a98198b0a) (q (ReplayFast.packedGroup 6 0x18f49e6821a84bf19e43ff825e93ef00d424180be93bf0cd41cf814121fd276e18a83191ee926f62e7971e932f504478449778c6e511a4b5d131045d24f684385f928c924a63f490e90f2523ce216842a91cb30f437f8c388f070b94b5144d78d86135a2dad3ad13c914ee1f386c3020a1e0c26b876f2679130e361818507ce041426b81f10ac64582071c09701c6485a0f5c221070a0932046c1eb011a178c11984c288830e14bed43d383be49ca0f5c1eb12ee06f404683d311b2110450b893b02f60dec29d9187147514ee49d857f07ee1604a5683f1138a05149a8963e888307ac4bb83d311b20fdc22089232fee26f429d89c512ee07acbfb89bd2a42023229dc9233036283a220c1eb12ee0f4c46c88f3011a077c472853b0b6a3d3c735837b088114ee31186110e2207ec8f096150bea24a43ce86b10a76601451094e9145123960f589770b920f4c46c81bd011a0fdc2c094ad29a20fc40a286f5068e076473587d710ee46ac9f09651127923660ef81fe87a707ac4bb808d07ee0f4c5098a45132e29241e58e6b2a821bd446c981913910f4e0f58977011a07e447681f930460f4c48290a10dfe239473587f31211236646c8a448f3b187c308879c92930fdc37a87010dfe2524c0c896a92ef25444ed808d03d6188c308897312de277c4a28a1b12ee1c841e596012a8223444a489f707720dcc1bd890d30460bec110871106a5286e0f5808d13b625bc4ef894512e6077c47991e10bea59644948f331292254cad894230e02138c83549f792e621dc8d5936112d6608c54d890c93bf25cc0ef89df12ee4784139897307ee0fec30f86110be217d4353892909561a6cad8895321be256a4efc3cb2a8257cc4a449db811a07ac2f1857712a225ccb1a888122b258041198976936b16240fd49978fe652cc4e490a1147124a6a65891703f5130e2f181eb03be0804939808d0c3e186436282e907aa005c3088383011657cc12695630459023626181eb011a23cc1fb89db132e24a40fc85f5123625341bd94cb2b6227d44ef97f70cea138c33489b513da271480c49e18e425f9a494c1df13e2260493944c3811a130c4f889db129a265c49481f909b2246c89f89ed300a27d2494c08d098627c44948997811a239a494c61f0c22532c4ef95b10cd241b427f89f50d4a2784477c69920f5130e04689db03d6077c4799273129a226c440974911dd07ae04684c3125207ac4f881f711cd130e494929f0986265c10244c39252265c1fb83d703ee27dc2618581295a53441f88347254d27de0c885e10ea21cb411885f32a1d130e31186110e2223cc30f86190d8a1e1c2da8017004a05bc1fb86b713ee130c50749f7a10a287c83149c5a95a0d1ca684997925207d40f5892903e623f24c7c86311a232824c2d18d069e14ca1f8c3f7002e00940b68f330a6d07ae4948577011a23cc1fb83f903d6276c1f8891b06f626144c78067132e17a444289c50dea27dc4f6858308c614dc333966893ef07ac04689db123615dc1bd89970bd222148d588830faa25348e38177129a246c2f183e122fa06ec49349c58aee02341bd89970bd2221443b85e107f25e0c971871d032212d44f692571299265e2de894c931f25341bd857707ee16f444d9269110a05140a98877235627b434a85832d2a4b8a4c2c9db1236277c334837b129a1384a17888510ee15dc39d93790e4205444fb81912d0a26d21f8c92903d602341f888efa9e627da1f8c94d1136220c87585bd07e227b450e89f487e327d41fb874123ce4224c1089b483d707ac2f183f10b0623bcaac81f3130923be1fb83f911de263c8cf48ef8bc608121f8c1eb11e64a7c0e685e311c223bc44d888110be0f6cbf480e1287a23c4aac97be83d707ac9a3873f07e2283c9a28a1687e327149a2929f098507ae0f5899707e2288c50d89729447155c5118a1b1475288e44d888321d607342f18a1d07b645f40f98904943b1bfc84449cd8e824d120f5c1eb0bc617420f5c99711e607ac1f887210bc607342bb85d5143625cc51d8a251136143421083db1102220c43a90c102ee48948be91f11399286e3a088192be653521f8c5b503e624220f5c3f1132e23cc0f584fd0d6e24222daca1b147e292c4bb9805127907ae1fc83f708be11742da85770bc617a44428877253e0f6c33386230c221c442f097e9040a07ac0d981ad2a1e1c7439a94d505f6090c1ab43f1932e16d430f86190d8a188c30887110bc61e2484283f122ce287250fc51b1e6d287696189c5a53e24124cbc5e30465263e08c811108bd26162838917040924a64c288f31252263c2728577011a25f48f08997132a16ec9c692ee930b24a43c74981a9e61e32494c995130223cc1fb8017004a24a4a5694d1304605b41a68911068e0deca8e81fb2996138c4c249798e4248448444929930202344be892906ee57cc4bc4929930226344a098051222162493c9235132d1e76a66879d125126fe0de81e4934f1714c08476d8aea1db2494c3f707f613fc2e684ac924f16f490a49178b160fdc1fc809108bd244e3a392e091b7051437a896291b31bfc51c479d81a21a9a29dc3f71252249c49d892f09b61bfc1ff905a888324bc37f893a87e328fc37f8a4a829b17042b8874301d71bfc51a408d81d614ec479851307f21e7446d808d09ca0534486858b144e) (ReplayFast.packedGroup 6 0x37646be8d8b1472180c6b54d7d8a22145c026834902e5180e6df805700560dcc6ec819b00da1ea46be8ddf1baa0c443014ddf8a2a145c2ad855d2ebe0c2a6becdd90052369418683310c06375251cc0291b4a19141b98dd90ab6157402482ab045a286e198836c82df14442ac854f08c6119424d93128213144428b96f6807700a46d2803b0212355c0148da502de4e4c6c5802d047208f46df8dd71bc2015c32b8a391bba10dc50d96f30f5128e602b80291b4a4e4c6c5802d0a22446495b842d061a0ce450d8f8d1ba905be0b78de6882b4e346eb416f805236940b782391bad05be0148da5047a4e32084c0290476369201dc29f1bb100a6014816f1b1500a60148d7d00724ccc6f092790fd243a494d8dbe805300ec6f393331bc2105451c80291bae08542ac854f02124c040d993531ba6377c01f92f1085a502436794c91bca37a49e153538052375c1228414a60300a46eb84150072091498092788213044c0848ddf8566523c15b403ba6a628e41398039266637843198321043e1fbc4248415289a4c046ee803b086604ac6ef5301a60236faa26d48b26a728e41398039266637843198321043e10540148dd726a637746df824526034ccc6f08657082a01143f490e9147208542888dd328ca35f4980841b08a25132980c6130c924c0415b53538a22146c5545333882a00a41258dd682df1054020816e882b10549998dd30052091c6eb44159bc2355c01792790fde1ebc3dc93331ba6105451c8273297e377ca2b8de5299a355c216931d1ad6531c23c80bf012e35f408d9352a98f10b4a62c12f0a15515e6ab802f2666374c93c87ef0f5e52fc6ef87e921d25314a639456a98b01bc02a94c51af952fe21c94cca66752fc6ef93330da23792999d4bf1bbe4ccc36c8de0a667355ca5f8ddf005e49e43f787af0a22196ca679333002a36fc02b806f085a10d4bdd8ddca99f52fc6ef86d71bc552fe6ab802f24f21fa487494bf1afa01541178dbea97f533ca5f842d082a1324a7fc1190a1152fe6ab802f24f21fa487494bea99f533c6ab54c9947209cca7f4415a99210546ab54ff88f2126c3ff8ddc882b374c6f4802f24f21fbc3dc87e921d228e413985a70a2216746ef86d91bc2533c21684351bba190cbdd8415009611e42588d6b2b9202fc329800721fa36faa67c02f24f21fbc3d794cd80de015c6df54c99aae00bc51c80291bae091c93c8de11b7e1fbc02b87af1bd2377c21c86d32f26378c1548d6a9bd317d46f454c78a2210b421b8ddd0932584293cca3904e6421c10b863b0c660c346f392791bc1531616494bf9bca51d46df54a78cb64ccaa45c2e714714c76288931c947300a46eb8a391b7e091c6f094bf1aae522c31d802f294e602410e54bf947200a41228dd6a967146c2428c94a42b10dc90a548f86823c12a45cde70052375c6ec8341078549e628a851124f13c966288dbe947300a46eb85111bb228e46f383410e2928e66e9948f05020a0c6b58de31e4a0c341908a391b153c96a45863b1bb200a46eb821d0fd21f441e18329067e37547928d8aa94f00a46eb8511061a0c846c5838302e1527e02b822ea91f068c31d8dd90052375c2888701293e0ca419f8dd51b161b9c01c948e9e4b3c9417b549f8dfe31aa999c5150a2618fc999548b8a2200f401a8ddd22a235aa014c0291b7d515e3638de2a89b1b646ef54418bea1e3a98ec42d086e10e46ee931d1bbd50f602a806ea85f191ca1c541b8bea142aa08c7331bcd4f3636a8de2a71b1ccc6f04a39808e5e62014c373279a00a4186830f147237641ca8dd4805300a43f490e9279a1f14117865900b237941688d7c805300a4288938ca79b0dcc2ad855d06dd4e3631e86370c7637746f18de722a235aca28934584e6492a014c21d005200bc01c8d5702de362a99ec7770f0d4c0601f85130a2e027cb41416f8a22145c0d6816ea5bb364c0cd8d5e9f8335540cd8d88820f02341088027020e145c0a185e10b660eacbc64f8f805e0c6c0cd949f04393e3630187a89e8b016425d94690ff61f040734ec59f963b1c13f8f8e9d833e3476282771f393ace7c68fc09d533aa4140828504ee3d12754cea91d6609d47604ea984f20a0c7544fab8e2a46547d552af85020a146da527b833a345a782c647259d38e62418e3895e32bc4a268f05063a3c7a93cc6410e2d448e1179123111d49be33c9475224609821d3c3a9074d44b6394912ca4cf04f40b75261aec617b292bc6ff2c3548d621b8402952f068c34c8a9693430f2c4d052178ea25c52853c3df214d48560189790a42300c4a205167878e49823ffc03d0ffd4586015948aa2671724bad5085807a5faa28fc5730a3d41ae2c097c0a0c718d4bdc505f8502511251cc5171471101631e8404a0b709e4a394319852e44ca17bc31905ed406633e91929e9f043cbea4f378ae65c2a01dc63900753cce37592989cb30f8cb634477a99e0232057c0af08ed391e93d808c9c370dfcb4c473d8af61cf22c9c5d70b2534d609c96dc991f13b49574c858afe58fa2a0c5d50a812a6e1259506948b0144ba24a3f8afe4c0251dc1d12a9928e62ae94fe8aeb15d4b744a338e5e5c32515c5cf2d1128a62e595f0880b00f42024a25849e06cc1284a23838e16ecb754a21807e321250fc753191d287601f80a3294d286e0cd80708fff))) (q (ReplayFast.packedGroup 6 0xa4167832b1922158401d8029061a0bcc13982f70c0618bc6bc8dab100e369c14d81371b6a025c10487b3017e120c6d894411b75082602c820921d21abc30294648c5f09cc18682170fd243a43e894671b060ca41a08d7f29263612301c2731b52360402c87a285ef0bcc139832b1922158401d80291b8a0a6c6e183290682368c6e88dc11af6373404b888b0fd21fbc3f587bd0fa21ee43d7880d05ee02fc4fb8479090a372c6e48603008a3554166805505c6371c1e380e48c07144420b842d08a250f46aa42f3865632442b086031b8a0c346e18329068237446e082f31b45180e1958c91007600a420a868904220c34301862f1b56286c6c1462f81660c342d385150a2614442ce83410c5e286c6dc8db30cb6529c31492af1b6a190c25994b31b5d286e02c82810f47518c10b462f86820ca418687a28c070c3432b860306520d0431787a39af235fc1798d848c5f18bc32b94650fea1fac82f8da70f4636e2301cdab1b060a0410b915728c90cae50d833d068a0cac01d802904221a24301830d059e28e264ad605253528e66fb8e291b2638746c187a31b89286e01d802904221a243018561061a14546c88e0b1c0e54441a582cf1bea38446c08dc30f4704dc94d910d05e9180e28a85130cb61914314456186e600ec01484158ab61574166836e843f0ee4005403b843e158420a86030076084ca53833106e628e201dc30d082a158410f8603066209dc12c82df01660adc3d1803b07d2002a01dc277013236b471a803b28a11e8e99e82771b763954a28915b2a85180e059821f06e6105413b825905be0c34301835b056636aca2887e92226550c71086e78cfa267a301c5610672087c1b986e704b238a43d18e170c061ccc70e47a38a224c4c88c8499089e388436a8e1c843f158410f87a3100f0cc41948da88f47158410f8e07065636aa10fc21f06fe381a10fc2770f4600d42b08099061a0cd41948e110c76087c3f487ef22261ee405f949108f21aac70647a3842a1b9c2b0825905be02cc15983292882384a373c561061a1b9c19883291436324451c8c950f46382436b8e0c8f4709dc04c94510fd21fbc88987b90f5e524413b80990a22366c72080bf100e13a4a1987a31ac932566da86d71b61324601a80331b0d28e616f824e943715843738329066a0cc41098415061a529c51c8033143638f470487331c89286e10994a704ee026428885590a9e1b646d994510fde1ee405f84790902286c71b462f8c6618bc6dc4a399b2e1b646cc4a1badf2584402284648dcf1b9c70c86d71c41201e2408e388dcf38642b08213082a529c36c8e1c8ac310543738d8f1bee00cc13b809904b215846d38a390fde1ee405d82770066096404c85611b4e28e43f787b90a2215642a78807143637ec05f8479090637fcb7c9611002a0114a53846494730c34a284a1b900e096404c82770ac20c3450d8a390c9250e251ccda7250637fa01dc03b0fd1286e6d3803304ee026423c84991bfe3fdc3f787b9017d201e12c809904ee15846d38033061a37e431e821f0fd21fbc3dc88490f5e201c70180bf08f21214a178dfe900f0fcc01985110a36453c2408aa91bf604ac08c8d5b1afe35140a391608ac30cf41a58df51c0615846fc8603100d158601985112626446423c842d017e1edc3d685611ab61e8e0cd80728ac31444a198806882b1b9c13b80990f4610541988e010ac2370220ac6e71bee1e8c19c832b04ee026412c85111b8a389c7148a1b24de38746af84152866385a3d1c27701320c343d18db70ac2368a3d1c277006a1e8c3f482168f4709dc04c90e9222651ac3d18dce94371ccc70348078e6637f23d1c7c50c02538a373c2ed06fe19c62ad855d06d9180e20a823d0ab6157450d8dec882b10540148277006e02643018e0d090a550c88f80be8c0700a43228243082a088437382770a2215742a78603028a146c0cd81b91655180e014864504421b9c31c83f3041e145428986030cb618a433887a31b1245346e247a380ae538c3a4c96b10011b9e059859d07fa169c25982770a2235942428c950a36354c8a68d5e882b00a413b82430c720fcc04c820f0a2215742a794a70442105430181450a3606e4595819b1f82359c2b0c6590ac251aa301c02904ee026430183491b3a354c9378d888c0700a413b80991c4e19e4a3588070c06354c6aa83370f461b9c6ad460384ee02649378dc4882b3574707926f1b8500ee8899490805300a46d2803b048600a46d2803b047e00a46d28dd90c0610546f346038a2a1444327834b0e2d00ee6ec803b1ba600a46d287490052369430182411bad1d266f08dd51bc21d240148da51bb2180c6eb833d1aae15642a792b71bba118c21b8c91291e56946f38a391b1532466ee8d6b0076374c2d3859d1bc612cc1428c909473355c0148da51bb2180c6eb833d256e3774b698f2510851d2601d8dd3005236946ec86031bae0cf49c293cc8c07355c6ec80291b4a15742a783731afa362c0dc819b0c06378451c8dbf1ad60124155816f263a1d2459a831f1bcd36fe51c86031bc200a46d28dd90076374c6df92b71bab0ab49e64dbf9aae28e43018de1005236946ec83731afa362c0cd854f0aba06e42ac8ddd08c6484421b8485166a378c18f8f051bcd28e63018de1005236946ec834b2821180e6ab80291b4a) (q (ReplayFast.packedGroup 6 0x2edc556880707ce30843a88cb1078e335c39f902f0ede297c44d43e78b620f9c2b04807820e0bd455681f7020e0bd45568751196230840fc958d167d1f46a7982048f430b0c7d642f5a9e60bd43e182f503ee0f943a883bf0e9a16843d08a8914361c548ca90568f430bd40fb87a103220f94083874d0ea216842f98a53300a2aa4b1695a122c91e8617a81070f4207dc53447a18b421cfc3a8874d020e1cb417a83e50f8607d447a8bb51056206437f8bb285eb041c4fb82f517025634a798afc85eb27dc2e48807020e1cfc3e887d5104e43ac54c966f0eba28e40ca918926da04de09b80330f420bd251cc5c921d659bc51c8b13183a0dec8b69781183d28e62e490eb2cde56340ff978116751f463a883bf100e53cc41b87d107c640b481781ff07da1b44a9c49f7900e1d44083874d0e7e16845d48c1313ee06f452887e124e258f2403c72d0ea2041c3a6873f0b420f144038a391752304c0de8a510f922de4656858122ca051447a972d16612de6c02963c94a317243ea90eb03b21d740a286f50dfe457c6564a398ea2041c1e2872d100e1d342d083c7170228e4a798b1294730decc028c1d0b025e048b287c9028a5684b2f93f6900f1d44083874d0e7e168440389f79752304c657934d103207fc0a286ff105632b2403c3c71702307c0e0968b1136307444181ff0b0a20a2083c751077e041c403837707d620dc87587010eb620e443b87d107c61c041bb87370d8e40b24ccc70123ce231c461841d10ee4b92403ca3903220f142d881f113ee2de440387710bea17cc0fb8191020e1d441df874d0e9e16b42d0853b2c964294ad0801322ca2944642824705ca3d0c4cc8604990b1c543808fce94a31c548ca90530da24102403ca390ea20efc1e289f716f207dc39681912dae16c40f8874d2af62a24167962d1e42429400f8013004a45e41648fd1100e0b84533815114a12de62d897be951306443a687512b4258b251cc9f7078a1d340fd8a390ee22a2438995550c820ba416d811104a12a264fb81ff147217d43b881070ea207ec1df87012082414c17486d11f9d28e64fb81ff020e1d441df8a390b022a2251cc9f703f607fc2d097a7020e1d441df85f7025e04ac51c882d1cad28e63a68e572aaa424c1284a1b8b0245924fbc72d078a041c3a883bf0e9a168447a870110561c541c18377201d23d60c495a1035e0daa415c58522c920a62e4873f0b421f5487581d9221e1d72301d7a703f5041e08386030ea21d3441483c510561cb447a88ad0f92220c44d8c5f13ee53cc59049f786ee05449f093f70dea4a340bb89f722bd23d608387510c0620a44158c2f0e5a0f143a685a10faa43049128c5b29e62c842bf91f70b7a317c2c091652b420dc40bb818d215205b49f482df009a0104389864104a120ae1e2874d0ea216841e390a10e5a33e441587d511ea2d3c0c4858522ca27dead0837091eb1d448508cf906ee06f40a8817b269a5cb40ec8cfd0f8e46ac2e390e5107233c40f080e107de2af416f84ff11170b6c433c771227d20ae3a8874d0b421f24441889b19fa16048b28145157a5cb40fc8b4e9053180c3a883bf020e20ac0de874d0b420ddc91090a1105253cc5bc8b750b024594ad088030e5a0f8cb2f482b86ee219c41583831641219e1f190029057488462f837707c640bc0a887712a72424481688390d9a4de2414c15119091f463bd8771205d1e8e32593da820f0f940c8872d020e0dc229dc3e5032258b2083c3e503221cb41b785b107ca064408394f322f9041e1f2872d03ea0dcc85280130ea21d34ad082ed0b6214ec046819103e2040407e85612dae180c1df874f0b5a1cfc2d485a10f461f4412c8107059e55ec2f985f510ce20a48d0865f084a4bc412882971e8520a6046860b044a10ac99a825100ce536ca568abd03820e4c414882b23561f6c577922f16e91f4685280130ea21d34ad083bf0b420b548bc8807034603543e893950b025ff48cb4807844a0acc15a86a301ad1f4613980d5272a192c7d547a38e9e16b42d082c905820b9411c957b034603542fa94150c0b4c0c35546038e5a1d445e3874d0b620f8cabf837329e62c343fe8b9114f215860c880f703e1144e28b9396872f0f6c98a433d8e8e0f241f5912911ea20f205fc1ed0232080201dc561017e00eca20833d0d961b5c721433d9c9e1b4472042f38ab61574a40403b85e6158405f803b005216a42ad833d0f0a1e1a19ec29b072e0f02179cdc505e60c3419e8c910c06144c10b87e921d202fc8a287c50cae392a179c03b00520cf430282f30ca60c3464886030a26085c3f490e90f8a3712357c5150a221c422b0ce2f067a32443018513007600a42b08d9f05361a0c18682170fde21244cf8e5d0d561a9c23c8649229e38ea2b0c0bf1cb61b2c72a4513867a02fc2b0833d0d5e02fc28946af867a00ec0148dab0c7e1a0c14d86a68c070cf401d802904e64abc301862f8c7e4492301c281067a02fc2b0433d807600a428a86032a220cf433846038c06181605f8e210d96389a301c03b063200a2289cdb70d9636d2179c2110a2a144c17945619b6e1b3c6d9432b8b4e14442ce93132232113c25842f78422145428986830c9618a2179c683248102fe1958c91017e361c14082f31aee0c3410b87e921d2519c6c442f380760b3c01440bf8076) (ReplayFast.packedGroup 6 0x368e755827d1d75288608e8a209b3f004c0a091548ee75e8c3b98f089b3b007c00980d49b333e4c13d8eca9b2f16f49b581da9b233ad47a682771e8d363e0d6804102d9362e1428dea9b135dec6c4831d063e3c226c4cf1b06423d626c3c37902a215fcb54460b8c1649aa6c2c0112e6a4eaa395c6bf0e56584a6c1c6530c762bb26c0c74d0dd61e12217c1c1085d35fe2d882309afb16ec9d684eb264135ee2c793e49af305142224d778b9258826b5c751076d359e7548f4b1f2209ec7644d658b821d041bd872124ed0c4e18783131ee9357e0b8926706a53576756827f050e3d026adc0ab03e1355e1c297dc9aab071c1e396ce9aa706441f09314888b17242224d49a9a24a8c8af4d378476126469b423780da08dca3a4d3b861a05ca69bd119047a1192648c09904f649ba1d1c02b0745323604691cf0d89321638791968dcb13e43724b79a9a258ec206850495e71d343a7917927b110f6276843d2e392a260e085c92bfe037a52fcaf12b4228c251cc58127d127de10882d491eb003c975481781a212c23bdd54501bd1dce7ac83111ea51dbe2758817275916d6bb285b48b4b056c0a88b5883435acc352401180224aea083d5552b3d006ea7981a1003616940e085c9020e1cfc3b7877315e627dc0ec47738ede068400d85a5020e1d342d085c923d252f446387db23ee4a1c5ac814514351dbe3bd87730ede068400d85a503821724083874d0ea2168459991df197623d42c08a1b028a56840ec87dd1192037c37a93e9031a0dc247ac78f0ef71d441df81a1003616940e085c9020e16c42d6873f0b421dec51c8a5f0aae2a245798cbd11ea174c4418e2d0faa43ac3cc81ff040a076c3af80b308fa1a4465b84b107ca5f92579c15123f22d6a544c107003606842d2877b147207042e48a8894bf28e439f8107003606842d2877b14be07042e4874d0b4245940a28a8983b21f5444188f50342006c2e485a5038207643eb91ab103e1d441df81070b621c0493e8b5b14a25fdc1bc817718760c9c1f2980103e2085410282cf0216045cb724a398e7e041c00d81a10b4a1dec51c8a5faa32297c93e8cbc94bf297c2b8941294bf47e46904a39820e006c0d085a50ef617240e085a10e9a20ac0a281d90faa220c47a89f78fba23248f448f5ac9232f23bdd4f30ef52086a8c92f88ef7068400d85a503821724083874d0b421dec59991df197644fc2c08a1b028a07643ee88c922e64eb437a8cb72c7613fc51c980103f51dee0d0801b0b4a172408385a10ef642acbd38821118e1f6c8fb8a569043068400d85c9020e1d44a9897508ef71d44083801b034216940e083bf0ef622bc3eb91ab10ee5a4a3bdcb530e0219a474f90568b4b006c0d085c9020e1d343a8873f0b423294380875d118e230c3ed841d10e221dc9128ce30b4a30943bd91f919c91dee3a88ca50e9a168450d814503ea4b945a145a5994a1724bfb81bd1686476441541a18b4a1dcc3b78107034253bc58045a5820e2eac00d87010ea2068458083bf0e9a16842d295a110564be22d2c10703422c041c18107034245ec58041a1820e06845d543e78daa3f420d0c1a10036041c3a687510b420efc5e987010afe0de41f38a1b028a16945c2923f0f921e9c87588b72cb61d6c39b800b0da61b5417295288b4b1d443a685a10ef50f9e0ca817107ce0bd60aa8bd08343006c083875117764ea45d5401b8036041c5ea401b803657442d2810705ea1d443a685a10ede1dcc0d047798c8619048c645a590421de42d282f506f21d442de81510f9e3a54441817b0faa47dc61748218ef20bd42d2801b020e349c61e81fb0ea2339c0a8817b03821d3c2d685a10afe0de492d8a512fde348c3e387c9078a160487287d52af607848fb81d50bea03842e380b31a2a12c4b5986a705ce0b6a3bcc5a505ea041c3a687510b421de46738d27038215fc8f68d230ef7286cad0853a8ef31d442de93c70faa47dc67345a5820e2d72263c19106e1006e00d87790ef60bd4083874d0ea216845ae81a191ea20ac691815b07cd006e083875119ce06840838d27032a1de43b882f5020e1d342d085df13ee160489f8a1b1472182cb598821098e5064208801a898f05443bc8a5f0b8e47dc3eb91ab1a3a131c2d2817714a1297e3618d3a904316844fb8581032a1d3450d8a392d66182c3b888210ef21ac417a81070e7e177c25b8a5f05de2a2468a801b8b0216b42d485a1215612cc9ee816d003604e49864a898382171c2a087d323ed297e30585a90b424fa48c6801b027210349864a398b424fe41f887790e9a1c4c8d093e90cc604e42d249f78ea20bd40ca817102a2041c1f3482185ea06840a881950ee2041c3a884d9147227dc26c874f0b5a138c26f8d3715e6350c51588211a9528ae51597210a6203444cf4a3983421dc451c86c31a9129461bc93f6904315cc4104a3989b20bd40a88195020e1d444fbd13f02e20f9e38a83bf2a323c7a0d0c10705ea0f9c0d048078b7a503a0d0c6c30af205443bc877b0e9a1d4440389f719ea13948fd8885235606841b9957e93ef0de49e248078ea216c40bb817b03e230bc403981287cf1d441f388073026339a403c5790b7a1d44272880719e90f9e2bc85bd0ea20f9c403cc8d23ed0f9e0708579157a03e4617817b25590bd665f810787c6041c3a882f5077e)))) (q (q (ReplayFast.packedGroup 6 0x387c606898b0db21dec70192449c3f1724b918e11a41a5972707c7c318b1382e6908e0183ee30e225cc4b91a4a56345bb44b983be07fc6ff837f1bfe2aa40f384b90f3a13fc1f197d31c020f1c8148e03078138061f197d30f3a13fc70096850aca380c2c383e32fa6002c1e0869b2a4e57b4353874f2d8938061f197d31a0e19a47008e0387c657740888e1a9c03002c1e0869b2a4e5aac81d4dff9bfa0f1cac69541167537f65ac97f7197512e655481e707c65f4cbac879d09fe1cb46fe85f3097256345b684e3226e5a141748b610aca0634aa4808f27ae4c2a25cc3e32fa65d642e48b591a32138c68396850aca37fc00583c12e461a6c45e90e5256212ec25c928b1c4a387c3b886bf0d761b9caf693649bff138cb568d069bfb17348e485f69bf71a740d14df99d22556a6fbc1892c9531ae0d18c0d241631aa6fac1bd038230aa6ebccfb1bae31726f7d0eb0faa582a6f4d5c106ce577413382fd27a9379e0e096749bbf1b347e44bddaab652ec46787d3117a209c09b46fb8df630723b4c2ed2ce51bee5c68b1f18ba4b1462d462d83ce18b419e86fb29e61da237dcb090df61da42f187c28ed31da45ee8ddf16112f76554857917f61d1c5e883c91bce1dac46a918b0aea2f742f64de78d621adcb998bee8ed32fec3b48b8c8df71bec5c64769a9062fe219ec7691bbe0cf26f2c72d07ca06143c782311a23006c1c0836e99ab1e3c118433d83ce18b43b494f306792f9e2d085ad095920f600d95c4867b16f419e8d110fbe317460682e107920fb45548be710791f7e1e381c10b7a498c3ef96ef193d0cf655485bd1a220cf492a837719aa376e04595dc867b355419e8c5c9a2330e49318d2497cf462c68847698bc6379c3b44989a9be0d5a3b4cddb0f9e22048ac862d0bc6079c6f4898907c206446f78be70ed20dfc1b38de51a9d37be692874725824b843588d191bd75ccc102498998ba30e43a383c913121dac62986b12e662aa23b4c88122b21d1c1e487690e3a5d325f3c5bd24aa2f9a6f4c7cf1102439493191811a49376e31685e31bb6379e3e192729bcb1d0c3e7888321d616f4b9187d50382220441282ed13ca0e4a6f0d0eb026d376e2de8b5924aa2dda5f3ccd5100e2dda43dcbe716ed18b60f3887b0c5a2f0c55485e317a207cc5c68ddb110245645fc82332c022fea6edd4550aea2f762728bdd23622fba316c87b0c5a376c6718de11551378e1b395dd05fa021c03e87ba9bc337840f98c2a9bc345c467c4ddba9e633ea316c87b0c5a377c554898d131637661ea83832a8e0ba41b3808b060a44e4b8d960e9a83032423881d101da5d5a69ed79b0bd534462f285eb188613948d88c52947b021c126489986ee0fba316d5f31a2206f42de85e304661e2438a85771136220c442888d0faa43ac43b883f1a7a0ddc91081db07de0f2c51e8d4f238a56b4391871f20ae1d6c39b83c30c5a0a1444c82651f6934fe06886a3056d34f666a917119a534462f1889b110643ac69182331a4a1d048fc8cbb2cb22b4c0054b67809a5b6243dc5e316ce21ec5e14b678bc616f45b38d1119c60dec44d8881110622348ac90eb107e49cc67c83ef0f8633ecbad86cb258514f61e2853d03b134462f1887a99df348cab88cba998f349462e8cd51a9e0dd49054c4b8d4209a415c4be799aa55c46a74b678bc62d2c43dd21924e51c96064925c8e13159495f467389360af229ec1bb22f9079e68881e70a7a312c3398d108a7b1c2429e8d3d0e4a33bc0c88be7100e5a1466347259bc206541ef81cd0a7a5efa0f3c1e71a7d14f629e9641189514f629e8d108ce719cc384d4f316cd14f629e8b670ce734fc3398be68a7b14f4a798d408a7b441c29e46fb832a0f4a339c673078e33bcbfb8dd88ce706f40bd837b100514f60e28b6683cf079c6a0413783822a642e480df250e4db4914813683cf079c6ed8b6683cf378c69e81c583f22aa20e1c17b07961d04bba86fb0e120dd441a8837107244a440190e5271e43ac8d5853d0e4a070c0e281e72eb646ec91f867300aa00b443d4de39bc6312c8b88be69bc7378c677929f1551378e1e492651bc32d9c6efc1f31551376e6ed8be69bbb071cbc24ddb9bb65f246774ddba58a3766af98cc69baf2aa4692958d03f22dda6ead0451ebe0a1c76e4dd3857a0accb59958e8b2715ec2c94985a23a26126a4c13902d92b762e58581152a1de46a448578d6e1d042e2869908d62b7442b88bd2cad24ae1e6892a9ba302bc2d94dcf8b02561cb598d489b9b1c1446195309b9717348f947f18fe210124d8c023002a44522d2c9b1128d0bd62d282f51601357613f8e808b7316e42f449d18af249a24e3cd5d1f3a3ab413d8f56936326e44e389b113a216f419e4dc98a224f74b824dc19b823d72189c3131fe63d4c18e900086270c4c7ac8317204d371e13b8fa49b8b10dc1d14dc39fa236ce6d98fac9b833e8c13a8fc69b7f3eb4ae78fd0899f0fe41fd84cf011936e605182709b6f18f4a424da99b5232b26dac1bd02f65fcc0eb43119f763c341888fb69b6709dc7724d719bde376c13b8d709b633b146d88db304ee3b7a6d9cfa71b630a1413c8ebe9b5f185c39795329b5b028ca524da9983a335445c8cd09acf3aa46b34da79d823aca6d2c14103a5368e13a82811d8536666cc8f4c9acf359c6d182871e7d) (q (ReplayFast.packedGroup 6 0x2bcc3c04e3d86e623ea2b3c5550ace37f48be44878d32216487584872baa54ba71dcb1b10ae2c7271cd19127f6093271aca1f07aa28ce5198e349c6f064c1b6442f8b9210ba71ac755213218a2713c2cd057138963ea90eb24661d72708c6f52345200e0bd8375100517fe26d85fe913f059c4de47a58db61e9444f8595234d0c0e1818e0f941a584a705c4450f911c261ed81050e121342700c727141937fe0b08167261137f62d181bb2db537d628896b3227937866f788372cb9375e41b83ea9b5313440464d7da446236c2984d6384220b4a6abc82f0d4d30362e18c0c98bb0dd4170965d0d6e31748544d4f811a4f5a67dc5d5263d33be0a28cee99f35fc4b074cef8116583a669c0fb03f5333657b88b1155d331e1d882f1076d330e170917e995b06149694769ab6a31f43a387692e7931ee20f843e98e713c438d4c6b85ca522262ec54b106a20dc8ac87d524561d9a3b1c5c30ec644ac79b4c5b839a0f6c9ba4c59820a5f7a629c2c11f59310e0fb8b1498570f84bdf4c1d841e0932606cd63270114869bf852096ef38445694b75839a0f6c8be4b73803608c2316c7d5104e18b25b6c6a328b511062aa856708812d9e81783e920212d860b28d56969711a4256492d87ca24b259dc5cd09e24a4a595c64908c1022604482508a3f170c8e38e6f0a3d0ca61948370963f03dc169449f87be07341db44918922127c2d94a0d8d8602348bc49ed951a49fc53e462da1d618b24f3ce191c3a1b4c710499981c644ba458c15b1161263627f97c4915311a436186e48fbf596466b462d953222a494344578b9205444cc41c58c5a071422b462d931a115c31687df13ce2aa24f5d5f31839279e2e389e703e63164a798c2b24aa31723efd81708ae263431687df13cf0f5404582e92be620541c1855506ce09345b3960e8fbf53cc4f681bd1136220c3ea96750aee077c2e3808b0fbe279c4f58cfb18f602dc50647df9136223441f81df0fbe5874506d5dd1b5127b667b8d4d2b6a602c16f808b13d918b64c684570c5a2aa4a798a0d03e63162506cd4d01160ba450649edacfe580c17089ed19a128366a58e6b11964e6c17089edaa2a32724f4c38301160ba412a49e187be5fa24c6c457038a34843c78d230c5a15dca01888321d64eb4671888510ee22048ac85c91bde002c8f08d25265e5964a8c48bba4a6597243dc1910ac203dcb6097d708cd1dee08290cc8df7137c9df45b987ba13e436194e50ac631ca25cc46508c2158c20f83fd2c261ac485f44578972178c316878f0df6115c5ba85b91a9e5f24a558cf92432316a2dccb7523c233e4ac687c318b5115e25c85e30f1e18b42f1845708f216e44418def21d635f427586992266498439f877b23c221ecb2c8c9e8ef733ec11892728df72d646918cef0f9e220c8758def275a002cb2c8ce2897312e445d86fb16ea352c883877a8df712e445d898d0df62dcc4f09641163d27861e595412be62cea37dc98d0e821d944f086fb155207dc4f446fbabe61bea4f4d29f18b126364c68b4b0792538446789c38faa209c6f0498d8e825f2467b89e12c8230aa45dcb591a4634849628cbb117657cc67148bb9176590461c492f8fe2417225cc4b9155124b6b2c8ba4897324bc25c892d16ee35342bf81f72be6331a4c5d7d7045524b68f0878f03ee0f644968b7518b615fc0bd95f319a60544854972d05c21f1c0d190e504ca58e4958492da3c21e3c496898b03ce07dc58f96150d621b0caf98c5302e21c5460e924509be53a40a88c430a023caa4c5d1e10f1e07dc496898d131524b68f0878f141a079c8f085f503ee585435887510d8657cc38a8a1f011a1a6417489c3125a2db459d964d09be53a49b88b6120e2023c3d149c385d2023434c857f06f65fdc66689c308d6137ca74964d2b6e330c4f48667011e4b324c5c75103ee2c7c4c595f302e21c5460e9245143e0544b268f1f07860ba44f64a0da3c21e3c3ce8751141a24b4af987151676287c9b8964d05d227b459583c305c23f3a506d75903be47843c7879d0ea215fc1bd97f72be61c5466689c3143e593417489e913db09941128d3e93d331ac1e182e10d363f2ca9487a309c6023c661492f897224bc55449e583be07ea497cd231c1657cc6fe44b9897224bc5a58ce319f233dc67d8aa903ee1cb434c837b0b8e37d4615817b2fee200c65683c513ca20d441b883921ca1f548758def23564ac40ed875f18f61a5407080b30e7e0b9c033877f0bea04c24f2c9ed13d259747018c7a925f2aa425c89e5125e35340fb8dd6925f24bc0ef81f71c1d24be4978b752b1a316a497d3ad118e23243ed883f141a24b44978b1f078e37fcb778e03165528363a181c10b8e5634b5091f7131626346068e03183927966918d211a4a2aa470081c115521d0c5078a0d1bfe5a84701800a897312e45a58cf719f62aa40fb8ce319f20dec4f689e918565fdc6568e0305d20dfc1e08c7b05c23eea25cc4b91a462dd46a5958d0ef7590462d44b989721dec6a6964118b91dee25c8aa903ce382c707877b0f3a13fc0fb8b1f13160dec70f8c0d1c060efc38a924520811dee0f3879d03ce13fc2e685c90e8607040fb8b1f13160decbac8c5309c6310c70f8c0d01a21dec1f78835106e20943ea90eb13ca45cc3af83930dea1a4417684b1243e1c9c2d6964c8ef7) (ReplayFast.packedGroup 6 0x240458c8aa50b9213fc2c0898d2eb224142718aa29633488c6be814516622c540de8ec4954b2d1458c972716692a8e58e8b3916920f1c907490587c60efc2e58581200e54e474f8565120a0efc56e8b45078e2c62480c457154a24045514add8cd2172c2c090070e0a40ec41c87790482092c54a965d0cde3d747bf8e871b064102480c37b09fe16044c697591202138c4bc4aa588ae488c2988d7d028a1bd46098e0b2e592a8e653958d182d25e6655958d183524061f183bf0b96160480395391d3e15940c68a3912022416203940892032a5481d90d10cd20f1c65348a18e0a263a057c0af114207ec4bc943b120224145518787227e172c2c085db0a2214147358ae914c22bdc1ed857f039a2ab40a8819118ba4a540d190c7152f0b94ab14979815e22840fd943b015e1e1c89f88a103f62a8c28285db0b02172c0e68df509b22b741bd857f08ae2a945b7874112f22ddc37a94d122be113c664952718fe0b9454b4cc9867e548263fd5292a4e2e9636a904a96df49ec34c8de120a20ee454e4add94b6297442b8a62954b2a9c5528857155d2a8e3c38581215650645518a6115d22bdc56b837b14a12a8e3c390ab0b02506452c878715452b462e58581106a20e48ac870515b24bbc5684aa38b02506404683d7090e39aa52ccaa314a6298c52c83771ea12a8e1bd8457154e2abc5518a518972263a450c787227e172c2c081f7131a5e9c27c812f024a57cc3c385cb15ba373c45081070786068c75788efa56e4a22083c5cb0b02176c288826519062bcc0838f290c3a1d4c6c248a1a27e136445088ef0f2a2d0493d975316e22d94a9884b9118523be71d8b229143115c89f84d904da396c66593b311dd09b66118c1910ae306a057c0af03f624b405781fb0b96176c288826d0de707343a8919f01565852136c1fb07be1d440e693990b9616042ed8ba4815f02bc13644c18faa43aca97875f0dea52dc91544b98b9616042718704815f12e41ec84870ea20bec39686f30b723964707808d015e1c3c0e8919c89730f64243875105f61cb4379879d1d765932243d7d307625af2136c26d097206f424384c116d22cfc1bb88bb0346171cb0a86b107b2172c2c093f907e216e41328b6f18fe2d8cb6088a103b2051450d840f060e08ac17848a189be1f4c42f8ec88983585435d85b906f647842fa8487037a172c2c093f907e21d442ed851114a2333c6648ebf09be11ac2e388bb028a361445084c103464f74ae14a5182f647842fa85cb0b024fe41f8815114a21f1c3e490e50faa4ac40708d3523222284047959c890f06f476085c92c2a1ac41ec85b91d562cdc59c869909be11ac7378487164a21841328ec9ac724efa755c5cb0b024fe41f88ec5028a286c1838eaa9d8b1c041bb85c903b211143ee8837115a2324b154ec1837a05ec6bb81451d7f172c50d83070b024fe41f88eab85e23964115919127f6103c56e892b85d2094225cc5810b964fe41f896150972228449586bb05d23aac1288a95266a591418382f09d57172c2c093fb2aea5cd41784ea989fe05ecb9687c70f9243943ea92b101c234d62bf837b243a075416f9238914300442e585812322363c87883052d6912e63a880f522be20b46a08ea884db07dc45084b9164230840a891e10bea5854358837b189e171c3a885cb0b02176c28885b918ae137c2358c7f098209b462344c181c202ac260921a98ff137c2e5858118fe4c6a25cc1f70b0247842fa8d3516262c6c1bb87012a62230c43b87370cce434c04790f709722c7269ad6150d620dec2bf845718321a642c085b91836137c23594e92b6e305c333808f097122862e5858127f20fc47558b2118420544b0a86b106f61d4407a8c570b0213fc2e5872b1a8224ac35d8ea90a5e228469a9645011e0bc4b648ca29143424c623866909c610849bc903b10c622841e180d12169115e1bd870108ae05442cc84451aee22b49714eab8e5a160427f85cb27f20fc43a880f50e5635044958eab0dea3aa40a28445115a1f249f087370cce434c69a808f19450cd6387840d29a102be2e585110bb616cc05783b707660cce199833522bd3aee387963a9d671bd46fe4ead8d32137ca9243b1867e3ab2178c75107ba35ac17883b09d2b1de4337416b82d626f271ac5cb0b0214442ed963b27d638d25d2d19f020203f4a1d808d07c2064439687512c2a1cacb5a96d1174a3a541678305060e2db4579816c9a23062439683e31a221dfa756c34122bd3aae1b982e91c713aa639685cb0b02176c50d8e950dde396271cce3926753a562889223137a10acacd492b8e5a58ec50f8e0e8ee3427449546078326063439282e907c6144474a8e0301da11c416d82d309621dc43034e9f87c61cb41b8968527d61bbc8b191649d2b47f44de90f089af1cb426b4e6ba33e040407e81cd07c206442e585110bb60bec8ce870d0e1e28ca3cac5c9037a0f2c73587410dea457c0a287949d230bb438e836c9d031f5487581d92d961d6a737c5c9017257f4b3a4e5b8b925ea4b658e6a84db0f5417495c1011e594c1364e57ad5a5f0caee40f589fe172c288846d1b9603d40e787251c9f5a341154e4587c23912725c3e1205d39160c28161035e56a2721d0e519f6150c85b4e4198b202348cf81cd0b0a37fca8189bd1aa52bce9ee93fb056d17fe23585fe8f03))) (q (ReplayFast.packedGroup 6 0x1714afe498387b25ef24bec5c9235925ee04d942c8a8b0f342a2497982aa4802482d5f3155921762e596df07aa608c2ed882b10ba1ca4acc822a91771bbc415485d8b9652b48af882b081a32243778cc68a830f542a0434da4460d3429844879d7607342e585db0a220bec0c883d7090e28cc3a992d08f2b59f45be473996a20f1c591471d8b9616042ed851127d628e450f963b039e063451945418b96176ca56915f0a821044416958903a3074423891b68c0f172c51c81cf031a38d22a0c5cb0b02457c50d89bd0e521bbcb1b44b9831242321a7cd79115902be2a0834f0f0e02bc0fa81f9031244fc26c85cb0b022bdc1c184b90a6a05a4a6e8b610dea1c3ca568ad708320ff44699419131e2ba225cca8d07962ab425c8377202515061a78787227e136405781f503f2172c2c081890a8214d40b483810dea52b40dc83fd08a241aca0c86070f2a2b6446988c301be1d6c55f869b2cb22a72303ca8f15062a1c469898e8a830d3c3c380af03ea07e40c485cb0a8206f43ca8aaf1d8a05148af882b07061ca4377836c8a83172453e8a8f06ee1c0493a87ed0af622f4541915925664bbc54344b9957a2a3455683c706ee5874b0386072d9a20e437a85c70a9621dca688ae1237e101c56b443f8cd215ec21f434fa9e602ba136c7792b5d02be1a78787227e02bc13684b916fa2d3c1e4967f2c060b8459f8a61034604acaee44b9a27e172425c81c10e865dfc8ac94e10a822dac53181f709f22c8c7218b708a8316044c68a6289732d443ca8c4314a909b61a78787015e09b425c837b2f921ff4260cc6303ee2bda25cc5cb1a022af40fb97a7185e2cb4676426d8972115c2bf837b227e13642e5858104da5f24ac6978124f620dc45693ad07d6231c46183c50fb61c14943814522be1bd439c871d098207dc0c892df155d13063018c4884db12e422b837b04da07dc55a8a9f157e13046f08721115a2a4caed951e84db12e422b913f09b2172c2c081fb0c0613e4095812f04da2614af2426d84da1e5465944b9a27e13642c0898d215650640fd819106f62b4452c83eb078a12e4be4978115b222b4b7e92de89732afc5598a51156d0d3e1a780af097215040fb8a5b14c229542e38699275a231c3ed885d250e051426b94ad14ba0ff4aeb4541815e12e41a781fb0a822da4590893712762d3c2e381bd078e181c59f85cb0b023a7c414ce0302ee330c0d14607ac3a581c41b86f50faa5b9c8af4541815e12e41a786072f0220dcbbf854110520dcc1f197d321ca07040fd85cb0b023a7c0bb90b71636244434c8e6f1c062c42414c1fb07d6387c1e38b11121e24447014541803620940e085c90e5a15041f58a9906e60bb4372c3e306cd15063a183c5078e1e1458d86b10d862a8c26f85408c0f07ec0578b47162a1a640de8e6f164e181c48c891b1c05181e5a384c1115a20dc34c83bf16620ddc3808ec511321cdc0a286d922be561ca9344b9815e0d3c25c860689831a642e484c08c0f0dec05781fb0c0e1b9441481c12b1a313c45d81a32b1a26444ca8e0290530dec4fa8cf113e630bc0de88bb1c06068a372c57f0b961604372958d189e30842e38aa524111b966588cf12c4630ba303c1fb06f602bc30388291c3e5e0441b83eb078a56341bd837f120a5f4c308862307f6023450686e4920b0dfcbe98e0307821aac605869920152406b5993a290531cb41bd85cb0b020f8c48081bd02f635dc0a2915f190a1bd4386955110522414492c69b27065972482d4ad07ee2414b6185cb0b02395c1bf8c771d5a31e2482c9dd1c0631d2414d15f0dea52b41fb8581085a19a4ace8737002a22b4414964c920330a44be8de11209181e22b837b0b961604303958d18324eb446189871d3e199c86885652769181e1df801b08ae32a46098699037a05ec6bb81452bce457c361958712f2137ca93434f815e0d3c25cc5cb0b02064474f434f815e07ec3ce84b9069e24dc5908b4f1202181c59f4901878e0ddcb0e96072d9a20e437a854b10ee14c48df8b62869f07ec3ce80af120224944bd830d06f611e428c958d188e488c2038531069e27141a68f55200a18f4202803d27bd25ee2bf837b19da30bc91184070a6206f40a289c522c6497c851492586f619a44c3883906f659740d189252b1a2644701492593e6380a480c4ff0b96160448089252b1a311c203808f08be159474f4925996233b46178151011e3aa2480c3bf06f613fc2168add09c65d646678cf52d4a315a25cc1fb0f3a02bc4808983097207ec4bd8d7d124a181a4bdc9190c0d12e60fd975907c612e41b997d30c0f13fc2c0898d0b96176c30344b983f625ec25c9781078e375a25ccb49123212e441c965d13c7380c593497b962a2c7425c897a930f21dc9bc96cb0e6d260e0fd83e31632261c4c19223080e14c44e29590930f5d6427f8581131a172c2ed84e3130e56344f18606930f5d6427f8581131a172c2ed89870c0d2c661bd81fb09fe2c644c19223080e14c44e2834d200d260e27f8581131a172c2ed89832b1a2774303498386f6309c4c18e1f1c06302258cc3e306f616040fd84ff131a172c2ed87050fc620e41f7965d05be25ec48292b101c2358c303c6072d0925ee46187d72ef124164bd8e031809240648085cb0b0224141bb8b1316625dfc1e390e526222a960bb8e9e920b) (q (ReplayFast.packedGroup 6 0xf840c2809d039a3164bef808d0706021c1b397d3035a0c146ff8397009a28f412982e50cce31b40418c9c82bf057c17e806a833b05640ce94f304e6241c0c283e103e60e04be989091209241e04e81f3155e0e0c1bb8828920b059496f83670aaa0bf45b08903ae761eea0b2c38107c206140b2815f195a4c243dd8563035a019247fc1cd072d20a61e18789202106760ac8829013a37941f088ff033a226c44187d5030a4b7c39789030c2226b4aef80af0cdd240e0c283e125be15545b0838106ce0bf4be985bd114a32040d1968b24fa354c7598c9e91ff02743c4819d07c20efc1c1901116ce0ddc7e882e518e10676bef80e129e631640f9889b110a21dc440885f0aee2a7457b890715d659645578ccd238a2aa42a38e411cfa0672043c3e107065f4c40a855518b202340e681852a0606e40438d52905320a40ac48a587020f840c28de2905307cc04e94f315e91fce510809f26ae09323cdc0db0b9e50323ccd32705791e562e785348e73088451246e1835e5d1a113c5c923d1056604e81ff02b2089c04e80f705e20ba461583e12b824ae416d45678e822b4a144c0b90d3a0a22290c6bb039609c4ae04227813a07fc11387210a4216f492a8765013a05640c88c2b07c24a7c17380f70b5e072c0e48d6312364f54ae082db2bba36bc1348b310d8a0ddc8cd92b51689148604e81ff02b202744998931044e4a7c5a6960323ba2cf41b983e101ee37a2178c09d2431089e04e81ff013a1f0c178809d044e2c8c5a88b7b113630ac2d183e10b7a220c3ea9189028a43ac442819116fa4eb48b99671033a1bd40e292230ace2d9464784c186e64b4a178c2f1013a08ca178c22702b24a7c5914227813a23620acc09d040902d627186690dc102be04895dc813b02bc05a85d70e42089c0de8135079605640fc81c50a1a170cbb98939126a0bc404e8b4e85e30bc405a8227026a05640fc83cb015e0714bb9873882b302d411383cb026a06f439085d7146614342e188ff1206130455e809d8e8e151494e980b114a1e643ea882702fe060404e918926ce0e440ac82771925130617880b5044e04d44824227898207e41138a8d03ea130611380b505e213045908c212f9257cc61744c183ee089c260837b14c1130611380b509821d943ca97c915791306af9822705e22ab2113c22703f2089c05a81f5098214848ed83c914fd14860578aa8898302d411381f50e82172439082f1015e27ac2b886ff06ae28d40a295f3173243421abc5710dfe1482113c0b505e202bc0e2980523b60f241ab81f7044d0d5e58995f31629089e05a80af038a476c1e49805044e57cc52a4227816a02bc0e286ff211222f48ac980523b60f241788b3128764bbc59c40b5816a089ca79890e844f0d5c05a8a330b860bc411381bd0f3613040de8b4f16fa24dc49d8b3f078e20a4b42479b94c21e6c55e422786ae02d451982f1044e1fcc5908c21185e0decbfa81772d091fce0fb8227016a0bc45568a7515190d5e1ab81f9016a0d5c48782f10fe62ab2487c1f915ed0d5e1ab81bd1466170c26080b505e21ce6af98b3e8983054c8c2857102a6589a1abc227016a0bc41ab81f72be630821abcaad125a2a32113c4c1016b02d4a798a33044e243c05a81f90ae206f437f8e63028a170c17880af155e2afc1c083c72a7a10bc17082ed153a2e641ab40b5921e089c51998050dfe170c17880af13ca1ce439683e3122202d448d891916620b844f140b5837a1bfc1e39671085e1d1445e82ed06e6439405a836a92232794a9e891b12322cc41748e0307822c9c7e7869b24963f2a39cca33044e243c4f28571037a1bfc731814503be60142e182f1015e2d045a887392a7a10bc3a282e105da0dcc59796ad06af577c11092a106ad243e178890f03f253ccaf98aae921f089c51998050dfe0bc44f2890f2be616e404683dd0ea20bc40578715122a2ce450f964d05d224441708b25044a594c08581110f46320a488c2e91f9e3f741e184df04ca089469f8b36921f6014b78432590ee52ba113c32529e60c94519980505e20f8c52781f71626244448795f3162a07043a19671117a2094b42837f05d206341b382ed0726096416980ed27ae4f5411395e4949f294c53a8a4e864b28ccc02832503ea07e454743259466298c0fb832494b753cc4f24a59ac660fba194c32911f529462fa845e94734cd427d9337194527b638a83bf20ad21b683692a120ed0c96591980518c50bc605782f121420712178c0af038a15c418682f103ea07e44f642f1861a02bc38a81c5244a21b4461837725aa152c04186670e0e056c2e181711e3e0f0c178832505d63c3c348875b1cea2c82192c57113d90bc618680af0e2a0714383815b02e23ce43c38f1f077e0ddc2b885c3064a0bb40e682f0946702bc0e246e18d6e1b8444e885f22b23282511d4e1079253d24f9c0fb04ca0f54ae049dd994e477466249bd878e288a4bec04b2a6d10a6267842891ab09f49f148cb8c6248d244fc11b2785127e3a8849e8fcb00bc6ca456187c21582357c6410d5d150e19c957488fb00c483143bb8c66417a0f2c585113d057602583ba826b1d042e483cb2386233c875875f12fa17640de8721213e150c3cc847d119623543f281e50faa07640198285012e5f9c09a954123b605724cac5cf2f9926461f18e1a930f) (ReplayFast.packedGroup 6 0x20c53a809d001a065490c809d006600341bd837f072d020e019800d06f6056444d888d107e020c0be817902b2020c09a817d801a065404e87c281070564006837b02fa020c8b6818129f2308a0c0c15902fa020c09ac00d100e04d2041c89b111a20fc006837b01065974019800d18ca5f24638417d82b2226c446883f006600341bd8387030204d40bcd65d180504d600681591136223441f8883103a1f542de803306f64da422b8151026a555c44c817902fa27440ea81bf0df200ac0d182810646083417c881b13261e7a0c0c00d032a0bc20bbc5e11ab504d644d88830faa16f48d9800c806700340ca809d03fe003409a889b111a20fc0c0809d032a1f0c90c837b07de0b7c1f08177185622148d5857f040a07a46b1818b2f92292c019418b87c227d4019c0332bb9060604e800d032a07fc09a8191013a00340ca87c3185648640c0889b06f645b41e2888d107e0fbc16f8885235615fc10280f71ac65774aef96ad2b6200ca0c0c5bd001a226c44187d5037607640a285af0b460dec8b683c5032a60140e29571013a1694b8e820503d227746039501081e0234233417f80361dfa0bbc00d032a0274041921919b65f246584135826a0274006819502cb1f0c0ff413582b20c3404e800d026a3544be487df19f904d60068195013a04d4be4958d148e29246308c2b07c2021c0b28af4826b5964006837b032a02744f789f119fe1c8409a8741225230b455d83c51856021c0b2d5dd03964f520acc09d0f1e00340ca8159003608c40ff4159813a00340ac97c919b2115c6a84159813a00340ca815919fa3544883921918bd05660068195013a115c6578cd9026a486460f40b783220f943968328810f062c0e4917c8107226c44187d50b7a00341bd8195013a4da4910815102ee14f2019c06700f206940bb8e3e801b059400680871136223441f88830faa220441290e50b7a056404181bd0a6a02dc93183c726ce462485b976d07da00cc04b814502fe060412984412e7a0bb41c7838b0e96082c13b826113565f1a05bc159010e020c0de889b1102439412a83cb03c605dc0068253011621041748721110a21dc2bb80b70cce1cd40e2809d0f1a57949a681450a361104522973d066240e212ac535010e226c0418255001a223441f8159190206249a68abf028a110496f83c52ddd020e0068159070a0954043889b111a20fc2de8083013a14d429f9255180a094c04582e92bca1e34b7782e1078a3f4419883668a7f14d412a800d010e226c446883f11061f5444088250b7a020c0ac8c3118224d9c8c48189028a2a3c22092df2e7a0f1417683ed04ee0e2a29ac00d0106056404e97f12bb910be37a86ff0a6a071203bcd4100ed0036043889b110a214444187d5110243942de857702b210bc29f86e124c60f1c9b39189216e5db447c8033028a05fc0c082df29e6025c4e989cf155e003443f8b99016e1efc3d58cc50cce039c8b0926c8dc314fc2178255010e226c4408159136626bca798cb30796548cba481bd1136220487281e3030205fc44187d50b7a4d340ed8033012e5f8229fc42f04aa021c44d888122b2020c0ac8c1329c253cc611442f810e48841e2889b11064304912825502b2020c04e81c503120e0c1b3819d027a56a212ac08302b202741ea8383102a5f4c397820105d2022c6ec90db296a02320cec58519f104de9f98772816f022cb064087813a021c3b28253085e0ba405b878d2da902de04e819d04aa021c09b80b702b2094c045818910821d9463e8c9d0ed252ec2e184410fa65b9a217c15904a6022c05b82e92bca0cc41a484412e7909560ac80b71bb6094e041809d04010676af980b7810e04dc0ac8135013a335c1bb83cb026a06f404e8a411486335c85096cd181e1d146a5853f028a1bd42c280b72332350a09bc09d01060674616808707925384467882721d61f5409b8c5e833b57cc04e8083183e0ddc04387210eca056462f87890b9249d4380857b1d2631141e283c907060d9c6168829204e0c1c17290950e250596a798158829b3ee418a8f4c810f056404e816502b253cc04e8083033a021c10081590702062412982df2be6022c12a95b519fe1b843338d4d0dfe0534748842e84a702740ce80872be656d41298cfe8dc30f1c0ac8519108205dc85b89c30fc1094e1f68835106e20943ea90eb026f59c409b419d813a20f40418159013a31846a88cd915ea06f4a5e8d4d0b0a33bc7624165a9e63542043c09d01060564a798c60810705640ce808302ca021c2de925503e6239c0af4165810e16f492a857703e62a7c55e837724e9021e44d888122b2021caf98c5903e6094c1bb8aa725de2ab2043d65918b202341ed97df03e6226c4428877110643ac2bb82e502ca0dcc1bb97d3155a021cb9c8dff23290596390873b0cce1b840434083833a056404e81f3010623f40afc18507c24b7c2aa8b6107025f4c0af8164872f1e247f7408383e6027404183771555020e041827304a71d9404e83831051020e1f08185013a020c1c0815f2fa64b7c129855513522d840b2c1651205094e1f083812fa6577c05795b11149020e1f0809d01060dcc1bb97d306ce0bb41298caf03821d1c5114253813a2724bef808719ae05146ff85c906ae3342041c721013a47740418caf25aa33dc7228b9919d615ec93a8cfc8107)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a456f479f8a0e410c5738ade8b332eec3cf8b0088632f245de97cb0b3210c23efcaf917062e4c3ef83c90e8e0dec56347df8cd22e1a3cfd56517ad1dae10d8f648d1709ec7724457aa5a2eec1e68bd682ff05fc22b8b8f03f2299222bc17f08ae1694345896f17fa2f145e9896d078e55041008e031769171e2e38d268d1705fc22b8bfd17d21a2c5e24769a62640e401b84850c1e414222bd4f308ad1d5e37f8bd088af07e453d8a7114f2115c53545a58d56169482845458a16410a1c8c6ab0df241420bfc54503f60e4449f8b891722250434c90510d561cb41f18e0302fd15162a281fb072207fc71686e10eae2bfc58681c7275a171483488bd160e22a4945475782f656341bd8bc71296253434c85c520a2571c1e287810c8e192482b94d10dfe2f0a37dd3ad26b64602370cbbf2b1a2c122a2cb8503f62f4c7168bcd17aa2eec2e281c7275a41a445e8bcf251613e4234913f24621512282d0dd0a0a410a1c8c6e1072207ea2a2cbcd17aa2f445e5869907fe4144b08903887231da41c8952d17260f245c143918ed20e445c98b8917222e0c9d68741134e22f44648b8b22b220fc27c876b07da1b44821439187222fb46008bc90eae2c3a1c8c769205e1e7c82886ab05ce3f443ef881b07222f1c5de89a709d21bec5e04391838e52ec3a38545117a209c9d68391161a2f8412c96a509d22edc821812518d5206e30185010b3e410c91884df0da22fcc5e08ddd160d1f7e5df8b0517d62ae4a5d96a50ffa0bb445e8baf06e655ac3ad479f8d221be41738fd10dae1b2c8219055024a389a3b4cb85179a2f545dd845717ad1d5e9d6935b29191d2e2e2975a8e8b30d434c8c3c8e770f345a14729a4f61ca461483c918691ca61e583cd19bd1bee27c90428df31be40d1869d17d51be634d93288dc32ff45f48bc5171e1a2e22b8bfe8b4b16946fd8d428c4b2ff434c8be88c1f1aac303c273284e192c7d694390132415405d911f28d5171e34c8d128b4b1a6c34c8c968a830d2c1a497028a7f183c30e86a68a7b1a2c3ab40eb8e421d040754535801a171c2e48d1488af37e49d6420b8dfe2d620f1cce30dfe339a0bcc16d2e6a5652083c20b0f0e06fc0bc8195020e003465e84570a6a05c40f18cba8a6b09cc477853488af0034550420b820e05e40ca81bf0f0e05447908457001a082c693445782e209cc47784570a6b16042e5913f131a0494097817c88af09cc0b888ef1eca44fc26c85810022003496c8ee5072e0a1c5668acb2156506482885c925da2b0456284992f421adc21087a48717041465c4329ad66355a0dfd15d020d06066a08e3882fb09cc1c54179830205e4083800d16b605f468981bf03e630ec0de800d14262844b3a87d329763764672417d8302003465e81791a4e115c61d81bd02fa06040068b5b142206fcbd28d090b9e115c61d81bd02f2003469383291979115e0c0800d16b607cc0dfc181001a2b220c0c179020e06040df44419ec20c3c7fa42f9827a502a0c0c44103f209cc1e1818101b60e5c3c38ee4830309cc1e1800d0f0e208422085cd037a00341ab8acb05f206045584441837a00344918b33123e2d7439087010b921d0474d90891686231c3ed8871244a2d640ec96a1028a15045aa42818d361a7468a41bf850206fa1cbc00d01722b0a1c5ceaf272a0c8eb599110850300340fa81f9150106fe0068b17001a07dc52b4179864600346944107820e04d6006800a820f05e414081bf026a00340838cbf0716496c0e2438b820e05440bd8195037a003450b8a1506f2559439093f723de339c3e486f50faa181c0ec85c71a29041e0bd8195037a077c00697f723be573465d85cb0b0207ec1738787227e180c4c684f9024a373c08341bf837e0a02198c5851176465a140c33102f2003409a800a82fb0a046904135801a32f4693800d1a521d0409a87010e420f140be95b4866305e40068331166600341abc1f915410cc6006800b06461e1c198835706d707e45654357801a0d5c1b5951913d90dae00681f905f22ac21abc5c906d607140ad835686d706f400685cb03f20606194818115810cc60ef800d16ba17243a081350e021d741e283cd117a2d0c8ac92ef25862d5c3588cd3216106062e58181035e20ac312885c865306042bd837324e906062e481350e020f148448181118e05148b74323801a2d7c00681f915990be6a5d977e85e31adc37d42818e1647ac5774255845602aa129d76919c1078e0a98f2083ab137c42b417982f200340f181d51a4e32f4105d2c51a51078e0068c15187a4b1461f41d5801a07540fb8aa083ab06fc00692c5039307dc56541bf801a3304695818b8e02054422288ad0f924b920bcc00d02f2002a0c0c585031220ac8cb87290dde0daa0bcc179001a2d6c0068c3b03e62b220bcc179001a060458b800d182a30f46128227118e21c49128c390b961f6c943814522be286c39486ef2e790606006818103ea2d720c0c1f507c200345a1800d1666089c4638871244a2d642e587db250e05148af8a1b0e521bbc263417987aa00340bc8c15187a30fc3a087210e0205f684488bd22b21d9c3588a9682f300340fa943b16ba2ccc5af8b570e02422445e915925dd056636284c905a504d6380809d8b92474a019c69916a90036019809d001a020e0ca88d880670274006819503fe) (q (ReplayFast.packedGroup 6 0x215a242cee5005641447e882851eca2b9423fc7ef0f72438408c8efc88fb22ec82140d7812a3b948288fd1050a22ec5388a67208612144839039089e2e9204ad051012a035c093811f208611f411e89ea88fb3d9423f827d1f5a0b0c364905481af0254828817f01b60a3c44c80db05423d941478fad04e6178c747847f208625dc3f4911313c6036c13982a11eca25dc3f4911321d20a3c7d6889f20aa5eb47c24095812a27d40bf40959fa24144747847d284a01247d68095024a284a04ac17f0bc6035c04a809f1dfa015482d8a71100a1f0407384b709ba141c821447d9d1e3f448288f65005e0a0c4bb87ef10921ebc23e812513de10b41dad43d076911f674790511fa23d9414189770fde1ebc424802f02fe178c06d82b50146035c025903908fa410c36590552786142c77e842d2879290682187978d9a415233dc27307fe10b4a14903909d61ffa244cf651fa21aac2f1812109b21a440598273053a3eb43cb90552786142c77e842d08a2026c81c9387210a1ffc3f485b7267e444c441826110b219ec2444797aff21e5a51ec6d120a928ce7b28e8f005e5e84a1e87a921d226b2354cf651fa218fc0ae86a9260e40e434190550c7a3eb46df9495289128a601787ef0f5e50f43678efd27864152512cf650c7e289441bc273106d28960ae90390c7a178c285842d005e511c3f487ef21d21ebca1e8efd27864154a3a8f849447116c09649f5a0a23f442f189f514271b5c82149f59fa241444fa845b174927d6090850a93e31b4c82149ef9fa24144821847d207246f44f6c6d92095278ea398efc88ff3d9423f90391d1e00bc4bb87ef0f5e278c32189eb8da6412a4f1ce8f25fa10b448c447f9eca3a3c21a847f0ffd272601589c893bb00ac87095eb287927467728e8f0c9210b44e889d39eca09eca588fac93a33b942d2802b017624cc3db49cf9d1e00ac2168f65050e25dc3f789c98f7226ce3d780bb000e01ba49ac89f126925be4d9896e93871b3c82a49b3806e26be87087b7226226b694d8f84935750fc7d649a98c6a05fc2f189390d8e025c82a889f1df922a682a88a91f59264e1dd87ef0f7243844b7c6cf1dfa415408a93c2929b19e4a27821a9277227c77e8f85112e1fa410d4939806e44042004937a09624d6363905492671eb448cc06f00ae3e12488cee5006e3d94a0e821b293a1fbc003947c921f169405d89098f6e31a4a2349058902512a473c43308011da6a3590548b3f3b9401b817f0bc63d94a0e821b0fde1ee48708efd0b3e50dc821459f8b3e03120eecee500563d94a0e863d03ba0312356d043005605fc2f18285090a03143d987bd0d96415428184b709923bf402a809701cd0ffe27583fe8c1f10cc307463185923bf2096c12d0a15183e24086312895169604c8097120914162f1850b2086120c1ffc4ed159d0e4632492fc84d710e421a904b237a40e20bfc39107fe09ac0929043011e3a3c135842d0a0a3f441c883ff02fe0e1c36b86d90da2414482590550c7e4c1c139829d055e3eb47b2802f12320ed60858efc84d709ac1c88be907fe2f7c274812520850e461ff83b5011e0e421dacee504d62fa41ff83910b3e410c0968fd1076a2e8c6e1941d050a4144341864b0d59167e241848120a2326481c439184d63b940bf85a5121e3a3a135c3ff04d60e44047826b07fe167c08e8ee48b3f09ac1dac5051fa205fc484876884d714141ff817f070e3a3c2cf842d2f4e14042d085a30b9607e41c8827304d6042c0668efd04ca3eb41da937724ce200479087ad005a50f2135d0431d1e3f440bf8ee500561b5c828879f0c1e09ac159479f8d4a5f3c595459f8b3e1e7c77248378d521a0c6df479f87fe14147e881250ed3410c36c86d10dae412c82a971320a1167e48883908a0b0e4417583ff94ee0e44538827307fe05fc1c3859f0f3e239c7d687691dca3fc41578efd1eca4ddc4008c690a0a114447e476991ce0ffc0bf8a71106e02cc1598909227e1da23cfca7104e620dc0bf83870f3e410c1328fad12123b947f8803f055e3bf49938f6526ee40e4498d15b0435242613280b312120acc01b94432071246e12187978d9e412a1ffc8371fa20ffc06d8ee514ce370ca0e8285284e41421ffce8f12223b941ff842d04e620dc7e8817f070e29c41328fad0b3e0abc7b2802f12323bf49ff9039043652743f4800722261e5a48cd43d29424dda2cfd0510d3229e2282c587208617dc26f859f27ce29cc211938a87ff09cc0bf83870a0a12dc5388a6f04ca3eb448c8efd013e4ffc06b9039008e0ffc5148aa8923301549bb809b2f612446747817f121f00ac484c273070e09947d6809904ba447c05d49078166414415e848510ad24166298efc9207120c242904308a240e247ec21b207123e61b0856891cf09940bf48bb890629c2454c2cf1df922668288fad0cee09cc124823b20960aec7c28ff10cae2a4477e4857a23a40e23f6cefd112e3e12261c5733005070e0e187ed241a5dd206cc27301b105fe0bf84c303ee22641f0902f10ae29b244cc4d704620e4428285a10036161ca8d85f690bb5c3c5eb485794f60f24535483785ca0e42414d7a120951e7e2748a6e898705fc5e284c303e62f4c585879f2f922ffa3cfcd7f0ac1130e5e2817f0f3e2f4c10284c317fe0f2472548219a5e34cc2748d389037) (ReplayFast.packedGroup 6 0x3b94142802b012a11e406287b30f6e44c488995431f5a1b2c82a80d7859e035a0eed05101b63f440ee82732d62284c0518e8f012a11e424d90390d9641543448271059a3e1490a904b0c8a09049539338888f1b1c82541dda0a23f44509905101b63a3c7e881dd174a3f4482886cb20aa09047c28057088e3eb420182d11dfa1d2482d440388063f42223c2cd08072d9c00541dd9fa22e9406d82951f5a19dc04a80d11fa23a3c3659055093640e401880db1d1e3f4412082211f0a4044534805703ba0b4477e9453112e0dd488b41dd9fa22d9c536417f8cb6436206dce8f1fa2025423c8f65005e036c0bf8ee5283a077481c80c509321edc3d9904318d244c488994470bf217ec368905513560b3c77e94651f0905fe7b2802f08f212842539043207218f421a840110661ec448c40db81b6414206bcefd00aa035a06dcf651fa20a0c747802f0f221fa4874949f1f09035e1178f84812b035c06d823b01b6025406b84031dca16947b28447208611f423f845b209605fc13d8fad05823bf430790390c924c1c82a90cb097604a4539417f88fe111c821817f09d62e7222dc447208611f42168f6501b6025406b84031dca169431f9429296240e47d6827b08b511fe223904308fa10b47b2809501ae036c2018ee5006a169413980bb0f6e31a422d90392852412c319944488b718f42408938888f3d9404a86ab01ae05fc2f180db012a04b4228903908063b942d2827305223eb449d894d20a9100e1548d3081b73f44223904b01b61b6482140db888e412c20180950c963f4424180d70806510c81c809501b63b94223904b1fa205fc2f1827312dd036e157812101b5111e201824301ad100e7e880d70806410c2238ee5283a116c81c942913d9116e7b2803509020314229c7b718d21daa223cfd10806410c4f680d70806410c7b2817f023a19ec06d44039eca3f4406b809502fe178c2448ee5283a00d4201845b1326412a201c17f01ae02542448c990b3e40e2135c1b30409035e04a80d72b0209aa151c64b05464c1c82a823d024e412c163c6cd208509ae06b8e8f012a05fc7b28403208609ac77285a5088e412c163842d13a240e431e8904888f3a3c201904304d63b9406b80950b4a3d943078391207219244e942c78c7e52c41ff8f851f5a324482a82eb058d09ae201904301ae025415480db021a09ac223904b08c219249838796888f3bf4821809502fe0b1c82a90cb097613ac5f2426b84d6100e7478f65005e035c04a81271dca100c21689d1207218f4487827b13a63eb4323863f0582415c8258efd2f2a1eac3f588452f5e1c1c465440381ae05fc2f194c4872300bca3f87e4824f049c15480da81af3f44201904313da100c8218fd1012a0e4474780d7088e3b9401586070129100e74784471dca035c04a8453085a100ca138dc31091100e7478fd101ae111c772802b08a6100c825842d012a192c241802b012a05fc2f18273052e11fc4ee8fad0f663bf404c911327861da2201c42d09b23b9404a869102fe199c227942720723eb46e1809901761edc3d98847222650fca3585fb08064cfc242c88711461b6a229ce8f088e3b94015845301ad120e98389c288ff09cc14b80bb01323eb2229cee5012a05fc2f194270a063eb46e1809901761ecc889946b20aa13243f6444781ae561404a43b5973a13745cf4391858e28f206bcfd11d1e38bc7198f65072210b406b8ee5283a24444e490390fde0eeca229451209618ec229844720ae0ebc7908ff9063640441af88f881af3a3c06b839108fe10b47b284832096118402583b504e63c9c6df43b5805e0ed43f24483812a18fc41b842d1eca00bc1da9447042e18ec186958720ad0ed63f787af076911fe2168fd11eca00bc04a847f1dca50744889039089e412c1dd89330fde1edc4d9447f9eca00bc0878efd287a1ea43d590e90fd611fc4d6904a88ff3d940ae86a9207209cc10d43918722410c23ec17f08fa13b40bf426ba0863a3c0bf826b08fb13ac5ec439181ae3a3c7e88f65005e02540bf85e307223b94a0e847d209611fc1dd447d82fe178c04a80d7072250747728e8f1eca00bc7178e330c7e11fca22821b042e18ec81c90572c224a8c2918ff90c7e56bc1af824c87233a3c1c8810f1dfa11f4519904a88fb01541c890391eca1aa42818273053a12dc10d8fad0fd2026ca4d40d79d1e3f447b2817f0bc6035ca0e8a71090610b4488903908fa13ac821447d885a113c23e448382fe29c42f18a6f09ce151206bce8f012a05fc06d827301ae10b4241904309d629c2241cf651fa2178c512847da09628a43f240d79d1e05fc42b904304d629ba04ac0d7090604a482880951dca141423e4483a0a2141482189eb09061ab42424483a0a2025477285052086120c0bf84ed17b1141606b8505113208ec7b2489982fe178c06b85051446412c04a8ee520a20a1c44c842d120611444d490389133178c096450581ae04bc04a8ee51d1e414444c842d0a0a3bf4538802b2f2a1eac3da869d21c1141682885052096035c0bf85e3126922660bf88578bc6142a282c5050d5b08f406b4505812a3b9406b905102fe12140978504890b025477289cf20a1035e8288fd11426035c242812b1d1d121626c80d7012a3b948288fd1050a1214356842d109304644ee8efc8d5b025477290510d5a))) (q (ReplayFast.packedGroup 6 0x3d9431b82491d1e09f4130447f847a3d941248e8f005e414431b8efd0ed63eb4161828f08fe41523b5c27d0ed51ec608e93c08f5b225c8764797880e438a3c8c0a3052a4d5a3b5c8970fd225da3b4cefd0992043c283847908025184421474984e6035217ac2f516651ab696e8e068d531aa481984391d091aa621984351d1119ee81e8f5d050e3b6a32acbcb179a2f444328bce8c63173c3bc460f89de19ba303d1d103e10ea637683a90a791206878836c818b025c24040c198e6154ca0c40038182000c062403b807635ba0f6c1ed040515167148e170a36364a223d1132f590e9e00180e683bb195432c8f8081af10dc3ff40c3885a106205ec42d086a46f481a40958186077406b823d209608ec747809508f2111c77285a500563e1402b83a70932410c21c80bd2bd601ba1d3c09508f2030c06b823b074e3a3a223c23b1d1e11e425383a7847a40e482597771f0a314442140d79eca077406b80c3012a11e43038e8f088e3eb42a28ee5006a09ec1d387b718d2421c3198249209515167c28f6505923bf4124904b0cae1514a1590e68c0f3d940ee809508f23e143039043088e3eb43078ee504f60e9c3db9131293d183e02b802f08f2129c81c863d086a100441987b100dd181e7b281dd012a11e424c84a120723b9431e84471f5a09ec48483a683bb025406180d720a2077482584531dca3e1432b8f8505923bf41618fad0bf719dc13f8a908b3f1edc898823488a7114c7b2859f04763a3a2cfcf8513e211e424d8497a42a40e2229cf850cae0b0c7d6827d0cee2a4431841dd8186035c0ee8f84888f030c16180d6858f10b43d6979283bb414411e8f6505863eb413e82c91dfa225c3f4897703b90986a2387e921d2527a06bc0c3012a11e482a80d7088e08ec747845320963e141638ee50b4a00ac1309474890300ac2404453818608f4223c0d720aa030c04a8f65088e114c825859f1dfa0b0424b459f9eca114c8258f8501ae4154061809508f251a43fa87b5108a151477285a5006a02f22a2c63308f212842539043207200f447344979f5a09ec77282c789420b1a229c4471eca035c82a80c3012a11e47c284531f5a09ec77284a1094e410c81c81dd0c7a00f402b84352f1e5172229c0d71eca114c317448380aa039a223cf650906412c24b84471f5914161d3939f2889111e06b90550cf2030c04a8479088e128452044979eca120c825863301ae4154061809505823bf47c294690fea1fac10d94452072129c77244839eca035c06180950906125a223cee50b4a111a24bcfad20aa09247478f85192251d477287f5094e1fac47e4483818609247b280c305823bf482a8e8f005e120c77290e10f6e44c4a348f848907030c06b82c11dfa015404a84a1094e410c81c84352939114e06b90550186025423c827305520a447728fad0b4a19e4223d3b7074d035e82a80c320a2035c22984471f5a09f47b2823d090512267839010890724dc8284447a0a2120c1218446890741447b282872f6a3b92229d05520a2030c229823d088d114e747905520a23d947c2844720aa414406b827d1f5a0a1c772802f0c6e09cc06184531dfa11fea4280a3048e404418d8f2105d24b62229c2c10185035e82a905101ae111a1d3c0352241035e061823d0186414406b81dd84923a3a06bcf650c6e4154c038f8481873f44061904313da077412180d683bb030c8218fd113da3d940ee8453074e100e1399018874f3f4404a81dd08a611e41d38fad08063b9401a80c50f6e1ecc6349113210e17eca7144038cb611e425390390ffe10b4ae443a788a6077406b809508f20e9c7728035018a1edc6349131059e3bf449e8f84874f38bc7198497095243cc14e83a70496100a229c0c3208628f47e840c383ba035c7e8809508f2126425090391dca00dc22980c31b66090c8258f8508fe41541678efd012e098494d4481a8d20986b0280bc8187077404a84a11dca126481c803708f212047d6809901861edc3d991312226098430087c51f09120606b845308fe4154121904b03ba02542508ee5093240e401b82cf135e3bf223fc45301ae246c7e8445383ba0254250849920725074229847f20aa077404a84a1283a3b9424c9039006e11e487080c31dfa026423e447f83ba0254250941d1dca126481c803708f21dac3f487ef21d21ee4061800728ba3e120eecfd120a207745d2447d859e3eb20eec0d7048641447e88a1320a23d940ee8ee5006a3f4414187910fd21fbc88987b92a86438436588a883bb025424d80dba0723d9401e90511fa20a0c7c287910fd243a488986cb20aa036c7d69491000e518a06dc2cf28ce3bf206bce8f012a3f4406d81dd01ae11f4821845b1dca00ac6d984791f0a015c3689055059e3bf404b80bd12d61eda23ec2730c96083c04a84790932128481c8ee51b6600c4341847d20aa0b3c77e8055012e02f43db87b3108e1ef4bbb904b0cb6039c25b82cd191911f634186cf2326412a06bc09503ba3a3c06b8ee5005611e406287b722621ecc889847d1f5a50fc30094711f0911f60ee831901b5035e74780d72086025422dc479094e40e421a80311f0a015c03787a90f5643a442284010bf243f206bc09508f2126425090391dca00c406287b70f6644c48898f8500ae51d482a80d71f5a50fc30090fc83bb3a3c7e8905103ba) (q (ReplayFast.packedGroup 6 0x2fac36e81a307722edc92c8bf90b02172cb0a86b107b2176c2fa81fb051a0a64ac382548533172c2c0800d17d62f84274870510c64c6c2dc8bf284ab00345db82eb07b258545f5925917f2172c2c085110ea225cc4b885db04ca5b0457982552b810a3628883b90ea24fac9f481cf1ad602ac146829902611b76006837b0ffa2f1c17083ef1076228cb30869d05c20034a8686dd2b7a137c3338be12a762fca3e2c3e125bd1ef65f191dd17791e860068a7b23ba29aa218c00d0fbe115c3fe84308e7b0034586873d0f421ef40fb8b908f7b00341bd87fd2be62f1a3d0c73d0f0e29d40fd473d801a1cf43b5c1f714f11cf61e183bf0f0e006c0068b0d06f625cc4b885cd172205ec0fd84ff01a217cc3b580f517e61e845f0866909c6108439e85970f5b0bacb9747a18a62101c230845f2532159418396b48ed70034586817b176e0dec2bf8bf902e21c54383980302aa1e9c795921d116e1b6439b4769abba0f02300c721020e2eac580860117991cee0b484b88b33051425c434986920cfc12644038e42100c3a0886b1d32054c5c2969b0b31100e5ea81072be6100a21ccb5f2be61cec21c46a98e821c84a9f91c48d170034584977d15fd18be0068af91aca2e32300c701147e17149be45f98b8a079a2d2c00d14ca29a41e595408a0714442ed915f22ca103c91195890ea608ac9d544b784e600345868b0f15f20f2caa08afd2cc6579224bc3c308ff57cc1e0447d86f600346008b9102f657ba22dca6d0236295a21ccb5f16ba476c5ac43a7874e3982201cc3d240a339a200c00d13ca2be21d3cd5d1ce10aa60e28bd0854717049ae4127801a29ec53c8127149908d62bf837b02f61f2a086c00d0219049e6b28aa882371bfc3b1410d94f629e48b48a6481d3170437f85712425039e2e0857101d5036e2758ac2812b039c7c280db2086046c82a80951eca08f4366904a812b3a3c07380e905823e1408d905528ea1fec3d780db2086015c7d68095001a00bc086847f00dd046e07482c901cd043604a800d05d60434345800a81b73a3c02b80e701b603a41608fad012a049c08d8ee50b4a08d482582c920aa0e8c93797a109320e5a11ac095001a2b242de80db024e3b9416f8e8f0d22199c11e8c871eca2b0413d844f293a40e2074cf851d1e3bf402a80e701d2412c11a905528d21fb43fd90430f5e1f0421c84bb074e01ba11acefd01ce3a3c11a90430f4210e432b805501b6439c1d187bd0ff63b9415187af1eca00bc03742359dfa08d407340e99d1e3bf402a80e7047a3d94017845b20860aa482a84bb28d21fec3d787c100da020c07442a99dfa039c3d0845b20863a3c073823d1eca00bc06d863f00aa02542018ee505524c1c2539039086a1004037445b81ce08f47b280db1d1e025409387ed1dca41543d08403801a09ecaf140e781ce100c82189ed1fa1039e06d863f0806410c0738fd11d1e02540068f850da2415422d800b08fa015c04a800d01b60b8c3e2880f101617e43008c6922265124a718f65055e3b92201c0e71fa23a3c06d8f8500ae100c82582510cae12dc24b9426896f025400687c504e636cc04f810f26ad100e7478f8500ae036c3d180e71fa20254006840320aa19643e282730c5e09cc6df8db30482043c3f944038cfa196c26482cf0d8a0b443b5876911d2043cb7240e781ce412c7e88e8f1dfa015404a800d01b63e143d186d90cae1b3c82187c520aa09cc24b930681cf100c7e88efd20aa036c7478055012a00347c294690da219643fd90430f8a1ebc3e082730f5a18bc06d8fad0d52026c25080e688073e1406d8fd11d1e3bf402a8403096e4062201c0db1fa202540068fad08061f143009452896f025400680db04e60a7414b87c505c63b947b285f92e86203a11ac0db024e3b942d28e8f00ae036c11a83a30ff610b4bd087c10932039e07384b70a051fb606d81271dca169402b94750ff61ebc3e0979501ce10b425b812f0a11049e25081268803036c3d487ab21d2211487e85f9080211e498394b104e6225c7d647c5a1de43f23dec4790872015c06d8235242a1fec81c87af094e5e4c772445b9fa2036c13982cf260e116c6d9449788f2126424b47ad885a113ca1e803120711aa604a800d1f5a36cc3d646378d5218da3dbc03111950f9e1f3896c8ed71b0c1688c8c8ed319f4107864b191918de81d8e87086e40c231acd2d1041114e13b8eda87cf003450842c787f20fec6d4403b807637b2130cea51db2146c77140d5886a421200cc2871dc9003e007801901a9036e82880db20960f9c1308ee501b60254006905108a60b1c7d64453a096414436382c320a90b1e13f95e284c3036c04a800d20a2098408f823b007e43247b28fad04fa578a130d04b04c20a8436386d320aa410c22997b684c33a3c8258f851eca1b1c369905520860b0c229889f1f5a1dac77e40db812a003482882611fa2036c7728285058e203c17142c7812a00341308fd11f0a414406d8ee5050a002c15e82431d1e1b2c82a865b00ae090416390da81b709847e88095001a3e1482886cb0dae4154821865b02ba40e431a80db0486090474790db00ae00c42168769006218d4a1e87ab0f5e211440884010d3a0b8a06dc15d01b5098604a800d20a208f47b282611dca0a1caf1447f89da2b22130cf8508fe314c7c29051047a) (ReplayFast.packedGroup 6 0xf045a1872d0e3a2d549d688bd118e43943ed887126da02cc3ae83330a051d762e481c504161434b0c847b25151c76068843b06665dfc87285038f5a116e0de89bf03c20f149a1443b8e8617240e2820b0a1a15c4b23935c883b29d43c344138e8e1c84489876727762d5a1a4c0e3069238f43c34349906e09541a48bab01c61e1c1bc94f316010fc61bc8aa0869f0de460a4349906e178c0df83bf29e207ea1a0c1bd18490cc65dc8379161d00ce0198b5c86531d1cb7d41838a220ca20abcb43079a2c5a071c2550682038c5d5967716021e1c00d83c3077e2f54380857f0bea58bc5e8815703ee2e140bb8bcb03062f342e286992a624f2c46388c30a8e107443b923f0e6e58540a286670d6252b4a9d83fd217e2f3a0c1c57f0692488c45a81452ad105de380894f12a219a439b88ad116643ac42995310eb62f3434880d101ea12bc5e783fd0875055e5ea8bab160258bc5e885110be2006c2ed81fb039a16cc379894f12a2203a071c34104aa0f0c0bb81f901c632fc5ae857f02a217d40fb8c3d247e361c28187c681c709541a085e3037e05dc0fc83bf0786006c0e885810b964fe42fa81f701c62c5c0a7c18b1829038e2e481bd01c6053c380818b16aa54c445e88c711860bac87287db10ee076c9718b28829f06f42e48b33196e15fc34c9243028a457c37a875b117a231c87287db2562076c07080b32b85038e2c083f10b961724139847901ea03440718701031624744908b5702962d4c1a4834f2445052e38081bd0b9219a427187370e0a22ac45687d7118611140ed875d02ae052c4cc40e388f226dc4dd8b33197215fc0bd9243028a051c0a7915f295a488c37a882d07fa1e5c65a866909c610849918ee701c6165a0bbc3410bc606fc1df825503062b2c1ec96150e5a006c2f985f103f60744c0f81cd0322467c28893f902ee03f440141d1aa3207143b194bd1665060e1c1834104aa060c56581879542062c52b418384aa2b2c12a8341077e07d42c483c30bb617d42f88413054e0a7c55088ed11d22a04a5e81bd038a116c0a2915f295a0cc40dc8f192b1220b4326818703061a640e88ac288b71c042e4844503b222b43ee8737119219a4a988ac106922b0a209c1f50b12176c55088ed11d22a0438094bd037a0714209814522be52b40dc9589105a19340c3818303a22b0cac395311f7a230c333963088271c042e4844503b222b43eb8737103e199c193821504ad074620981d0869314c4b3c83de83a30744013434184aa116c5ea871d08b607dc0fc8255187a2d741a4834103891c7622d82551595116e1bf845a8b33530c8f14503a1ca02cc281445b88b616643c343a58b720e922ccd64f07820baca89447f83ee2c5a22dc37f0be617d43c3825508b616645e887570ae2170423f83b9177645cc46388c310e221dc28e873707fa199c334846117951666199873b0b31116e2f9878704aa116c0e283330e3a1662395cb55069a2d4a38ec45b0e76071222dc45b08fd166622181fa88b70ee4558845b0b323c5a1a5c0b703f50d260bd81bd230d0d06174834922be0d041a5824c8a071eb4958433f8ee24bfa12ac00d067e07e43d196ed067e140c0fc87870f460f0c068801b077e1e7427f85cd001a58541ec825512160b9c39582650d7604c407987f3143e1bbc38a83b70b5e393a12ac2550f0e0cfc28187a3077e0f64b0a872d0fda17cc0fc83c301a2006c3ce84ff0b9a00340bd8d4105ce1cac13286bb026203cc423883b27f21c7441984cd219e43c42098af3095a2db42d7960890771c544b3883a908f003428c93a70e2a251c41dca1f0fe72db4314822519051fb612a8787067e1fcc28187a3077e0f64b0a872d001a2e040fc8af9127e0f0c068801b0f3a13fc2e6962f171a160407a871d05d620b409880f301da0b3c4198e95085624ac867822321e11e8eaf996bb0781140e19f800d106e140c1bb837b03f22bf2281c2550f0e0cfc41b83c3077e0034b0a83d90d6207e42fa85f30be2140c3d18afd0e0254c445e88c31192217c43b883f0b721cdc1f79653160e1b64916450383f20efc1ec961500360f0c00685db12b6255c3f68511051a5624ac385b905ce0994ae08af301e603b46c285032b391e8e0fc83bf2c2a0f6400d83c3001a176c2dc82e704ca1aec04687a30a224fe4146958715e63614ace91652d821bbc11583b68f470234b0a86bb0d32006c38a8a1f10762ecc5f789670e02137cb2687a320e120ee34c92590dfe5a045d88bad09be1e7c8384837abe61da2419c3df1316582494c47f383ee0cfe3c3833f11ed0f7e27d9642867f09543c387f3067e0efc1ef801b039a4e642e6934703ea00342ed8a69149a0ddcb178aa90a2220862d9880f88e2200e28881cd0b9a176c3969615233e06442f990cf0d0a1334b5a8305060e28e23ffc1892d091fce12a833f01571e1c055800d14b62992055c3bf039a1e1c0fa801b001a176cb0a919f0be202ac28887ed149a29a492c8aa88fdb0034baa81e7160a58bc5d7433f8f0e1cb405b87ed0802162419f47ed816e06540fd433f831212e41f1833f29311f7e00682e114cd1f2e1fe885921d64a921d2c3a51ba11cf61e5873c8e971a643a5473d838616444014255acee095236ec3dd1ad5095612a800d0ed50a660068b0c84ab1e1c0068b0d06f62e443fe8bc70e7a)))) (q (q (ReplayFast.packedGroup 6 0x4c1dc91a103a6372a316c5e301560c940fb898d09fe44fc355847d0e3a155485584790de60f0406887630c5a5fec381cbd52b1a2f1a316c71d0d561c0c139862d09c63ba411082eb1eda3f7ca2287ef0fd61ee440680030ee30034171476397e6003468e462d8c5a342a38ecc3d001a2e42379c0ab117d1aae0e28bf888fb11f42018d2a8d170f8c3c0462dab1a33b230dc1910f8917e60de817b0fad121e00687bc864b07ec24383bf016e0c922b9c555117d121e19280ab23c10c9605585f90ae62b3424383c1077e15cc56595cb015642ac3908a6d064a0aa475d81fb0b0214442ed81912b5e577a192c5c926ba046c461832516a5121e2b98acd0ae62b2c04685e30c360aa40fd8a6d090e041a30dc74110d617049ae88bd22b24b0c42e815314ad038e0718b008ae702ac2b985f9a832154c3bd81fa8ae715cc2ccc00d14f515ce2b984d9024e003452680ab0b0200342e690ab06f609b44508a728ae702ac89f812688ff1d04006868b2f9635941e48bc2883b00345e38c012f922c321d2c5c10bf1017e87c82cb059a134a02ec05d00be433a1a5c47d16190bce2bf872112f21c1c6bd41c9801a2c2457e837701d1052e2bf837b2ce24cac463854b266103d6ac68bc881c715fc5eb8bd10b82576c07540ab81561e1c07180f507860efc1ec81112ca503d63c3964f015607dc3c383c101ea02ac0a58187801a250449f8e02815703d40068a790f0e07241df83d90e5a03d40c3837b001a59dc071806703f60644b6b85f30156607c1798a6923822aa20e4c7872cee0d2a0c3c0f5001a59dc52640f581ea052c0e48c3c829f13fc25740f5829659dc07180670bb61e1c07a894f12a22c045c2814f17560efc1bc85f123820aa428882f30de5053e07a814b083a2e1207ac14b2cee03d40c381f7029e11fa179c511039a006c2ed85cd104103d63c3814b0bb60bcc07a85730b320ee43a8800b0d561a6c20081c50b02172c2a08dc903ee172c288869b01c6176c61a80b9130e04a4b3a8d6703760e922ccc2f301c6052c07a857303ee1d146128c3508024eb40e288c70fb6203c94340f585e617243c3814b0f3a15cc2cc83b90ea207dc005897f0d3610040e2834d01ea0d3c61b86690e39166617981f705e60f042b9857f0f0e052c0718067184a4d640e28333069a0d3c0888669044257dc1bf83c50eee18b43fb884f2d4e30da2b9c2f3029659dc23f44018dfe1662179c787029602dc54041818ae6054c0cf414b829606041bd817b01c6019c34a91ab10720fac1e2967713ca044417983c32ca60efa179d5f3029617d4b3b89e501c6044416381812b1a1e1c00683c11296380a0c0c14b001a077cb3b80e308022c3408882f315fa0f0c1df81812a810bceb3b87870296077c20080e3001a04a42f88b0d0bb6186c1dc8afb05c21a6c1798b050d5654d427484df16065b0c58342f3801a1d44486890b07b20bec042807922820bcc91d461bacee1e1c0a581df0802038c0068111121a242c4c883c083a3171434c817b001a0f2c4d395c706ea27cc5d84177801a29ca0a5c1df2cee038c033814b160215fc0bd878717aa186c1e183bf00362eac1bc85f503f639fc154817703a1186e0a5861b061a5a6a30dc14b0f0e0f043f98951129e380a0e8c08f1795052e0ef967701c6019c0de87870c360f0c1df8273029615fc3b8817b03f61d8c071967703be1e1c30d83bf078609cc0a5857f0ee205ec0fd81110b96160403387a3034a1f1c87293b103030f14b29414b837a2d7459985c903a216042e5919113ca052c5aa9531118e023c3ed91d91e51052e5ae81d113ca04a42e585811666247c48e89211246006c23c80f516ae06040a5808f16a506062e5858106e61cb40c0461babe61e1c0de967701c6019c1e087f3100615fc0bd87d7038a186c3b1c535101e21ca30dc0e300ce200c0de817b0fae0714199812b02220b1c1a6876300ce06f40bd87d7038a17c42f9919102560444163811d02521cb41bf861b2bee0f149d887e10fda12043489102901f0514047906a9007247c071812b02220b1c70147f383be59dc0fd47ed8b923a023ebc57324a2054c8c144b5801a2e244d38b8a8893176ca56906b089212d2226c65d089a10aa3d6c00d12b51e964ff800d12ad1da661c800d1719140e0068b8288b72ac40068a6a87e32a040068a64869f30cc0068b8684db2b040068a6e812746442888093049e0174136434996be2d745aa8b5703aa2d7c5ae8b5516a62d645058b56851b0fc452b42558e8614342e082a304aa1a44b4388bc84ab1d0c28685c10dfe0a8c9239341118d038e071825506920a341a78bab06f207e4580434f8ed21e1cb2a80e2851b0d240fb85f10be617d422d80e304aa1e1c281969f0f4a0a34af9834e851b14d40ca85db037a57cc1e187712c2a0f6414686f52fee32dc17586990eb622f446390e50fb64ac495e81da8f4b57cc3d1c79d032a0dcc1a783c30ee24fe439682e703011dc60e295192ff51da63b483be8ec72854701450386920f04b5d83be88b70d240fb834901c60dcc12a85db0f0e17d42f985f103f22c5c48f8b5d124606f42e485030ec60ee459981d10e5a0f64b0a82eb03022d541469531117a231c87287db03b2076c0a280b3143604c437780e108b51d8eb2a83c28e3b138c21096610f49140e5ae8373077e) (q (ReplayFast.packedGroup 6 0x540ff41d18eae1e545e640b587c602d20c3c6f50f2a23920abc69f017217242f3888310b243ac992939c821b1724006801501721a7cb3a96a10fb21f742ca885b1192122c3ad83fd0dea1bfcc0c8d2081eb005410040eb802a08ca071d7292c9102d639693a505b502ae33e84c4812710f40cd91b51025005608680ab01ea024c0e2913f0762172c00a854101d60742049c09303f2038c07a814b0dfe15c407a85c3016a1a643ad88bd118e1f6c438851d0b8614340de800d2cea076c005847b07724a2c22d414b801a2b2a071c09301ea003400a81f91585024e07a85c30a3202d40de800d01260054055814b01c61bfcbfd80330eb622f446387db10e259d40ed800b0eba0ee45a140e383be00345ae81532ede038c1e286030e5a5ada05ac0f5002a02ac0ab81c50b9615041d880b5030e07e41f84187a27e03ac0fd415782ae07e400a80f5001a055c0fb8b17001a1c743a2840082af061c1f8414b837a003468a91df16a9049e38392e881eb03d4086c157077d03d609381f902ae024c07a833307621b9207ac10d01ea024c00a80ab0e5a0f8cae8877f0d621b0c2d097a702961c0c17a823086471b0cae84127824e043217ad6b9029656345e197ff178108c63ab865482972c345848b072ffe2c0a086c1d103ee2e440fc8af9170a02ac41b8067025644fc3b4810d02960ee45c1421f8dbe0fba0e8c093030e23da0e4c5a10461061e05b809282af02ac8f0809281eb005407a81f903ee2f3404980ab23c20d2a093c1df11ee024a086c093015647841e040f5802a29c2074c7430382212a071c00d0e3a342c0de8c0c81831464006815305e9024e07180930bc60304083800d002a49ec69580f51a4a03a40fc8b5e81eb178c0608107002a02ac07a40e9801a10049ac869f043e33a2071c0930bc60304083801501c603a400a80ab038a03d689f85cb0a820ec4075c12b2dfd03a63a085350bc6041c2b8886b01d21bfc9ae80eb02a60dcc04e88c70cce21c428e83fd03f20f140068b5524ae2d4c0fb85870a02055c8fa845c81c71c8404980c1001a00540558d1501ea348c89f850109f207dc0fc8d0b06921d8c071871c81eb030404981f9001a178c5ae81f70805024e2f180c1020e003400a80ab0bb614d45668ac315961c8407a8aa9227e16042e58541076213640ea874b0d322b1446188c509ea21dc451826d0af619a439a86e3085e0b7c049824c81eb003456587410a1a21ac9ae86ff02a622f44638a5722b221c40fa92c32c360fc43588ac1037a5fb467d8ac481c705ec2c940c18156005407180f5024e0c8c086913f0b02172c26c812b025e13e428081f9018249ec5dc8be306623732060c3c3077e00542f18601096e03040e884b4821b1c540e481872b5a07e408641c98bc607e423a418783f2061c0e4432388760c8a093ca7b14da169453c40f581c607dc00a8a7114f629b45348a790b8a1aa42bf81f51499038e21c8127002a02ac071913f0b9603d4095812f09f214042188bcd10ba2f3ca748bca886307e4af98497086212da07aca7114ca29ec53681fb0b8a603ca7640e38872049c07181f914ca29ec53696651551038e21c81270bc6038c23a95f308fe03d4587447596022f5c2018bd0887310e421dc1f914f110e6093832286971b845c4432386962f52093c0150156049c89f85810b9607d42a083b103ee29c45368a4d06f61e847ac83b90ed65c645338ed70d3e09ec81283231f3d049e0fa81f7024e29b220ec41d17a90c962bf815106f25fba086c171161e5afc79c40c1801a2f645c48baf0af64a4205ac3b106664b6a00ac10d0182178c0df80c1015642ac2e6801503f21624a0c800d0bee13641368ac5159a15ec334898f016a214416f924f03120e0403394a284ab071c5dd40c1818200540fc8a6c81830304055801503ea07e41df91e114f2169453d40c1818204360558d11002903062e680ab002a16242fb84d9283207d40fc90ab07e203040b494ad22be0ff437a810d077229ec22b872102ee4ee453788d311a104363ef810c81830fc45548a7b0796476c53c4015802a02ac19281f709fe44fc0608255001a071458b90a116650956060801501560c940fb84ff227e2be45808b0915fa1c1c12a8b0f08ea581c57f425586ee0f2cb0b909a818300540558325131a15ac2aa81f709fe44fc2e680c1001a2c5c5ae8255117e0f045a180d108750956006843881832be45808b09161a1bfc2e094ed161e22fc1e08aff01a2095200ac0ab064a00541df898d0aaa07dc27f913f0bc6030445f8187830e0aa40e2876917662fec4b289690e79061e08d85c10dfe038c0bd92e9177235945d540e3970a18bc5c940c18d56478423e401581560c944c685530a9e07dc27f913f0b9a42ac071801501560c940fb84ff227e15cc06082a9038a599c3b440c1864a02ac2b983c101a213fc060898d0ad607dc2e6818702362e1412a8bba830f030437f8325015615cc1e080d1215613fc89f80e3131a15ac2e6800d030e09545e08bbd09c619a44364187864a07dc0c3457381c611d605583250ae62632071c0c101560c940fb84ff227e42acaf983c108620aa408d80e288630dec21840c181560c9427f913f131a1aac2a9854f03ee173485585e308fa18b400ac0c108da11d435c86bd219a1e74085966b095a4c5c3028649002a) (ReplayFast.packedGroup 6 0xe2c84b40ff91d2139406d80ff158a040c85940ff89b2139406d8917158a009c07f90b282bf017c0f9800d02bd05d60a285bd03b205d455441b983e6017a0c7c6c71fb5017e2f182050bc6017c0c7801b19a9066607b83db05b1063e0c7805f253e06e400681988373178c61581bb031e1f3c44187d50b7a46cc1f0929f01ee1f3c440915900be00346528747260a4b020ccccc1100e33a20c7c0f7001a2d7c2de929f07c22d0c3a394071102456420992c1025e066202fc18f03be16f42f1800d037215e43e78881110622148ac90eb10ee017c4ea89d919ce1f0c674899b079e20c4961932f0d6a1acc37e86f71125017e0dc85e31856072c2d785a307c2021c3e1878900be01d400681db142a285caee93d50409076e3e7888321d615e42de85e30e864d3c21d80df01660d243af8095028a1bd434882050a72465c173812b008a160c258843c8373178c0068b5d16861f0c5af800d0aee16f42f181b90ede22048ac81db040910f688e8798837317940dc418f839a178c615405fabe629d403a85e30f1a0254006800b040a04440958129023a023c04290431b863414108805f031d10e637a82ed06a903a62e480e881c716ec07140b5ac2a02d220ec4df27e90bce1bc82f2880710d448243f5802a549a1f6c0152a39063e163818e837f01d40df43c3805643821e0c07518d50efe00a878e877b01d494c435980ea0d621aac07506a90d6e03a835a86a701d41a9435180ea0d421dcc075077d0ec603a83bc872701d4782434d803e367a199c3e110f50cc627e8a2a85d701d4a6c42899a6e4c4a143c5cb1435094e02b8f8e84632de4ac1420d820a0234984420b9bce0a2440487d882bf23b40af41db96aa244c1f08b5709e6104a0dcd4030761051e1e581da821b2e4c0068c3e81eb00345e440b79b32368c6c840779d860a1c7a34075802a01d411880b7002a01d403b8d29001a2ffa03bc07700ea083410581b9028e03d412982e122d103d61058015001a06f42b388bd0e4203d48ac92e7021a4bbc3588d132e66346a0dcc07500ee08341058015032a06e41e691db17ee05a40ce41b9879a00340dc851917b9094e00a8bd2841b005403b81fe841700540e8cc3b001a2e3a03bc07700ea00540f981d103e3003453b41d1802a2b220dccbd3259234820a3c01507ea003400583b919c901de03a801500ee051c90c8bc4828f005403a807717a62c2c3a083c90afe476c1bd94e1239a2fdc4678bdf21d60d343a58be880ef005403a800d00ee48646724077802a0e1c1e08205038217243a08077119e1f5441390eb250e4db406f975b028a02cc37a869105d501de1f082e701ee06649614075816e01d40c381d1028e01d438e8077001a0f2c0dc8bc70772068c17083ed03b720d44d090e522b216442c794b8837300341c39167078213b40578be080ef285c50a8bd524c606f467383b90602068c44d88830702062417d87d5231e59d41ea81451a2a562c0dc8077159507460ed8147816e01d40a381879a5600346004147828e01d40c3800d03a1061e0f98aca828f051c00a8075030e48645e34187802a003490c8ce6828f01d40a3818703a307cc53c418780ea02dc0a383870839051e1c3800d0782285c50a88a5070e0f040068747002a2d743e7888122b20f8448992c11a3a1ac410280f92bc1046e0828ae880eb046c05b8075028e061c0068741133620641e589492be6057c5c14187816e046c03a814702361d042dd80e310321a6c34c800b077211d40f1840319bd051e0a3800d0e8216ec39080e3280e1a6c442833310ee10e436a951e828f1d042dd801501c6501c34d86991102002c8ac83b92582337c3588deb04a501d608d847d00ea0e1c08d87410b7602dc45c81470aee266c40c876f030e1ca20a3c7410b7615dc4cd940710321dbc1e288810dea456497781d10dfe062421781c50b46173c0f881051a1d01d608d8075160215dc3b78b5524c62c5c0c887212aba10ec37a820b028a1cac8cc92b50aaa130203ac0b70236005410285bb0af258d444190eb2eb61a4c34b888122b21f54aae876f0e820c3437b92c10d621ad403a8bcd2e66217203ac8250af216ec2e98331038210ec2da8393028e083403a411b816e046c00683c317920ee45d3869b05c200342dd971117c6003421c8b0f0aee58d444190eb0eb61bfca6e8bfa887315dc1bd847e87871d0c00685770ede49ec1e18b0f10321bd437f879517f50f0e00685770ede49ec1c3837b2aba1bfc5fd834d0b9e5c74243411b816e122c08d8195096e2f5c21c800b0aee30fc34d81bd2ee20f0c4418d1721d61d6c37f84b4823712dc2dd8bd716be002c3e7869b1106221408d80e30faa43ac6f7885123563494915875b087a345a25bc3b919d1122e05b848b17ae15dc3b78d1724fa5a2c25ac42f0b9e3492245cbd716be15dc1a487cf24fa1dbc21d88851a2e21448d5843d869a173c21e8d0c88ff2224b1a447d8b76495223ac3b9177510ee85c963487632d541d88b5288732d7c218c1f31599100e2e7842e87eb00545e283b917450f0e34d80b909d64bca1d8c5e714ae13948dc8b56869315e43e788830faa1dbc1a4833c86971a2c191808c86930704493433395f60ee457f42eb84420bac1bf898886630fd428780e88463349c0068bfc816f02dc11842f5802a2362118d4f303b7))) (q (ReplayFast.packedGroup 6 0x3dc0d1893f037658921e6c00d0422084c1e6893f093e07ccbef8c5912ea03844af81751a790f3600685e30466051c4ba41a38422084c36e4161801a25c40b083cd02c20b1c29b81a3001a0f3c4ba41a3801a0f241e6897482c30b1c107821307ce0fdc1fc89bd02c20b7c1b981a3122a238c0458c1c834705841b9838703460ee464543f9801a25c21fbc3c7058e5a943f389ca87cf003449f43cd8e5a084c1f284c685cb0b9400543b593b6265a163c2c707ce26c400a8537041e084cad98f12858f14dc109820f07ce0054ad98a30856b08441079597272a002a046c2b51e46002a012c2111f7e03ec1694021802e08449aa401d997a00345da4017858e023430f86190c221a941da80170cde00744fd8a17140613a4334869920ce008483d401d801a184430c83b5002e19bc163861f0d4a02344b9895b0d32254c00e90df004313e43c74017802e10f4046401d8c321844337942320f5005e00b84290c22187c35283cd07f1005e2148e47002e0fdcad8401787f610a4723800d0c2202349a489530852391c23b83fb001a005c0128021003a10c4346860888ef1eb41fdca1707f612ac50183f9885211dc0468017004a189c1fc90cd041a1e1c4da9418895710a41e68a0307f711e425583f78c22187c3528429002a02341fb801707f60084a6595fb09ea42b49a484cf05920b3c15c82432abd12ae507968113f510a62148a17141e1bfc1638a030c461844388861f0d4a1e3c8d444298f1e1844163861f0d4a12ac3118711011a0fec21484e11fda420c36a869920fe23c4a7595b089c30034218442985ca1e3c30882c70c3e1a9425586230e22269421444ab801a25ca163c08d002e009431382c7076910c600b8025004200744b986ff0c1110a684194d500ea41421e6c08d0c46189c1fc8611141a31ca173c2e700150b1e279847d058d0ed6470800d11d90ae66d882b900150aee15d941500150ca6237882f09550c8e1bf8430834716ecbec4147828e0f2c84841358daa4082005c135001503be1e68329235d002e07783b515f6002c2148b7f02f60f1c5cb88d903460c8c9d385908853299c94f8a67001603bc1e28b9707922e9c07b85610a4228da1dac0ef14ce25144a185a516fe002c1e38dd9172d03be00580ef17460ed45cb842916fe164c0d1442983ee299a1dac0ef1746299c1da81f716fd0ed60058a6703f2563457d40ef8bc6002c0778b97076a2e9c2148b7f11b25b841bb91f1172910a653381f3174e2becb3d8594876b13842da85e3076353cc46c41618b763552077c00b09c216e457d8387076216942e9818909b2178c53389451286022c1c185b70b1e0ed40ce884102ce05845ca80ef2c0610a480890030eee2e9a2e9c18914ce0dcc1bb8b95011621042c785b78b6e4954b258ba68b7313842f1819511b216d65bf8a6709ca13ac2768b9f173a46e45cd44e1801613842bc85ed111a20fc2cac37b07d513862ca8ba7001613843ff8afa8b4b07cc533459594ce16545bf85a503e62bea2d2c5790bda22048ac8a67253e46bc5cb45958bc623642ca800b22ce47c45cb4595801613865ca857722d617b21dacb9f128613841da8a672f4a2e6a191c32303ee002c0068a6686470c8c005858f034616042e58015001a250c533894503f22becac68b970b2a2e9c3a885a511de2e54aa083c5098a057c2dc872d23c21aec5cf85f50b6a5b04047892b0ef24cd4aa5830704560dc42b292ca8b6b00545cd8a950cd2138c81d45a5801a163c0d18595174e5634b278b968b2b5804ad388d10dea46ac637915e864704d45bf42318e9a0c8c506870f0461164eaa0800d0b2357cc5ca458f801600345d045738f163d1a2b5cd13001a2fa22a0c00d17c914de4dc800d128d0dbe397861706de0db41ca95a08a1f5e5c7f5907d0db241d2260c4c1031e3f5c7f086c91fc5063e0c786d30d9a3f9a0c7c18f1fb1130626094c10da21b5c83c44c18daa1b3c36c906e896f04bca0d44b588fa0b62245c27f1f250e6e757839b1e45121e50680b48157177c0c196b30b6202ac353447f9e463abc05182712f1a1aecaf34019a0a200647b2441d89be107435b889d0db5004e0098025027a120223ec0fb1a9d06060c093b088eb1d34968443d89ee4f421ffc3ff10362b5221cca7100be2b7a218c2fd06cd104e9fd93dd0579103e3698fc883cb15c40f243cfaa9e5d3a1c5c35b027a0d4a1a4c43901bd06060bd87e323560602180c75104560eca0f2c7210dfe5a448e141db80be041a0e5c5e3020d06e624c867282eb1394539415fa7d643ec9f4415789d61a64bb388830faa43ac8c7875b0dea05143e58536820715dc081409389da19a4b8e85770125040eaae8e11087503fe020824c80bf017ca79805f001a03fc0f988e881ff017c006843100be040c2c28185001a03fcbef83db18b207cc070808d158a2b2c44d91ff1bfe15dc4408aa110be0c0447f816b158613742ff81571582002cb0f840e8207017c006843100be00340f98acb139a2aa207fc0ff00be07cc22d40ff8372040c2bb805f0b7a00340af81c501fe179c44187d52dce2e6207fc0db244607940b080fe82bf06e408181c100be14640ba8b9882970ee43c78094820716f42bb800d03725d042f3888321d6057c02f810323d2052a081c383110245641c3818529e60f8466095a91226) (q (ReplayFast.packedGroup 6 0x29da1b6d75f06d9051e17a814703be01d401280150b2208020a3c74d0e4a003400e814717911c96006801517891c660068b0e803b1c6400a807500391c6603a8725154201d438c874b00be00540ff80250b211d2e03a872517551c6638c80750e4a329403a87250e9633043a6c01507611d2e392807524c62eaa38cc0750e4a1c6402f8baa8e730ee4395c1cd002a30aa392c00d00ea005439283b90e561c64b71823317711cae1dc800d00ea4a7c534472580ea0034534800d00ea0dec57e81f306f60dcc00680750e322bf43928df71772003403a872993362eda392c3cb06f6003457e94f317711c6603a8c15001a2e02387cba9001a3292138c68904e11c2e672800d1789131e32590f481e3131c078802688df13fc2e6846e8e07192c12d43d787ae0eca237c4af095a192c23790f48dfb1bf45f884e317bd1bf627684e517b51be65ff86b717e115862d785608def003402f8d268de7422c38595f8860b0a1c18293eb02da4fc42a193dd057509ce1398db884b709cc12d426584e60992373c2731b5911fe139847e8017205c00544138826002a243c273090d02ae13980aa873709cc1cd46e3a77a002a00bc017001506e60dc800a8dc309cc97d40b584e602d236fc2732501060e1398182801f09cc007453f84e614fa36ec2732ec11b6e13992d88d7b09cc37c46b984e61e6a35ac739001502be057800a8d672bcc00546ababb2002a1e0c3c1001514ae295800a8d53316c00546a7ad5a002a351cc4b00151a861398a208d3f09cc6ce434d84e60d3234bc27323251a3613986e68c0b09cc302468b84e628720f5c1eb001519ce13997188cab09cc983463984e6351a317c273256d18b613993388c53558c005462784e64e42312c273133d188ebae800a8c3f4dcc0054619aace002a218c431001518463c1800a8c135774005460790de002a301d5df00151806139956e8bdb09cc98c45e7aa2a002a214c4290015100e201800a8bcb09cc9c945d38d42002a156c2ad00150abe157800a8447088c005422d84e608b2153c2a700150a7e14f800a85630ac400542ab8556002a14ac29500150a86150800a854b0a94005429d853a002a14dc29b00150a5e14b800a85270a4c005428b8516002a148c29100150a3e147800a84d309a4005426784ce002a065c0cb00150886110800a81bb09cc06e427184e609c215ec2bd00150ade15b800a8b8f1a8c0054225844a002a159c2b30015125e1398496818f031c00540cd819a002a1a4ce6729762ae40a288bd069105f60be8dd300150346068800a8b73596400545b7805237b413a8daa8a37402c3999044888f43a42234261a9fa09841428f1d206a146c82745b5a07a3d741418fc681df071c07740d38d1209f200bc01701a5169600b94008b2b005cbb54481802e12022c9c0170c0d164600b8dd88b1f005c71c4573802e37fa29bc0170f7514ae00b8b6c8667005c1994521802e1c9227ac01711fd13be00b878089c3005c89644cf802e5912263c01723a112d600b92168957005c4c1449f802e467223bc0172c99119e00b91b6887b005cb624431802e380a214c0172a2d100e00b950887f7005c87843f9802e50c2115c01704550fde00b933487cf005c8fe43d1802e472a1b7c01723410c0600b846684fb005c3144027802e009a03bd78b2e7e09f403b42658c265a3a12fc01706010976132800a839f30d40068b88826f189400685c681d7341468484e31a35035607580d5092e0ab403a83bf026d03fe1ff943481d7035424b82ad077e362206ac0d5092e0ab4153824e81ab125c158863f01aa196c33e943901d61b1423680ff0b9e1e5c25684ef2b9103fe07580150f1601d424b82ad054e073c189813d01fe05ca0e7c0750e2903ae07583b883535d0456440d5877201d400a836f1e6603543c7877c81ab03541b786ef07721d4c24b82ad05360a9c15881a907b601d406a957306de005430b802521261c5410097a503fd06a600a878b04ba0ee41c3849704e601d41db81cf07a206a212ecf4d1f860c3c7dc41a98f1606a47ac8f9f1dae405c04c825d22b64e1a0d4c78b03520c3c7fd8fff04be3e521b7c0d5143e0ee20d4c78b0ae63d9c12f8f7281ab125c15683b900ea0054b0a878b01aa0e549f8831282cf38546de830f1c09035600b849700ea009400a80d516da0dbc0d4819103fd035600b83b92c2a00543c5863f092e0ab403a80251e5e1a943aa868101aa174438c8313073e059c7098e152279059e0b385b31cba0c746dd41679b7a0c7472f40d5802e18fc3528681077201d40128f2f0eaa0054b0a878b092e0ab414d82a705620f9c189830501aa08040ff81670969035603a83b9002a1e2c18983051b1e0e7c2888519092e09cc2f081db233e16cc29583f702320fec1fc9017203a035474143fb8f1615cc7ba8eb51ed63db473680990c72100a1fcc31d20ca3bc475090771f6a18f404c840287ef005c03a8025002a37fc102425f87d2097a1f3c0752b0d0f3e33e82d4879b00a46f982771ae90b1e57382c709ca2b7a163cae715b5009601282c713720f3448f8379129e017c9e4897e879b009450a802513720b1ca7991ff1431068e2dd85770d510586006894a804b14dc1fc82c70b760584006894b079a242c2bc83750bd2220444688dd21ca20fc1f783eb05be0f146b1802501c2) (ReplayFast.packedGroup 6 0x23321ddc0f32b810ede24b8052862f1bc418b40d38422034a1dacd67056d0e86312805285674e54159421384261bbc13e439faa8e163a1a6c51706990e4e0bd83cb2a5659b215eceaf05790d860148ded04f238821afc1c517850d56186810686972f840068d0a864300545788a3102e204f49f74317875614f2184c10714d90bbe02d80208563088c15e42ad95fa07e453442a794be0c24518429b82820d52106c4d509a6154c9a542039ada362c70640d38cb6034a0f8c1f10eb61b4c36b8a5883e3230c4648877107e1cdc36c83ee836f2b2402f8a6c82b300540ac41b3802a0ee43c791e1003a06cc45881b7038907be2dd8e24836f017c00e801523fe5924380818b16be220c2228145033906ce00e91ff17ad06c6094811d056d06a60d486d10dae42020d4d0730d9641d20ccc057224505660d6820482371fa4a2241018a4e1c5207ec773003903aea3f908681ab3d3478883211fd902267a68fed062e3ee2029c0d50112014c0d8804100ea00541dc816d0272036e5ba81a880a7014c15682a704a1014e02985c70ba6036c04480d5077e1dec075829b054e0b541f081a881d7196c30786c481b70ee4075808900a6171c23c80db055a01d401283bf096a03f47b6871505de146449740eb80a6174c2e380db05360ab415882a700ea00941dc8387073e0e541d080eb077e5bd429585151c923db47748faf1fbe4524448893120b903ae1dc838701d61e1c7b68ee91f5e3f7c83683bb22b62242075c3b900ea00941e883071c1d02261df80530ba6171c14d82ad054e01d4012801d03e2046c07591051b12022430b834b06ba0562044c05303e2127424c80750b8e0a9c156829b0ba6046c07591050a7200746c48025002a14ac1ae86610cb61b0433182d30202178407b850906be06cc0cc80890ad2145c10641b38b1606cc23141018a7200540db8101002a06cc23194fe836f06640db8250833300542c6845904a103ae24e849900ea009400e801501d61c4c30b86eb0e2a14cc2ab858506961b141b884f307c2080a08dc05303e2123c24e85c705360ab41538075003a06643b980eb1b420e4c38986ed0b6601d400a871524464ff416b825105aa07bc08d419985360ab4153801d06c21bbc0cc436180a6171c14d82ad054e01d400e8713033306646c441f180a6171c06d82ad00ea00747b68f2d06420c5483b91051ff906a600a949683330d7416a414d829a3c4208dc1b30256080a07ec01d0f0e4e82029c0fd055a007403a801500a61e3cac380ea82030464101405380a600540cc81fe81d70ed47a980eb200103f61dc805305360a9c00a839507423cbc10082d305aa571407d945e81ab035400e40eb86423c52029c73903e61ce40c280eb0202584415682b100ea009400a876b07721744bf48c5901fa06640d484f50236014a0d4c1cd0bc2145c035882f07424eaa0ccc01d035e035208dc015003a09ac06a41018772144407585e1053600741ed81cd0e565f7c0c28c590b0a040479780d51bea10ac2d0856906c20eda075c29b054e00541dc81cd18560ee400a801d01aa0f6c0f98c590a0e09ac1e7879e81b706a408d80db001a03ac0ba411b81d6046c26c8015033242bc082973107fd06660cc80db028e03ac08d856b2e2e2a120ccc0db028e03ac08d84d9033207c485783f083e306a426e80db001a03ac53941a981b600340758724833303ac06d801503e2139c13640db802a046c075819901b606a20ccc4eb1591036e0cc875d2e2e036a0cccd132e2e1d72075c11b00ea009400a80eb0a82066468985c70ba62f4c1dc833d020d0666075811b05360a9c0a381988a8303ac08d801508f21504006814709be13a42b080f717e256fc5ef456189b200543aa956d1889066600a83b9033207422a0c0eb002a15042748d088a8303ac08d84d9002a137cab68d1a81d713ac075433d87a2584a075c3b902360a9c2a097330c3203dc00a80eb09ca1d8c3488075004a00740ff86f32f4a0cf45f745418772046c153854101f61862163c00d00be337c68b9263039d046e16385610236136415882a7003a00541dc80d509da18d407d8131036650ec0ff4635802a09b431a83f1028e29b456186fd0b8e11b44ca4635a6c610e22b5c4ed15050b1e2b082c70236136403a8107002a0ee42b58bd308da051c38481d08ac3046c16384eb09d200540df872517a62f7c0a394eb0ac207422a0c4eb09ca150431a474b828e2f4a08dc4d905620a9c08d82d10e9604c4047801501d51d2e3a5876b87b60ee208dc2c705360a9c169876b0e9600543ae800d003a29dc272811b03462baa3a5c0150eba051c3a584e5150d1dae14d82c70cfa0a9c16986c50cc6196c00a84d901ee1dbcadc858b03fd0b1e1df82c68ebb2b242728ac48dfb00749af833c81d703ac00686fc8eab1d5426f875c8c6b13ac2728d0e858f1b0c33e84d9002a1dec2e3876b0c6a023c163477b80ea00941a5476f802a03ac0a380150ede1d742718c448edf13b42728c408ed7171c3cf86348ebb005462a81471a351d5600a8c4d028e344a3a5c0151516051c56442f59f36407c13f8ed2828f0bd40a3801d0e96580c0068753a9e629ea3a5c9e90cce1d2c0a381c7078e00741bb8577275d1d360068a4c8e97051c00680150e965634a798b0a8e97051c006801d002a580c5ff4725802a))))) (q (q (q (ReplayFast.packedGroup 6 0x6260718ac30b9614442c48a6d0b9205a41c08459085e12e4911834907fa45cc0338ac1159a231c334857b144e215463d40a594da2b2c5588aa90dfe15c428685890e8617240718f17054639945618145117a231c4618aa10b9a12e43ed887100ce14740fa83fd15024db494580b308d212b426c84fb014a2b02071ca6d275a231c43887db117a45640e085c50d3211e43a1936d01c60764564814504c207d4540955b159a1cb40c48aa90a1a1bfcac99618831306242c484492c1d098653693ad118e1f6c0e0967508f202c49ac88af15522a8435594ac844b0e5c5364203842209bc19e407f94f201fc53d407b80f62b320fec07b0b322b3200bc9c705ea369c00b823b074d005e0fe80171d6e09fc7bb401783fa33cc6d389c7040609fc7cc80171f2d080e6d389c71da23af400b844483fb369c4e38ed5201608ec00b83a7202a10dc1d18f7c837f411490a903482df1a2433e808c823f25c40068a1481e3003400a8387016229e43a1958d07e2047c0788a7a823f06440068a79016229d41538e99155258b4084c5810b964fac3779163050d03c61e48787205d02c63a68a568103016c013407f8b7601fc006925514d501fe03f81a323e2087a03fc1a32be6294a03dc07f159601ec0d9807f80f6007400681a314f101ee00a8765037e29da01dc1c70e8e229caad402991d6003446f401780ea18bc14f400b802e002c03a862f0556014c195829f002a00a2005c00b002e144432885150e21002e0058241001608fc00b8511262615642a7846509f6126411c80298f1e393472a86d51be5002e2888017262615642a7800b005200ec0b7846500f613ec3c78e4d0e66397201dc00b0052005c22889e68053002c28880170ab2156c2a78289007600a417b84150cc900ee2ac854f0016005c28893130932119433882970442024428983d700fd002e3388511002e145428b85590a9e002c1ff830b01020a248a8803a8103145c338851500160c2c00b80510ab615741958081052a1b9cb9282cb25bd020611e83610a2e19c428a800b04420c2a005c017089e14440289313041e169c28a859d0a9e0bec317808109560fdc1eb87870ba65f14005820081030a5414b832a80531444014836122a213d203fc1fb276a07fa03dc511002e4c4c2d3859d096213ec3c78e12802f01ec00b8343066e19c200bc08100fe005c2ac854f047a0a84231811f1459020603f8081024a139a040c081009201ec03a801701620d84370864b091d02c6110807a8103005ca12407f80f600ec2a78559044a01ec11d803b80ea00ea03dc511010207f408480f1008601ec3138601047e01fc00e8261038a0a9a03fc2030a4e12cc6b4831f1ae501ee107808101e2010c2ac854f048611741b6829300f600542d585a70a2e1574102807f004e02c405f8537040101ee2d585a70a2e01ec08a80b1004d0db628a8511271204240788511047e0db42a282a886db087c1bb8e0681e3153c2ac84630c8a14542888717021215741b690c501e214442a286ad09b90f5e2d585a907ad0db62a785590482118a078c54f0ab2118c22f8109010200541b68293041e16ac2d385170ab215741118241218a07fc10280f1023202c21b6c6450ab615741168a9b06da1a1a293c2031b360c7c72844b38d220a141018d8d063e37c20fec5590a9e07f2112c23d08c502062ac854f010207f611e823b08c502069c2820f0b52169c28a85590a9e0204231864507ee18b414a82ab0d1e38bc28a8a0d0f0d02069c280170a2a14442ac854f048611740908a2d0556089438b85111c3a37b48ca86d51ca1005e2ac854f09ce13f427d8017010207f4316864508c60f36048820483fb020400b84e709f6169c2ac859d0a9e12cc300804308c608f41e64081802e139c27d84fd0b4e145c2ac855b0b3a153c03a8527096614e42318043047613d404880810052008417b86650b56157416681fc8a7301d411e84f5005219ac17b452780ea005c27384fd094214e411e85268a73139c2508075002e13f42ac854f08c608ec293c79106c1141601484f59ade09dc6f643cd86321e3c1e640178b4e167400b84b300a6139c27d8526802f083c28b85590aba153c00b84f500fe118c28282412189149e3c78e2e8a0b144428b8221281513d627384fb09fa0812273c5590a9e117c121845c89bb2d640068b08893b087c59944539dba1b3c770429b9f46114c7e341d38456029c1fc829b03a5123e32a82d688b305a4c124445a01609fc76743ff866e56820bac17514ed0ab636f95c8854f2eac10fc00d043e0a9c5c08a5b07fd087e0068bb7001a11645da84450d620ffc1538b81004a007436186bf17620ab41f1958d06f62ea4247849d05c21a6c10f81f109c61bd437f8bad0a622eca24ec6e301a20c1c2958622891f00341538b8108b22ed4156958d17520ffc00d91770be217d41f1872d088a1b0c5d886bb0d6200745d7869929d2137c5d68e1907ea28ec51793a30c961e7c3d8861e88b300341538b810bc62364a7983fe888b0ffc215c01b2bcd0ffe00683ff17720a9c5c083cb0e510ffe00682a717022ee45da910705590cce1ea82d2854f0034534800d06662ee494f870f03ee07cc5da8afd0af25e1c012857528060a9a199cb7303ee1e3a153cbaf06662eb213dc38b054d007e13d85048027007c00943cf8326) (q (ReplayFast.packedGroup 6 0x18cc7808f89112e046a1a0c053056d0b460a88001016606bc1df8fb300a609de09480b682a300040d780b30d220ed41df807705cd0006059823b008604d40298243035e0efc0008fb11f661b547c94001847602cc0218001026b01d43008150800308ec1df80011ef6090c7f28657002a014c7f483410bf61b4c77b8fdf022a0d82000c23b016608fc09a8243077e09dc029834b06820004168865728f60b8a1b0c4c9079a1422168c27700a602641df907b0cee4dba000c27700a602641df800d028e0fa4168907b2a86200440291310f7208bc00080ba85a31b5432b905912f60b44780434b84ee014c12183bf1f0e1b547c44135835e0efc7e18f9f04ee014c15b9025048604d20a8c1af077e05447f4848b1d950d0e03a83bf16e506be24b81ae86830d0483e907b0d963f92075c03501d50d06bcf8fe90d8e1b547f5433d803645da199cfc71bbe3f3217fc6130c421a94108422985d257cc1bf83e30dca5f4c17f8431145e121c114847e8657126c02585ec864b0e6c9ee82bc863f1a0c87a43058b02172c00a825d0dc60c1c182431d82a23f42189ceed0daa3baa139c27305860af2185c03d2f5d0c2628d904e86030c0436b840e860340ec36a8fc685fb3f2c82286cf20990bee76e8dc71f910bde22982770d9e3ea212ad5bb00dd070636986d91f9506be12e83b8833300543a581d082eb042c06380cd0b2505ce0d7914682cf11e490a40fd83220c02056c4ff227d0286580805f16b5019603281c10681019612a8b84803f02b402983bf003a01d41dc80fd01420c4c09e839d00ca0be40b982b70082013c1738053077e0074189839d070e01d400a820103b6007c0b38f47063a3ed20b3c1671cda3dc40cc8f3c82cf0c7484188d51de1007e8138f591f3e3b5ca82863b003d01961dc83bf003a0284189839d015a04f40298a1f02ea158c17b816700a601d401280151b1e07fc17382b70806042c03242f780ea009400a8201233e15cc1024175877e00741898395002a05d4996820082eb287c1df801d06260e54056805302ce0054ad581fe82cf07cc8cf811702e902861df801d00ea19048828167015a1c542968f3319124b3c1dc8053004a0b94050839e81fb0ee41df8075004a007400d80fd0626190425a40fd872a12f2056c3bf003a362405683bf01f908b604593c080930124322822c815b1bbc1de40a1814202b415b42039c02080a169c3d10f090ac617282d2850b0ddc1bc8b00835700ac0364179802a2f4c0d98bd482eb01d4ad0839d228e0ed20adc0cd056105460a884971dc90546142849720a104060808d2317aa32fc0ad95190e2a00541b581711e3d040665f8bd529e62d740a8857f06f22b2c0fb871d248648fc19285350f921e9c1e2881d116e32fc5ae837917aa054400d811f098a040437a83270e6e0854333866905d20944047834a820316042e5963b27d6380206dc7410d321072065c175001a1d72054c0a9013e0ed2026c3470e2a14b400d85110bbe036c0bc804d01960284023802502020234327829682030ba43a482e481970aec15c85e505c901361f183472b12009432383d127e64fc438a851102f2006c08085df01b6360427783ad0d1a1a943c782e5009a011c06591532f3a07d4b9a404d8a22036c1a382b3047e090402683df05a613342b481ab1a9105e61a3801b004a56240bc864727e60bdc17d862504ce0a44ae295e707c61a9427f82cf2e960bd217dc64721e60a74346833c85ef0d1c0bc93f3035e14ec0fd4179868e006c01281790bca193c0268267052d05e61a3801b02f2579c12e916304ce0d1c38a852d0202036c01282c3059a104c17ac3fb2c5905e61a3801b2bce0d1c00d82f52b12036c16182cd057a011c139817903f2571217ac347003604042ef80db0e2a1ae417a82bc815b02b486b42f58586579a14bc3e308ee0fec377962c85270b5c88d82d2835306a47f48feb0d923f7a146c3fb06e1036e0d78347002a1e3c06d958907421c54296882d020200941dc88f5092e0f548f0825d05ca18a41da83330d661b14265864f07f2177423340db868e06bc8a181390772005406d428984ba0cca140cf372176075a108c20f0422023213fc4a1145d09be5e684df179d0986140800d0d7906de3b184e306950626517903c81c7062407185e3061247c405240e383f601ee0db81f504c22ac4071807b036d098653681b7013a2aa40718acd1596017c1aa8aa103ea02c40a992031cf20dcc9a840e3813a2aa40db8a6d1596038c0fa80b1125a0a3433a40e3956202745548a6d159602949ac80b0813b06dc04e8acd01c6089204eca6d00be1d9404e8ab1046357cc083409d8eca06dc04e822583ea02c2071c1b70b02144400a85e114da23a439683e503222b2c11285f503162a844968ab101c62b0c75d8d7d02d656bc560866920760dfc89b84e308860c0456282fd0b49089647481b707ca1cb489f877f300208c45b9409d832a01ee3c38a6d0bc6041c058837f00f629b47178acb0bb62b3404e956526b212245408aa90322160489f94d10cba113c33785cb0ef1027603d8a6d0bc6041c5658acd0dea037c46388c310e221dc79b8aa9227e15fc390809d0e6a2a244b183c50cce02cc0a283670c0652b419c801909320892052c0a5031306dc10040a595962ac42f180a503ea2a040c494f30611) (ReplayFast.packedGroup 6 0xa477d8f61000a28b431c824508f240d4805803d0c7a3e0ca3494850fea0c3418d8441108a3c7417c8519080900b600080291df63d84002802f00aa1a7c5168479017a00b431c9045206a5ddc0378842805b00047c194690fea1fac422815d005a40d478e863d080a011c10e85191a7502f60008efb0d62001481e9731097605dc562405580020a3c7d3809b226a20044028c690f821f94822821b206a057481e84bb090500b6000824702ba402c7c19035063636da014c0011df63b7c01680291d16000402a8097000a3e0ca3487fb0f5e1f048b080e500db06544f2402980020af41248001005240d48228edf00da3a2c21b80bd2f2901b60008029206a0fcc7b090450c663b7c01a8097057a081c3588f8300b251a4a4287f5061a21fc09982452016535c22090ff2c2a1e1c09640298002411415e806d005209147454029800200a405ec7a900df43a401540298002001476f80291ec20154319916100de3c747c18035012e081ca3494850fea052443f406f80023d8476f9161032a015401a8005005218cc04b8207009e3e0ca3494850fea0c3405e887e80db00047b090450c663b7c01a806d1d163e0c0008f61201618cc01a8253290a0e8c78e94d7085a0e32036c00120163d842288f83290a0c6ca6b8031871a3c72016c0011df63b7c04b8001207a000477d8f451f0500161748004805751a47c14005800200148268fcb00560af43688125207900ae0008f830002045c77d80591f96001482694690ff61ebc3e086d105fa000481e8243024a000474581171df63b7c04b916107ea020c072400580023e0c00081171df60164add8001006205640168125057a191476f812b1d1600ac32d81171df6016403682412016066c78e80050db900c6000802d024a3b7c0958e8b00563f2c08b8efb012e0ae415e815900b200c40368195048208840ad900b03363c7403782e31016082405ec13302d901be000817880631eac3d787b510221dc41e1402d8002056408b802d0262090c15e402d800240f40ac81171df63f2c108811d1d1605d406880cd018e02f40378f61052a19147d388970f52202c039943d05c600c401690351e3a181c89d824120160dd410f83e7032653ea037c059005e01bc3d487ab21d21fac49e40bd800202f20bac001207a05d4000811d1d163d8401781590cb6045c77d8059033209520cec64104250666000842d086a438c81a417580023f2c08e8159022e3bec02482410c8a402c170905102ea1e1a002c0010c8a045c77d80590bca0cdc8278ff5045e1fd43fd910b0f5e5cdc002941f287905d6000830d1d160844a3387f910460df40cd8f1d0bca0cdc7004159800241140ba8e8b1f9604ac0ac417987d20b34815417580023f2c08b8efb25361fec3e087af00b2019c0ba8edf02620af404b97951b8a4584072842d206a06540ef911d09fe07fa0bac001024a056636c903c822f046408b415180ae08da0a6d03d024f1b447e541178002045c08582b9207a3f2c1678126828f1bfc2e094e6826b00042168437083240d2052c0a514d904b60009050814b03fc006807b014a07ea093c6d12099046e09285f6822700044f0872d214d03fea7980d58002481c0fd40b78002505a04ac00128390226000863680ef00046df4075800238ba029c0012085006600080188087000404a401f80020c7200ec17b024d00568a496f88003125c000829f00a500060448001028a005424b804300ea00941df801d00ee03fc142801f05ce02dc0a680d506ba277c0ba40ff808607cc00a40018002022616f8053802a010c0d783e1163d000600a804303e601dc24b8053008600040d78075004a0efc00e8285003e0b9c7888f931cf63fa40b888f50a3202dc15580d1228e100c0448f4d02660ebc01789771faa1fa41f990851a8a10d477b810f1fbd02de00083bf0086125c1738e7b035e3e4c02983b51d96090404c802b1ef63f942cf80ba803f125c00081af077e3a0c7cf8fc3054a0a7c76b801f1eb202641c8902080ef00541df807516e6076a00ac015003a01dc5c28199077e0ee438e81a323c2043203bc015028e05e200ac075002a003403b8107076230ea03bc00d03661c7400e889b1106430491281c50aee394c0a28015033a2362034d30f2a15010e0fe801506860802000c001016e0efc021807701fe3d6478d80390772125c0298077077e40940218f59035e3e7c1c3801f111e4084034880081ff125c0298043077e007407f8f7106363cd207fc3bf008601dc0008497054a03fc7a6801f0daa3dba07fc3bf0002125c152801d06363c440218077003e1b5479840438002125c155400180020efc07f823b0086090c765813500a60c4a07fc00100ee0efc76b801d00ea3ad418d830f1d4e3b3409e8d8e80ef01dc08e80fe810300fc04f808081ff005413540b7823a056203bc1af077e091411f80b7068100060d780b300ee014c00082b7048a044c00083bf003a03fc0ac877281ff01dc0898015023608143778159035e02cc0298001056e0efc00e80750e2a4fb4048812d01fd046e0d780b300ee014c00082b7048a044c00083bf003a05646c44077877e00040d780b3076e01da089c11300a600040d781b08227044c00080b3035e0efc12480b68227000405981af077e09dc1688151000202cc0d783bf00a60adc7b8907b0226))) (q (ReplayFast.packedGroup 6 0x6c60008ef8835f000482641ab800240fa0ccc0011f99064e0009052830b00048234179800240320bbc0011eb505d600082ba82d30004734408d800202320b3c0011e3d05760008e2c82b700041d9415980023f220a8c001209105360009008829300047e7413580023a32099c001201d04b60008f62824f00047bc411780023f1a072c0011efd03660008eda819700047ae40c580023bd205fc001200d02f60008ec68153000473b40a5800238c204fc0011d4502760008fa281370004739408180023eea03fc001200501ce0008ee480e30004825406f8002415a036c001098e0c6433f86811ae214142d9405b8002001478582791e1901660008f9704f23eea02bc69b000901560009010808f00047e8403d800240ea01ccd0900be2f2a018c0011c6500be000902e805b000482a40218da60012007c3e305e90016000800520a21e1c0528001000a0084017902b20a20fd43c3800f0062296c016403180023f2c0e0808d07d24114120900a801f0004002800f209a0084815800d14f20b0c7e581c105c20fa4822825d201607c4125845b15c607ac078402f8002003c826933d20a1008600280290002008401782e11f9500be0029817005b0004007904d05923bec1618fa701363e0c02c80e50f7e44c4a334021800a08040108005005a061421c807b001a29dc2758001000a4144710903d0a16141c2c59707251d00b60028204804300b40108005040a080403d800d0002001453b8195085a11e40488e8b242201cc81a87ab080e1fac55487e521163d844418221218229a4383856c805b00040109051001e41340028e211c4641141028201030a162c3c68775251e112c065903c805701fc53b4021801e0014010826d040201ec0068a7709da12142ba4021800a19a4136400f8002008481e81270002008481e800f047a423a010c005004200a605280e280430004015900b00523a2c0108fcb09b2003c358800d07d20fd481582e11f0651d402b87f50ff61ed43d7802d1dbe0a5405f82d6805b000400283c303563bec0ca81ec80570004010800f0d62090417e40298002003c01086b104860bf2010c001001e008411d8e8a8043000400780211f060a2c002823d208a00a481a832b00a2194476f802b026a0e8a015c001001e00841458005005240d41958edf0ca2014411e90451f06015c23c82c1074651d477d842d0ff6031420d87af035600340ca809d03f500a6000800f047a41147c181670002003c0108005047a08e426c820f0d62146c82883f5209e12dc283878d0c9e0b0415f842308e60f44aa94021800213640078fa7047208ec11e900b1d1641147c18057004251d43fd87af005200ac81a84371d3a146c78e85e5209d00ae000800f000a0144328862f227604d474e8f1d02d20152014c001001e3e9c11d8e8b1f0651d43fd87af0fea4424010823d03ba08e433c800508f206fc317849b1dbe02641318029058a3bec4bd806d22c100a6000800f07120ce418440218002003c150926f01323b7a007c001004200a47b0802b011a0af47c18659001e3a2c3458f4f206a51b410d400f80023e0c014802b01520af404680211ec200147108e23005e51d401687f500621b6c3f590351e3a5ecc31e904f043a0c3418a8ff5001e00e40f486730d3e12441d590fe8073000415e800528b208042788672805b000401582bd00423d84a3a9157008d00ae0008f6100563a2c0178021005200141608f83057651d404f87f50fd6011c01890350c7a087401680011ec200ac74580291f0651d43fa87eb000a008416082bb008e00c43fd87af1f4e19e432c8001206a0fcc42287eb00ae00bc1038247208a18ccbd781bf086e1edc2df887900e21c7c4bc40318936012c370402b800200f40008029048a402c04080211ec2001401582c11f060aec3c9809f007e03643fa849b0fd60c2c81a402b80023d843198029048a402c04082190fd200041608f83088e3e9a010c00100563a2c010824500020532010c001005200ac745900b01023d8400280211e3a00e4037805b2f6600c410e904f0c7a40d4a1985290a460924192405b8002045c7c140218002402c0158e8b025a41140a887e9029200040158e8b008200a4040805b00423e0c099813d1fea45143fa80bd221617f20a8c0011ec243a43c98f8282930924046412d80021b3481e40bd80023d8410c821d006a1a8476f40818002016c7b0830d08820c6c0128f1d008204f40108081057500c6000900b1ec2086c6ca8217206a4114a6b831b08aa00c2015c0011ec200bc05e806f00563e0c805865915da18f431d9035209e04b410b830d08820c6c2528f1c825b000408bc9291ec100ae000802b048e3f2a05ec00100563f2c014806f058200047b080291f0600bc15d809f02a2045c123900a80df00047a4402d817a402a015c001005900a6000802b1f9600b400080291d163d84017806f032a05447c140bd863602f208bc001000a066c05ec6db1e3901be26c800500ab0fd4102404780021f9410d904502ba40d2014c00100563f2c014802d8da240f2014c001005200fc015808d01463bec7b080051f060164a2e87f50fd600b410d897d206900b6000802b000a0e6a015c00100523bec016828f1f4e44d44009131000200aa01ec249208900b600086b1005a3a2c01e82491e8500f6000802d1d16) (q (ReplayFast.packedGroup 6 0x2f436b8008817b001400e8301050602f407782bc817b00140bf80f080db076c21a809c803f007c17d405384c2001200fc06d00a617d400f406d80a609ac002802902620b3c078405380a608bc03680bd2952049a05ec05300da00a427e822f0c96195421680bd058a0b440ac80a8817b01b4014811900da00a405e85010086014c14940bd80da00a408c8053045e05fc16b406d817a0ab40148a2f024e128c02980bd045e101c120862f00a204c432582b50a7e01b438881e901e6074a093c053145e00a4117846f05f502f602982c505361b6433480bd01520e8c093405386320894128402d80a61b4401642258d061a5a0ccc78d008502c605881990daa06120acc159024e0e8c05e4205a27e4c4a00bc1750472005a0fac23d0c8e02b20e3c657279d060e2f98a5081e3060c36b80f08307045c36581aa81e31b240cc40ef886a05da06ac11702b210cc0e040b18d961b1c0ac40af9dd23bfc82e8f6d012e18f407540ad847a563c117407f8556011a015c423003900a6014807f08b600ac1f880ad2b1a02c2056c07f08b600340568a7b079200ac1f881c70e8e53844678827071e0bb406a821f11ae20fc07782592e7a1cbcc0596ef05be088405786032b92023206ac07f08b60034056960314f500ae0158183155202b40fa80b1001a29ec6b28a78815b00ac03f845b29e602c4ac680f107e101fe03f800d015a03543908a7a815b225403fc00d015a01fc53d872d14f2593c10f8a3f102a02c203fc225015a00ac03f818315524754102407f87aa0fc488383cb01620e0c03f40ad815a08961bb8205abe6087a056c8b7107e003401580ad1552060c1f888f7247a29ea056c8b7107e003428c83eb07de02b41f881fb07961d4a056c00d05c2097445690eb1156456412a82bb14f61cfc53c80ad0ecd00ae3e8802b032a08120c1c18308b60c0c1124183839a17841ed81f5030616e418241838b02172c0068a790306015a181c37b032a08141818387032a1ff41f8845b01e30f940784303801a477453d42f98b0e0072173d2d700390b2616782c9045d0a9661b800d1715059e38a816685130f44181426d960a00345aa422797ea003468f40e381c6171429a8bcc82d302a40b482750135088e39086ff0b82038e3a094d325cd00ae071800d005507be09d96ae83bf14440059118811302240d1c461003902563c782a5003e0c6404a415b978200346704091812200720a5c2e70bcd0506633801c81ff0b9c12e875107ba0acc1dd815b0282097c201814a80f703fc0d181f700f503fe0d181f503be0f9407f80f10345077e0fb81a2836b19a418441a391f61e3c3e1838116e5052e111822e822719a403840ff81fe044c22d40ff81fe044e94f811303ee1c2a089c5e3022607cc3e141138bc6044c22d411b84d608bc32586a480731a64002401d803a046c01c814b302d00e600e814b007200345f18a5b061d052e00e814b069e00340da821f03460ddc5f081190222550438082fb078a0f1c49281f103f22ef410483050e2906d60a5834f003a00e40068be3036a2ef4ac694f3160506d601c801d001a593c5f141a3803a052c1a7800d043e0ddc5f095410e020f1c4928bbd05ce0a220a5c1df003a046e00681a317c102b636589c1155100e600e800d00722ef43b280ad07aa1e1c01740ad803a02b418883cb061d02b600e85e3062500e600e8313007207e41364039807200740068b03003a0034ab2834f03ee29ba01cc313003b0074619803903ee2b0200ec01d007207e4560403986222f2c01c834f1136220c87583151a161e3c0568cb5023633740a587432d164eb40da8d0703de340a08dd1e10b72159c68640ad9136220c875822723fe33748f08d0c803b0c545a98bcb03be0be466e8d0b2fee32d400e8d07063616042e581fb015a261408d431b97962d4c17c8cdd1a165fdc65a83992c9e343200ec5c3003a5c2217ccb5317965594686831513f2342cbfb9359196a341c2e585812efe4394958872d07c611d4070831b1d76283416d82dd05ca0be402b431b9a16340c34c890100090c5601c81fe862700345f0831113360f2c0d143119a1200345ef41a3861e0d3c0d1800d06221f0c5f14311801a2f7c2dd925524322ef20d1c00d17be16ec1888be30346087c1c0925513364d445de4311870623ea187c34f03ee09b208dc5810b9644fc08d812f02f90c2eb598f2f28720dbcaf3430989c600f2180c117015210d40e042ff8dee2f5217ed81711b2022c02142fb8f1e010a17cd6b3063d0006000833285ef00041804273800209ca168c00105ed0b3600082fe84530004114418980020622162c00105f5084600082108537000414d416f800205ba13dc00104f50b0600085b6857f000441442bd800216d215dc0010d51097e000825e8573000433d42b580020ad215bc00108250ace00086e282bf00040af41b9800206e2155c00116cd0a960008dc2854300046ea429f80021a8a0bec00102f90a3e0008310851700046af4277800248da135c0010571098e0008dc084ab0004be8425380023c4a124c00115e108f600082bc84770004b5e423780024f9a117c001056508760008eb88433000470e421780023d7a104c001208107f60008e2a83db000481b41eb80023b620eec0012071076e0008fa0838300047e241bf800240ca0d9c0012061) (ReplayFast.packedGroup 6 0x7c23c869909d20624110817d023a57920aac0b102de0d7c0b5801f0dfe09145dd837b02aa059c0f8820882ab05541f1800f06fe0d9c2a190d5049d0916bfd816e82cf049c100812302ed05560b7819506be1c3c0b8870702aa059a0b7c22502dd08ee01581a709a902ae34d80ab000908de33e8604846b07e4100815b03aa05da118c00b0c1108a62c2873a844b022c07789810085087e3ad801e842303fc07b81fe83f707ec07d80fe8417041494b4203803a53dc0eb41ad80561342014c1ad0051069e0d38028811f023c01440d181a200a2067c0cf0051080627f802883f713cc01441f989f200a2087c10f0051049609280288217042c0144129825200a208ac115005104ae0958028824304840144085810a00a207dc0fb005103de07b802880f301e401440f981f200a2063c0c700510336066802881930324014411d823a00a2076c0ed00510446088802883ef171497b403b8bb200ea00bc01704d5051e2b8814683e70c3419040238476097a009c0230025043602f810c82e70cb40b941ef885a106a0f4c42d082d0076232801c83b7117400e41d788be00720e9c407003906de205801c835b13f400e41a789ee0072047c08f00390676335801c8333103400e418d8b0600720c3c4270039060e212801c82ff009413e417799be00345df416f9686003457f416b8a0630920b4cb57001a2c1a0b2c71916bd03d607a8ce882c727f4006895482c32814006895c82b305844eb414f940200344ac414b941200344b040db81b6007a086c10d037a178c0a5800b1b2e080405981290129052e1ea82b3060e097411b85b9021a15dc9399815105504362f182330aee178c2de85e9110643ac086801f2e725d6c37a800d03321d140ff81ad23ad04c60068c15003e062c58b412f801a1c3cbfb8b42824f007428080288117022c0144123ad02007a08fc5cb001a10bc3808356823313ec00e410185ee001207fc131005102a61a9926706b50056028822b002901ee11e804f8486002a00fc029003e1e1c054800d009e349c0c3872101fe1d8c0fb80fb09f207e438e913f041a2d7469186b1240a0bccb4e8ce6809f007c0c380a9001a047c2f1805f0b7a1c7445c8ce70052164446c401f809e007c41e404f8ffe02a4006801f05fe07fa00fc0a9001a00a400f82290201007e08c83fd003e01ec38e80a9001a00a40fc8b5d02f613fc2e681bd003a15ec08081271a4644640a9851f024623041b980b3262e12c402782ea824f00a4054800d0202047c75d847508620ba424341198e5a02a4006802909fe1734080811f0232348c09184ad2842002c06841238152003401481f916ba054c286801f00f61c740bd801d0cd217642bd84690b5a11b43b181b70842579c35884bf10c2218c86093790a9a1cc479b411989fe17344e294ad29a2058c19d8e370a4226741f3401f805202a400681010bbe047c2c385010232173400f81c50a22101c75d84cf02d611d4194827d06624a5423883fa803f02a4006811f0052046408081f90b0e26340fb871d16ba049c059808f0246102400f843c8247023c2e68501029e12b4230814b0d021a5a08cc02903ee02a40068d150b0e00a408085df023e1c740fc8b5d0232048c2f88127038a1444bf184752c9e0f8c6738335141a165494a818d07f611f416e82db04b2099c16f820a824f05ec2bf81bd0bb214346da81d702a60a043e988c10e6221d41fe808f083e060a091c0292f4e16848bb4119815200340808d1501721a9c01440ff830e02a42f1800d03f207dc5ae871d067e08c467340ef83f200a2054c0a901de03fc38e802903f21e3417e40ff815203ce0f9802881df53cc054cb0d17aa047c07780f302321c740fd83d50152048c0c3964f024e46ac41c965d01fd049e1538b0d02f62f54261869517f2019c00583048247441c5ea4119816203ce077921903fd03be5ea8bc701de07fc079818707920f843c6802e81e70594077cbc7161a2f541bd802903ee1ff438e40bd848a002c17240b183ee00a2054c3752be60a9a04dc067046901b61348030803328bc00c405b8b160072018c16f045e023401882d71fe21a842e940318c3a185430686210b2a05bc046824d04a20b541b183652b921e1c018804700ea112c016405981620012001cf031dde3e2ca3296050005014e0918028809304bc014401f803e19ac1b78786803f17cc2fa878722960dba007c2e90051002e01482e9003e002c00784a7145d003e17d80290016007c2ed804900a6022431f8a2f063e43d413280cf019212a40fc82c1001e19fc194801d099e07bc2c381f708be449c1a6934506b2094c24e821f2a320a9c60a97fb0551014e005827f003d012600f800b0c9600a4085831904b60b5a007c30102d2098c036843504ea05da005c029000a03bc00580f105ee196c871800501de0bdc05e800b800a02a434d800b0f1e07e414c8b5c8017014c0078531032a001407780a9003e0bdca37866d01e2196c06482112362016c00582410092026c02c81ef066e38043c685f1218d026e34482710512069a02dc211011a05bc13980d3034e0c1c101400f803e0014077805305ee03c432d80c9019e084402d86892362069c0ce800e80b702342f2824100b3001404d805b03360162054c0432156098204dc0a904f2026a077c125003d02f600e80050602)))) (q (q (ReplayFast.packedGroup 6 0x54a049c05b03f2002c0798111023a024cb98412f83f204ba0a9c10d0156017c0068c37044e054cab2810482a7016c005812b025d0436055800d021a346411392c7003d043607d805b03f2003c1188067010a04740478079056a04342e6973108da4a4c04984ad0b8e07ba086c05f01e60f04133802702a604341e2832282a700343b48c3502a63a5a086c181038902ae00f810d037a02ac8ef81c4815704340bd81bd003e016c00685810b96055c3a7875100125dfc87281e1276203841e2816701560b944458201034200e468741678b5a07e443384d282af016c2e58581003e00348bb85f52c520f8c23a95e70156281c50682e52d661de4080410d80b6017c0068c3703f203ec92486c32bd1040e1ee802281fb003461a826d0bf2079a079c2610335026e0e994d08123074ca56408384ba002202fc0b100b7020c04d809101e6020c04d805b003e017c00584b90b72051478b800881e7017c28c8715003e1bfc073c78f00dd026e04d801f00be1bfc2b7927f0b860034073968b0012204c39082330b723302073c0f30136017c2b7801f24fe020c0068cbd0d6a199c07394f31a5103ce172809b8016022c041c083001a026a050c6110011017e041800d00be026e05081fe80bf003402f8d2129e6003469480f303a2041c00f8229070204a4a3c8349012a041202fc05f0b0a071202fc05f001a15dc00f80fd0012557421d972b0dea05140e2809b232e16843c7874502ae45dc163409b821a040c00440838136020a07ec10d0389020e04181d1001a284407b82fb00f202141f080fc82b7060c00e41598aae15940ed4119ac2a0022082c5b9001103d61ea8008816b00ac0d381d6812713c42368237167500a608c82e6801305bc0ca80090e1602d40148575110a21dc42891ab003e16ec3c7837b237e19a41e9810526f21c840b5835f0126072407a41058af258d444291ab10ee0dec9b086ff2186152c374873680530024014947702dd021e0058609003500a6014815b0056069c0824029801205bc0ca8c2b0b5606442f0870b09ca4aac440915902ce00a42b4872d031203d2014c00902de065461585b102f21c2c27292ab1102217c2d785a307c2021c0c88159083e061c29b92a902ee06dc01480cf095905e635886b725ea03d20b3c0090e1605bc2aa818d06be5c0430d870e81b711b40d640b5977605bc004870b0137065402f81fe8013036c04d80f5016a05bc0b3800902b600ac082816b072605e45dd410584160414ab0417981b6026c2f1810702ab023c118400982ce026c07a816f00120dec5dd801f0f0e4b1c89f835e801305e404d80db05f2059c07a872102de15fc05a85d702aa02c4007808f02d6002400e817b0db2107c0d28d592349055604d80f50e4205bc05a849502a905e604d80f502ce05e4455915903134bbc00f41798cce026c07a872102de15fca8f87350f0e44fc0f14167824e036e06d809b01ea05bc334801f0f0e44fc058835f02d64b1c22b81e481b719a404d80f5040207e40bb80db02b502d604d80f50e4202d41af816f02ce2eec64d870f00ce08c20b3c09b01ea05bc8838155816205aa097c787227d02d600f809b01ea1e1c11a913e8137055404d86bf0d86056c05a8167025e074c3cb81b4825f059c0ac8155013602c40b585810b9652b48c686f5009a04bc75d870d141904be00f816f032a1c3c097837907da07c45dd41678136055405a801f0d86056c35d86b102ee53a434c81670d4a00120b3c5810b961de40cc80bf811e068a05ac09b003e1b0c0ad86b1024e0804a748176813757442fa81550b96026c2c0801f016a02fc0bb869902ce137c0ad80fb0475059e0ac830b20dd02fe05a801f2ba217d40aa85cb013616040e994ad231a01340bc816f016205ac0bd815506f62eec03285c9031102d600f95d102aa026c0b780b102d605ec05a837b001e059c0ad94e909c605dc05f95f482cf007cae885f502aa172c04d85810bb603ec3fb924902ee16bc34c84e91bea41ba04dc16f016205ac0bd815504a60dec0cf8201049e0b94068809b03f603fc0ad80bf09c6074c0b340bf81c208042c085cb017e074c21087050b2d02fe2c085cb295a463402680be813705bc058816b02f615fc03381110d2a1fdc3e6815b10a6026c36886cf249e023a04dc16f0162026c0b5424f80160b8404d419f82ee067c34e819a833f05bc129837b04aa10ac0bb81550b02007c34c82e50b9605640cf82b70982408c3bc8245138a030c127827d0e1a1c9c196915e84ab0b940aa85810b9604942fa817d04420cf2129c0b102d605542c085cb02de06545dd8253227e080402481250256007c0be800b044204ba129c0b100ca2eec0b7816b02f605542c085cb02b206542fa801f0b9204bc05a818902ee1a640cd82e5033e13043bc8245049e11d413e424f85ca06742604245844201b20cfc1590615066e5178004831315fc0e994ad028a0624005806710e50626068816797ce579a05ac16f032a2eec058816b003e04bc2fa806502aa16042e58159001e059c0bb8ebb016a0624348869b0442034411e40b582de065409785c902f635840b7857f2356067c03380b50bcd062633485810b9615fc0a2915f0a661bd41fe818910ee214439b87350336151c21f41898b921f8c46193b12cb61d641e280d1053e1cfc1694167801e) (q (ReplayFast.packedGroup 6 0x18e288852f0f2e20b42a8808106a1004e1f0801280bf00740004013803a00cc009805f008a07bc047405f8022094402f80d12af9017e00e8011047a006c11740138022004c00e805f003600ea02fc22f02160b5a00dc29d059603fa009c01d0066004402f80ad0022017c117825d04ce0ad411e801d006601b400084930b9e0114288824b00c2018cbce801b09c212040098317004e16cc03e855111e9006e28885df07a245d48a483e70035018e12580610b9e01142888063232d020609f865d0425018e1f184e109020ea46d2821322921544416405f81a2017a030c5230a4a009202fc045003a00cc061808e8093023c07f40338c92190c260401d802201240dc801c804b09241ad80f0803b0494024823d0c9202b2008c65100a2047c008801d0402030a00ec011024e047a00ac06f0126075406040118442007c078822501fa1c040088715025208843288051023e00cc00881ef011e009409193130f0e006c06882e501fe1c5405885db03be083c00e806300be14ac8a480150e4e029c6d24025833a056a008c22101e2089407e811f05ca048c00882af052a042c08082410f0e4dec0124011823e0884172812300a20894040823f0482004403083070211018607f820f0f0e018407682f480c31ddc000c06100021b64368818480230884172822503be014408f85db0ca200cc09185f1025e083c8b2817f02da04f4008872f051a0f8c3c3408182620884078822501fa047c172808107da1b640a641318442089408f865105ca007c078870101fa08543338737115a2074875813122be4414147875b0dae0fb2098c0f1028a0c9a097c01f01e21c0407e861d2b124594b9a8685105e1304094c2410265048e328805100665f14102411f8f1e08841128043047e015407e80f0822f01c436a8046821b1e3c0458042820f1b0c037400d87a21e1a001c00d000502be00680ae81d7003407540fd801a0a12079c00d04dd03c600682a681d3003437c40df801a217206dc00d0ead032e00690e08177003405d40c1801a2f3a05cc00d17dd02de0068b0a815700345e9409b801a2fea049c00d179902460068b0080df00345eb4067945e0ae2030c001007a1b3c0d5405f84d6130402dc2cf01fd00ce17c858103dd00ae02b801e804b03c4811402391e615a2006c025001200cc02d80230b9a00ac00695190e2a071400f857101be14342e1806f03fa22f446380e910e211a428e83fd0bea4a14544402580b600ac2f1810729e200cc02f802b001a05c4012801b0e2a071400f827701822ccc8f283dd04ba0aec4348c1521ca4ac41729576806701840158033004a016c02f83d906090186077805a8067016c011801f001200cc04d88db012100ce00f80090e86172402d80230b0214642e684790cd215ec019862b2d6658ec31884110c9e001437a81bf042e1a4c51a83f3040e1014391871f10f900ce015800900b6008c00f85810a2217342ed8033283e197430b882d050e051409c93e9023e258a019c0250056006c02d8023003e0034b14820101de06d465c818b16ad009602d802b0395008e02d80670b96160401585db001a007c29a80230d3200941ab9531000a231c6fa95870fb637f2012c023003e1a6404940238056016c03385cb0b0200942f181070036008c00295732d6611da011c02b00b6178c0068cb7020e007c033869100460184a7980330a765fdc61a406180b600aca7981088047016c03385cb0b02144402f85db04ba0f7405580230e5a018415840aba7f64f740ba409380b6019c2e585810056176c00295871bea457c09d93ee80cf00ac006801f00ce32dc34c800d005632ec02d85e3020e1004a798b3280cf007c015805b0bc60d5438a81c504ee53cc0b8405f81e6007c2e4802b00b61a6c002853f00be03bc09881bd00ce231c3ed81d9028a030414381c480cf016c077802b003e1a6c002853f27e2178c083801b0b9a172400697232cb60024a8c858107ba057a01dc0f1000900ae118808f007600ac02d80ef00be0034049800b0a6a019c08e812b015630d413680fd037a05ec2be85810b9646444398145295a321406140ab8172136c06c40a980120974046409384420b9401d805b0462047403c8085056a08f4117826701260b94110803b00b603bc1bf81f50151024e2c085cb2d660f9c06194ac80cb0f74004403b80760b9402d802b00ca138c01d80d104020c34006811701b2088417194870195019602d803b01a20804015805f0b72016c00f85c90b9a1754006800900ca1d0c04984af0962074c23481c50a1a166c1514093803e1724348805b0baa00243a1875f118e1f6c94381450122007c34885c90e861d7c45e805b0b9a07140a3850d07fa2d2c074403b80b60804015800b003e04a408e869b000a00ec271808e807702dc18c829a8057016c077800d01562d5c01580f30b9a024a015c10d00b603bc00680ab16ae03ec0fc82e50056036c06880ff0b9a11b494985c7095a01140f7402b80b603bc00680ab16ae04345ac812302ca170c07d81f900be2c5c5aa81050ae21434a5d803b253a2134234854909a24934015412380b6003407d81f924921b0c236823b02462d52086c05b01de00340558b5701f607e42ed85810b96043492485af08da007c6fa803916a9043602d80ef001a02ac0978b568157016c055810d025e) (ReplayFast.packedGroup 6 0x12200bc00b015500561bb80548017171427585eb110643ac9d685c509d617ac44190eb00c254c40234005817a0014005824b05f5001600b800b0042005400294d122be16042e5864300220074067808d0bee05cc3c387270075001600b800b0cce008400f837301aa001434c807b0dfe1cdc45690eb22e60062002c0210009006601a82410015005e010802a8017007c010800b002e00ac00e810080170054025800b003e018417286ff02a219a400c403585ca02a2005c01f00c2008400a82e5006a53443c7800a806b008401a801e8097007c0308021002a08e411080f10e0200140a486d502a100d601c807a8067192404280128043007c010870106fe03c2010c021006618fc1208247015900ce010801502a203a4172800701fa19f40a486cf03250086010801501cd0086049808701d200540198021006a0524096815103da1b6406b8209024204d2019c03310c2021c00f8015009613a402680b30d2213a424685c501d20a7400e94d103f2043c05c931b08d6489c358876101360b643a18064809b0054104404b806a024c074808700da02043248127017d00d6049808701d2009a019d0eb0d22087a013c06d015d0086049808701d219240274015802a00d401080e9012a09140574021806a0054120802b020602cc37a83730cce007c39b88b5231622b432080cd004e507c061860b105a196c4e285190f1e00840d48f7120c213640fb87f0804f00d400a824102060234051824b01e6190406680270e2a322417d8127227e0a5c3c34027806a00541208103019a0234051824b01e61bd41b98667003e1cdc45690eb068e0cbc17d86410dea049c17c803b0e1a035408491730aca061c0138033028500ee069803a806b091c00a401780ae0b9200ac017002a025401582e50202048400e804b006a0162025c1f9034e1e3c15f4035ab1220b438a86c5009a00d200ac345002a0b940258647009f01b4040404b802e0d1400a82e501e603340638385065e0d1c02581ff00d6009c03c825080970d141b9801f002e005417283470dea006402e8669138a1cdc06a88ad21d645cc0504019811e094200bc373009e0d1408182e501d2006415080170f1e012c334812700cd013e04a8715105a562401582e5020608fc008810105f601640fc94ad009a1b1201ad4ad05f5008600f964901b9001e07480970c66001c028829d0042036400e81eb04361fa4874929b0439001e027807d022a025c31980e9053a027c01a80eb000e071c062404f819603a41488667009e0002065c021022206c204bc683022e03a414e83190042032c7588f691e7603fc04b8ef281ff044403e40cb825601f6333807c812f00dc64a80ca80fb03a418c829104a1014604b80ea80431b6408d802101d20a4434181170381013e0748291009d012e36686d3035e0b0c08d86d90da613640c78fd3059e012c11e865100a203fc061808e8097012c051807c823710cc26c866707fa02fa08bc64901010056030801e8007000c00a40c38006030a033c00300cd044e001819a821b000c0a7410b8006058a084c0030405040e00181f481c7000c07140ad800602b200cc003003103f6001811a81ef000c11640f380060b32076c00301e503a60018a2e81bb000c09b40d580060e92068c0030f49033e001817c8193000c89e40af80065f3a053c0032745025600195868127000cac24087800655e2042c0032871020600186a480fb000c06e407b8006079a03bc00304d901c6001809280d3000c93d40638006073a030c003145e015a02fc6c32c5216b40a0404381ea010a02ec003009607a4061864d22bd016e03485fe809f0a7402d404984420932023c10501e100260818008808b0f3c004404385660022020d613001100ce11580088053467c0044025870e458a011c7510011006e1838008801b53cc037400b822e0012001c00304021e3c09580428007002c068800f00060004006808901fe0044164400d80060034007800b01a20ad404780010bb619a403882190f0e1dd43bb86c30d7e01e404281110be610a4011400b801e000c00581010002096c324808f0cd2009485e801a804b03540da82e10181006e0018070801b003c006811105f50036006801b01a2157c07f401b8016047404a400d800603dc007800d01a201243c78112801b003c07b8003012a1e3c06780c90a1e003413881010e0601da006c3db039a358c2c94003801a04340068033008a1e3c17280d10c7e11e41088243011e507c329865b0cbe004c38d8be713460444057800309da03a2006c045001a00cc077801f0d22199c11080f101fa1c041b4400d808a0b9406882b50066174c31f822f04ce097400d824b0052003407780250d5e0104305941f011d010607780250b9a16048c8805d0162009c02080630a65010602e85810b9a176c297979d02722f9c8f9844d219d009601281f3008203c4016805d093d00a607785cd227e00a4a0f80850496182c016c28b0049006e02280d105ca08bc01982b50ba618fc07f801b0592004c5f382d3005901160078033009e18fc87a831f006100ce0198045023a002a022c033001e01ea019c0d105ca12bc008823c80270b9400e8033002201b400982d513ee0b6c314805f008a011c04382d2808f0074016c787005a011a022c045285250cc12582ef00c2018c1c5827b01e1))) (q (ReplayFast.packedGroup 4 0xc40578256802b049c0054013835602740d980d901ca026401b84470f6602ea007c0150005002e0058008801b00e400440038012000c037800f001a02ac00b801f000a1a64b4081130552172c2c0811900261b94299802529a1005e004800f0d62005c06094e9003d005e0018106801b0024006800f000601bc2f181ff002e28dc358876d0031005e00480e101f2016c060400f801e03bc00480910036000c037800f05f2007c34c80050e5a049c02f83e301da005c1bc815501e1006e2b2800300de0014b25400d8006003200cc4d70181005e2ef901b1c12029c2b486490c7e0562001c003044a0242007c0170011000e0048195000602ac0ff84eb0af25014440885f22b2006400793d30051006600480e101f20bc406040178016007a007c6b1001e065a001c0090eca005c06f801f0d32000c11182a8802f07e400b876501f61e1c10640178d6207e400487210eca007c3c3869901c644fc06d4009803e01c400b806300120894ac6807680130344002806101060b94021801b0032008c23b872d0c1a011407e80cd001100660388061020a03c407a801700c6042c086806907961cf4017807701de1e3200bc071002b02c4002806105ca0f843c7807e80170014005878f00a9002e00b8061001600143c7801506f603c405b82e50116) (q (ReplayFast.packedGroup 3 0x407784e905f2137c26c800f00c2171400280110c9602d40eb808502d2052c0b082a50ac61bec02082270386011a002c0052b4602b2003c00500c20474029800d01260a7400b4001801a0054003801b003201841728061000202bc3418012803701840498087004e0002003c0150032002c03080850cfa192c323863f29a200f404482e5000e03f401f80c7000a03dc016401980c200ca00ac015001200649d68743117a0024030801d0016176c2e285f5025617bc092815d014a07740398075057e11ec31f884b0376032200cc01b003203c200dc003001600141bb83ec80330184002808305ca0f041108121002f) (ReplayFast.packedGroup 0 0x3e002401c806105ca002400084e9011e002400180070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40245 : (runProg 6 (evenMask 217) (s40245,get4 s40245 0) p40245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h30 h56 h60 h64 h78 h80 h84 h87 h91 h96 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R Z7732 u64 64),(R u1 Z3 1)⟩,⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R Z4559 u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z1754,(R (R Z5192 u78 78) u126 126),Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z6522,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3758,(R Z7850 u64 64),(R u84 Z177 84)⟩,⟨Z1107,(R (R Z4774 u8 8) u96 96),Z1107,Z1107⟩,⟨Z1956,Z5463,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z6844,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4042 u8 8) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1286,(R (R Z4911 u78 78) u96 96),Z1286,Z1286⟩,⟨Z2093,(R Z5752 u126 126),Z2093,Z2093⟩,⟨(R u60 Z2959 60),(R Z7169 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4216 u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1442 91),(R Z5060 u78 78),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u107 Z2269 107),Z6130,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3261,(R (R Z7534 u30 30) u83 83),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R Z7762 u64 64),(R u65 Z30 65)⟩,⟨(R u84 Z920 84),Z4600,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u43 Z1789 43),(R Z5245 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z6586 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1133,(R (R Z4828 u8 8) u96 96),Z1133,Z1133⟩,⟨Z1985,(R Z5501 u126 126),Z1985,Z1985⟩,⟨Z2770,(R Z6883 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z392,(R Z4083 u96 96),Z392,Z392⟩,⟨Z1327,(R Z4935 u126 126),Z1327,Z1327⟩,⟨Z2178,(R Z5774 u96 96),Z2178,Z2178⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7264 u30 30) u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4338,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1499,(R Z5096 u78 78),Z1499,Z1499⟩,⟨(R u109 Z2316 109),(R Z6232 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3326,(R Z7598 u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z7785 u30 30),(R u65 Z63 65)⟩,⟨(R u84 Z1030 84),(R Z4701 u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1862,Z5278,Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z6658,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3875,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u87 Z1177 87),(R (R Z4859 u8 8) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,(R Z5616 u96 96),Z2018,Z2018⟩,⟨(R u87 Z2832 87),Z6967,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4124 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1346,Z4990,Z1346,Z1346⟩,⟨(R u43 Z2216 43),Z5827,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3108 45),Z7413,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 Z628 45),Z4444,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5141 u78 78),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2335 45),(R Z6358 u83 83),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3388,Z7648,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R Z7829 u64 64),(R u65 Z125 65)⟩,⟨(R Z1065 u23 23),(R (R Z4749 u8 8) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1886,Z5306,Z1886,Z1886⟩,⟨(R u113 Z2612 113),Z6721,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,(R (R Z3980 u8 8) u78 78),Z300,Z300⟩,⟨(R u56 Z1216 56),(R (R Z4881 u8 8) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2054,(R Z5710 u96 96),Z2054,Z2054⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7006 u30 30),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z489,(R Z4163 u78 78),Z489,Z489⟩,⟨(R u91 Z1390 91),Z5023,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2237 107),Z6006,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3183 u30 30),(R Z7457 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z746 u16 16),Z4524,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z5163 u78 78) u126 126),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6430,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3462,Z7678,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R Z7736 u30 30),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4563 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,Z5213,Z1769,Z1769⟩,⟨(R u49 Z2505 49),Z6546,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3762,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1119 u30 30),(R Z4778 u8 8),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1967,(R Z5467 u96 96),Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z6851 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,(R Z4048 u8 8),Z380,Z380⟩,⟨(R u91 Z1296 91),(R Z4915 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R Z2100 u120 120),(R Z5756 u96 96),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2964,(R Z7201 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4228,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1477,(R Z5065 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2275 107),(R Z6178 u83 83),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R Z7563 u64 64) u83 83),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R Z7770 u30 30),Z35⟩,⟨(R u84 Z924 84),Z4628,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u107 Z1828 107),Z5260,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),(R Z6594 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1137,(R Z4832 u8 8),Z1137,Z1137⟩,⟨Z1989,Z5600,Z1989,Z1989⟩,⟨(R Z2783 u120 120),Z6933,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z396 80),Z4092,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1334,(R Z4956 u96 96),Z1334,Z1334⟩,⟨Z2198,(R Z5782 u96 96),Z2198,Z2198⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7280,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u80 Z592 80),Z4352,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1507,(R Z5116 u78 78),Z1507,Z1507⟩,⟨(R u109 Z2323 109),Z6310,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R Z7602 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7789 u30 30),(R u65 Z67 65)⟩,⟨(R u84 Z1034 84),Z4708,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1867,Z5284,Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R Z6672 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,Z3879,Z277,Z277⟩,⟨(R u87 Z1184 87),(R (R Z4863 u8 8) u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2032,(R Z5630 u126 126),Z2032,Z2032⟩,⟨(R u56 Z2843 56),Z6978,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z462,(R Z4140 u78 78),Z462,Z462⟩,⟨Z1350,Z5005,Z1350,Z1350⟩,⟨(R u43 Z2223 43),(R Z5845 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3124 45),(R Z7425 u30 30),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4452,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1576,(R Z5147 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2339 45),(R Z6374 u83 83),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3433,(R Z7655 u30 30),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z150,Z3707,Z7834,Z150⟩,⟨(R u87 Z1072 87),(R (R Z4755 u8 8) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1890,Z5435,Z1890,Z1890⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6784 u30 30),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R (R Z4010 u8 8) u96 96),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 (R u84 Z1233 84) 87),(R (R Z4887 u8 8) u126 126),(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨(R u56 Z2061 56),(R Z5716 u96 96),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u49 Z2904 49),(R Z7026 u64 64),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z501,(R Z4167 u78 78),Z501,Z501⟩,⟨(R u91 (R Z1408 u83 83) 91),(R Z5034 u126 126),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨(R u107 Z2241 107),Z6034,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3234 u64 64),Z7468,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z752 80),Z4530,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1630,(R Z5167 u78 78),Z1630,Z1630⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6446 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3488,(R Z7684 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R (R Z7740 u30 30) u64 64),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4570 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z5221,Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z6562,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3767,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1125,(R Z4800 u8 8),Z1125,Z1125⟩,⟨Z1973,Z5473,Z1973,Z1973⟩,⟨Z2734,Z6857,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z384 80),Z4056,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1310,Z4922,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5762 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7237 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4246 u126 126),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R Z1490 u30 30),(R (R Z5071 u78 78) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2301 45),Z6194,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3317,Z7574,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3609,(R Z7776 u30 30),(R u1 Z39 1)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z4652,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1847,Z5267,Z1847,Z1847⟩,⟨(R u49 Z2525 49),(R (R Z6599 u30 30) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1141,(R (R Z4849 u8 8) u96 96),Z1141,Z1141⟩,⟨Z1993,(R Z5606 u126 126),Z1993,Z1993⟩,⟨Z2787,Z6940,Z2787,Z2787⟩⟩,⟨⟨Z402,Z4102,Z402,Z402⟩,⟨Z1338,Z4980,Z1338,Z1338⟩,⟨Z2202,Z5795,Z2202,Z2202⟩,⟨(R u60 Z3056 60),(R Z7286 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z605,Z4426,Z605,Z605⟩,⟨Z1515,(R Z5120 u78 78),Z1515,Z1515⟩,⟨(R u109 Z2327 109),Z6326,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3359,(R Z7626 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R (R Z7793 u30 30) u64 64),(R u65 Z71 65)⟩,⟨(R u84 (R Z1038 u83 83) 84),(R Z4736 u8 8),(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,⟨Z1876,Z5291,Z1876,Z1876⟩,⟨(R u113 Z2558 113),Z6694,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨(R u87 Z1194 87),(R Z4869 u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2044,Z5638,Z2044,Z2044⟩,⟨(R u56 Z2850 56),Z6994,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z471,(R (R Z4152 u78 78) u96 96),Z471,Z471⟩,⟨Z1354,Z5011,Z1354,Z1354⟩,⟨(R u107 Z2227 107),(R Z5868 u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3147 109),Z7440,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z664 109),Z4466,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5151 u78 78) u96 96),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6394 u83 83),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3439,(R (R Z7659 u30 30) u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3713,Z7838,(R Z165 u20 20)⟩,⟨Z1093,(R (R Z4760 u8 8) u78 78),Z1093,Z1093⟩,⟨(R u109 Z1925 109),Z5442,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z6808,Z2681,Z2681⟩⟩,⟨⟨Z331,(R Z4020 u8 8),Z331,Z331⟩,⟨(R Z1275 u27 27),(R Z4893 u8 8),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2077,(R Z5730 u126 126),Z2077,Z2077⟩,⟨(R u113 Z2937 113),(R Z7036 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4182 u78 78) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 (R Z1412 u83 83) 91),Z5041,(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6068 u30 30),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3239,(R Z7485 u64 64),Z3239,Z3239⟩⟩,⟨⟨Z776,Z4536,Z776,Z776⟩,⟨Z1678,(R Z5173 u78 78),Z1678,Z1678⟩,⟨(R u80 Z2477 80),Z6486,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3496,Z7693,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,Z7754,(R u65 Z24 65)⟩,⟨(R Z905 u20 20),(R Z4586 u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1780,Z5239,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6578 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R Z4807 u8 8),Z1129,Z1129⟩,⟨Z1981,Z5487,Z1981,Z1981⟩,⟨(R u56 Z2748 56),Z6871,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u80 Z388 80),Z4078,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1317,Z4928,Z1317,Z1317⟩,⟨Z2155,(R Z5768 u96 96),Z2155,Z2155⟩,⟨(R Z2997 u126 126),Z7253,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z573,Z4319,Z573,Z573⟩,⟨Z1495,(R (R Z5092 u78 78) u96 96),Z1495,Z1495⟩,⟨(R u45 Z2311 45),Z6214,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3321,Z7590,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R (R Z7781 u30 30) u64 64),(R u1 Z43 1)⟩,⟨(R u84 Z1026 84),Z4676,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1856,(R Z5271 u96 96),Z1856,Z1856⟩,⟨(R u49 Z2530 49),Z6638,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z1145,(R Z4853 u8 8),Z1145,Z1145⟩,⟨Z2000,(R Z5610 u96 96),Z2000,Z2000⟩,⟨Z2827,(R (R Z6950 u30 30) u83 83),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z434 65),(R Z4115 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,Z4984,Z1342,Z1342⟩,⟨Z2206,Z5818,Z2206,Z2206⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7292 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z615,(R Z4430 u96 96),Z615,Z615⟩,⟨Z1550,(R Z5126 u78 78),Z1550,Z1550⟩,⟨(R u45 Z2331 45),Z6342,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3378,(R Z7642 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R Z7814 u64 64),(R u1 Z100 1)⟩,⟨Z1042,(R Z4742 u8 8),Z1042,Z1042⟩,⟨Z1881,Z5298,Z1881,Z1881⟩,⟨(R u49 Z2588 49),(R Z6705 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,Z3898,Z296,Z296⟩,⟨(R u87 Z1198 87),(R Z4875 u8 8),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2049,Z5646,Z2049,Z2049⟩,⟨(R u56 Z2859 56),(R Z7002 u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z477,(R Z4159 u78 78),Z477,Z477⟩,⟨Z1358,(R Z5015 u96 96),Z1358,Z1358⟩,⟨(R u107 Z2232 107),Z5981,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3179 u64 64),(R Z7452 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4515 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u91 Z1611 91),(R Z5157 u78 78),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6414 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3455,Z7674,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3733,Z7843,(R u84 Z173 84)⟩,⟨Z1099,(R (R (R Z4766 u8 8) u78 78) u126 126),Z1099,Z1099⟩,⟨Z1943,Z5457,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z6823,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z335,(R Z4027 u8 8),Z335,Z335⟩,⟨(R Z1280 u27 27),(R Z4904 u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2084,(R Z5741 u126 126),Z2084,Z2084⟩,⟨(R u60 Z2950 60),(R Z7139 u30 30),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u43 Z516 43),Z4204,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u60 Z1429 60),(R Z5049 u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2249 43),Z6110,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3248,(R (R Z7503 u30 30) u83 83),Z3248,Z3248⟩⟩,⟨⟨(R u80 Z821 80),(R Z4554 u96 96),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5181 u78 78) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z6506,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3503,(R (R Z7704 u30 30) u64 64),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,(R Z7733 u30 30),(R u1 Z4 1)⟩,⟨(R (R u80 Z828 80) u96 96),(R Z4560 u96 96),(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,⟨Z1755,Z5209,Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z6526,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z178,Z3759,(R Z7851 u64 64),Z178⟩,⟨Z1108,(R Z4775 u8 8),Z1108,Z1108⟩,⟨Z1959,(R Z5464 u96 96),Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R Z6847 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z344,(R (R Z4043 u8 8) u126 126),Z344,Z344⟩,⟨Z1287,(R Z4912 u78 78),Z1287,Z1287⟩,⟨(R Z2096 u120 120),(R Z5753 u96 96),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 Z2960 60),(R Z7171 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 Z542 107),Z4218,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 (R u84 Z1447 84) 91),(R Z5062 u78 78),(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u107 Z2270 107),(R Z6134 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3262,(R (R Z7535 u30 30) u83 83),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7763,(R u65 Z31 65)⟩,⟨(R u84 Z921 84),Z4604,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u107 Z1815 107),Z5246,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),(R Z6588 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1134,(R Z4829 u8 8),Z1134,Z1134⟩,⟨Z1986,(R Z5508 u126 126),Z1986,Z1986⟩,⟨Z2779,(R Z6892 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z393 80),(R Z4084 u96 96),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1328 u30 30),Z4936,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2195,(R (R Z5777 u96 96) u126 126),Z2195,Z2195⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7270,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z589,Z4339,Z589,Z589⟩,⟨Z1500,(R Z5097 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2317 109),(R Z6294 u83 83),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,(R Z7599 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R (R Z7786 u30 30) u64 64),(R u65 Z64 65)⟩,⟨(R u84 Z1031 84),(R Z4703 u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1863,Z5279,Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z6662,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z272,Z3876,Z272,Z272⟩,⟨(R u87 Z1178 87),(R (R Z4860 u8 8) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2020,Z5619,Z2020,Z2020⟩,⟨(R u87 Z2833 87),(R Z6970 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z455,(R Z4130 u78 78),Z455,Z455⟩,⟨Z1347,(R Z5002 u96 96),Z1347,Z1347⟩,⟨(R u43 Z2218 43),(R Z5830 u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3115 45),(R Z7414 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u45 Z631 45),Z4446,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5142 u78 78),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2336 45),(R Z6362 u83 83),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3415,(R Z7651 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,(R Z7831 u64 64),(R u65 Z127 65)⟩,⟨(R Z1068 u23 23),(R Z4750 u8 8),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1887,(R Z5312 u126 126),Z1887,Z1887⟩,⟨(R u113 Z2613 113),Z6725,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z318,(R Z3998 u8 8),Z318,Z318⟩,⟨(R (R (R Z1222 u8 8) u20 20) u23 23),(R Z4882 u8 8),(R (R (R Z1222 u8 8) u20 20) u23 23),(R (R (R Z1222 u8 8) u20 20) u23 23)⟩,⟨(R u56 Z2055 56),(R Z5711 u96 96),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7007 u30 30),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z495,(R Z4164 u78 78),Z495,Z495⟩,⟨(R u91 Z1392 91),(R Z5027 u126 126),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u107 Z2238 107),Z6008,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7459 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4526,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5164 u78 78),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨Z2435,Z6434,Z2435,Z2435⟩,⟨Z3463,Z7679,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R Z7737 u30 30),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4564 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5214,Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z6550,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3763,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1122,(R Z4779 u8 8),Z1122,Z1122⟩,⟨Z1968,(R Z5468 u96 96),Z1968,Z1968⟩,⟨(R u113 Z2725 113),(R Z6852 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4050 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1305,(R Z4916 u78 78),Z1305,Z1305⟩,⟨(R Z2101 u120 120),(R (R Z5759 u96 96) u126 126),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2965,(R Z7218 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z551 107),Z4230,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1487 u30 30),(R Z5066 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2277 107),Z6182,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R Z7565 u64 64) u83 83),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R Z7772 u30 30),(R u1 Z36 1)⟩,⟨(R u84 Z925 84),Z4632,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1833,Z5262,Z1833,Z1833⟩,⟨Z2522,(R Z6595 u30 30),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,(R Z4833 u8 8),Z1138,Z1138⟩,⟨Z1990,Z5601,Z1990,Z1990⟩,⟨(R (R Z2784 u120 120) u126 126),Z6934,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u80 Z397 80),Z4096,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1335,Z4960,Z1335,Z1335⟩,⟨Z2199,(R (R Z5788 u96 96) u126 126),Z2199,Z2199⟩,⟨(R u107 Z3042 107),Z7281,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z594,Z4367,Z594,Z594⟩,⟨Z1510,(R (R Z5117 u78 78) u96 96),Z1510,Z1510⟩,⟨(R u109 Z2324 109),(R Z6314 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R Z7603 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R (R Z7790 u30 30) u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z1035 84),(R Z4732 u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1869,Z5286,Z1869,Z1869⟩,⟨(R u113 Z2555 113),Z6678,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨(R u87 Z1188 87),(R (R (R Z4866 u8 8) u96 96) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2038,Z5631,Z2038,Z2038⟩,⟨(R u56 Z2844 56),(R Z6981 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z465,(R Z4146 u78 78),Z465,Z465⟩,⟨Z1351,Z5006,Z1351,Z1351⟩,⟨(R u43 Z2224 43),(R Z5855 u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3125 45),Z7430,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4462 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,(R (R Z5148 u78 78) u96 96),Z1582,Z1582⟩,⟨(R u109 Z2356 109),(R Z6378 u83 83),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,(R Z7656 u30 30),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z156,Z3708,Z7835,Z156⟩,⟨Z1077,(R (R Z4757 u8 8) u78 78),Z1077,Z1077⟩,⟨(R u45 Z1892 45),Z5437,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2664 84),Z6787,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z328,(R (R Z4011 u8 8) u96 96),Z328,Z328⟩,⟨(R u84 Z1239 84),(R Z4888 u8 8),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u56 Z2063 56),Z5720,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2921 113),(R Z7030 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,(R Z4168 u78 78),Z505,Z505⟩,⟨(R u91 Z1409 91),Z5035,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨(R Z3235 u64 64),(R Z7473 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4531,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5170 u78 78) u126 126),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6454,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3489,(R Z7686 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R Z7747 u64 64),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4572 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,Z5236,Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R Z6566 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z189,Z3769,Z189,Z189⟩,⟨Z1126,(R Z4802 u8 8),Z1126,Z1126⟩,⟨Z1975,(R Z5479 u126 126),Z1975,Z1975⟩,⟨(R u56 Z2736 56),Z6863,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z385,Z4064,Z385,Z385⟩,⟨Z1311,Z4924,Z1311,Z1311⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5763 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7239 u30 30),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4247 u126 126),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R Z1491 u30 30),(R Z5072 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2307 45),(R Z6198 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3318,(R Z7577 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R Z7777 u30 30),(R u1 Z40 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z4656,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1849,(R Z5268 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R (R Z6600 u30 30) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨Z1142,(R Z4850 u8 8),Z1142,Z1142⟩,⟨Z1994,Z5607,Z1994,Z1994⟩,⟨(R u56 Z2789 56),Z6942,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,⟨Z1339,(R Z4981 u96 96),Z1339,Z1339⟩,⟨Z2203,Z5797,Z2203,Z2203⟩,⟨(R u60 Z3067 60),Z7288,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 Z608 80),Z4427,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1516,(R Z5121 u78 78),Z1516,Z1516⟩,⟨(R u109 Z2328 109),Z6330,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,(R Z7629 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z87,Z3656,(R Z7794 u30 30),Z87⟩,⟨(R u84 (R Z1039 u83 83) 84),(R Z4738 u8 8),(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨Z1877,Z5292,Z1877,Z1877⟩,⟨Z2575,(R Z6697 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,⟨(R u87 (R Z1195 u83 83) 87),(R Z4870 u8 8),(R u87 (R Z1195 u83 83) 87),(R u87 (R Z1195 u83 83) 87)⟩,⟨Z2046,(R Z5641 u126 126),Z2046,Z2046⟩,⟨(R u56 Z2852 56),Z6996,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z472,(R Z4156 u78 78),Z472,Z472⟩,⟨Z1355,(R Z5012 u96 96),Z1355,Z1355⟩,⟨(R u107 Z2228 107),Z5962,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),(R Z7443 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z665 u78 78),Z4467,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5152 u78 78) u96 96),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6402,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3451,Z7669,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3715,(R Z7839 u64 64),(R (R Z166 u8 8) u20 20)⟩,⟨Z1095,(R (R Z4761 u8 8) u78 78),Z1095,Z1095⟩,⟨(R u109 Z1930 109),(R Z5454 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z6809 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4024 u8 8),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1276 u27 27),(R (R Z4896 u8 8) u126 126),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2079,Z5731,Z2079,Z2079⟩,⟨Z2942,Z7076,Z2942,Z2942⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4184 u78 78) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1413,Z5042,Z1413,Z1413⟩,⟨(R u43 Z2246 43),Z6094,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3241,(R Z7487 u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u80 Z808 80),(R Z4546 u126 126),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5176 u78 78) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u80 Z2480 80),(R Z6490 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3498,(R Z7696 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,Z7755,(R u65 Z25 65)⟩,⟨(R Z906 u20 20),(R Z4588 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1781,Z5240,Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R Z6581 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1130,(R (R Z4811 u8 8) u126 126),Z1130,Z1130⟩,⟨Z1982,(R Z5492 u126 126),Z1982,Z1982⟩,⟨(R u56 Z2749 56),Z6872,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z389,Z4080,Z389,Z389⟩,⟨Z1321,Z4929,Z1321,Z1321⟩,⟨Z2175,(R Z5769 u96 96),Z2175,Z2175⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7256 u64 64),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z579,(R Z4330 u96 96),Z579,Z579⟩,⟨Z1496,(R Z5093 u78 78),Z1496,Z1496⟩,⟨(R u45 Z2312 45),Z6218,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3322,Z7592,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R Z7782 u30 30),(R u1 Z44 1)⟩,⟨(R u84 Z1027 84),(R Z4688 u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1858,(R Z5272 u96 96),Z1858,Z1858⟩,⟨(R u49 Z2531 49),(R Z6650 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3868,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1146,(R Z4854 u8 8),Z1146,Z1146⟩,⟨Z2006,(R Z5611 u96 96),Z2006,Z2006⟩,⟨(R u87 Z2828 87),Z6959,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4116 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,Z4985,Z1343,Z1343⟩,⟨(R u43 Z2212 43),(R Z5821 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7405 u83 83),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z618,(R Z4431 u96 96),Z618,Z618⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5138 u78 78) u96 96),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 Z2332 45),(R Z6346 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3380,(R Z7643 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,Z7821,(R u65 Z115 65)⟩,⟨Z1062,(R Z4743 u8 8),Z1062,Z1062⟩,⟨Z1882,(R Z5301 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2602 113),(R Z6706 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z3976 u8 8),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 (R Z1199 u83 83) 87),(R Z4876 u8 8),(R u87 (R Z1199 u83 83) 87),(R u87 (R Z1199 u83 83) 87)⟩,⟨Z2050,(R Z5652 u126 126),Z2050,Z2050⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7003 u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z478,(R Z4160 u78 78),Z478,Z478⟩,⟨Z1359,(R Z5016 u96 96),Z1359,Z1359⟩,⟨(R u107 Z2233 107),Z5986,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7454 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4516 u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u87 Z1612 87),(R Z5158 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6416 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3456,Z7675,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z174,Z3735,(R Z7845 u64 64),Z174⟩,⟨Z1101,(R (R Z4767 u8 8) u78 78),Z1101,Z1101⟩,⟨Z1950,Z5458,Z1950,Z1950⟩,⟨(R u49 Z2700 49),(R Z6828 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4028 u8 8),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 Z1281 91),(R Z4906 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2086,Z5742,Z2086,Z2086⟩,⟨Z2953,(R Z7141 u30 30),Z2953,Z2953⟩⟩,⟨⟨(R u43 Z519 43),Z4210,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 Z1432 60),Z5050,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6114 u83 83),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3252,(R (R Z7511 u64 64) u83 83),Z3252,Z3252⟩⟩,⟨⟨(R (R u80 (R Z824 u78 78) 80) u96 96),(R Z4556 u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5182 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),Z6510,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3505,(R Z7711 u64 64),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7734 u30 30),(R u1 Z5 1)⟩,⟨(R (R u80 (R Z829 u78 78) 80) u96 96),(R Z4561 u96 96),(R (R u80 (R Z829 u78 78) 80) u96 96),(R (R u80 (R Z829 u78 78) 80) u96 96)⟩,⟨Z1756,Z5211,Z1756,Z1756⟩,⟨(R u49 Z2497 49),(R Z6532 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3760,(R Z7852 u64 64),(R u84 Z179 84)⟩,⟨Z1111,(R Z4776 u8 8),Z1111,Z1111⟩,⟨Z1962,(R Z5465 u96 96),Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R Z6849 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4044 u8 8) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1292 91),(R Z4913 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R Z2098 u120 120),(R Z5754 u96 96),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 Z2961 60),(R Z7193 u30 30),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u107 Z545 107),Z4220,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u84 Z1453 84),(R (R Z5063 u78 78) u96 96),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u107 Z2272 107),Z6162,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3263,(R (R (R Z7538 u30 30) u64 64) u83 83),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7765 u64 64),(R u65 Z32 65)⟩,⟨(R u84 Z922 84),(R Z4616 u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u107 Z1818 107),(R Z5258 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),(R Z6589 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1135,(R Z4830 u8 8),Z1135,Z1135⟩,⟨Z1987,(R Z5598 u96 96),Z1987,Z1987⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6908 u30 30),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u80 Z394 80),Z4086,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1330 u30 30),Z4953,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2196,(R Z5778 u96 96),Z2196,Z2196⟩,⟨(R u43 Z3016 43),Z7278,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z590 u16 16),Z4340,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1501,(R (R Z5100 u78 78) u126 126),Z1501,Z1501⟩,⟨(R u109 Z2320 109),Z6298,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,(R Z7600 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7787 u30 30),(R u65 Z65 65)⟩,⟨(R u84 Z1032 84),(R Z4704 u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1864,Z5280,Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z6666,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3877,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u87 Z1182 87),(R (R Z4861 u8 8) u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2021,Z5624,Z2021,Z2021⟩,⟨(R Z2834 u120 120),Z6972,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z459,(R Z4132 u78 78),Z459,Z459⟩,⟨Z1348,Z5003,Z1348,Z1348⟩,⟨(R u43 Z2221 43),Z5831,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3119 45),Z7419,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z633 45),Z4448,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1572,(R Z5143 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R (R Z6366 u30 30) u83 83),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3418,(R Z7653 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3684,(R Z7832 u64 64),(R Z139 u83 83)⟩,⟨(R u87 Z1070 87),(R (R Z4751 u8 8) u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1888,Z5432,Z1888,Z1888⟩,⟨(R Z2626 u83 83),Z6742,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4000 u8 8),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z4883 u8 8),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R u56 Z2057 56),(R Z5712 u96 96),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2893,(R (R Z7008 u30 30) u64 64),Z2893,Z2893⟩⟩,⟨⟨Z499,(R Z4165 u78 78),Z499,Z499⟩,⟨(R u91 Z1393 91),Z5028,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u107 Z2239 107),Z6014,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,(R (R Z7460 u30 30) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z748 u16 16),Z4528,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 Z1617 91),(R Z5165 u78 78),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R Z2456 u64 64),Z6438,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3465,(R Z7681 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R Z7738 u30 30),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4566 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,Z5216,Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z6554,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3764,Z185,Z185⟩,⟨Z1123,(R (R Z4782 u8 8) u126 126),Z1123,Z1123⟩,⟨Z1969,(R (R Z5471 u96 96) u126 126),Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R Z6854 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z382,(R Z4052 u78 78),Z382,Z382⟩,⟨Z1307,(R (R Z4919 u78 78) u126 126),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5760 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2982,(R Z7229 u30 30),Z2982,Z2982⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4232,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R Z1488 u30 30),(R Z5067 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R Z2294 u124 124),Z6186,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7568,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z7773 u30 30),(R u1 Z37 1)⟩,⟨Z934,Z4645,Z934,Z934⟩,⟨Z1837,Z5263,Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R (R Z6597 u30 30) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1139,(R (R Z4836 u8 8) u126 126),Z1139,Z1139⟩,⟨Z1991,Z5602,Z1991,Z1991⟩,⟨(R Z2785 u126 126),Z6936,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z398,Z4098,Z398,Z398⟩,⟨Z1336,(R Z4964 u126 126),Z1336,Z1336⟩,⟨Z2200,Z5789,Z2200,Z2200⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7282 u64 64),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u80 Z602 80),Z4368,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1513,(R Z5118 u78 78),Z1513,Z1513⟩,⟨(R u109 Z2325 109),Z6318,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,(R (R Z7604 u30 30) u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R Z7791 u30 30),(R u65 Z69 65)⟩,⟨(R u84 (R Z1036 u83 83) 84),(R (R Z4733 u8 8) u78 78),(R u84 (R Z1036 u83 83) 84),(R u84 (R Z1036 u83 83) 84)⟩,⟨Z1873,Z5287,Z1873,Z1873⟩,⟨(R u113 Z2556 113),(R Z6686 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨(R u87 Z1189 87),(R (R Z4867 u8 8) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2041,Z5632,Z2041,Z2041⟩,⟨(R u56 Z2846 56),(R Z6991 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z466,(R Z4148 u78 78),Z466,Z466⟩,⟨Z1352,Z5007,Z1352,Z1352⟩,⟨(R u43 Z2225 43),Z5856,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3143 109),(R Z7433 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4464 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1588,(R (R Z5149 u78 78) u96 96),Z1588,Z1588⟩,⟨(R u109 Z2357 109),(R Z6386 u83 83),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3436,(R Z7657 u30 30),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3710,(R Z7836 u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨(R u87 Z1082 87),(R (R (R Z4758 u8 8) u78 78) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1918 109),Z5438,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u84 Z2670 84),(R Z6792 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4012 u8 8) u96 96),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1254,(R Z4889 u8 8),Z1254,Z1254⟩,⟨(R u56 Z2066 56),(R Z5723 u126 126),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2924 113),(R Z7033 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4170 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 (R Z1410 u83 83) 91),Z5036,(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨(R u43 Z2243 43),Z6062,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3236 u64 64),(R Z7478 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4532,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5171 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6458 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3491,(R Z7687 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,Z7750,(R u65 Z22 65)⟩,⟨Z883,(R (R Z4582 u96 96) u126 126),Z883,Z883⟩,⟨Z1778,(R Z5237 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z6568 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3771,Z194,Z194⟩,⟨Z1127,(R (R Z4803 u8 8) u96 96),Z1127,Z1127⟩,⟨Z1976,Z5482,Z1976,Z1976⟩,⟨Z2744,Z6869,Z2744,Z2744⟩⟩,⟨⟨Z386,Z4070,Z386,Z386⟩,⟨Z1315,Z4926,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5766 u96 96) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7247 u64 64),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z565,(R Z4248 u126 126),Z565,Z565⟩,⟨Z1493,(R Z5089 u78 78),Z1493,Z1493⟩,⟨(R u45 Z2309 45),Z6209,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3319,(R Z7587 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R Z7778 u30 30),(R u1 Z41 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z4668 u126 126),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1850,(R Z5269 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2528 49),Z6614,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z255,Z3863,Z255,Z255⟩,⟨Z1143,(R Z4851 u8 8),Z1143,Z1143⟩,⟨Z1995,(R Z5608 u96 96),Z1995,Z1995⟩,⟨(R u56 Z2792 56),(R Z6945 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4113 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1340,Z4982,Z1340,Z1340⟩,⟨Z2204,Z5802,Z2204,Z2204⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7289 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u80 Z609 80),Z4428,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1517,(R Z5122 u78 78),Z1517,Z1517⟩,⟨Z2329,Z6334,Z2329,Z2329⟩,⟨Z3373,(R Z7632 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3658,(R (R Z7795 u30 30) u64 64),(R u1 Z89 1)⟩,⟨(R u84 (R Z1040 u83 83) 84),(R Z4740 u8 8),(R u84 (R Z1040 u83 83) 84),(R u84 (R Z1040 u83 83) 84)⟩,⟨Z1879,Z5293,Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R Z6698 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3885,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 (R Z1196 u83 83) 87),(R Z4871 u8 8),(R u87 (R Z1196 u83 83) 87),(R u87 (R Z1196 u83 83) 87)⟩,⟨Z2047,Z5642,Z2047,Z2047⟩,⟨(R u56 Z2853 56),Z6997,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z475,(R Z4157 u78 78),Z475,Z475⟩,⟨Z1356,(R Z5013 u96 96),Z1356,Z1356⟩,⟨(R u107 Z2229 107),(R Z5974 u83 83),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),(R Z7444 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4513 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6406,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3452,(R Z7672 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3716,(R Z7841 u64 64),(R (R Z167 u8 8) u20 20)⟩,⟨Z1096,(R (R Z4762 u8 8) u78 78),Z1096,Z1096⟩,⟨(R u109 Z1931 109),Z5455,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2686 49),Z6812,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z333,(R Z4025 u8 8),Z333,Z333⟩,⟨(R Z1278 u27 27),(R Z4897 u8 8),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2080,(R Z5736 u126 126),Z2080,Z2080⟩,⟨Z2946,(R (R Z7086 u30 30) u83 83),Z2946,Z2946⟩⟩,⟨⟨(R Z511 u78 78),(R Z4186 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1425,(R Z5045 u126 126),Z1425,Z1425⟩,⟨(R u43 Z2247 43),(R Z6098 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3242,(R Z7488 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u80 Z810 80),(R Z4548 u126 126),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u80 Z2481 80),Z6494,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3500,(R Z7701 u30 30),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R Z7758 u64 64),(R u65 Z27 65)⟩,⟨(R Z907 u20 20),Z4592,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1782,Z5241,Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z6582 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3826,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1131,(R Z4812 u8 8),Z1131,Z1131⟩,⟨Z1983,Z5494,Z1983,Z1983⟩,⟨(R u56 Z2750 56),(R Z6873 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4081 u96 96),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1322,Z4930,Z1322,Z1322⟩,⟨Z2176,(R (R Z5772 u96 96) u126 126),Z2176,Z2176⟩,⟨Z2999,(R Z7261 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z586 u16 16),(R Z4332 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1497,(R Z5094 u78 78),Z1497,Z1497⟩,⟨(R u109 Z2314 109),Z6222,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3324,Z7593,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R Z7783 u30 30),(R u1 Z45 1)⟩,⟨(R u84 Z1028 84),Z4691,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1859,(R (R Z5275 u96 96) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2532 49),Z6654,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3873,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1147,(R (R Z4857 u8 8) u126 126),Z1147,Z1147⟩,⟨Z2012,(R Z5612 u96 96),Z2012,Z2012⟩,⟨Z2830,Z6961,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z440 65),Z4120,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,Z4986,Z1344,Z1344⟩,⟨(R u43 Z2213 43),Z5823,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7410 u64 64) u83 83),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4432 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z5139 u78 78),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u45 Z2333 45),(R Z6348 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,Z7646,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R Z7822 u64 64),(R u65 Z116 65)⟩,⟨(R Z1063 u23 23),(R Z4744 u8 8),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1884,Z5302,Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R Z6710 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z3978 u8 8) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 (R Z1200 u83 83) 87),(R Z4877 u8 8),(R u87 (R Z1200 u83 83) 87),(R u87 (R Z1200 u83 83) 87)⟩,⟨Z2051,(R Z5708 u96 96),Z2051,Z2051⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7004 u30 30),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z483,(R Z4161 u78 78),Z483,Z483⟩,⟨(R u91 Z1387 91),(R (R Z5019 u96 96) u126 126),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u107 Z2234 107),Z5990,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7455 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4518,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u87 Z1613 87),(R Z5159 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6422,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3458,Z7676,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3739,(R Z7847 u64 64),(R u84 Z175 84)⟩,⟨Z1102,(R Z4771 u8 8),Z1102,Z1102⟩,⟨Z1953,Z5459,Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z6833,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4032 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1283 91),(R Z4908 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2088,(R Z5745 u126 126),Z2088,Z2088⟩,⟨(R u60 Z2957 60),(R (R Z7144 u30 30) u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u43 Z521 43),Z4212,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1434 u20 20) u27 27),(R Z5056 u126 126),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u43 Z2251 43),Z6118,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3258,(R Z7527 u83 83),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R Z825 u78 78) 80),(R Z4557 u96 96),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1731,(R (R Z5185 u78 78) u126 126),Z1731,Z1731⟩,⟨(R u49 Z2492 49),Z6514,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3517,(R Z7722 u64 64),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R Z7735 u30 30),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4562 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,(R Z5212 u96 96),Z1768,Z1768⟩,⟨(R u49 Z2499 49),(R Z6534 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3761,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1114,(R Z4777 u8 8),Z1114,Z1114⟩,⟨Z1964,(R Z5466 u96 96),Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z6850 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z348,(R Z4046 u8 8),Z348,Z348⟩,⟨(R u91 Z1293 91),(R Z4914 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R Z2099 u120 120),(R Z5755 u96 96),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u60 Z2962 60),Z7200,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4226,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,(R Z5064 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2273 107),Z6174,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R (R Z7560 u64 64) u83 83),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7768 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z923 84),Z4624,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u107 Z1819 107),Z5259,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2520 113),(R Z6590 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3831,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1136,(R Z4831 u8 8),Z1136,Z1136⟩,⟨Z1988,Z5599,Z1988,Z1988⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6916 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z395,Z4088,Z395,Z395⟩,⟨(R Z1333 u30 30),Z4955,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2197,(R (R Z5781 u96 96) u126 126),Z2197,Z2197⟩,⟨(R u107 Z3037 107),Z7279,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4348,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1506,(R Z5101 u78 78),Z1506,Z1506⟩,⟨(R u109 Z2322 109),Z6306,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R Z7601 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7788 u30 30),(R u65 Z66 65)⟩,⟨(R u84 Z1033 84),Z4706,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1866,(R Z5283 u126 126),Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R Z6669 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3878,Z276,Z276⟩,⟨(R u87 Z1183 87),(R (R Z4862 u8 8) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2028,Z5626,Z2028,Z2028⟩,⟨(R u56 Z2841 56),(R Z6973 u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z460,(R Z4138 u78 78),Z460,Z460⟩,⟨Z1349,Z5004,Z1349,Z1349⟩,⟨(R u43 Z2222 43),(R Z5837 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3121 45),(R Z7422 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z634 45),Z4450,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1575,(R (R Z5146 u78 78) u126 126),Z1575,Z1575⟩,⟨(R u45 Z2338 45),(R Z6370 u83 83),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3432,(R Z7654 u30 30),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z7833,Z141⟩,⟨(R u87 Z1071 87),(R (R Z4753 u8 8) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1889,(R Z5433 u96 96),Z1889,Z1889⟩,⟨Z2628,Z6758,Z2628,Z2628⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4008 u8 8),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1230 87),(R Z4884 u8 8),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2060,(R (R Z5715 u96 96) u126 126),Z2060,Z2060⟩,⟨(R u49 Z2902 49),Z7022,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z500,(R Z4166 u78 78),Z500,Z500⟩,⟨(R u91 (R Z1407 u83 83) 91),Z5030,(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨(R u107 Z2240 107),Z6018,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3232 u64 64),(R Z7467 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4529,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5166 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),Z6442,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3467,Z7682,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R Z7739 u30 30),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4568 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,(R Z5220 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6558,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3765,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1124,(R Z4783 u8 8),Z1124,Z1124⟩,⟨Z1972,(R Z5472 u96 96),Z1972,Z1972⟩,⟨Z2731,(R (R Z6855 u30 30) u64 64),Z2731,Z2731⟩⟩,⟨⟨Z383,Z4054,Z383,Z383⟩,⟨Z1309,(R Z4920 u78 78),Z1309,Z1309⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5761 u96 96),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2992,Z7236,Z2992,Z2992⟩⟩,⟨⟨(R u107 Z556 107),Z4236,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1489 u30 30),(R Z5068 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2300 45),Z6190,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R Z7569 u30 30),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3608,(R (R Z7775 u30 30) u64 64),(R u1 Z38 1)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z4647,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1841,(R Z5266 u126 126),Z1841,Z1841⟩,⟨(R u49 Z2524 49),(R (R Z6598 u30 30) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,(R Z4837 u8 8),Z1140,Z1140⟩,⟨Z1992,Z5603,Z1992,Z1992⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6937 u30 30),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u80 Z399 80),Z4100,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1337,Z4965,Z1337,Z1337⟩,⟨Z2201,Z5791,Z2201,Z2201⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7285,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u80 Z603 80),Z4425,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1514,(R Z5119 u78 78),Z1514,Z1514⟩,⟨(R u109 Z2326 109),Z6322,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R Z7622 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R Z7792 u30 30),(R u65 Z70 65)⟩,⟨(R u84 (R Z1037 u83 83) 84),(R Z4734 u8 8),(R u84 (R Z1037 u83 83) 84),(R u84 (R Z1037 u83 83) 84)⟩,⟨Z1875,(R Z5290 u126 126),Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z6690,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨(R u87 Z1190 87),(R Z4868 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,(R Z5636 u126 126),Z2043,Z2043⟩,⟨(R u56 Z2847 56),(R Z6992 u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z470,(R (R Z4150 u78 78) u96 96),Z470,Z470⟩,⟨Z1353,(R Z5010 u126 126),Z1353,Z1353⟩,⟨(R u107 Z2226 107),(R Z5862 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3145 109),(R Z7435 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4465,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5150 u78 78) u96 96),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2360 109),(R Z6390 u83 83),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3437,(R Z7658 u30 30),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3712,Z7837,(R (R Z164 u8 8) u20 20)⟩,⟨(R u87 Z1083 87),(R (R Z4759 u8 8) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1924 109),(R Z5441 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6800 u83 83),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z330,(R Z4016 u8 8),Z330,Z330⟩,⟨Z1260,(R (R Z4892 u8 8) u126 126),Z1260,Z1260⟩,⟨Z2076,Z5726,Z2076,Z2076⟩,⟨(R u113 Z2928 113),(R Z7035 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4172 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 (R Z1411 u83 83) 91),(R Z5040 u126 126),(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨(R u43 Z2244 43),(R Z6066 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3238,(R Z7482 u64 64),Z3238,Z3238⟩⟩,⟨⟨Z764,Z4534,Z764,Z764⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5172 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u80 Z2476 80),(R Z6460 u30 30),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3495,(R Z7688 u30 30),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,(R Z7753 u64 64),(R u65 Z23 65)⟩,⟨(R Z904 u20 20),(R (R Z4584 u96 96) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1779,Z5238,Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z6574 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,(R Z4805 u8 8),Z1128,Z1128⟩,⟨Z1979,Z5483,Z1979,Z1979⟩,⟨(R u56 Z2745 56),Z6870,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u80 Z387 80),Z4072,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1316,(R Z4927 u96 96),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5767 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2996 u124 124),(R Z7248 u30 30),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z567,Z4252,Z567,Z567⟩,⟨Z1494,(R Z5091 u78 78),Z1494,Z1494⟩,⟨(R u45 Z2310 45),Z6210,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3320,(R Z7588 u30 30),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R Z7780 u30 30),(R u1 Z42 1)⟩,⟨(R (R Z962 u23 23) u27 27),Z4672,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1853,(R Z5270 u96 96),Z1853,Z1853⟩,⟨(R u49 Z2529 49),Z6634,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z256,Z3864,Z256,Z256⟩,⟨Z1144,(R Z4852 u8 8),Z1144,Z1144⟩,⟨Z1996,(R Z5609 u96 96),Z1996,Z1996⟩,⟨(R u56 Z2795 56),(R Z6949 u83 83),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4114 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z4983,Z1341,Z1341⟩,⟨Z2205,(R Z5809 u126 126),Z2205,Z2205⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7291 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z611,(R Z4429 u96 96),Z611,Z611⟩,⟨Z1518,(R (R Z5125 u78 78) u126 126),Z1518,Z1518⟩,⟨(R u45 Z2330 45),Z6338,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,(R Z7634 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R (R Z7796 u30 30) u64 64),(R u1 Z91 1)⟩,⟨(R u84 Z1041 84),(R (R Z4741 u8 8) u96 96),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1880,(R Z5296 u126 126),Z1880,Z1880⟩,⟨(R u49 Z2579 49),(R Z6700 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3886,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 (R Z1197 u83 83) 87),(R (R Z4874 u8 8) u126 126),(R u87 (R Z1197 u83 83) 87),(R u87 (R Z1197 u83 83) 87)⟩,⟨Z2048,(R Z5645 u126 126),Z2048,Z2048⟩,⟨(R u56 Z2856 56),(R Z7000 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z476,(R Z4158 u78 78),Z476,Z476⟩,⟨Z1357,(R Z5014 u96 96),Z1357,Z1357⟩,⟨(R u107 Z2230 107),Z5978,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3153 u126 126),Z7449,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4514 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 Z1610 91),(R (R Z5156 u78 78) u96 96),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6410,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3454,Z7673,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z172,Z3719,(R Z7842 u64 64),Z172⟩,⟨Z1098,(R (R Z4763 u8 8) u78 78),Z1098,Z1098⟩,⟨Z1939,Z5456,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z6820 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4026 u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1279,(R (R Z4903 u8 8) u126 126),Z1279,Z1279⟩,⟨Z2082,Z5738,Z2082,Z2082⟩,⟨(R u60 Z2947 60),(R Z7117 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z512,(R Z4188 u78 78),Z512,Z512⟩,⟨(R u60 Z1426 60),Z5046,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6102,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3246,(R Z7491 u83 83),Z3246,Z3246⟩⟩,⟨⟨(R u80 Z812 80),Z4552,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5178 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2482,(R Z6498 u30 30),Z2482,Z2482⟩,⟨Z3501,(R Z7703 u30 30),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,Z7759,(R u65 Z28 65)⟩,⟨Z908,Z4596,Z908,Z908⟩,⟨Z1784,Z5242,Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z6585 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1132,(R Z4827 u8 8),Z1132,Z1132⟩,⟨Z1984,Z5498,Z1984,Z1984⟩,⟨Z2754,(R Z6880 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z391,(R Z4082 u96 96),Z391,Z391⟩,⟨Z1323,Z4931,Z1323,Z1323⟩,⟨Z2177,(R Z5773 u96 96),Z2177,Z2177⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7263 u30 30),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4337,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1498,(R Z5095 u78 78),Z1498,Z1498⟩,⟨(R u109 Z2315 109),(R Z6230 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7596 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R Z7784 u30 30),(R u65 Z62 65)⟩,⟨(R u84 Z1029 84),Z4692,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1861,(R Z5276 u96 96),Z1861,Z1861⟩,⟨(R u113 Z2549 113),Z6657,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3874,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u87 Z1176 87),(R Z4858 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2017,(R (R Z5615 u96 96) u126 126),Z2017,Z2017⟩,⟨(R u87 Z2831 87),(R Z6962 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4122 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,(R Z4989 u126 126),Z1345,Z1345⟩,⟨(R u43 Z2214 43),(R Z5826 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,Z7411,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z627 45),Z4436,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5140 u78 78),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2334 45),(R Z6350 u83 83),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,Z7647,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R Z7826 u64 64),(R u65 Z118 65)⟩,⟨(R Z1064 u23 23),(R Z4745 u8 8),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1885,(R Z5305 u126 126),Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R Z6712 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z3979 u8 8) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1201,(R Z4878 u8 8),Z1201,Z1201⟩,⟨(R u56 Z2052 56),(R Z5709 u96 96),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7005 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z488,(R Z4162 u78 78),Z488,Z488⟩,⟨(R u91 Z1389 91),(R Z5020 u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u107 Z2236 107),(R Z5994 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7456 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z724,Z4520,Z724,Z724⟩,⟨Z1614,(R Z5160 u78 78),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6426,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3460,(R Z7677 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z176,Z3756,(R Z7848 u64 64),Z176⟩,⟨Z1105,(R Z4773 u8 8),Z1105,Z1105⟩,⟨Z1955,(R Z5462 u126 126),Z1955,Z1955⟩,⟨(R u113 Z2712 113),Z6842,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z341,(R (R Z4041 u8 8) u126 126),Z341,Z341⟩,⟨(R u91 Z1284 91),(R Z4910 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2090,Z5746,Z2090,Z2090⟩,⟨(R u60 Z2958 60),(R Z7162 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4214 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 (R u84 Z1441 84) 91),(R Z5058 u78 78),(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6126,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3260,(R (R Z7533 u30 30) u83 83),Z3260,Z3260⟩⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u96 96),(R Z4558 u96 96),(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R u80 (R Z826 u78 78) 80) u96 96)⟩,⟨Z1742,(R Z5186 u78 78),Z1742,Z1742⟩,⟨(R u49 Z2493 49),Z6518,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3519,(R Z7731 u64 64),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40245 ok40245)
