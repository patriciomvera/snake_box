import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s31477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561319460892) (lf 57349) (lf 57349)) (node (lf 130304812916909) (lf 9150593980134220103758) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062962225558880396) (lf 846774596413046804) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1144045712696983758) (lf 8707908152260916215888) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11476770955) (lf 864783491727163420) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 8559919828922833928200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154714497172) (lf 16375873652) (lf 134154714497172) (lf 134154714497172)) (lf 134705544077493)) (node (node (lf 1310856) (lf 954876376337989660) (lf 1310856) (lf 1310856)) (node (lf 66524279119913) (lf 792721504743063564) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852630117) (lf 107763280150566) (lf 7852630117) (lf 7852630117)) (lf 3285391)) (node (node (lf 57727112241161) (lf 8265042163909842763828) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 765699907113009166) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 8781587024572645507120) (lf 1925227) (lf 1925227)) (lf 3490127))) (node (node (node (lf 1597587) (lf 1008900885470511148) (lf 1597587) (lf 1597587)) (node (lf 4228259879) (lf 950357387305697292) (lf 4228259879) (lf 4228259879)) (node (lf 1071971074416623758) (lf 9003074038853966594068) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507192107217)) (node (node (lf 112159649513604) (lf 1008900880973791260) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339638464533) (lf 6493992579054663139336) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901705) (lf 846773497975144484) (lf 8120901705) (lf 8120901705)) (lf 16577880247)) (node (node (lf 303139) (lf 1135039055815114780) (lf 303139) (lf 303139)) (node (lf 138551150149804) (lf 846767998806310924) (lf 138551150149804) (lf 138551150149804)) (node (lf 9003074085041038983332) (lf 801734195918815274) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293461)) (node (node (lf 97318121824393) (lf 9298167919530025418806) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 846773496498749454) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 104465550524466) (lf 68727060930637) (lf 68727060930637)) (lf 3178861))) (node (node (node (lf 10000375941) (lf 900827140743299136) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567661961230) (lf 116010288349232) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 62128917192781) (lf 792727003643379754) (lf 62128917192781) (lf 62128917192781)) (lf 7852679219)) (node (node (lf 5436219407) (lf 864791188308672540) (lf 5436219407) (lf 5436219407)) (node (lf 846776247694688404) (lf 96766150443016) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 630813) (lf 1098968476816965668) (lf 630813) (lf 630813)) (lf 16712122600)) (node (node (lf 125905692598437) (lf 8855301938875533361192) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650863194294) (lf 93467883945996) (lf 139650863194294) (lf 139650863194294)) (node (lf 66528037642313) (lf 114360618450986) (lf 66528037642313) (lf 66528037642313)) (lf 3359023)) (node (node (lf 94569476931722) (lf 9371873836529263165504) (lf 94569476931722) (lf 94569476931722)) (node (lf 128106595131529) (lf 127552879132686) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823949) (lf 13959299128) (lf 132507057823949) (lf 132507057823949)) (lf 3424633))) (node (node (node (lf 891803995215036551) (lf 1008919579315667022) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 7583703085) (lf 1728700) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353737) (lf 129753110380600) (lf 132506252353737) (lf 132506252353737)) (lf 112434528969722038816768052)) (node (node (lf 46732801187861) (lf 1135012667535654940) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322675) (lf 6272532573176966791180) (lf 135802505322675) (lf 135802505322675)) (node (lf 1876131) (lf 6494019617145101828134) (lf 1876131) (lf 1876131)) (lf 1139548161054703804)) (node (node (lf 127004935774343) (lf 8265006130714777223212) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115624206496) (lf 936852085981970444) (lf 106115624206496) (lf 106115624206496)) (node (lf 136905372803301) (lf 1044931877552980016) (lf 136905372803301) (lf 136905372803301)) (lf 3375425)) (node (node (lf 11068262641749675245580) (lf 8855355999663247949896) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 9002749779680795328532) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 13960183888) (lf 8523751535) (lf 8523751535)) (lf 107213658325020)))) (node (node (node (node (lf 1138821) (lf 131954482479132) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 9150593983432754987092) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504262754050629702) (lf 97866467393556) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 62129856946225) (lf 8781713142954398154832) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11476885643) (lf 1008898681950502940) (lf 11476885643) (lf 11476885643)) (node (lf 819754100241744018) (lf 6124958618387998687240) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 729111) (lf 7674593222366639472676) (lf 729111) (lf 729111)) (lf 9150688575524852891828)) (node (node (lf 10805797007) (lf 1135020364117164060) (lf 10805797007) (lf 10805797007)) (node (lf 4228276267) (lf 1062937482385784844) (lf 4228276267) (lf 4228276267)) (node (lf 7852564517) (lf 8781713119864653971494) (lf 7852564517) (lf 7852564517)) (lf 3178761)) (node (node (lf 31338833158153) (lf 8855446060660679245876) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 846766899428884494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846266603) (lf 127555160834096) (lf 16846266603) (lf 16846266603)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 864790095440904244) (lf 1409359877) (lf 1409359877)) (node (lf 7449600049) (lf 1098994316951322636) (lf 7449600049) (lf 7449600049)) (node (lf 53331750412365) (lf 765702107344224292) (lf 53331750412365) (lf 53331750412365)) (lf 132507191877809)) (node (node (lf 112161729912964) (lf 1144008871808172060) (lf 112161729912964) (lf 112161729912964)) (node (lf 11363446580124630417428) (lf 6272640657369000624136) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2056395) (lf 96768029491236) (lf 2056395) (lf 2056395)) (lf 9372063017957968363702)) (node (node (lf 1351843) (lf 1144052852273938460) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 91268860657676) (lf 8523358271) (lf 8523358271)) (node (lf 16040927463) (lf 9002812842170206535722) (lf 16040927463) (lf 16040927463)) (lf 3178789)) (node (node (lf 128104984289445) (lf 7600959383852160712768) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 8707655914397899292686) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824881924623630630988) (lf 130853829984306) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342701))) (node (node (node (lf 13221666949) (lf 1008911880586788928) (lf 13221666949) (lf 13221666949)) (node (lf 4362477613) (lf 950373882396278832) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 855777398426681386) (lf 6510223433) (lf 6510223433)) (lf 16846348531)) (node (node (lf 5436219401) (lf 1008906378532012060) (lf 5436219401) (lf 5436219401)) (node (lf 1098981675319459988) (lf 882808890184990728) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1843408) (lf 1044938478649671716) (lf 1843408) (lf 1843408)) (lf 16980599019)) (node (node (lf 125905692565637) (lf 8265096200508301541416) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047669808) (lf 7231916387398939181068) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 108807751488355205487820872) (lf 8781713122063677227050) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3391797)) (node (node (lf 128654337392778) (lf 9298113881832055013440) (lf 128654337392778) (lf 128654337392778)) (node (lf 1044945627757707400) (lf 134149948997646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057627309) (lf 15838576696) (lf 132507057627309) (lf 132507057627309)) (lf 3539321))) (node (node (node (lf 11342520455) (lf 1080987068958376032) (lf 11342520455) (lf 11342520455)) (node (lf 7583834161) (lf 1098994320709419076) (lf 7583834161) (lf 7583834161)) (node (lf 1080987069898670284) (lf 127555966599272) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 136905641320629)) (node (node (lf 12147925139) (lf 1008916274136809500) (lf 12147925139) (lf 12147925139)) (node (lf 135252682399922) (lf 7674485122781442850828) (lf 135252682399922) (lf 135252682399922)) (node (lf 1892515) (lf 8560081975002093977638) (lf 1892515) (lf 1892515)) (lf 210015244697662)) (node (node (lf 8486322021408760414342) (lf 9298167914032467279916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 104463000387596) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 11811618864) (lf 136904835899561) (lf 136904835899561)) (lf 3506497)) (node (node (lf 97318390292621) (lf 8855446071655795523656) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 765693304271880212) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203907735787) (lf 1071986466303623276) (lf 140203907735787) (lf 140203907735787)) (lf 107214463729692)))) (node (node (node (node (lf 1138823) (lf 138551552344092) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 9298240000213807661152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967755) (lf 1098959680723943444) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695761) (lf 8781713156148537688168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3020136461) (lf 1144006672784883740) (lf 3020136461) (lf 3020136461)) (node (lf 1089971177395601554) (lf 8559928836122088685576) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728711) (lf 6567806592340562624548) (lf 1728711) (lf 1728711)) (lf 8523817079)) (node (node (lf 10738679950) (lf 1117009263874179100) (lf 10738679950) (lf 10738679950)) (node (lf 21072592938) (lf 6567779557548658819084) (lf 21072592938) (lf 21072592938)) (node (lf 15638241477) (lf 846773498377797674) (lf 15638241477) (lf 15638241477)) (lf 3244301)) (node (node (lf 57728186064937) (lf 7527136373262611120182) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893181639) (lf 8560036925811680657422) (lf 13893181639) (lf 13893181639)) (node (lf 16040943819) (lf 130853695766576) (lf 16040943819) (lf 16040943819)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 1116991674574110772) (lf 4630618117) (lf 4630618117)) (node (lf 7449436199) (lf 950367283447365652) (lf 7449436199) (lf 7449436199)) (node (lf 62127843434569) (lf 103365100175396) (lf 62127843434569) (lf 62127843434569)) (lf 132506789224625)) (node (node (lf 13892706443) (lf 918833285130780700) (lf 13892706443) (lf 13892706443)) (node (lf 134702859460787) (lf 8781397851398063046664) (lf 134702859460787) (lf 134702859460787)) (node (lf 794709) (lf 8707664933691781955620) (lf 794709) (lf 794709)) (lf 13872496543863466164280)) (node (node (lf 1351717) (lf 7084369471799921393704) (lf 1351717) (lf 1351717)) (node (lf 516151) (lf 846770197829599244) (lf 516151) (lf 516151)) (node (lf 16577847527) (lf 11408965674) (lf 16577847527) (lf 16577847527)) (lf 3309861)) (node (node (lf 1044931881915957412) (lf 7600977398250670227520) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912455614661) (lf 936852086116188174) (lf 114912455614661) (lf 114912455614661)) (node (lf 110016824881924623227781164) (lf 134153036005432) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3457393))) (node (node (node (lf 2617319431) (lf 1116998271643877440) (lf 2617319431) (lf 2617319431)) (node (lf 401449) (lf 950367285460631602) (lf 401449) (lf 401449)) (node (lf 123709085573325) (lf 1098971778305130538) (lf 123709085573325) (lf 123709085573325)) (lf 2007157)) (node (node (lf 1225023082331226120) (lf 1144014369366392860) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 34638441930791) (lf 104462731952136) (lf 34638441930791) (lf 34638441930791)) (node (lf 843877) (lf 12617809956) (lf 843877) (lf 843877)) (lf 2072701)) (node (node (lf 8412526037914533249156) (lf 9298167911833444024360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926222979120) (lf 8781442889593360089100) (lf 175926222979120) (lf 175926222979120)) (node (lf 108807751488355205487591464) (lf 134151828045866) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522871)) (node (node (lf 59926672416811) (lf 9371954901322555981888) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 87970862792724) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 12752224318) (lf 139104127393965) (lf 139104127393965)) (lf 3359103))) (node (node (node (lf 13490004101) (lf 1135030264486920288) (lf 13490004101) (lf 13490004101)) (node (lf 132504104607913) (lf 1099008065611399276) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728707) (lf 12751994942) (lf 1728707) (lf 1728707)) (lf 139104933028053)) (node (node (lf 14295670933) (lf 1144024264971190300) (lf 14295670933) (lf 14295670933)) (node (lf 35737953558581) (lf 78074720927756) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990851) (lf 97867675353126) (lf 1990851) (lf 1990851)) (lf 140204578889919)) (node (node (lf 31338833174565) (lf 9150404814656219037748) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 8707908114877520871436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789159081) (lf 1062952877964492848) (lf 132506789159081) (lf 132506789159081)) (lf 3227973)) (node (node (lf 130303739125925) (lf 8265069198701746569292) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 93468420816916) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735759) (lf 107764890763326) (lf 140203907735759) (lf 140203907735759)) (lf 107215269134364)))) (node (node (node (node (lf 1204363) (lf 878307491728326696) (lf 1204363) (lf 1204363)) (node (lf 3288686631) (lf 9372081019704308629600) (lf 3288686631) (lf 3288686631)) (node (lf 131405532684431) (lf 12617678868) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510795824) (lf 130857722298476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81000834017453136196747268) (lf 900814488306286620) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864371) (lf 765699906710355976) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288981) (lf 9002776810074652622884) (lf 6510288981) (lf 6510288981)) (lf 17114800375)) (node (node (lf 12751945870) (lf 1117015860944044060) (lf 12751945870) (lf 12751945870)) (node (lf 139100905971885) (lf 9002749775282748817420) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906676901) (lf 8560081977201117233194) (lf 15906676901) (lf 15906676901)) (lf 3457297)) (node (node (lf 89464347826477860678565896) (lf 8265060179407863906358) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13893165191) (lf 8560054940210190172174) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 1098976173398360114) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625))) (node (node (node (lf 9463472261) (lf 878307492667850806) (lf 9463472261) (lf 9463472261)) (node (lf 4228177935) (lf 116012436684880) (lf 4228177935) (lf 4228177935)) (node (lf 7583965263) (lf 103365234393126) (lf 7583965263) (lf 7583965263)) (lf 1085498367919390896)) (node (node (lf 3288457229) (lf 1080962874132037660) (lf 3288457229) (lf 3288457229)) (node (lf 103915996881045) (lf 846773496096096264) (lf 103915996881045) (lf 103915996881045)) (node (lf 696397) (lf 855774093315080228) (lf 696397) (lf 696397)) (lf 136905775554793)) (node (node (lf 88255274414891845003001860) (lf 7527136365566029725736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575607) (lf 8560054939110678544396) (lf 12953575607) (lf 12953575607)) (node (lf 15503777959) (lf 12617859114) (lf 15503777959) (lf 15503777959)) (lf 3326247)) (node (node (lf 1044931881915941000) (lf 8265069192104676802624) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912455614601) (lf 8781587005880947834894) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639757) (lf 13153894456) (lf 139104127639757) (lf 139104127639757)) (lf 3309941))) (node (node (node (lf 13355786375) (lf 1144021520621748288) (lf 13355786375) (lf 13355786375)) (node (lf 925745) (lf 1728568) (lf 925745) (lf 925745)) (node (lf 132506252353743) (lf 103366039699506) (lf 132506252353743) (lf 132506252353743)) (lf 66528306044981)) (node (node (lf 12013707411) (lf 954868679756480540) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 8781713103371979554824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892581) (lf 127554355527716) (lf 1892581) (lf 1892581)) (lf 139104664527037)) (node (node (lf 3691307015) (lf 8264952087519248678956) (lf 3691307015) (lf 3691307015)) (node (lf 106115557105825) (lf 97865930522636) (lf 106115557105825) (lf 106115557105825)) (node (lf 132506789404841) (lf 9002812845468741419056) (lf 132506789404841) (lf 132506789404841)) (lf 3440955)) (node (node (lf 26941055082509) (lf 9298276011418640646208) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 6567779561946705330196) (lf 15772246155) (lf 15772246155)) (node (lf 9298226494919463764140) (lf 13154877508) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473791))) (node (node (node (lf 1006739467) (lf 1135039060579942512) (lf 1006739467) (lf 1006739467)) (node (lf 131954281685160) (lf 6124949611188743929864) (lf 131954281685160) (lf 131954281685160)) (node (lf 64327135043605) (lf 1062977066146562152) (lf 64327135043605) (lf 64327135043605)) (lf 136905641074869)) (node (node (lf 10738630792) (lf 1080976068271767580) (lf 10738630792) (lf 10738630792)) (node (lf 66524816023607) (lf 81373255860236) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315726437) (lf 11140530214) (lf 7315726437) (lf 7315726437)) (lf 140204511707326)) (node (node (lf 26940786663433) (lf 8855301945472603127860) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 9003074034455920082956) (lf 125907840344261) (lf 125907840344261)) (node (lf 8855486620552901755048) (lf 104465416306736) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424585)) (node (node (lf 103915728511141) (lf 9150593979034708475980) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 8707655917696434176020) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788374758) (lf 127556503011396) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 112161125400604))))) (node (node (node (node (node (lf 155655) (lf 123156241842204) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 9298167932724164952142) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 7674647256766074994708) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1974385) (lf 8781695128555888640080) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 900812289282998300) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 8707493781512778776584) (lf 100617462112403) (lf 100617462112403)) (node (lf 1098995421161226388) (lf 6494001601647080685604) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9298276040563618513108)) (node (node (lf 1269907) (lf 1008919572671741980) (lf 1269907) (lf 1269907)) (node (lf 66524816023593) (lf 103364831576076) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315693637) (lf 114360350015526) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 31339370061861) (lf 8265060178308352278580) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172896167502018) (lf 1071944681774759950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 114361021104176) (lf 7449976939) (lf 7449976939)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 1008913530458210348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653839) (lf 950367282910494732) (lf 3288653839) (lf 3288653839)) (node (lf 1071970524325265550) (lf 129752305074196) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 132507192107185)) (node (node (lf 918828891447050372) (lf 1080958476085461020) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 738665109437841416) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728715) (lf 8560081973902582349860) (lf 1728715) (lf 1728715)) (lf 17114783975)) (node (node (lf 319523) (lf 1144046255204073500) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 7674593209172499939340) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 846774597889441834) (lf 7449944167) (lf 7449944167)) (lf 3326229)) (node (node (lf 128104984289447) (lf 9371954895824997842998) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874309) (lf 7231916388498450808846) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930605) (lf 127555295051826) (lf 68727060930605) (lf 68727060930605)) (lf 3195245))) (node (node (node (lf 11074117765) (lf 918839888039215168) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567661928462) (lf 116011094638640) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 6510223437) (lf 801734202898137130) (lf 6510223437) (lf 6510223437)) (lf 16577896691)) (node (node (lf 3288440841) (lf 900819985864507420) (lf 3288440841) (lf 3288440841)) (node (lf 1098981675319574692) (lf 846774595607740424) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1024029) (lf 11006312484) (lf 1024029) (lf 1024029)) (lf 16712106216)) (node (node (lf 99517145063557) (lf 9150449844055423057960) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 6567833600744187363340) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 8707908131370195288106) (lf 66528037642281) (lf 66528037642281)) (lf 3440943)) (node (node (lf 128654404575394) (lf 8265096213702441074752) (lf 128654404575394) (lf 128654404575394)) (node (lf 128107132035209) (lf 8781713106670514438158) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057823917) (lf 15570108472) (lf 132507057823917) (lf 132507057823917)) (lf 3449251))) (node (node (node (lf 1122313) (lf 1008922875703066708) (lf 1122313) (lf 1122313)) (node (lf 4362477609) (lf 14161526846) (lf 4362477609) (lf 4362477609)) (node (lf 8855446076609906966728) (lf 1310776) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 112434676543674628493180980)) (node (node (lf 10182836931262867980292) (lf 1144019866924613660) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 6493893502061884063756) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 93469628776486) (lf 1925351) (lf 1925351)) (lf 139104597409980)) (node (node (lf 819747502366670982) (lf 8265060173910305767468) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115489988768) (lf 1062952875548573708) (lf 106115489988768) (lf 106115489988768)) (node (lf 132506789388489) (lf 1062946276330897456) (lf 132506789388489) (lf 132506789388489)) (lf 3408193)) (node (node (lf 11068532859376786292748) (lf 8265069196502723313736) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928820162573) (lf 90169885884436) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211023) (lf 1062977068025610344) (lf 7584211023) (lf 7584211023)) (lf 94568939094044)))) (node (node (node (node (lf 1204357) (lf 136350381572124) (lf 1204357) (lf 1204357)) (node (lf 130304812884109) (lf 9298167936022699835476) (lf 130304812884109) (lf 130304812884109)) (node (lf 1504246261309030414) (lf 103364025581588) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 62129856913489) (lf 129756331606096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624500363) (lf 1080956277062172700) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177462849698) (lf 6272532570977943535624) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 974919) (lf 8560036937906308562980) (lf 974919) (lf 974919)) (lf 9298262528114529304756)) (node (node (lf 12819112091) (lf 1144027563506122780) (lf 12819112091) (lf 12819112091)) (node (lf 172627486720042) (lf 10738565132) (lf 172627486720042) (lf 172627486720042)) (node (lf 6778560549) (lf 129753513033766) (lf 6778560549) (lf 6778560549)) (lf 3211529)) (node (node (lf 57728185999397) (lf 9150593965840568942644) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 8781388847497343172622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726091) (lf 8781713125362212110384) (lf 15906726091) (lf 15906726091)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 1008905283517022260) (lf 2483101701) (lf 2483101701)) (node (lf 7449485327) (lf 14161117196) (lf 7449485327) (lf 7449485327)) (node (lf 62127843434573) (lf 792723705108496420) (lf 62127843434573) (lf 62127843434573)) (lf 132507057856721)) (node (node (lf 1171471) (lf 819754091852234780) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530132) (lf 6494001586253917896712) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1663131) (lf 801730897383931940) (lf 1663131) (lf 1663131)) (lf 2039929)) (node (node (lf 1368227) (lf 8264916056523206393896) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 6494019602851450667020) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 97867943788586) (lf 16577798375) (lf 16577798375)) (lf 3195173)) (node (node (lf 128104447385737) (lf 8265042170506912530496) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 8781442890692871716878) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630630956) (lf 134152364916786) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162479))) (node (node (node (lf 13221798021) (lf 1008913531800387648) (lf 13221798021) (lf 13221798021)) (node (lf 401453) (lf 1044951123838697520) (lf 401453) (lf 401453)) (node (lf 7583965257) (lf 882798996190953514) (lf 7583965257) (lf 7583965257)) (lf 16577880243)) (node (node (lf 1225005487863463944) (lf 1080963973643681820) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1499191) (lf 936852085713534984) (lf 1499191) (lf 1499191)) (node (lf 15101198496) (lf 1062952877159186468) (lf 15101198496) (lf 15101198496)) (lf 17114816755)) (node (node (lf 6641602578041397330052) (lf 8855392010868080934952) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028280) (lf 7674638245168773726220) (lf 175926223028280) (lf 175926223028280)) (node (lf 108807751488355205487820840) (lf 9003074050948594499626) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359031)) (node (node (lf 1417261) (lf 8855446067257749012544) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 738678309751390228) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590605) (lf 15972810808) (lf 139104127590605) (lf 139104127590605)) (lf 3187075))) (node (node (node (lf 13490004103) (lf 1117015863829921888) (lf 13490004103) (lf 13490004103)) (node (lf 106114751766697) (lf 1062965524495695952) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898670280) (lf 129754989854828) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 139104664576213)) (node (node (lf 14295408787) (lf 1080973869248479260) (lf 14295408787) (lf 14295408787)) (node (lf 135252212596902) (lf 8559928838321111941132) (lf 135252212596902) (lf 135252212596902)) (node (lf 1990891) (lf 8707655927592038826022) (lf 1990891) (lf 1990891)) (lf 210015244632126)) (node (node (lf 1035927981061849222) (lf 9371954890327439704108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 107761535320076) (lf 1663171) (lf 1663171)) (node (lf 128108474212521) (lf 882808892869345328) (lf 128108474212521) (lf 128108474212521)) (lf 3522881)) (node (node (lf 130304007577771) (lf 9150593976835685220424) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 846770198366470164) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090831) (lf 15839232108) (lf 132507192090831) (lf 132507192090831)) (lf 100066497314844)))) (node (node (node (node (lf 1204359) (lf 139648916504604) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 9372026976508780085344) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967751) (lf 9932570644) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695729) (lf 129757942218856) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5167620109) (lf 810742494416699420) (lf 5167620109) (lf 5167620109)) (node (lf 1482805) (lf 8707502788712033533960) (lf 1482805) (lf 1482805)) (node (lf 2023635) (lf 765702100364902436) (lf 2023635) (lf 2023635)) (lf 8121147447)) (node (node (lf 12751995034) (lf 1135023662652096540) (lf 12751995034) (lf 12751995034)) (node (lf 106115557138605) (lf 738667308461096972) (lf 106115557138605) (lf 106115557138605)) (node (lf 15638241445) (lf 7010555475006696325162) (lf 15638241445) (lf 15638241445)) (lf 3293453)) (node (node (lf 57727649128457) (lf 8265006136212335362102) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503794375) (lf 8707610878401625505806) (lf 15503794375) (lf 15503794375)) (node (lf 16040943787) (lf 134152230699056) (lf 16040943787) (lf 16040943787)) (lf 3309923))) (node (node (node (lf 2483200005) (lf 1116999922052169780) (lf 2483200005) (lf 2483200005)) (node (lf 4228210703) (lf 1062965520469164052) (lf 4228210703) (lf 4228210703)) (node (lf 5436465225) (lf 1062939682751217700) (lf 5436465225) (lf 5436465225)) (lf 1085498367919587536)) (node (node (lf 13892706439) (lf 927840484519739420) (lf 13892706439) (lf 13892706439)) (node (lf 99517816152213) (lf 91268592222216) (lf 99517816152213) (lf 99517816152213)) (node (lf 794701) (lf 9002812838871671652388) (lf 794701) (lf 794701)) (lf 13872496543863466033208)) (node (node (lf 29140078370853) (lf 8264961092519480180776) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 7010528436916257636364) (lf 8523341879) (lf 8523341879)) (node (lf 16040911047) (lf 882808892466692138) (lf 16040911047) (lf 16040911047)) (lf 3326245)) (node (node (lf 8560081976655523119240) (lf 8265060184905422045248) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 1071960074937548814) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091627) (lf 1540152) (lf 139104396091627) (lf 139104396091627)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 1116998268757762112) (lf 2617368583) (lf 2617368583)) (node (lf 7583703081) (lf 950373882530496562) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595533) (lf 11409817642) (lf 132505178595533) (lf 132505178595533)) (lf 68727597867123)) (node (node (lf 1225023082331209736) (lf 900825483422728220) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 31339772698647) (lf 114358336749576) (lf 31339772698647) (lf 31339772698647)) (node (lf 876647) (lf 104464611000356) (lf 876647) (lf 876647)) (lf 139105067245805)) (node (node (lf 8412526040113556504708) (lf 9371954888128416448552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 9002803818478277361676) (lf 106115691421873) (lf 106115691421873)) (node (lf 108807751488355205353373736) (lf 801737494453698608) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3277113)) (node (node (lf 24741897609229) (lf 9150666030031676768320) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 1062937482922655764) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167084) (lf 936856487249707076) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3383707))) (node (node (node (lf 13490266249) (lf 1144037461594194016) (lf 13490266249) (lf 13490266249)) (node (lf 105564995944616) (lf 16376291444) (lf 105564995944616) (lf 105564995944616)) (node (lf 1990867) (lf 1062957274937262148) (lf 1990867) (lf 1990867)) (lf 139104933028021)) (node (node (lf 954862087049461892) (lf 927853678659469340) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813353) (lf 6272559594774731063308) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 103365233541158) (lf 1990819) (lf 1990819)) (lf 140204578824383)) (node (node (lf 22542605918217) (lf 7527136372163099492404) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 8781695091172493295628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835670185) (lf 1071960077219250224) (lf 136904835670185) (lf 136904835670185)) (lf 3260741)) (node (node (lf 103915460059277) (lf 8855365009061525962828) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 6567833605142233874452) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485263) (lf 114361960628286) (lf 140203773485263) (lf 140203773485263)) (lf 109962102112284)))) (node (node (node (node (lf 1335435) (lf 918841537642201128) (lf 1335435) (lf 1335435)) (node (lf 4228259883) (lf 950356287525617672) (lf 4228259883) (lf 4228259883)) (node (lf 1071971074416656582) (lf 107762072190996) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488242360368) (lf 134156257230956) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112711552835723) (lf 918828887084204060) (lf 112711552835723) (lf 112711552835723)) (node (lf 29140480991253) (lf 1062937482117349384) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 93469494558756) (lf 8120901717) (lf 8120901717)) (lf 16712130791)) (node (node (lf 1581217) (lf 1135030259721961500) (lf 1581217) (lf 1581217)) (node (lf 105565801316524) (lf 90169349013516) (lf 105565801316524) (lf 105565801316524)) (node (lf 16443547845) (lf 8707655929791062081578) (lf 16443547845) (lf 16443547845)) (lf 3522833)) (node (node (lf 97318121824421) (lf 8265096208204882935862) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503777927) (lf 8707628892800135020558) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 11945836594) (lf 1941613) (lf 1941613)) (lf 3228009))) (node (node (node (lf 10000343173) (lf 1008906383028650038) (lf 10000343173) (lf 10000343173)) (node (lf 7449600039) (lf 950373881590972452) (lf 7449600039) (lf 7449600039)) (node (lf 53331750395977) (lf 855775199403425830) (lf 53331750395977) (lf 53331750395977)) (lf 1085498367650955440)) (node (node (lf 5435940877) (lf 1116991671687872540) (lf 5435940877) (lf 5435940877)) (node (lf 134702859460773) (lf 8560081958509419560968) (lf 134702859460773) (lf 134702859460773)) (node (lf 1024085) (lf 936838887815708708) (lf 1024085) (lf 1024085)) (lf 136905708437736)) (node (node (lf 88255274414894044026257412) (lf 7600923341861002149928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200686117047) (lf 8707628891700623392780) (lf 140200686117047) (lf 140200686117047)) (node (lf 9076870068535266164902) (lf 104465013653546) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457321)) (node (node (lf 1400875) (lf 8855365002464456196160) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 114358739402766) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 1062963868517138488) (lf 139104127639725) (lf 139104127639725)) (lf 3342709))) (node (node (node (lf 11208351879) (lf 1008916280780783688) (lf 11208351879) (lf 11208351879)) (node (lf 3288703017) (lf 116011228954686) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556937) (lf 1062947379332612146) (lf 123709085556937) (lf 123709085556937)) (lf 66528305913909)) (node (node (lf 12013756563) (lf 1008911876090232860) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 129751499767816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 129753378816036) (lf 1925349) (lf 1925349)) (lf 139105000128748)) (node (node (lf 88859811120682653817520134) (lf 9150395803058917769260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 869299194305052832) (lf 1062926485121597452) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 136904835915977) (lf 97868346441776) (lf 136904835915977) (lf 136904835915977)) (lf 3473723)) (node (node (lf 59926672416805) (lf 9372081002112122585152) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634004080183119200394) (lf 738671706507608084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298240007367613317292) (lf 1044949475376562256) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3506559))) (node (node (node (lf 2885787659) (lf 774711497837576220) (lf 2885787659) (lf 2885787659)) (node (lf 1080969475564863656) (lf 6272523563778688778248) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134704470204565) (lf 15570567272) (lf 134704470204565) (lf 134704470204565)) (lf 139104664461525)) (node (node (lf 10738630792) (lf 1117004865827602460) (lf 10738630792) (lf 10738630792)) (node (lf 66524279136297) (lf 738678309214519308) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852597349) (lf 1044938478783889446) (lf 7852597349) (lf 7852597349)) (lf 140204243271870)) (node (node (lf 57727649128487) (lf 9150449850652492824628) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 129751768203276) (lf 125908377215173) (lf 125908377215173)) (node (lf 9150634525732254580904) (lf 8707746005082144538672) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457353)) (node (node (lf 97318390243469) (lf 9298167931624653324364) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697860) (lf 9002803822876323872788) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080995317913796814) (lf 129755526299716) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 112163272884252))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 9371954909019137376334) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 8707664924895688933396) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 9003056057440805912656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403045515) (lf 918826688060915740) (lf 10403045515) (lf 10403045515)) (node (lf 133602945179827) (lf 8781280757807751200776) (lf 133602945179827) (lf 133602945179827)) (node (lf 729159) (lf 747687701855387684) (lf 729159) (lf 729159)) (lf 9298276040563618513076)) (node (node (lf 1269899) (lf 1080977167783411740) (lf 1269899) (lf 1269899)) (node (lf 11511056563710617616424) (lf 882793497290637324) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 7315693605) (lf 8707908129171172032550) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 26940786647049) (lf 8265069185507607035956) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 10738581518) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742763) (lf 8707908134668730171440) (lf 7315742763) (lf 7315742763)) (lf 3318163))) (node (node (node (lf 1089541) (lf 819754099167117364) (lf 1089541) (lf 1089541)) (node (lf 7449485351) (lf 950373879980359692) (lf 7449485351) (lf 7449485351)) (node (lf 1712209) (lf 130851816718356) (lf 1712209) (lf 1712209)) (lf 132507192074449)) (node (node (lf 112161729912970) (lf 1116987273641295900) (lf 112161729912970) (lf 112161729912970)) (node (lf 64325255864341) (lf 8560027915313891016712) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056403) (lf 8707655926492527198244) (lf 2056403) (lf 2056403)) (lf 17114783927)) (node (node (lf 352291) (lf 1135043453861691420) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 8560036924712169029644) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 7010564482205951082538) (lf 7047274535) (lf 7047274535)) (lf 3391773)) (node (node (lf 128104447402121) (lf 9298276005921082507318) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 7674638246268285353998) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722466349) (lf 9003074055346641010738) (lf 62129722466349) (lf 62129722466349)) (lf 3244397))) (node (node (node (lf 13221601413) (lf 918841539252813888) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 950363986791481392) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 93469226237994) (lf 7583965261) (lf 7583965261)) (lf 16846332147)) (node (node (lf 5435924489) (lf 918834384642424860) (lf 5435924489) (lf 5435924489)) (node (lf 1098981675319574676) (lf 1044909887320424456) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843297) (lf 882808892064038948) (lf 1843297) (lf 1843297)) (lf 17114833147)) (node (node (lf 125906229469349) (lf 9298023796645367906344) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356228145) (lf 792710503989641228) (lf 35738356228145) (lf 35738356228145)) (node (lf 62129453998121) (lf 8781695107665167712298) (lf 62129453998121) (lf 62129453998121)) (lf 3457327)) (node (node (lf 1053936882281627786) (lf 8855392024062220468288) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1044949476249747652) (lf 129751902421006) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104396091597) (lf 1071986461069115448) (lf 139104396091597) (lf 139104396091597)) (lf 3473785))) (node (node (node (lf 4899282953) (lf 1008922877850550356) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446953) (lf 950373883738456132) (lf 62126769446953) (lf 62126769446953)) (node (lf 1008921229322191048) (lf 104466222415934) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 139104933028083)) (node (node (lf 10182981059645083369476) (lf 918844280247222300) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 639588116658765836) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990887) (lf 792724797640802342) (lf 1990887) (lf 1990887)) (lf 2089087)) (node (node (lf 1035927981128999074) (lf 8265096202707324796972) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 565315) (lf 12617613324) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 1071953475719856176) (lf 132506789388457) (lf 132506789388457)) (lf 3440961)) (node (node (lf 97318390292645) (lf 8855365006862502707272) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 6494019607249497178132) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735119) (lf 1071984267280367720) (lf 8523735119) (lf 8523735119)) (lf 107213926793244)))) (node (node (node (node (lf 1335429) (lf 136352529055772) (lf 1335429) (lf 1335429)) (node (lf 6936768500368374268044) (lf 9371954912317672259668) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1504262754050629646) (lf 936830091722686484) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 62129856913457) (lf 130855843250256) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7453250302387237781643) (lf 1116985074618007580) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 6493893499862860808200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974871) (lf 91270471270436) (lf 974871) (lf 974871)) (lf 9298276040562678857908)) (node (node (lf 12819112079) (lf 1008922871206674460) (lf 12819112079) (lf 12819112079)) (node (lf 21072691250) (lf 6272631652368769122316) (lf 21072691250) (lf 21072691250)) (node (lf 15906709733) (lf 6567833617236861780010) (lf 15906709733) (lf 15906709733)) (lf 3293449)) (node (node (lf 57727112224777) (lf 9298167918430513791028) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 90169483231246) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 9003074054247129382960) (lf 15906726059) (lf 15906726059)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 1008913530995081268) (lf 4630585349) (lf 4630585349)) (node (lf 4228210727) (lf 116011094360078) (lf 4228210727) (lf 4228210727)) (node (lf 5436465229) (lf 801730904363253796) (lf 5436465229) (lf 5436465229)) (lf 132507057856689)) (node (node (lf 122887) (lf 864790088797028380) (lf 122887) (lf 122887)) (node (lf 103915996995749) (lf 747672308692598792) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056347) (lf 846774597486788644) (lf 2056347) (lf 2056347)) (lf 66528306077753)) (node (node (lf 1400995) (lf 7084360464600666636328) (lf 1400995) (lf 1400995)) (node (lf 69823350956087) (lf 6567806579146423091212) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638257863) (lf 1062942977796014122) (lf 15638257863) (lf 15638257863)) (lf 3227941)) (node (node (lf 128104984289417) (lf 8855337980866691924032) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877828) (lf 96766553096206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 110016382146554406048989228) (lf 114361826410552) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 1080969474624847936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583703085) (lf 14161412144) (lf 7583703085) (lf 7583703085)) (node (lf 7584096337) (lf 1044928582776586282) (lf 7584096337) (lf 7584096337)) (lf 16846315699)) (node (node (lf 10035389090457404407816) (lf 1116992771199516700) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 34638441930803) (lf 1044938476770623496) (lf 34638441930803) (lf 34638441930803)) (node (lf 1843360) (lf 1071960076413943844) (lf 1843360) (lf 1843360)) (lf 17114816747)) (node (node (lf 8412526040113757855906) (lf 8855446054063609479208) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028272) (lf 8560081960708442816524) (lf 175926223028272) (lf 175926223028272)) (node (lf 108807456308923179341512744) (lf 129753781469226) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408183)) (node (node (lf 26941055131685) (lf 9150593972437638709312) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249731208) (lf 765699907515662356) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590573) (lf 16375513144) (lf 139104127590573) (lf 139104127590573)) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 1117015865977405536) (lf 110512261111943) (lf 110512261111943)) (node (lf 132503030833321) (lf 14161674320) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898653896) (lf 134153036365940) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 139104664576181)) (node (node (lf 12147925125) (lf 1117002666804314140) (lf 12147925125) (lf 12147925125)) (node (lf 135252682399910) (lf 8707502790911056789516) (lf 135252682399910) (lf 135252682399910)) (node (lf 1925315) (lf 8781442903887011250214) (lf 1925315) (lf 1925315)) (lf 1720444884563640382)) (node (node (lf 1384489) (lf 7084369478396991160372) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 8781587004781436207116) (lf 1613893) (lf 1613893)) (node (lf 136905372803273) (lf 936852088397889584) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)) (node (node (lf 103915460059301) (lf 9298167929425630068808) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871749) (lf 8707628896098669903892) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735783) (lf 15973449838) (lf 140203907735783) (lf 140203907735783)) (lf 107214597963804)))) (node (node (node (node (lf 1335431) (lf 139651063988252) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 9298276029010826690656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858267791) (lf 1062952876085444628) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722499121) (lf 130857453863016) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5167751181) (lf 819749693805658140) (lf 5167751181) (lf 5167751181)) (node (lf 31339638579237) (lf 8781289765007005958152) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023623) (lf 846770199440212004) (lf 2023623) (lf 2023623)) (lf 8523800631)) (node (node (lf 104464343318670) (lf 1144030862041055260) (lf 104464343318670) (lf 104464343318670)) (node (lf 139101174472885) (lf 846766899294666764) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443613413) (lf 7231916403891613597738) (lf 16443613413) (lf 16443613413)) (lf 3326221)) (node (node (lf 57728185999369) (lf 9150449851752004452406) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 91268994875406) (lf 13490512007) (lf 13490512007)) (node (lf 16846250155) (lf 936846584397103154) (lf 16846250155) (lf 16846250155)) (lf 3342691))) (node (node (node (lf 4630683653) (lf 1144013272338382900) (lf 4630683653) (lf 4630683653)) (node (lf 7449600043) (lf 14161182740) (lf 7449600043) (lf 7449600043)) (node (lf 62128917192783) (lf 11007164452) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919587504)) (node (node (lf 113259295359110) (lf 954862082686615580) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702322573477) (lf 6494019600652427411464) (lf 134702322573477) (lf 134702322573477)) (node (lf 1024097) (lf 97867541135396) (lf 1024097) (lf 1024097)) (lf 13872496543862660726840)) (node (node (lf 88255274414894044227608610) (lf 9150404808059149271080) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1040447) (lf 7231889365801174908940) (lf 1040447) (lf 1040447)) (node (lf 16040911015) (lf 936852087995236394) (lf 16040911015) (lf 16040911015)) (lf 3162407)) (node (node (lf 1044928033423917192) (lf 8855355995265201438784) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514274869385) (lf 12617629710) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873101) (lf 1044939574134423608) (lf 132507057873101) (lf 132507057873101)) (lf 3506545))) (node (node (node (lf 9597689991) (lf 1116999922857476160) (lf 9597689991) (lf 9597689991)) (node (lf 532529) (lf 1062965522482430002) (lf 532529) (lf 532529)) (node (lf 123709085573321) (lf 1062946279820984368) (lf 123709085573321) (lf 123709085573321)) (lf 68727597867093)) (node (node (lf 3422724115) (lf 918839882200645660) (lf 3422724115) (lf 3422724115)) (node (lf 34638307680295) (lf 8781695088973470040072) (lf 34638307680295) (lf 34638307680295)) (node (lf 942183) (lf 107763145932836) (lf 942183) (lf 942183)) (lf 139105067245757)) (node (node (lf 1368103) (lf 9150666016837537234984) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 96766418878476) (lf 106115691421857) (lf 106115691421857)) (node (lf 136905372803303) (lf 846774598292095024) (lf 136905372803303) (lf 136905372803303)) (lf 3359035)) (node (node (lf 59926403964965) (lf 9298239982621621616704) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 10738630676) (lf 15772278987) (lf 15772278987)) (node (lf 8855504637150434525356) (lf 1044942878306795588) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408255))) (node (node (node (lf 900812293645844612) (lf 1144037463741677664) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131953275011240) (lf 5239505895649074839560) (lf 131953275011240) (lf 131953275011240)) (node (lf 1728659) (lf 13154648132) (lf 1728659) (lf 1728659)) (lf 136905641205973)) (node (node (lf 3691175943) (lf 954875276826345500) (lf 3691175943) (lf 3691175943)) (node (lf 66524279136309) (lf 6493920523659648335884) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929278100447367282850) (lf 855775192826708006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 140204511772910)) (node (node (lf 57727112241189) (lf 7822284277342989189172) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 127552744914956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9150666052579048063176) (lf 12617908272) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293509)) (node (node (lf 130304812884139) (lf 8265096220299510841420) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912724033677) (lf 792714902036152340) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452495) (lf 130854635290686) (lf 140203773452495) (lf 140203773452495)) (lf 109964249595932)))) (node (node (node (node (lf 1597579) (lf 1008898686447255592) (lf 1597579) (lf 1597579)) (node (lf 3288686607) (lf 950340894631034892) (lf 3288686607) (lf 3288686607)) (node (lf 936862535504150670) (lf 114359142055956) (lf 936862535504150670) (lf 936862535504150670)) (lf 13577312604388730732592)) (node (node (lf 112711552835717) (lf 927836086473162780) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 10738532360) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288969) (lf 6567833613938326896676) (lf 6510288969) (lf 6510288969)) (lf 16712130743)) (node (node (lf 1843361) (lf 1144037459110920220) (lf 1843361) (lf 1843361)) (node (lf 138551351550132) (lf 6494001588452941152268) (lf 138551351550132) (lf 138551351550132)) (node (lf 16443547813) (lf 9002803834970951778346) (lf 16443547813) (lf 16443547813)) (lf 3178773)) (node (node (lf 92919941079177) (lf 8855446061760190873654) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 8781415869095107444750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930667) (lf 1098981675117740082) (lf 68727060930667) (lf 68727060930667)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 1008913531129298998) (lf 11074084997) (lf 11074084997)) (node (lf 7449403407) (lf 14161313828) (lf 7449403407) (lf 7449403407)) (node (lf 62127843418185) (lf 1062940782262845478) (lf 62127843418185) (lf 62127843418185)) (lf 1085497268139327664)) (node (node (lf 3288457225) (lf 1135006070465789980) (lf 3288457225) (lf 3288457225)) (node (lf 134702859460757) (lf 8707655911099364409352) (lf 134702859460757) (lf 134702859460757)) (node (lf 696349) (lf 1044925280483213348) (lf 696349) (lf 696349)) (lf 16712122612)) (node (node (lf 99517413531813) (lf 7822284270745919422504) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 8781415867995595816972) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 8707746001783609655338) (lf 1908841) (lf 1908841)) (lf 3522857)) (node (node (lf 368683) (lf 9150512907644345892928) (lf 368683) (lf 368683)) (node (lf 128107132035269) (lf 8707908115977032499214) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307900154029) (lf 1071971067906097208) (lf 130307900154029) (lf 130307900154029)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 954875284275494988) (lf 13355835527) (lf 13355835527)) (node (lf 4362477613) (lf 116012436914256) (lf 4362477613) (lf 4362477613)) (node (lf 132505178579145) (lf 11946688562) (lf 132505178579145) (lf 132505178579145)) (lf 68727329169461)) (node (node (lf 945853788618653843) (lf 1080969471201902620) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 93696104730989123407757334) (lf 130851011411976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 130852890460196) (lf 1990885) (lf 1990885)) (lf 139105000128700)) (node (node (lf 100616656707719) (lf 8264961094718503436332) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624304816) (lf 1071933684510556172) (lf 106115624304816) (lf 106115624304816)) (node (lf 136904835915945) (lf 103365904629808) (lf 136904835915945) (lf 136904835915945)) (lf 3506491)) (node (node (lf 59926672416781) (lf 7600977402648716738632) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 846766899831537684) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1062963873886077008) (lf 1957999) (lf 1957999)) (lf 3539327))) (node (node (node (lf 9597722763) (lf 810740295393411100) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 6493884492663606050824) (lf 1466419) (lf 1466419)) (node (lf 134154714497220) (lf 1099008062188847212) (lf 134154714497220) (lf 134154714497220)) (lf 139104664461493)) (node (node (lf 1310868) (lf 1135019264605519900) (lf 1310868) (lf 1310868)) (node (lf 35737953542185) (lf 747685508469276684) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047258181) (lf 12617826342) (lf 7047258181) (lf 7047258181)) (lf 1148555360443678910)) (node (node (lf 31338833174537) (lf 9298023803242437673012) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 134149814779916) (lf 117111478853765) (lf 117111478853765)) (node (lf 9150666052579047833768) (lf 8560226095687728234544) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359055)) (node (node (lf 130304007577765) (lf 9371954907919625748556) (lf 130304007577765) (lf 130304007577765)) (node (lf 936861435992506508) (lf 96766955749396) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1144046262788374734) (lf 130855037943876) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 113262784528412))))) (node (node (node (node (node (lf 1106053) (lf 131952334995484) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 8855446078252865290324) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806735) (lf 9002812830075578630164) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946257) (lf 127557308317776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476787339) (lf 954855485616750620) (lf 11476787339) (lf 11476787339)) (node (lf 133602810945683) (lf 76974940848136) (lf 133602810945683) (lf 133602810945683)) (node (lf 974937) (lf 846768000416923684) (lf 974937) (lf 974937)) (lf 9298276040563618382004)) (node (node (lf 156132597465100) (lf 1117005965339246620) (lf 156132597465100) (lf 156132597465100)) (node (lf 11511308769138242404392) (lf 1044923083876270092) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7852564549) (lf 8781695105466144456742) (lf 7852564549) (lf 7852564549)) (lf 3514795)) (node (node (lf 57727649128485) (lf 8265096207105371308084) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 6493992582353198022670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 8781695110963702595632) (lf 16040960235) (lf 16040960235)) (lf 3375457))) (node (node (node (lf 872488965) (lf 878301994975412276) (lf 872488965) (lf 872488965)) (node (lf 4228259855) (lf 1062965519932293132) (lf 4228259855) (lf 4228259855)) (node (lf 44535523156041) (lf 134150351650836) (lf 44535523156041) (lf 44535523156041)) (lf 132507192074417)) (node (node (lf 918828891447050372) (lf 1135001672419213340) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 90169080578056) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 9002803831672416895012) (lf 1728667) (lf 1728667)) (lf 16577781943)) (node (node (lf 417827) (lf 1144050653250650140) (lf 417827) (lf 417827)) (node (lf 532543) (lf 8781397853597086302220) (lf 532543) (lf 532543)) (node (lf 7449927719) (lf 8707664936990316838954) (lf 7449927719) (lf 7449927719)) (lf 3490077)) (node (node (lf 97318121808009) (lf 7527172407557188288576) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 8560081961807954444302) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 129754318340146) (lf 68726792233005) (lf 68726792233005)) (lf 3309933))) (node (node (node (lf 11074183301) (lf 954870336271843392) (lf 11074183301) (lf 11074183301)) (node (lf 3288703017) (lf 950367285326413872) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192777) (lf 103365502828586) (lf 62128917192777) (lf 62128917192777)) (lf 16443662515)) (node (node (lf 5436219405) (lf 954863182198259740) (lf 5436219405) (lf 5436219405)) (node (lf 9002857884217955877012) (lf 9127264264) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 193520556769360) (lf 936852087592583204) (lf 193520556769360) (lf 193520556769360)) (lf 16980599027)) (node (node (lf 125906229502117) (lf 9371810772940340330536) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047669808) (lf 846773496364531724) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 66527500509225) (lf 127554758180906) (lf 66527500509225) (lf 66527500509225)) (lf 3162419)) (node (node (lf 1053936882281627786) (lf 9150539929242110165056) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 936859236700815496) (lf 130851414065166) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091565) (lf 1099008059235991608) (lf 139104396091565) (lf 139104396091565)) (lf 3506553))) (node (node (node (lf 9740205152082650513412) (lf 1080980471888609364) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583703081) (lf 1062965523690389572) (lf 7583703081) (lf 7583703081)) (node (lf 1080978823360118984) (lf 107764757299268) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 136905641320661)) (node (node (lf 83418980840616371454885892) (lf 954873077803057180) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 104465887019174) (lf 846754804666581004) (lf 104465887019174) (lf 104465887019174)) (node (lf 1892547) (lf 846773498109362214) (lf 1892547) (lf 1892547)) (lf 210015244697710)) (node (node (lf 1035920284480454790) (lf 8855446056262632734764) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1614019) (lf 7674701295563557027852) (lf 1614019) (lf 1614019)) (node (lf 136904835899593) (lf 1098975073886732336) (lf 136904835899593) (lf 136904835899593)) (lf 3473729)) (node (node (lf 103915728511147) (lf 8265096218100487585864) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 6567806583544469602324) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332567834702) (lf 15570796648) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 98966985670684)))) (node (node (node (node (lf 1597573) (lf 138549404860444) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 9150666047623862812768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920481182758518798) (lf 1062930883168108564) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856716849) (lf 134154378182736) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155085) (lf 1134999473395925020) (lf 1155085) (lf 1155085)) (node (lf 1089970077883973778) (lf 846754804398145544) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1540295949652901910) (lf 6494019616045590200356) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 2023543)) (node (node (lf 12819062927) (lf 1080980466318344220) (lf 12819062927) (lf 12819062927)) (node (lf 21072691242) (lf 6493992581253686394892) (lf 21072691242) (lf 21072691242)) (node (lf 16443580645) (lf 792726996664057898) (lf 16443580645) (lf 16443580645)) (lf 3326217)) (node (node (lf 31339370061833) (lf 9371954894725486215220) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 6494001589552452780046) (lf 5302198343) (lf 5302198343)) (node (lf 16846282987) (lf 129754184122416) (lf 16846282987) (lf 16846282987)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 1080971125033140276) (lf 2483134469) (lf 2483134469)) (node (lf 2886000655) (lf 116011094409236) (lf 2886000655) (lf 2886000655)) (node (lf 53331750412361) (lf 90170691354660) (lf 53331750412361) (lf 53331750412361)) (lf 132507057660081)) (node (node (lf 647183) (lf 900818886352863260) (lf 647183) (lf 647183)) (node (lf 103915996995733) (lf 8560036922513145774088) (lf 103915996995733) (lf 103915996995733)) (node (lf 137453047988378) (lf 7674647265562168016932) (lf 137453047988378) (lf 137453047988378)) (lf 13872496543863466164312)) (node (node (lf 1466531) (lf 8264952085320225423400) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 765688906225369100) (lf 8523358271) (lf 8523358271)) (node (lf 15638257831) (lf 1098971775351849002) (lf 15638257831) (lf 15638257831)) (lf 3260709)) (node (node (lf 792726454291169416) (lf 9150485886046581620800) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135754527527676485877768) (lf 9529917454) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 110016824868412175078228012) (lf 127555966140472) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375473))) (node (node (node (lf 1006706695) (lf 1080971125838446656) (lf 1006706695) (lf 1006706695)) (node (lf 4362477609) (lf 116011094655026) (lf 4362477609) (lf 4362477609)) (node (lf 114912858317001) (lf 1062942981286101034) (lf 114912858317001) (lf 114912858317001)) (lf 9224480056519836713138)) (node (node (lf 1225023082331226124) (lf 1135007169977434140) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 31339772796967) (lf 12617580552) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101198496) (lf 1098981674178215972) (lf 15101198496) (lf 15101198496)) (lf 1144052860663513322)) (node (node (lf 8412490009117514285188) (lf 9150593959243499175976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047669808) (lf 8707655913298387664908) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 108807751456828358694338600) (lf 130853293113386) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424567)) (node (node (lf 26941055131661) (lf 9298167925027583557696) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 801728704534691860) (lf 13893214411) (lf 13893214411)) (node (lf 130307497500845) (lf 936853188714823742) (lf 130307497500845) (lf 130307497500845)) (lf 3416479))) (node (node (node (lf 11342520453) (lf 1135030262339436640) (lf 11342520453) (lf 11342520453)) (node (lf 132504104607917) (lf 15570985064) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 1540256) (lf 1745107) (lf 1745107)) (lf 139104933028069)) (node (node (lf 14295408773) (lf 1135017065582231580) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161190) (lf 8781289767206029213708) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925283) (lf 96768163708966) (lf 1925283) (lf 1925283)) (lf 1720444884563640382)) (node (node (lf 26940786663461) (lf 8264961099116549947444) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 114358605185036) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803241) (lf 1044938479454978096) (lf 136905372803241) (lf 136905372803241)) (lf 3195205)) (node (node (lf 95119232770189) (lf 9371954905720602493000) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 9002776801278559600660) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058063) (lf 16376103028) (lf 132507192058063) (lf 132507192058063)) (lf 105564055535644)))) (node (node (node (node (lf 1597575) (lf 864783498371137576) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488437388) (lf 9372063005305799114848) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 1098981673104474132) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129454063665) (lf 134155988795496) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42334217805837) (lf 864785690750451740) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579221) (lf 78074452492296) (lf 31339638579221) (lf 31339638579221)) (node (lf 16510501062) (lf 8707628904894762926116) (lf 16510501062) (lf 16510501062)) (lf 16712130803)) (node (node (lf 12751995022) (lf 1080987063388209180) (lf 12751995022) (lf 12751995022)) (node (lf 139101174472877) (lf 8707601870102859120652) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676933) (lf 7674638261661448142890) (lf 15906676933) (lf 15906676933)) (lf 3375377)) (node (node (lf 89464347826477860678582280) (lf 8265042165009354391606) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15503843527) (lf 7674611224670521081870) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 1062947375842525234) (lf 15772246187) (lf 15772246187)) (lf 3178857))) (node (node (node (lf 4630814725) (lf 864791194952532022) (lf 4630814725) (lf 4630814725)) (node (lf 7449436175) (lf 14161510560) (lf 7449436175) (lf 7449436175)) (node (lf 6510223439) (lf 765703206855852070) (lf 6510223439) (lf 6510223439)) (lf 8892402629997261095088)) (node (node (lf 1006739465) (lf 1008905279020367900) (lf 1006739465) (lf 1006739465)) (node (lf 134702322573461) (lf 8781415865796572561416) (lf 134702322573461) (lf 134702322573461)) (node (lf 794653) (lf 103365099323428) (lf 794653) (lf 794653)) (lf 13872496542763149099064)) (node (node (lf 88255274378863047984037892) (lf 7379562412976084877352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 7674611223571009454092) (lf 8523341879) (lf 8523341879)) (node (lf 16577781927) (lf 1062952877561839658) (lf 16577781927) (lf 16577781927)) (lf 3309863)) (node (node (lf 1044931881915957384) (lf 9150503900445091135552) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035271) (lf 104463134605326) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057873069) (lf 12751192120) (lf 132507057873069) (lf 132507057873069)) (lf 3277173))) (node (node (node (lf 11208302727) (lf 1135012670153392192) (lf 11208302727) (lf 11208302727)) (node (lf 7583834161) (lf 116012436029496) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595529) (lf 11812470832) (lf 132505178595529) (lf 132505178595529)) (lf 68727597867061)) (node (node (lf 10403094675) (lf 927847081589604380) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 127552476479496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106994141370981130044981282) (lf 114360215797796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139105067180221)) (node (node (lf 3691323431) (lf 9298239969427482083368) (lf 3691323431) (lf 3691323431)) (node (lf 106115691323553) (lf 8707664920497642422284) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789404873) (lf 8707664940288851722288) (lf 132506789404873) (lf 132506789404873)) (lf 3391803)) (node (node (lf 59926403964941) (lf 9372026958916594040896) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 6493992585651732906004) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007368015970476) (lf 1062957276816310340) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3441023))) (node (node (node (lf 1138699) (lf 1135039058432458864) (lf 1138699) (lf 1138699)) (node (lf 131954281685164) (lf 720652915320127496) (lf 131954281685164) (lf 131954281685164)) (node (lf 1744981) (lf 13959954512) (lf 1744981) (lf 1744981)) (lf 136905641205941)) (node (node (lf 10805747849) (lf 1008918473160097820) (lf 10805747849) (lf 10805747849)) (node (lf 35737953558569) (lf 8707529812508821061644) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876069) (lf 1044926379994841126) (lf 1876069) (lf 1876069)) (lf 140204511772862)) (node (node (lf 31339370061863) (lf 8265006135112823734324) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 8781713105571002810380) (lf 117111747322053) (lf 117111747322053)) (node (lf 9150666052579048063144) (lf 8781505959779352690736) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661)) (node (node (lf 130303739125901) (lf 8855446073854818779212) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 846773496901402644) (lf 130306155323533) (lf 130306155323533)) (node (lf 9372026984762366017742) (lf 114362363281476) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 112155286593564)))) (node (node (node (node (lf 1335443) (lf 1008913530189774888) (lf 1335443) (lf 1335443)) (node (lf 7449485355) (lf 950356287794053132) (lf 7449485355) (lf 7449485355)) (node (lf 1071971074416656526) (lf 127553281785876) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 132507192107241)) (node (node (lf 94567463469188) (lf 954857684640038940) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987412501) (lf 6125057697579801018376) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120967257) (lf 792723698129174564) (lf 8120967257) (lf 8120967257)) (lf 17114783987)) (node (node (lf 15101075617) (lf 1117024657037197340) (lf 15101075617) (lf 15101075617)) (node (lf 138551351550124) (lf 747674507715854348) (lf 138551351550124) (lf 138551351550124)) (node (lf 15369543845) (lf 96768432144426) (lf 15369543845) (lf 15369543845)) (lf 3277077)) (node (node (lf 128104447402149) (lf 9150593966940080570422) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 93468018163726) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 12617924658) (lf 68726792478765) (lf 68726792478765)) (lf 3342697))) (node (node (node (lf 13221568645) (lf 1144021519950659638) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567661961254) (lf 14161362986) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 5436448841) (lf 11141382182) (lf 5436448841) (lf 5436448841)) (lf 1990771)) (node (node (lf 5435940873) (lf 1144013269854748700) (lf 5435940873) (lf 5435940873)) (node (lf 134702322458773) (lf 8781442887394336833544) (lf 134702322458773) (lf 134702322458773)) (node (lf 1024077) (lf 1062939679261130788) (lf 1024077) (lf 1024077)) (lf 136905708437736)) (node (node (lf 95119098552453) (lf 8265006128515753967656) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 9002776796880513089548) (lf 17114325175) (lf 17114325175)) (node (lf 62129454227529) (lf 107763548586026) (lf 62129454227529) (lf 62129454227529)) (lf 3457325)) (node (node (lf 129204227498123) (lf 9298086860234290741312) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455598217) (lf 8781695092272004923406) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091621) (lf 1098992666072973368) (lf 139104396091621) (lf 139104396091621)) (lf 3375481))) (node (node (node (lf 13356032135) (lf 1008918479804039244) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446957) (lf 134154580099188) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 12617777208) (lf 132506252353741) (lf 132506252353741)) (lf 112434676557187077582389300)) (node (node (lf 1220629) (lf 1116998268757737500) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 6124958620587021942796) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876163) (lf 134151425392676) (lf 1876163) (lf 1876163)) (lf 139105000063164)) (node (node (lf 127005875314855) (lf 9150404810258172526636) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624304800) (lf 9395699724) (lf 106115624304800) (lf 106115624304800)) (node (lf 128108608430249) (lf 936845484885475376) (lf 128108608430249) (lf 128108608430249)) (lf 3350935)) (node (node (lf 59926403915789) (lf 8265060189303468556360) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 7674584206371291693076) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574799) (lf 1071971073140834384) (lf 69826572574799) (lf 69826572574799)) (lf 92369915805724))) (node (node (node (lf 10403029131) (lf 819747494782369820) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 846753704886501384) (lf 3691421747) (lf 3691421747)) (node (lf 117112082825364) (lf 15839002732) (lf 117112082825364) (lf 117112082825364)) (lf 139104664330421)) (node (node (lf 1212552) (lf 1144026463994478620) (lf 1212552) (lf 1212552)) (node (lf 66524816023605) (lf 765699906978791436) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047258149) (lf 104464745218086) (lf 7047258149) (lf 7047258149)) (lf 3162371)) (node (node (lf 57728185999399) (lf 9371810779537410097204) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377247941) (lf 747685508603494414) (lf 125908377247941) (lf 125908377247941)) (node (lf 9150666052578913616040) (lf 8707800048277673082928) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457359)) (node (node (lf 103915728511117) (lf 8855446074954330406990) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027697804) (lf 801722101290909716) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1144046262788341966) (lf 134153572876356) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 116559171977244))))))
set_option maxRecDepth 524288 in
private def p31477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100a240c46f09013e5e244848705b93cde2378f369ddb11bc77643af8a8e1284032838f08660eba7cac045013d3e4e3c88f918ed60d42127c24f06560d1a3d8c7b30f6133b62e286da971f1a6c2aa86ba88fb33845c7823719d90dee1bd847c890319c42404f8f847a2eb27c5c3031f153e360ab82dc9c77115c71d4f8b849e0d3a7c4c2431f0f1f643a2c7b30e893d8e2378f629f0b0cd43744f83879e12ba7bfc3271efd3e0625584009eff1e343c787691e193df607580229ef719ac27a4f4d8d4a3d32789c69106523c4a7bcc32904d21ba47bbcef706993dd608080fd0e9b00ec7aa42db85b60c343a68f738f9e1d5a3a5c7d30e953dc678c87be9edf1a7c35184f488c31184264476b8eda1daa7b6c7d90eff1ecc3bf4f4d8d8a1bda7a3c67f0db921ee43d8f4d1e8d3dae1e7841a9c531a4c17a8e289ed30c541b1492b866231c243dc92b10f53d9e192834a8fa31f4c3e88f4a9ecb09fc1864f6381e212027b0c4a11ebf150435a4f5d8a5e15e27adce230045117e22f84c89eb315847ac84f49e971a547a54f598b661b2436d4f578a2605327aac3391ea6015408b4f5386723c7c7778103004524ae26684b712553d462f0861a9e9f0ca43c3878d0fa61e3c3aa87d10ed20c3c375821f06993d3625b887a9e970cdc374474f8f861d3a7a4c69b0d2e13d27a3c11d12553c461968f111e293bde77b87d09e8b1a6435e4f438be2106a7a0c33d022612b437b4f3f882e17ea79ec6cd0d9613d279dc4730d96193a79cc46f09013cde1bb847c9e6b11bc23e4f338f1e1e32798c0d905113cbe12a834c9e0315847804e458a5214347224f2d814a024c5b24f2b84fe367a794c6690cee13d2793c257069d3c9634c86650cde1b14791c6f51e4317a42f684f49e3f0ce408947518eda1d4278ec78d0f1e1da278dc56d0d813c663e987d09e2f171436f4f158d2a0cb43744f138dd23c463e887d30ec20d2a787c5e10dd53c3612b834c9e170e441e54f09823e1332783c7cf0fa93c1608d80fc9e0714a437a4f018d32155427a86cd0bd21bd277fc46f0cea390c27a4efd8cca19bc27a4efb8d3a1af2392c7cf0e493be6359878d0f1e1f1a77bc7d30ec13bd635282e89de71a6437b4ef18cf21af2777c105022504de01b81369ddb0ddc23f4eeb8102176a774c5390a6e125a773c5930bf13b9635286f68f7b04ac29c87bc9dc713ac27780db051d3b8627784e300ae059a76fc041014d3b76040809e9db7146c23d868c9db314342bb4ed78a1e15da76ac5111caa15ea0e3c58d010207dc0e34ea58a5e3a92769c5350bf102a604484ae814b029400480a89d0714d42c98e8302d53b462c681c29d9f1a6435f4ec5825e3b12766c51b0d093b2e2c382149d9314bc0d18e909d8f14a42fc4ec581b20adc7374ec38d3a15cc35f4ec1810e071275fc36507ca0dd23bac7850ee93af639a87289d7716142d74eb98a5613d275bc1e9038d16ae30285aa9d6b0e540114eb380f60262758c36508f20dca757c12f09c613ac0b5801305213ab60978011003205ac27282908b57160c2d54eab8a1e15e2754c04908f603ca722c61f0af11ef602f81688f77012472247058e0a1eea3cdc7bd0f353a9e2c385d29d4b016c0b546ff867617e2002c6ff00093a8e28c85d29d4316542574e9f8f7a1e9274ec3650a0e11e41ba4e9b8252011c15c815287db0fb425747478f961d1a74cc4a907fd3a5e38187b887170d9c1c54e9580be125a749c5290af11ede29485768ee71eb43db470181aa1dcc380871f01c93a4602d81669d1f058c0b2801109c60722736c1291cd91ea638287a88e6b1f2c39a4e8d8252012c28f81508f2b135c38287948b170da402e84190a660e722c4c5890b1612ba745c1290a3a191c0a9800b05193a2632386849d0b066c0948e89029e136426d8e849d13001c004816709c60712743c58d0389391e1b3804b0a3e0e1a390c3670096147c1c447038e061c82001c12702fe0b3c723800305013a160b38e8380220712740c3d307fd39fe2d78e7d813239ee3d387138f0a1c4a73cc7111cef1ef43b84e758252012c28f814e9ce71e94396c7bd0e5939c62cb808b038d39be323828e9cdb1474323828f0016054a2edc5930389175e2eb84db0bb539ae28885749cd3145c36d49578c8e0ad4344495592aa255c4f0842d13c9255e222843913b92556225843f086627ca4a5c95712aa19544a54e67811612ba732c6470a1e1a0a731c0870b1a0722730c5350b0e180272fc34f0ef71f043e187648aff1f143d9877a8afb15fc26c857c9cbb11bc24b4e5b82f605bc5524e5988a20f3c20e4e57810207a404f4e558766125a729c5930bf539462ca81c49c9f390c2fb4e4d9c660464725c105004539261c9839502d5391e292815a9c8b0d9c23d851b0715390e2c8858f095d154e1ea84af0b1e108a2a8c55309a215423c0c3d708451c1e38387809c8311542644e3f81e203fa71ec391079e113c20e4e3b8722108271cc45b09912616237837708fe03c44ac8985131a17442278e37879e0fea71ac64d051d17fe2c981c88bfb17fc27185fc9c67040c08c4e318a1e15d2717c2ff069538b62dc85cb09e938ae2dd85cd09e938a613f82da9c4f1254712c07307910aae13f82aa9bc7182c3038de29c4701fc04184ae9c4303641464e1f824204da70ec0410141) (ReplayFast.packedGroup 6 0x436e0ea8d70a1b3073c58a50d789ca1a2286ac04721a714740a950d18a823e6a1dbc3b7092d433e296852b092d42b628790aca19b37bc865cd9f053a3342864c5190412054a863c657218b3dc437450c38d221a4c4d150c18012071285fc459099d425e04090968ea31d443ee50bd866638a285dc39108ae0f2a85cc09306de2daa85bc5c51c6d42d634e8f1aa16717141fd4fe58d321bdc7f286faa163010c04f4f5184b23d42857c087004542b628686e2a15714f4122861ca153105c2354ea38b1a3a8a853c08103894296229841ea14718b436150a18a3a1a0a84fc0af081d42761e78400a13714a479e50998086054a84bc4db038942562af856b09e9424e28a858709e9135e26b877506e142462b986c0a11f3d2c45445a18b42226a846c14f000e059a845c1851ad142263bb8732a10f17d42f984f4a10b3ce479a86db01de420e28b8386a10304140588110a0fb0e7424b4897912e41f4266507f80aa02d2247c48f0fad41f608e8896a0f71394342507987a6100283bc6450d0941d62e285bf070d41ce3388fe6a0e301f404f506f85ea1aca836c495079541ae0398100a0d30e4420d50679c5a3f0436d506580d203fa2d9c5bf0b65418e25583fea0c315bc7d8505f808a417628d8388a0b715bc36050598712145c1ff505780b605aa82ac6ad18c1414e2a38fac9c6f114c71b50518d321b02827c6c5209b1a6437a504b80c603e2824c6950dd125862b484f4912f225c25b8960a08f147c1c5504580e603fa821c2c11cca0b22820c697051540fe1c88468a07b3c643be85df0dce122c207503b8b0e175281cc36d0ca23cd2810c5c508ba3bb41bb9020a06f0cfc0895035808a0e1a807d00f0fb140ce2048f6d0dcd401e22b9006a06315bc361502f8d4a0cfc174502d89521002815c6a5067e1bf2814c5730ad20e1a813cfc1095d409624686b2a04700fc01c84029f2b01f47ca502187f6100c1e9901f8082027a80ec3d109e9406e1e883faa0331a84142864ea02f194479c501589ea0f542f5841aa02717ac27a50118b0613e42a685ad0f261e62807c77f0819403604385daa017166c30c50098bca1bb2803c391083940161c7840aa00714542e950019eda10227ffc40f1eda1baa383c7070f693ff634886e89ff7168430c4ff985060372346c51b070d1a1e34684dd0d0d3fde27f8e1e9feb14d40b54ff39c8617ea7f8c72d1c3d3fbe28883869f5305741764fa18102029a7c6c04b0a3e054a7acc6c50de93bfe7ee86f49da312543604ebf80920e1a75bc5e1066e1bb2747c69d0d7d3a0e1c883c49cb700ec01f847e8fa7016424b47cf86fe3cd23e6c5e30c311f2e2aa8f588f87199c77f470185321c023e0c2651f511ece34a8f8c85570bc415547ad88ae3e8209bc50b026d1eae0958ed08f4704b474745ab89f216aa3cfc12d1da11e3e0968eb68edb140c75f4281825a3a0a0bcc1791cb5049e093828086e30d941b8437386ca0dca1bac36506e904d609081348277048409d4139824204e239ec76d0e791c9e3c787268edf1f343b7472b8f9a1caa3c9c7cd0f451cfe3d9873e8e331ecc38c473b8f661cea247c7c3091d1e163e187c08e931f3c3a447558fa61d523a0c7d30e811d7e3af879e8eef1d7c3bb470d8f0a1c323a9c7ad0ea51c7e3d6871e800b1f2c00247838f961eaa26bc79309ad123e3c1848e9fdb14940adc12302b53fae0e184eb03823fa600c828e9e6304bc7984e9d806a3a72752c12b1d493b060968ec09d2304ac7484eeb825a3baa731c12d1cc5255e28e89569cdf04bc7374e6d856a39b2745c2b51d1539260958e489ca304b47284e35825e38d22ffc12d0bfd054e094815282a304a40a8438386ce0e0a1c4c3670711193e239864e81bb11d406e414d825205320a7c129029d052e094814a82d304ac0b4416b825605aa0e0c12d0381059e095816682cb04ac0b241638256058a23fc46f08fd120e237848287b70dac1ed438586ce0e121c3c367070d0e761b4839c839304b40e441c3825a070a0e2c12d03890a3e097828e852304bc148428d825e0a32144c12f05110a2e097828a9c4304bc7104ef38d8a3bca7a6c33b1e993cee34f8f3a838f04b40e34ec982563b22738c12d1ce13a160f28e849fcf1af43618b8f0d2e3d627f2c6cd0d9617b47808f290d853f8e04780d29fc30e4c24b4fdf879e0ffa7b8cf710d650dee237867b06f53c0e3518f029fbb19ec3358f209fb71b1477245b38b663dba7ecc5bf0cfa1b8a7ebc391092d3f5615282a7196d3f4e1dd84969fa3116c2654fcf84ce186a74fc5ad0ee33a7c3b84fcd8a2615e27e5c15719f919a634c86bd0d8219a47804fc9823a03f27e3c45107f53f1607880fc9eaf04a47ab478d8f1a1e3c3b48fc3864e0d3277bcef706913f0636486c709e91de63e187789f7f16fc2d984f49f7b19b433e8f20849f0bdc1274fbb8b8a1b8a7dcc69d1f6f19cc35e4f0f866a3c3a783c6951f663e143abcf070ead3ed634e86c09f670ccc7b24fb18ce61b0a7d7c1031c953eb617d86930d693eae22e86329dcb0cfc7724fa98a8636227d3c5451b1137e61b78df89f4b19fc7b145db825a176a7d1c195154d3e861c88f428e371db438d477d8fa61df27cfc039013d3e6e3488f9a9d0f04b47434f8d866e3e327cec11d09993e6e2f0861b0dda3c643d74f9988ba)) (q (ReplayFast.packedGroup 6 0x48409b47ab83d61eaa905c1eb0f3d1db6018876ca1ab0afc86a520986523ff288cc5df0dd51086210841f07324462903c6a30d3e3cf479086f8a40b01cc71f405980b20ed41ce520385920b043238682a40311c41b48699092d3f1e33986e29c070d9c1b58fc69c030c4c1b14c1186ce13c426f847f1e6a03c43424be19c0235f43048e0295772f64608829517c12abe0d3814e92b712b436f417992b62aec0bc8c8b030a2aba8bad1751a6947fe007801d013d47f61388362a3f70d9c1b485711c4947e6238836923ef1a9424b50b388a60d9c1b590b2a3eb0d9c1b585c5080147ce5a28b5b03a22cba8f8c36b06d23d0a55dc95b1576328c0b98ce8a3df06a48e851ed88e20da48f5c69d092d47a60f585d4a3cf19cc7a2478f81021e3a7fdc4451ff53a0e22b8e82a3cb14f431a51e388f60e224b0c55d12c14786294858f09e9477e4d9843f135525164a1893d0caa2512846c52f0336144c84651dd82d606d28eac1c1038600248ea51dba216152a8ecc12d038a13b401151d7808645b28eac4db029d474e04081c0a3a3144c8e7c043029d47362978164a397144c0d591c9807a053a8e0c1a52381471e3868730a38b138c2ea427b8c5a09ea8e1c3c300e94706297805702d146fe29a8164a37b016c0b151bb8b0616b28dcc03b00e946be29791aea36f015c0b351b580ae058a8d9c057236314bc0b351af82ce005c27a51ad834246ae02b853502cd46a6028815aa34f0fdc87c51a58c1a468e291854ca34316f427a51978b26465a8cfc4c7090a102a8cec6c10d7a1554794519b856603fa8ccc6791ec5465e29a8600a32b1d7c39c448d8a6a3a4216cc2a1199d0b5e16c848d05ad464e0158e1ea323017c02d841ca31f16340f58ec0a267141465f910d9ce616b279fc52309fe443465f4d958b0e14d43108f3e997f00bc70f44d3877e391a268c4d109a616b265dc7770e1d30362f286ea97bf2f7c6068cbb05363652658c039226532be8c789e1085e27ca601c2a1052e32725efcbdf18060a846574bdf852a0a5c5ef49dd93ba0a8414b8cb093bb32fc14d8d96886311044ee442b885610c44ef49dd886a111c4ee518f885210ec4f24bd597aa30d41508c62983b307466b82a11b8146363388f34a31717bc1cb841aa3130f3c22985c106fe0fea8c3c3c10a2200fc1c4408581ae02140115185893a131a8c1cb471942077c6b850eda1da070a8c0c5690d7d45fe01f851107820e1a8bec1ef0086029a562c157066e33d2552cac5197a322c0be8aa4958b2b140b88189155d2b16562817319ed45ee3d8878aa2f3003400d809e9557145c28d86e292b7256c0c3817b03262a7a4adc95b031a05d45554aa1a2f235d24adc95b154145e666881d916c945de00580a0a2c7458c6685175998e074c5b05173859245c606c8290a2b745c48ad8b3103aa2c528adc1d722b545c65b18ccb03a634da8b7c0f301fd45b628c814e964708b4591516b861234e28b4c11b0225459e04980d2859b0b3408d835ea2cb1144264516396ca074c69c51618a3a05328afd0ad0aed45766638b6103b235b28adc1df19294566021814aa2af09fc6cd51559ab635a414c8297052a364c5fe90d5195139a633d8e691e69454e094812d19350b3608d82cca2a332a458d81dd19b5453e63f81d718a545361848c52859b0b3418b86c50df225c48a5c1bd18a5312614a8c34987734c414a8c9a92e3164c0e1495f80de01a4011495b8302320a166c95b062e3d34266914b059a257425b8894859b0d8463182cd059e0bec61d887b034204024add14b062e0c547798f4d12e2257c13f895a92e33bcc18a8f4d062e452c4b88eef04fe31224b8c9711dde07040de8c45052a0a6414b8c2918a243545e65149917609fc4664d99834e052a659c98b04fe267a648cc911966355c0e68cb0996707440ea8c9c995700640794c919a4e34340ed8c90980f388c88b809e97ff3cd40794bd997fe301c65982a517b1301e15182a1180d2ffe6cc8bff054e32aa588d149162207345a1514b9e9a0c548928c5ca293074c0e78c9ca28f2cb468681d91921451628c814ca287010407950578a6a415a8a0c52b0d5144fe0de8d388b7f16fc33d86da9893256c0e08331037a312289ec6f90df61a8c79e513b8ae242ea89cc0b30162008a89bc045226544d605e8b84a26701f4050513181020282897c63d082e18d2896c047009611fa895c4e709da17ea3e8c7d10f0d3bfe36f8eff0db944a62e2863ca24f38ac36f51258516193432586f6a2473f0483b51218722105c1e5511f800e028288ecee902d5446e08c8e4d09560e6420e511987ae008a88bc041008a11fa77fc6c50b663bfa88acf6f0df5432602190c8a22701f405a51119b06030c5b7510f89ba0a2a886c54d22171d7c399510989520fea883c0870bfd42f627586888ea33d2c3a890bca20b040c0895103a1120dc2880c10301b943fe145864d0c8e1b7287ec5d10dbd43ee386879ca1f3105c23450f78d12147487750f580720282879c429081943c61258d74a1df083c876c21701020722875c5c70dbd43a6349869111a1439e27585d4a1cb0cc40de8d3aa1c71b3437e4d2584fe3492870c72d0e21437e1068e63042d349619881bd1a49436686c90e121be3442870c1cd03b22cc286fc1d3168d436665090d9192943760e681db1a6d) (ReplayFast.packedGroup 6 0x4df636286da984f309c6e682a119bd4dee23784730d154de61958f26a6ef1a9437e53758d4a07242ca86f4a6e7002c00481ed038a13ac1475371804e13e41f2936f874e0dc299dd33b1356112c4e5536d865a3ddc78a536b8d32416a850c58d1d810b1685082c4a6d304041ad80570342059a9b3c11b020201c47aa52718d3a48821a3c2f1068d3c9679292ea8ab7159c2ad8f3c8f9f19d43e74eaf8b2e49c2756c2df1d5a3abc0e44c0788de301a8aac29322a92796226844913c94d9631d83f30c694d8e1e88598a6c319c479b535f8c8e1a2a9aec6711df5402e067808f20154d6e29a8ee6a30b11248c253598a3a1a2a788c2f11e212c560ee8b14a5af434c96b8152a6af0dac1b3840095d32ba40618ba4a6ab0bdc1a753538bca10dc206524d879e49329a8c5610d854d3e06f9044a69b3c7426353498ac64d229a5c0b715a14d262ab84f4a68f17241ff840307a249c410a821304da3a329a2c5f121494c7698e87daa68703dc0db534186064a92850d0a105814cfe22684c6a67b10dc4d4533b889211344d653398a6617ea99bc40108060f3c23553359936336c0eb8b1aa667137c27886889f3317147cc53318b8a11741fd532f88e61a22996c7d300e948d60979234a65701ac07f5329879e107a993c5d10dc14c9632d906ea59b0f3c9668422a647168c6f5532184ee293298fc3cf08a60ffa98ecf33098d42961e790a487030e0423f531b8ede1e6298cc2591ff5402e1e7844f262e0ffc2ee900aa62f0f3c2279068a62b0f3c3d64f9b84a63e6a1cbc397092d4c4e2a383010d693cee36285bf1fba3cec79053118a863eb2987c6c51e2d3ef636292eb1f7a1bd2903d2070ded4c3628b838aa6170364984c04701e54c1e2828134a3c701248f1530582ba0182981c25f06994c060ef8c54a5ff1da47999184a5fb111c26352fb8a3e0e2290bd2170f0d4be6023814aa5ef08bc62952f58d1e125a979c2f905fe22aa026c0ef00994bc63b08f191ff94bbe097812b05dd4bb62e3831aa5a74b4c3c8521d82ba4872975c6c519d945368a68c5ca59f0c0496752e98b3647cc0eb81dd1a1d4b9e2f1824080bb017424b52e580aa008a829c4a120a54b8e2588912a5c300ac09c5059a0b20ff296fc06f01da03e296ed23312c94b6e12a80d0a5b3137c01152d786fe120a96ac76b1e194b4e3b5834c9cb709741a647078bc61c1a1bed117014101361be8e5b222e44b402652d1892a1bd2967c5470d614b3624884aea597397c35852c988a2132a963ce3d14054b1634384a920ee0dfc28a83fa8e0f186c383840e9f233e443e4502589124092961c413092d3b3623f8ecd1e7140e62449038875b15042508785075a122c7b052c186024a9295fcb55158202dc5d652bd80e644ea95dc6a71fc14ae65068fa5131d4ade18182f912654ad60f78fa0a567396c07f52b184fe0a2c6cd52af9d6a0f22956c67d0cda13d2955cf8704814aa67818574a54f0bfc78947799c8e1de41c352a58a861ac2951ce5f0d654a5e2cb83daa0731e148124eb586d23ad23bcc517041d1ade7e09296875b1e143bc86b720720eb2950c53d0369116622c84c8a53f1a4c17c86b2a53b14342ba529b8cf63ce294cc6c521d54a5e36f86dd0cd638aa279c4e109e61a1294ac043249d41ee26c907aa52705ac1cb853508454a467748168a51f137c2738576a453139c27886a924514a360d78ea503714a2e8db8100a4c3069c930528985da0b9c350828ea50f09ac1b150478096411a6fcc5411bf14a165558382a507136c2718576a503011c0a8527f8732008a93ec04724a145ce8b982c2a4f7036414744ef89c213bc2ea4fef8a823fba93ccee902c949de79c868d08fd49d63df92739e323ada6dec6091b7949c604581c8a1cf1374873526f82ba06ba936c67f1e713fbe12c8f9a9b8b0ef47f74dbb9ac637143078dbaa4d714640a85135953a44d462b526984de0d8a933c6450d9d499626d84eb0d09498e26d84eb0d05498628e81fb239d497e0d89237037149760f48fa0a4b70a54602525985c2125a92bc6a50df54956323923aa4a71794057840ca4a314640a9524f8a3a0542863c691218d49361cc8422a4971b1436f5249841e1b24876524787223972922c1bd1a3d490e19d835c8b6f16dc27a503f879240fc1e643118eaa06f4188506f8d2641ba920c36f1bed48fe0d0923d80ae01d291dc51d0d0948e620f8423072211b291bc05702d542f626d90bca46b04a41605233837a0c3a918c145059148be72d80fa9def098c12e887a93933bdc904497d8ab2159479e497592fa195c32a897492fb25f432d89c8a45b04f40d7522b838a136c0a9522986d211c424b522788de1b147115225884e10ec4814ed99db214348e24d3d9b7237241f28b5e96a72d4c23c8af49a2b34540ee81cf1a7934566bd81d71a29488e26d84e30af54886097812b05d5487e2498473051e0baa90ec39500c1486e02a803900e948663ff880100451fb63f687eb00451ac635884870d6d485e78c9208a42b403c376521385920b043238290a067177c819521188aa132a907c329064a23428d7c12b235d44ce0ef91329ebf12747af51e98b1a47a2657c431195d10ae21a842a9d6f1a5475b42d9854a0b6286dc1cd21b5483618a8fc6a3c7146c8f1517d810245f26ccc03d1b3104de04381c08243))) (q (q (ReplayFast.packedGroup 6 0x25447d5469a8d2120c73a804b20521b0aa34c519008e053c0d486c2a8cf31e41d38c72a8cb072c79c8e9b0a3e3cd2a31d4591e72517e0e5804728be518c6358519029e06a462f8c690d5a31b2a31ce9b0a26146482a545f8396075ca2f8c511d36144c62694618d5a311282acc7d20aa31e2635cc6b28bf075c623545d8d5a3132a2dd45b15fe073457d545b83b2073c6145459a8ae2c2c62b81cf18a523d623c8091012a23d2a2bc1cb014951560e58c55014a514271ac2ad1c69514e15d90d298ab31540ee81d71881315662781cf18a951465808b0903a22bfa9aac26326a927f647f8f9d13f9513e1938f2ea89b4b7c01149fd896e27f2a25c2552545512634e9090a1134224090544780b602d2875c31721d5511681b84ad20553aae34e8fb51d561af2a21c6a505d951061c78433081d3ffe2f28ffea87f10dc807543d886e485aa1dc74f1f2d272612a82f9139150e617c92ffa5fe0d3a862c49b0caa1a4486254378d8e4062a1ac335246550ce33c8f38a8630044050542f88a20ff2a16c573079540162199004a85700f407c54299f0a267619a87d51ee648ca3c6c2550f19232e4658f9d096e2672804c3352011509e1fa9136a84b105c2fe42bf8a3a0afaa11c12f02560b9a9b7c4fd26dd508624890cf035a0eec2bc541f86ee0fea9afcded1a724ce61188cfca5c31a747da86bd0a1e4d7a8f5c2512725437612985e3048521669008858a1570c9c72d4fcf8a863f3a81cc315241a1b0c1b1859b21553bde00a801b016915fe239828e875f15fc1d74707815e1c1a3acc25913a50b6e32b82ff04fe1a4c18682db20721d6212dcef7112e096c13089409cf339e404c497592ea30aa647c1d7191d25d662081d3160119764ba89d9138e19744bd45098a124b8286dc4971c864ce26f4c44b0a8235f26f2d38112e21bd26f1d1eb0aed332e6658de31bb618146ee4ccb9bbe37943088de8992b325486e90db1a2132566508ccb03a23252a0ecdb319a205c467e541b8c4e4fbaa0cc0732015505e08281109fab37bc3568de69817302c7ea8db09eaf06a47ab541586761a9424b84a50ded504e2f5906889f700a427d83a708f20dcca08d31b0a9d3af601591a91d7a387aa07c1f91b314e0e28281df197d403e2f280af201e1b9a7ecc6c527061b7c7ec866d0b663c8aa06c69d05d1502e32b8dcca8131a5c7105407834646c2a02c33d2807046c8b49401a75e045a9ffc33b1ba14ff62d986231eb1298e531927919fd4fee6db83531ad14fe6178834aa4e749cc3c34fc78b8e3f1a780cee50d963c047da53f786324a627b3c2f91ecd4fd612b90d0a7e73c3c3ee876b1f854fc602f8166a7df3c04365904c9f87095c7e153ed863a36ca9f5c76b26f114ae36e86c30d7a14ac7e053e980d604029f3cdeb19a2075469c53e584fe34aa2e0c5c109e94f8e04d809d0045135e1b284d68df71a6437d53e18a5e3a42046c3d90b3212b404653df8ab61bf29eec3df074a0dc29edc3bd07054f660e581c098cb31941848c469ce739cc09d53c587824f1213dc20104f54f5e04f93d580fe04426cec9ab086626e2667c011001201d2656c1f1239530066008bdd199e0a7c6564c019b3a300414e8c169b3b0a9c14d8d9ca7a718248dd53d18c0e46ea9e7c033006e306a9e6c0d501c904e627f8138824f0b3c09353cba26e32c41e353c9a6ee4f1e2568118a78b14442bd4eb59d6a008c03583c6a7870cf416653c180aa444a8a6c103022131c68a68c709d2f075475d466381aa11e432080e51d2e198a604cc0905420a6c6cd4c0998260a5460440e381aa038a9dfc29b18b94ef66688c190536367a9ddcacf074e37629dcc51b20690ade15b8e208d0b143c35c8684a76f0f5421153b58026006405a512ba0ae14d489585fd0bf63b9426d8f3ca76718343098e18a7630f948994f53896212cc537c4b711e920ce10786e10d920722413c4c1098627ea26ac87d0f0a4c42093c7350e8e46a426a8126904b126c24f898685ab3d4c08d833d02260b544138825275d0b5619e811b1e8220cc53791051ea60a2416a8c709e83046c34c8f40906720cc08d833d022620c49d74833a40220ca9d7c10101fa015401d808485ab30fc16a8c5ca5b304a496c8150a75b00f49d5c51302a14ea67b9830aa74f11d423780f294df016c7a9816b1d4a13642728ee908de1a245378a590d5a29ca9d2cd890d5a364a9d1d3a31b12182c6c153a38c1e18347034f5382363c7c19c81050206045c944812b00b63d4c9d080231e0a00ec08053a1801e03cc07e4f5382360ce408b8f1f02064a2402d812b245e3d4c266939f905a12dc3f4522f81de48ba940c64705153dee2df8f7b0db50afe15f9280a73b13e429283a90c2215329cdc0870391460e00480b4962b460c58a4d23837a348a4f2c43713c94e660de827f1a4504ce13f81331959485e90b9397893e131a206c77d08194e5619c835ea727055c12153518d361a5c27a8efd26a14e462f8904ea71f11fc345538d855a07b49b9828f003248aa9c5c1ed03814e260c38cbea70f327c65e817b19092f6e5ed829f1981460e9c3918303b22d8a9c3c1df03b62d1a58acccb162a460a9c2cee920f94e0e36286dca70316540e1500b823604027e3c3191f8d1ed671e80ab04d2402a204c7af0f6a1df479984c7090a10229bfcf772411) (ReplayFast.packedGroup 6 0x25a2582c0f109052bfe78c911895fb0ca49bf4ac58d2a1bb254dcf770dd52a66194834c94ef0cfc92b47b9a25a434a3abc12b025206c23a3ce9527091c8e34a8fb30eae1bba38ec1a523651c3e76282ea856f191c15b470982ae0bcc562835319e5155634d85550d811bee34d86970df51c1671380730e031eec07f46fb8c7a424c31d46638d8e1b72330c4e50d4e0a3c174464180fa38722d3c02d26dd156e34c855b0d81154667b818719c9153e34c86fb21361bda280c69927de1b0227dd1bf24f212948264373a0ea1b6a1b6c165237e1a8c7ac4365a37a045a13dc45720d1049e1f1913281cb1b1477f40d58b0e188c80140298b0e188c2ea402587ea3712002c02900cd000e0de8c450006312c28180e5073e009461481cb000a311c06a8125829600f40804005988e05b40018c4b0a0603941cf80251852166c0e580d5024a00147ab940f033631446268a99186e1ab429294110a9e13ec57f8799179a010c2d34125804a30a40018c4b0a0603941cf80d502da166c0e58c5518825144021945318a242642898c4d0c261ab42a887990ede04945e6827b00e62a62092c0351d6103561b982b9006a2f32001c0e5073e009461481cb0a3e012c73a815302da0a4c62280d51532472c557819d189a310461b84f90c2614942a68c470f2e514c15687350e8e314462186410005035662280251852012c0e580d518a2514c62340d5804a30a402581cb0a3e39d40b680e5073e166c06a8c370336067c62a8c41189a514430986ad188e154474d879d179a1c34014836481ab0094614804b0396147c0a982931cea05b4072839f00a204945e6802900ce1c2406a8c43055a311a06ac0d5024d04960128c290396147c33140e5804a30a40928a9901ca14040b6819b186e31141b686611895198e74d8c468cc3012c0e5851f02a619847b183888cc30a4c025851f071211dc8f182b5179a310c01480d5279a049c38e436d81ca00946148501035231340cd8c370a4a049427c816d0b36311c54c83a7005a0db462281cb06e6001462880f90d5a011c8ca854f15fe1e642d3c76f04f50dce15c82bb179a31441b98eb08a03009461481cb0a02011c0a582b9188d140609280f886e70aec6288479055a310c3808c4481cb04940128c290b36072c62a94510086311c072814b057203e2072c1cb004a30a42cd8c5528a2010c6208c4728a631442808125153205b40728e9b0572144c28f8c4d18960e9c309827b0eea1e74a30855084f700b41d3837326de11dc1ee80f300323b7a072c16d03960094614859b18aa51440218c4728a63144280812515322f34014827b1896391c97d847725ae0a4c1568c43188a035432080e50e3a1c8c0938705186e19840cf945c84f700a40b681cb004a30a42cd8c5528a2010c623945318a211e413d87770e1e3114380836518860e9c1568c4d0a26426213dc02903960094614859b18aa51440218c4728a631442808eb11d3a0e9c2d38c4d0a26054c14982ad0cc6310a092c0251852166c0e5803d04f631546209451188e1ee40ce8c37044604923dcc1cb007a514c6288e750296312c15682b918862f34622803508f21c0474e83dd28a909ee0128c29039600f42cd8d99155e069c28e851f18a2312c3dc827b15fe0ab415c8a9a91eb004404f47b9999e027a385c1a31eb91c0e1cf83f520690d96033804f024b41c45c0402583aa314a002c1cb22c2435428e90d3213205b4012804b007a1c0c62a87b91eae066c3858c4f17a631cca338c79187a049403d83650a4a014403387090e6a00148d480d505963a2c62d470b83ae312c6268c37074e4dc402887770e1e019a381c16d039651445848b0514ee3d5c0cd8503160e2bf41d3852500a2019c385870f0ede1d7c1b885a50a9909ee6358b0281cf23d413d945903961c0c63587b9007a472c0d38d99155e514c73a829305720ab427b80e703ae31446258a9b979a310c622847900621c043b640e798e631f45e98c5b18c2415401880e68f732a6c0eb8a988e0709eca2c81cb0a322abc54e40e788f2190406a87010cc20dd43dc80970e06039a557c03d155d30c601f908284f709ec47acc5303a630d2283cc4703a630c213dd459039631948238ed90d5609ec6358c670a32412c02390d524fa053c63682b302da066c0d4850718b2317c61c914f18d109eea2f8ed918ca411ca2c81cb232a23d4a3186c30c5a3d5c0d4827b062a175aa31c5190db20aec2ec90fb89d61a2a47ac1d70d56411c01381cb18e623d415d8f5722c231e4a33816d033613f461e852500a2153c87d806691eb075c5e9904718e623d463e519583964652a2fcc65208e51640e58c472096465686a8e9b057213dc28c9462a29f149416783a723293b660e5914f0a323194823806328ca3b646338e9b01f13b660e59459229e3b6428c904b008e517c74d927d029e31b463482b302da066c28383a718b2317c61c82cf0a4a46568d491950a9d3b6631681a91db1518e0e58f57004e011ca2f814b02da066ca0881d718f231cca338c3d0a4a153c3cc876f012a0dc2a08cc4f189a312c61b9371074e1494a084c65a8c631948a794658a3a072c63782bb28c9319628e9459039619e4338814d1eae0c8463585d704e24144360869d1d160d046328c58a8cb1b6493285d8a8c751640e5946328ca31aca34946b8122)) (q (ReplayFast.packedGroup 6 0xcfc1a1831d1ba1299e1a193ec8aff11d42bf4a6594ce29945354e738a0a39cc2d650038db2400a0fac1f50f3d4bf628893daa5f7472c07f52e9829e002474352e5894611bc8238721077a0ffa96bc1cb12e14b5629a8167256300442ff52a38362154443d4a6787c2299a94bc47308de124c28e82bb251f1b0434444d18eea1e9c3ce84d10a994a2e98d854ca4fb11bc23a916ea4eb11bc23a9308a4af00fc986522b89fe05d4292854ca447189487c521f8c4648762c385faa3ff06848d951fb80824e9a8f9c1ad04f13c2e2398475055e0a3a6b8c03908e211d403e92e49a5b072c0e88b311d362bca688cd71168e075c6884c97a5d247cc0e78d2c96774ba46b14b17962e07640ee81cf192d2c5e5868b17039a2cea586c1d103b62c32532c3e514c937ee26c84db0bf1299e1f18a6693c3112422689e0982f01cc78549df888a11344ef4c0b8a82112c7034b6b98162dac6fb83e31bf5302e6058e0b07c22dea605c3df07ca2dba16ccc0b05b22f741518c169d9717e47738ecaa3eb4cdc23651c7a38e019a75cc6a11d71324e1d18cbc96a72d4c5a44b13962647d464f81cf192547d60ec81d31a1d25d6a2d89749037098440d51f180fa105ca2351ef8c5243e2895c12b22553ef68598fbc997b00dc65e472386661c8a6f2c6a51bc93c968598f24a3af140c9ee4e978a0a3a5a8cac1d92711460e23a921e86eb142c1ba4ea383e23a8a284c1890a1131ae1568c6aa29f0f54a0942ad855a4dca342c6430d09209e25b8826a23f07ec8f751198412475a045c08b252d443e8f8820a9c07380c10550b3a166082a881c2550496225a87dce9109c63b0284dc2932561424e0579352a0ab1284989504b89364c9281cc49d25f94006036921c86eb00dc1ba46e78dce3db67b694409fa33a540b54fb38d3614bc3604f778d3615743604f7582360d82771c03920e133a601c8edc997b142c8818120994701141fc83cb2105322e2828e1e990b0ac406d8e6e99073b8c7214c43997a06046424afb83b6077457d45518aa2310c9c3817702fe328a2a8cc830aa2060c0c58ce89907321464181911915310e0b78175188533ae56381731985338626d90fa998305340a584db2181045609b8114975314148c94b83a44618d25c0c40108c92dfe6c18b6f03ba382a08ac115020a070258ecb6f1c16077c66b486790ce34241158b9290cf08941118bc290bb2c745a8823d15c521666758d8b047a2ea241ccf33230920b67038e0b0c0a383240dc091019d20562f2832f0dd91ff61968f150fba0e3e3b58f2e8417082c00e801702360e3c05a820b02361ff4276801d09ce005c08b81c90c020ce4057816b16fe2e041188b82871f007400b838e8fc30cf48b4438f867a2162123c157048e3382105cf75071e330441c87fd0416205440d84b7093e003c010801d002e1fb419291fb0fc210dc9a69354903720b425e846106ce0dac43284c110be4cc4608481588e20da48fb8815103620b62308804903747ec40a882d1e260c0c40f84c108be206a416c81508c221d240ac4b7287a2052105cf77041612f4416482f8d260be419292a284173ddc105882d9f3a2012105cf77071e330441c87fd105a219c43282690872082c260885c84170d9c007836b06d2007422d83fd078a0f1c1fd809f251e06b41058d6c905b20e46088cc11eee3dd41b3847f1e6a19fc32880df105e20b47ce8874905b11c41b48f9d23ee20b441e87490ec63d9a417c3291e264dfc134882e905b11c41b48f9d23ee20b4155883c9eef3dd466087fd096212dc24f8801101210d499f92170f1220543c2849f06ce003c238802106d2007400b8f350ca24a7c8fb87ec9eeb20e442dc85b1f3a21b242dc4b7101920be17f8fa5105d1fd666d8b7b03a635321c7cf9d071e1fd425b885a9ebb34e46ba81d11bd5102e1939232871f1ff41c78cc1086602bca2787610efa102a77fc45d0b92507a76cc437272e1e1c78c869120113ac619f93c8998333047ce884a998312dc3f84bdb867e4f1c7724bd98ba2483255dcabb17b20a6414e8bda907320e441f4859816a045a387c69d01fa4a2c3878efa907f330440284c3097a33da41cc83f0ffa3c243f888390982211241cc11d23da20e442c833308be3f44265884f108210942ef838f2002446241fccc1107e3ac490091ed1f3a21a443a883d100a130442f8f07105a3b6426188709db33f1c8ff91f4907f0ca41929201107d3ac6660920123da3e7443a883d1e964b543ee4cc1896a12dc2588cc09d17003c010801d002e389e25884b7243133de1b38cf6907f47b441f4cf790e246344324cc186ce003c010801d002e48648c6881090c30cfc77947fd8ffa3e7443047fd896e1ff255dcbd915760a5c14d8cc099cb06ac9d64c7d867a0d7a63cc679160931ce252849698db178c4e045b78b8616da284c2a30a1131ae0f682ad245531a61ae810d06c5319e0f28aae98cb02e45da4c6181e23bb262fc6732071316e03e911f22253166079800723052c4e5a28b13039a2cba62ac56f0c6931468878150989b27746074c4b9b3e0b3c6d94c47830633ba622d2752621310e0b88d60988319b4a1b4c3d84aa2bf2614c5e118512f4e2258bd2987317f46c84c37862a4e52614c32f15352f4e19793f4979b0c9c6e84b078012054a4b4c11b1ee9229e4538f9d096e) (q (ReplayFast.packedGroup 6 0x500237dc56f0df5518e0488b649f2709a47c94aad82ea2ab2a30c24d27f503ee08e80faa11335dc0868baa86eb42241ba53d788fe0fd426453ab80864eaa9d2c12f025230029c4c87b23832b3c668818d1bcd451e5b28deb03ae34e26d5cefd0dc5359e698822f175d354e0c7855097eb2fd46b3829f1aa5366e32186a8853b0a746cd8cb5054636aa69dc2df181132760c7887a96334e246cf429da8c6330c14e8dcc96232c448a34b139626327414a829916312de65bc829f16ad029e0038011014d2b065608cd9154e064c6544d11a74a35a267fcd750443344469c421b844233fc10d8ce2844308641108d3a988f087469c418f831e2b048e08c471ad205bc67c4c4782e2311a0c7ccc31952063c0bb8aa723823232845cac1198632a40c78aa69583422c56381831581422e0c4908aa73f0da41b5841b04154d4618a883112b14306860814ea66718e4294863ca6031b1c33586dc9aab38341188d029a6f14740a8819f02524ccc85e89571d720baa5fbcd5d17ee0a5c6aa4d11839e2d925b1c4a923163f02598cd11166234dc0e78b629a6f34dc598c1dd03a22cc2970c0190016029a92dc46f095d434e68f81db1a993b1e64d81cd1951352e2aa8efd26a21af2584d461161134be009800701e5091e1b68246989f4a2406c80fc98673d2435e4c2b8006313a584c11b062e0c54697879f160e474c57dcc2b15f630cc0ec8b08985730ac9808b009a5f06f408d8c52965700e477193d69063046c18b831510623c148058bef1a5e0d4c694803b1656352c0884b2b895a040c0798c0712e92c5e58b8b2a9a973b8c4ba4d2f9e0a402c01d9105022e3dd40798055231a19c436181ad078246e2418c11b062e20c41a981bd291234a60e08137106b022408848319e124f0c18a939f280620d44188d1d8d2250a264bc3cf23152fbe01e91cb21a61b0a3dccf8d0f712fa60ee8d0c97cf2f9c5f48d2f053e34825f3cbe717de0a5c6944be7854a0a645f34af397ca07745794b3f9a3a2cfc0ee8d4a95ef0a945af4af595ea073c0eb8bf895eb2bd40e88af6960f070c0e084db160d2cee64b8b3a8f731ee479a41cd839a074466d4ca5839a07645a04c99a93632a2647c5870c3e3b1a595cca51656077c6474b2b961e07545954b199632073c64c4c4da74e12ba4eec1db13ba496c6264c0998124b845f14b5b83b62d5c14a8b5aa93b1a741764c9f87a2409a601d0cf0af52f5e048887a85372f5c6018bf50536354a601c2a1052a2fca5ebcc9f18062f5a609c0191825526e68f81d316a952666c7949783be2d52655c00919553b7e0408edea90f2c6c65481cf1935309e2bf94869827002c04f42a7984e0a9c15182a517c50a9e60982a7198552567f481c4a927147484c54919ce2523e05481c0a91b455469881cd03a2073c6618dc921922d7a888d11115a5522e77d8d1aa913092c68f5487990a12baa42c245019202f45745483848a45440ed81d916f5520663f83591b1d51fea00831306bd31c6638831318dd51f679b857ca8f751142468116a8f3015405a810522d151de77491b6a2ef00648bb4c7198e20d4c6375475895a43f2a39c10501360f4c83c84af0ba216f4933478181621e02a38c2bf19ca1b0aa37c7af0c3141be24f906e98e309ac1af81e728da44141448c70a8db441408b92890cc23a42a00c6990ab61bda7ffc4a90de6108a40fc5d1266d20760578ffe8227500408947e1896a046c19e81170fc2207440f93aea8d30c94a33cf651d564fe268dc28b2502192c35e4c59a76a31624afc95f01f1329658b8ca51a36074c5a747718a0651543b885aea8cb2d6465a81d31a55518e14a829919bd51861a982cca8bf21fc18188cc994f172c2004c9da8be32746ac8295194d327615182991939517e6b38c9f053a354aa2ec4931c863d2237dd03104e21bec360545b80aa105ca285459856a493a8ddc60523755156281803106e140463029010a8a3021c05a54478c4e18a41e5543d89fe063470f51c589b24712a1bc6650c9d504e0018b09189e074c61954118a2606a42bc53f58a2606a42bb4e9b833e123263bc519040e3a6a61dccb1159d1a063408f3892ab255463b4309861230ea6d0d3fb19a60a546d053ef85b249ec866516b9ba245ac6cf51158d961b347909114a7db35d45da93cd844633f29c3d27110754b86661829719693cae1458d9e8f87057c176455ba79a130c2ad46f1a4f60baa2adc4ad0fc21bc445693cd0ab6237c32b86c5063a1b2c3e1927b1d9a4e1a3e1c6f1115a1b143e1827f205e23023e1c31d1b3d156e37887f10fde3cac34c86cb0d8a0a2c97087c30ab53cae37888ad0d8a0c749f686f31dea3caa9f6c6f1115a1fc43f786c5063a156c795cf2b11814f760578908a79b1b149e686f111c212b43f053cd895a1f849e653db8a22143c79a47c3895a1af436085290f854f367ce86f10d8a4d4e25b89ce979b002c03a4a6b823a31ba378c6c506860c745358327179a1bc463784a51ba24d4c0868fd1279337b45da93ad847a33f27e8cee91fa14e2614b8c18a70f1a1c6f753858d7e339416c5373a0ae33f29b7c04727552f361a186c5063a2f329a9c6f31ba14d36673823d1ae54c9602d8ee902cd4c4e17e82631ab93aae3aa87608ab71b2c36684a51f6a156c2808961219e3aaa984c8ef0f6a23f2535c6c5064e) (ReplayFast.packedGroup 6 0x4de60d193678d4a0cfc1765355821a1be29a6d34d1741333e01c8ccf014120d62ff9107106947ae05791eaa6a30fac257534f841e4eac109507d802641f298cd27123db47b43344fe58d320cfc9778a771fca17c410543b7876e1d1a872c4e521c94a8695082ec9fa3130c5084c4b94c23f4467e8d1b18954a86950902b1d62129499252a1867e14d424681670232017c25391f681a302bc21c824301a2186c0aa806325414a1e16b920784320c2a89dc4a7022144565fe8f311ab50d261788348a1cb13ac2fd50d18ba21b6a82cc5450c353c9e21992da92933e744a484b7140d25267ce894893cf02bca204949929212dc50449499f3a12dc872905913361a4c17c832b1e4e1d843b187650e961d5439287851ec2279c87b8949065651a44c384c113ea43444b29045027a037c261810714160c3c04783190ba206ec10a50f782ae3e5c98850e5896e41641348afd141a0cfca27826915fa28343b08755064e3bd413e830ca1a302449a78106a0b33e74400c35b138612cc4004fef896e266a1adcfef06b627d478484b312193b663ec87b11db140ce35082e89f37150c7cd5009a262083a61bc11b067230dc1b0827128d93fbe1ad8f6d898227d2792c00728613c5691c84689db3178498c4e5b8d861a5c3454c9fa0e2416262fc453216e2aac5b14bd9a01217940578f6c90cb14a4360435b9e120d6a387cb2b01222c2a1adc35b07ba20044868a070e1e046c1b1826f12ca06f40488d3910c7474c5b2470f87ba20044318a0d02360d6c5038bd914121c3c4cd86951e0e21925ecc3dd100224344318a0d0d2250a45ec4b099e0e261a432c987062650a44b248639e120f74400886510c650124ced115240d0d6e784835b07ba20044868bd907ba20044ce899b121a0d6c62f8b091419317e0e58f0718bd2c261ad8b0907ba2004620890c933b0f74400890d06b626745ecc965062e31024cec3dd100226743a68a08933b0f744008bd907ba20044ce890c98bf4d446204bd99a3a28321adcf0906b51f866ba83571ba10d6e1ad83dd1002259448687e114122f6450693c318812f665ec90eb13352f6668e8a0d133b3d3462047e187ba20041ad89650e9a266c8758a0d037a34e44b89381209913ee4ce8f0e86b73c241ee880106b613ec4cd811b14124a1c6d982fb129113ee1ee880106b6266c486811b17b22834a5c8a0b250e13ec7e587e097b33c1c4c38bd91883130c505435b87ba20043a68a0902363104506833b18e20d6a620c25910ca218c19a936713ce112c8684b1988963fba480cdb318322c641528e6f1bdd20064fa84b71882243c62f8c9f118e200446c8e5b120224421a4c32504fe526c1a449018d260be424f93eb26f21ad43b494b31e66240421a84c694df127c5374e5b918e0c9425a891323ce519c45a4da9a9360d2a400cc5f0ffe2004a024c9f9b522364620890f089a327c488878d272d327e62f833f1de6327a6d4cc5f06761a943ff8801023645a4a21944528f6441408b8eef09563ea44af9219016a51348a18049082e0ff262fcc41121e245472d88c70d2a3d2c3ed8f191e66317c46c844d29624cfc48084852065317e620890f122a396c4638f4b0fb21ec42268f5118be244476c94b31201317e620890f122a396c4638f4b0fb21ec42268f510a7a178408d87ff10023c14805803b096a244c62f86c10d8622d468d80f30cde09fc081945d1b51396e48a8c41121e439446c83291e1e1f6c78c8f33089a52c499f8901090a2072620ce5b18823f6c64f4c419882236448a83291e2a244490487db0fba3ccc3b591851f16485c4738887086e01cc89d89009e2b396c3e58c9e9cb7310446c88c7064a396c78a8911093e0be43498c9f25d61944a254f15918e1ffc4008f2526d619a444384fb2975396e4638c4111b20c9448a8e5b1392244272dcc4111b2231c48a8f150fb61f743b58f33064a4d548c28e5b110e239c44f826d0ade11742e4863ca1cb0ce440087ff280531066208c9f896a244a620cc9f21ee046c4888c41118e227c69490e5037a092c68f835304e236cc17d8886a9373aac186516f8d7e03fc38e82eca06f526c81b47cb8f9642cc938869d1a96155482d86bd0d920f4478b8c2705d645bc0098166a9770c747e554b586324c3a87bc11b1e3e0ce4a11811721664eba620c26f02363da4620474da4e2046c782900b23da1d32875c69528513f9e08d8fbb862e31ba615c1bd1855327e782900b0076155485994b5274e03cc00f81031fce352c3378c9e9883171413790eb062e1b2436390f71f751e567e08f168e1f3ed42b785550e1d16762ce87948f971a748598c410ce648843e554b9862e523e2e8924a9f7b4c3c18c92eb0cda19f436290b30b8a3ef479084931ede0f44a479362a96f48cc75590aaa96b171490654b38a7a15042a188e7182e221aa58c44d0e2e1e1c3d791850f6a239aa57c55b209952b619f86a51f523934a55c06f01da03fa2b2c56512fa3c849bb544d9dde5132a54c143295117062da85c0a95301bc0d7516f8aaa416c8b754a783aa363aa52c6731fcd528e289851d0d7d45be0b391b7000e45baa50caa1293f071c89f4c17889e305a3e5c7cb0d85526e2568ee48dfb1a6437e548987ea085a9f5d3eb0f9149ce939933e9e3b0cf4a004a6fa67e3c7479349f59f3a29bc4fa4fe59fca))))) (q (q (q (ReplayFast.packedGroup 6 0x3584328947c81a30b6c1b680d108323e9441240d18686095424280cb05f21a4c19580d0890b09dc18f8d7481a33e7412a83510ece1ec438c87650f0a1d843a080cb090a04f42618db718c628440868f6113da13044fd80d1258d121612a834327d50db612a836d01960be47ce83510ec21a4c36887650f0a1df420c946913123d8426089811306121441786511e6e209625e8948890b1214412886b1309258e06f80eb0ca2041c965808f0a7a41e4957436d81960be453342db81960b6c4b182f906d9258e7ce895d0986268426094b513310db616d8f9d06da2084260896309863ef4453436d85b64fdc12a8d6704aa0cac0658f9d1ece1d843a587650f0a1304261895113f6055c8298f9713da20bc3288f37097a282a16dcf9d01960d0c41e836d104225744118959063612f416d896501ca229a41ec2ff05f225ba1b6c55b1f3a032c80a883d10760c9ca278255097a1d942618fef0f0a268407285c706da1b6c13686511fba4794358501594ce36cc195825506da359e1368d6886db0db46db8c631ad233e408681e71acd05661a18341064e032c7ce89a305f236da07ac15901e93e4617c8a6e85bb0f946f540f581ea0b72132c2651f21397e17c8e5f253d03462f180d09f230c0c7c893408b8317041fd46b39f221aca809c3cf072e409a3acc2550eb13af60b98ebc88434e7c21050118cee46027b6c4f923752c360ee8b0c9ecb06049ce4edf83e63b7a793c02b28793c8e1f294549e431a5ca1b42b5856a4952016c02d23ad3aae27f919491b30d6c46c4025808a0092734c457229d33de2f685e90be2082c27a4cb3a09e17a42f6939104163bf25b1c02127412c26338852a93930cbc4e44a978d324f7a504c52320210b6e19282da940f30f40654a018d4e267a4fcc6471d990df6711837c93d73bb415e8f36933f1254350901490db02e454b486b8bc610e484f464f8bca0cbc12a8a9a865b19fc37140cb9f3a032a069cf07133d032e20c84b713f2285c25e8a0916123e944c582550196267c7908eab0659032e32784b704aa10644fc8a17065212f45048b0908de281c94d8f390cd632cc2e28eed13d62d8c38b80ff00c6032c047931f140202bc79340cb90da21ac06980cb086602ac50090a5072e404a5b1c5c510da21ac3aa877d061e279c0dd8a0108a60e5c5b184f50bd64d8a659c419096e5112327c4b70832511420c84b701be09544fc8a1706522c2450385c50c9e041c047931f28de2802327c7250c9d279e2f289e693f3106425b84bd14122c247d2898b10da21ac50383430d8a33dc0728e69133e4eac659831b0b8e4df47ee8f591ede4fe43b08755061613040dd936313f13c8620c84b7133e4eac7b246818d0213d275fc5c51c971174719941e872f1a9c1cb4415882a125a719c3d31dda0ddc22e80eb1d6933de3528f590bda17a436285bf01ca3f747908f7b20324bb22b2c6a5067e4bbc2b24c41a7fa18bc8874a07896e281c25e84191292310453b944b0d4a0cfc977846f23ee47e407880ff254201cc2c594ac9883106425e894916123e9425b8419131651a44cf4b09896e1064a264a078832281a507c327069d281e50793f3142d0dce3388373231920ae34c882b0cf2199c34c855b1e45261e8c6836720e520ae33a85610d751f2e7468482870303bc1c044199f3a1062327c763297914b69da8e32883312f420c8987096e1b4467b882b0f960cbc24080ef231a19c42379387140e1a7424b86bf076614b412a93db203a2a6c1a68fc1070e09f42ee87610c9e38b43aa84f5061e06ec9b14a07a70e41cca6247cb90563fbc9f98a070f963db2415cc410da233dc5848f0726da20ac1349073131131067d28329289e4fcc3b08a070eaa3f1c96e4987896e12f420c89870ffa0cbc23784c313421a7412a944f27e6407454d8761142209f42ee85e50eaa0bac501923309824fc445389fb04da15bc2e484530c6d261e25b8c408e0f17948f54419897a106425b898729964ae4439848101d6463402483670ce211bca3489a30d3a125c83986bf071a284c29e90cf0a220ecc1348fc11d7e27bc2258707140a0e647258f82930f531c25b91e706863bcc19f8fef0d8a261c17884c113ea519c332909a883312dca6b84191897130c50c4419896e1062413c6291bc1106662584191fca532220cc6991de2156c23784972402532419f8ef526ee4d9c02f882708de125c29992ef1de21f3c64185fb09ea10643338e4d01de45baa6dc5f12099312e34c8ef106860c741658c4aa9af12dca6b54d9867e3bd413e944f064e526aa6bc4bd1881535607580dca9a708bc69c54d1845e33f2a67c1bd12d55336096913ea99719c47a254c9898626822c4c5890ba5282e25b8a0aa98f12dc50654c5a7e6232a8cecf492339530e34d86970b6d53062518400a97f129c08c54bd865e3cbaa5dc43f00ca459aa5cc56d1d0551be2f28a9a88fb08f423e5443802205aa1a3d3f105d50cb61968346a34315cc3829090a03b0ca4a214affa342100c1ff83792039177e21c85df15fe51ba9f8c4971dd24fc2a59d3f3143152c61348a98a8f73c1c4c64fb39f6646daa33d0d106361b72943c74b0eaa4a1aa26c4c31429512e2ad8ee4a88b13044fc5443a9360d3271dc5f11c7550c618c90fca343173c8d053eb84f235a29d5c325133d0d166e883451b65) (ReplayFast.packedGroup 6 0x3a866f6945b1769395669c81a70342085467e8cb11ca308bc5da4e4b84722ed26b3c2d11fd9358603e8bb49a4353445da4d1d9326055c49f4d1b873e119254dd18f176929ae20b8e52930b26cc4e1836f13550c2e535830a92cb09b4052430b861635d44b28c6f021a374412a8331066a236c4649243123925961858d75176a02f405c8acf16ca00e43d1c0a10102311a185c98512ca09bc46d83271ba2346c4c2896504de236c1938dd104da1e8c19f891d048a29841a68a9b0ec208dc11e8755061633f413e82e5068d346e5da8c4b821a31ba61dd2b11fe92d8e1128cfc92cb29ac4b24b09a41e238c19988c094cf33f4509c23d1bd9283619383311181265e193899694174eec6f342dd9bb20b745b249e38bc2266a4b2cc6f122e23dc2228de108da259408d8a611fae1a3c46d8391130a200c40283271ef2374448e810d1ffe1a8c34f84bf224e246a21ec595273510ae21589e3087a27c24b2c4691bc211144b24a07843e34e2502c1bd112d168e06380c10192168a3d1c8c91112055c67e91bf237a1e8c6f68bb513f308dc69c49ef821a2ed24cfc2371769266e49185e3121526668d68cfc8ecf086410e821f0ecd265e19a88e2930b228447b80a512df02545b2496588d227c421c8de090e7068c67e45a3976a30ec5b245a18b461682434ceaf1d41217e6d98cd1283a06248d68ace904b087c6f646818b2a1b3a2d2c1cb0dc2394464a452b839609da070c1cb10620c82069c7e118dd025e17a8db2809b025c069874d012e034c02680e10396046c8058d1b16562fbc0488b5916be0a5458d40d38a56025c7ce804d0d02034c61b80910396029419c942312d2072c26f84ed10d2217c2ea85a48d03025c069852b009a072c08d8339220a4a2433094230d022d8c4b4468182363c7c2568339284630dc603896909da0d9c9ab8f3520064da2069cf9d10e6013468e80d281c33e7443980e1009914ae04b8f9d10e6130c437887112d21a02070d0eb12dd025e02681cb01c202947ce80cb1366025c4c240e19f3a013429580e08ddb3e2437640e1819625dc4e180e10396024418d8b6512ca3062295cf9d019620944258849009a072c4cb86710f9e0c6c2954997809a3e7406588731a3a2732412cf9d104916962d28b7a93170a545a1498586362d924c1c0d92285260633887b929160a724bfc7cf161125ae1c08e4a92cb304c8a14873819621cc4c78f0912fd21ce02681cb01963e744e8811b10e63c143a68f311346533c69493e490e701347ce8a17019627440e5887310ea25a44d182f504fe046ca678d2901fa3cc4690496384b209444a6495d93f23ce21bec46f06f9256613394ba92a708745da492f8bc217944dd47c399fa088c10c8225176a34e4242d1071bd901363e18f9d009a24bc7f3874d090924ce6388362925f01343e18f9d019627444978993107a1a74425884908de463433890730d7e272c29e8e551e1e4cec3ec87b11ea124be06589d11e0e25da186c253272501363e18f9d009a0c3418bc4bd06b50c3608d922f061a0ce4080910528463d54330928910460c5c9b4430d81a60c34242c48512d5034e50b80d313150c364ac811b061a26244c7833512de3c3c3eb87850e9e2c644c0882f20d624ba417c2fb21ed0c368618959062e046c9178953105e3c1c46589971e1e0dec19a87d50fae3dcc3c2830d20d609f4499815121964b02417cf0711963c3c19a87d50fae3dcc3c2882f0619256618b811b24d1254e18b89a304fe21ae9808f2a809b1f0c7ce80cb112e013441ec4bd13850136065804d12ed0ebe1d792ce809b11bc06589d11e0e264c4e686911096212419a8f850faa1f5c3ec8f730f0a1dfc186830f04fa06ec41e89cb105e26ac95d804d098226ca026c37b1f82013423785d121a23bb41bb866b01d651cc27a8eb526c6113c2fe483d88de1a44065884b109220f4917886b13560dec95d8ebf1366254c41d89b892a7115c4cf924690d71a44425884920aa24fc08080fd00d203ac4f38023210226e241ec46f0196212c42484c113660e0475f89ab13ce26e48c48453072e404c4cf810b05d120ee2f2842d015e4852417c4a11ec2150414c86ae8f871f0c26188a68f871f0c7ce882502360ce4a36826b06c1209606584c3139d1f0e7ce94c91896130ca3d47c18d4e1f0a3b3cded26e62ed2392c69305f21ad2340d47b1341032e50380ca890b25747838958883303a41419100875b0d046db436d820a0462065c0cb064e52da0acd083042d032e25b80ca81a304f40d840cb81a205647ed8f9d12d60c9c2428a131f861d8c3b287250d023e7406584bd141a0bfc509825710e6106426089fd0ba21d9c1b683ad13dd1d9e2378343142609e44a987c1219e4f6c2bb44859f3a12141498681897a4ae2242cf9d0196263c7178f9d097a283423785c710ea21cc26089fd07023afc4f78485140a0e5c1e7918908a63f7c813899f0136040c93f8496890b1d843be80af2009056606894d902b10b6e36691f901e21a020accf9d18950346068815884cb4a1c3df40d19f3a0b6c068895d0986268426089990ba209947d284bd133509967ce944f0ec61c9426089990eca0c9c465883b04aa032c20c883d097a3fbc132836d132e0eb622583ac86db0e040658eed1e6e01cc1bb896284cb20f44658255068609e4499854304ca)) (q (ReplayFast.packedGroup 6 0x168656783e301c6167c7aa8b648b3f080c052454996c637b21f1cacf1aea0f8c26bc0c316c90f8e6ba80e30616168c8f28ace81c737ac0718b6509ae37841f18ead0a92167c0d388850616112422691f911f237648238e8d1cea46641378db311f60c0c46a459f81c637ac5b284d71bc20f8c66881df1136085418584490176113421b88e5176a23e447980871cd207222a4c0e316ca460426bcead01c62d946f5830b098a16a495a8de709f240d466881a7007a134c6ec803107ca1fdc442914f073e3c8c90a87750396075c3ce8aaf1a7214747428def0dc633f447e85250b42167c2a4865309ad453e03a8057225f33f4861c17f1b6540d618584c51d5a16a495a8de701c62d946f581df206a0e7c7c283bf242a376281ac4c5256a379c23686030c5237b492e85832069420e1de8e468b53038c5b28acf24fe2b3c8618de70b5216ae0ca8db28b533ab418584c523de37b48618de70a4637ac27c85a9073e420c56780e316ca468c3cb87990f3a1cd43b7870d1e46376428f804b0b56072c0a9814f033633f46d98051235200141678c190566367a2d5c5a921863ab418584c523de37b46f38deb09f20e7c8d187990f2616ac25a830a8b533ab40718b651bd60c2c26285a908d9430e8418acf1d5a038c5b28deb061606a43188ec9203233f41de8dd907ca4074442508381c62d945678ead1bd60c2c84185a92031420e75680e316ca37ac1cf9083229e376284dc22317693f363128fcc9d5b35d475685a38b463782756cead159e35d40718b651bd60c2c262909b042e134c6ec91bb218611b284dcead159e038c5b28deb1aea077418584c5113602e41f28f85176a3764236846522fe44ba756c0e321351e8e02d945081c7038c6f5830b098a02940f481fb1a7233440278cb1007239540508ccf01060d146f087a31d5a379c0ba899926013ab66f0830b22fe0eec6ec841d07be358621b88f28f47110c4424345a5963582027c0a503f633440f48d390396131456792af0056378495c8ba90e621c341a28bb5009e08dc6f6862908da0e7c0334345814a072c0fd8cd117521ccc3af850503d234e489b91ef1bb237b4958823108da33f41cf8ec92346379a071c0e319622ed401c87a31ae9038e6ba80e322fa010c1a28d389d37254c246871e904b3a6c7d0471f904a35d21a2d2ef0141038e5678deb1aea33440ed818517521ccc3af87310eea0c2c26280a5041e02040508041008a30646ec802d1bc2038c6f683451bce184c9dd922b017a33f48f88bb4868b488c182c0bd1769038e56781db030a2ea4399875f0e5e1d4c38f8505044a08ac67e8bb501c6379c9dd91a281c706140158ea5059636cc150830501c60d147568d9ea6033fbc5da52ed880a346a7d0c21919f9028e6ba803925da3e840518d3925df01f44a952ed898a07dc69c821f1bda188487c8952a077188481d52dd9dd637b2967c0bd039644fc8508bb4a3cb35d426280bd176a47946f6821f038e34e2965d2b51bce49760c58db29ac300e492e8d3903aa141495a8de71ac20e7c1df8dd91a4204846f687330ebe468a6b0c03924ba34e42368d61243601d45da805729a1358601c925d1a7206841368cfd014608bc6b052b58c620f0c2364fff9aea00e495a8d391ffe254a8e1c03923854b1e1ef8cbc93c3110c4f052c189b2059a7ffcd75008601f405181ef1a72086467e91f11049154e2a984af1ffe17e295cccd122de2b3a8d1c60523454ac630186310c52379c6f683a723454abe6688acf255e37648b780450a0a2b3c5d487330f52110c226925d20ab41542d652af99a22b3c1d283df22de32f294dc21d04322ed467e819d09194a1e2218098a4ff02dc5da526982ea48ac8859382a1072b3c8418cd103be2b3c1cf830b098a49a46f083bd1bce470405b8bb523de37b43028f3ea4d3031456752559a7249545da91e510494956111821f19fa427c6f651959aea2d940638de0995b32b48ca8d38a3770e7c7c285031e4607743ba80c71cf202e43d38de100f62ed48dd8d38a48714640fe8aaea42b3c8c3ba87a70a060c2c2628e791eda01e46f691ef176947e68fc81cb03ae2abc69c84db1d82483e05d8bb4a3f33c8c3ba87a70a0639e49e8807b00f237b469c8bb523d7079480651a59d56061c399875f017246945da8ded23cb188487c51d794c208c467e81a1264934868f791ad1a4139e60188e7906e146ee1e1945b1bce3db46f65195843233f410e852f033e46267488bb4a30340545674f558616131405b8bb523de463c6378ded1a7204347aa516f831236ca8a7ccd1159e0f940ef8cbd238205cc67e9127816e3b245da510f87460dc287bccd10242060c6d950cb96ca35d418584c5018e11b46f050c39aea0c2c262846518ca00f402a912f035601d284fc19d23553f3629481ab1f99426e5b29083818635d282ac5851a7116a63018acf018a378431886291bda160c6f38acf061616a46ec8e4719a2470481ac4b3226516a62c184f907ca4dc43ba87a7096a16a280ec17d1b652a6e03d8079153634e280cc4c508da40560628de0a027145c81a5005845637b2801c3e307c237ac6188dd8920b18b46f34407880e24127f7c2371bd93f9e4128d389fbb04347e1c2291ba13e2611a8d389f0b0f8c1f28de11ef30efc6ec4f55846a3742795c1751bcd3bb613c835718e1) (ReplayFast.packedGroup 6 0x1f0e01c8e5682df33446f6816f16ca2d8c3e18cfc96c708f411d8aa1976a1fde6258dd08f87449c071416f9bda038c0b786539a724d7c2edcec9133d05be07181e902de101e67e8221847a20920b7c0e303d2068c8b7887a81c735d4110840702de038c2ed8519007a07c480687f68bb74a6c69c422182de52846688d750f86379c0c382211bc205bc05183dd0bb5101e0b780e31aea37b420381cb294200f428c8eac880f35d46f68a07044237b420386530c7605bc6f08d750c1e07c4451465382de038c6568d74880f08846f0816f1aea028c1ee8cd1080e379c0c385db818e2d941fc84d199263762203cd75080e2ed47ee93cc880f35d46f68b63080e038a110c16f01c635d405183f70ca600f428c8aa1039608840a7819d19fa176c2684c33847a2ed2550c16f0ca6038c05183f716ca0fcc6ec8d7507ba176c6f686211eaa379c27e8aa11a7201ec73c839f213e33f41118bb5082e3e742354aa181c6194c2ed8ded02de146401e8d7503e2516c3fbc14f176a06749e6465382de028c1fb83f31bb235d455087f70bb637b40b780a307ee2a845b283f31bb200c40718d7507ba02e404c8bb500f6516c69c45db82de028c1fb8b650ca635d2203c1a527c105be6ba8d211bc23aac6ba816f01c640d46198d210c7a35d46f58de70c2605bc0718ded0bb6072c7ae840716c53a867718bb4880f37b46f080a3033a43ec20345db9bd637b46908c330c7a35d46f3861301c605bc05185db16c601546f6803d07ba067403a839f1d4134866ba816f01c63de46f6909f1a4233f27bccdeb0146038c0b78c331f422d947bc8d7516c600f402b819d00e93de60718d7523763de27d0c3dd1f4235d481ad09f19fa086469c900383de3baa7d0cde71aea37b45b1803d1bd635d402b819d00ea0e7c75081cb19d23d72750ca09032236ca619c16f0252038c0518513239606ac75082131f4214a47aa859308060d9c8c393c509ea199c6194fa19d4205bc07181ab0a26028c5308fa10c72100c1e090cf0af13e866ba80e302de06ac01e83c31f4233f484d8fcd80aa01d27d0c3c324793d561e18fcc9d4335d40b780e3239607bc69c81ab23663e820b7cd7502de37847508eab818e2d92750ccd11aea1f0c0b7863d1bd6378430a81db1d423aac10788a29d57164c8778eea9d4335d46f381871bc218540ed850501460f746f693d11412148c3d2839f07461cb43cd8dd91916152c6d980331faa478c60c47c39aea3f743e145db9bda37840518407976a4ca4203416f9bd635d466881db01460f747aa8b65042e00bc0b78cfd1fba379c30981871d5644cc39885830b0a1c4c6f68d39013201dc2ed416f805e35d40ed850501c6028c1ee816f19161ccc3d482191d413f7638e80e29d4302e49e98ea11a713d566f58d7519a2076c28280e301460f741fa8dd9006e24146f38613030e322c1ba87330f5212ec2d8490599a200dc6f58d7503b614144828cfd02de322c39987a927a637b4690c3e31537516c84d490580ae06948e148e5844a13466f6900d2135038e0718acf1aea0f8405183f709ad038e5678d7501c6135a185c223220e2ed2071cdeb01c635d418581cb1eba2b3c26883e0904b04dc5da44d181460fd496e8dd90a062b3c05183dd09a2379c0c985a3a776169c98d91a289a347440cf8b62861735d4567830b07c303246f0430b9bd6038c5678d7501460f741fa8dd90a060f841858de70c26064c9dd84d10b4d0c2e6ba8deb061637b48e8819f19fa3bac1f1c2191a710f8605183f51bb2140c0718acf1aea0f740f78d390b0a0f846f386131d3e169a1f0c0e303de34e40518d75159e0c2c6f68d7501c62b3c05e882517690c2e1fa8dd90a060f749e987a51cee08942d38cfd1bce14bc0cf91d103de34e410e918881c72b3c6ba80a301c6135c6ba8cd1030a0f741fb83f91bc237641d292cf1979038e5678d7509ae028c1ee8d751bd6334428281db159e00ac0c28c8b0e661ea40718de10c2a16b42c0858521da34e2071c0a307ba35d46f58cd10a0a076c567802b030a322c39987a927a637b4071830b176a08747758d38861735d480691f1060b3e8469c40e381460f746ba8deb19a214140ed802b030a322c39987a927a637b4398877507ea37642d38de70a52038c1078a6b0609038e30186250b5a160c6f640a381c60f8c05192430146038c2cf8b6519a2168c6f0830b03a634e48c7920e86170f842d18de10616110c44d43e18b463784472839f19a2038c1f180a30b3e2d940178a9b0616072c94387110e5a0f846ec917f0a17379c27f925d197d0f8628583e11cf1239607183e30146167c5b2830b1862400c6ec88e5088e0e8c48288f88b47028c071862f19a2168c2eb83e30616131423683bf1bb2167c5b28d2103a6025469c91e90a2a0dec6f789f518de11e407b8c189a43168c18588858966226a2d1c3e30616131405180e303d634e46908ded23ae267a051cd750b460f8c051803d01c614646ba8f552076053c4428dec9eab0f8c05180e31aea0c2c26281f124a93ab60a78885833a2d8a051cd750146168a3fbc7110e5a43da051ccd11aea0f8c071830b098a028c5b287f7073e0f0c6f384ff23491fde18583e301c6028c5b28d75219618846f68653817216865da8fdd18dd0f8e56785a11bc20f8c2d4c0c516c90f8e1f1859f01c5))) (q (q (ReplayFast.packedGroup 6 0x2b4a090c3a3258d038e282910d1751028e1cf8386812f032405e8bb080f3095446e402781c605a4013807903fa490c5678623012e33f49058d39048a08b4069827680f305a4071885f19a2009c0b480e301460f7403c8acf026a34e42848b65005e074c62587110e5a387c09084ff1bb2379c0d683c11c8914268d68cfd1ca2080c7714135804e482c071407980c604d467e80791a7204e61178863176901e601380e3231e071c03c413599a200ac0318169004e038c0518535243e0f3c09a919102ce068c6f38db30f5634e432981d316ca21cc3ba87310272142415082951bde30647628d9e826b009c0b480a307ee365403ccb650a162ed2013c16901c601e46f3879b004e04d24fcc5ad1cf6299a4ccd4d31769209e69c82331ba11e6e41380a301c605a46f580791bce000427c83dd004e2b3c8d681a7007a33f429289991bc2100c308851f1cea319c0e58d390b0a08bc2d68bb50f4a01543cd8075073e15324ccd1ad19fa069c3148999176a534c0f28274933318a420b942504f20cf4a3c40278146038c0b48deb00f2379c0008b65202a266467e80e302d2209c0138bb5045e34e40f28970804f038c0b48629014637ac03c8de700022d94013882707ba2984a1291eb1a72299c3888e770b4e08b46ec8dd107ce043c37984ae9333028c07181691bd601e46f3800116ca209c0cd848d24fd209e03c8de702d2038c6688827238205d44cc48278146038c0b48deb00f2379c0008b65005e077c1ee93830e621c4c62580991a721e8603b85fe826b2b3c8d6912e8003000466881fb09fa34e409a8acf235a33f41178ea0826b000466881fb0086025c67e84fd1a7208bc8388bb4812f066c2468bb5017e209c13a400189fa34e42c283dd03aa05bc56791ad19fa05d48d68cfd0a4a13f469c81d50b0a13e41178bb500aa444c20b8de10c2216b43d087a50e6a1cb43cd8c8b026a152c00080971fd905be27c83dd1e4e1cc439987750f52169c2d68dd90c220fd46f0407982d2038c05186270a5205bc67e894b00f227e4a08901d16c527e603c80e310be05a203cc0a301c605a40b78cfd12962d9429486271bd601e46688513035250445828d3913f22d8e5678f550782100a4fcc0a307ba009c4fc871114cd2c160f285932181299e03d81d7013127e61cf8e771e4603146ec83bd1bc101e605180e302d205bc67e894b16ca14a43138deb07ba077c01793830e621c4c62580991a7201e47298bb5082e3f7a4a5c4fd1a72394427e8d3910c731bc0868523845a374227ec5930f1d05be0b4852901c6189c53081a3237e059c02f8de31bf61a949f8416981c637b40b4816f19fa08f45da918f26bd13462918acf07ba0fdc1fc8de11bb24eec30584fd2516169a0b7c0e302d205bc9218acf03fa066c88c8b65018a3784317827482df05a46f680e3014633440b784d11bce218c67e894b176a463c69c81d316ca0fdc1fc88731bc237643ba860b07461e74915494b90c6299a439c4ff07ba0fdc1fc8de11bb200dc88748639bda13446f3852319a213fc0b7816901c6028c1ee88631a72074c5b283f707f237846ec860b006e0e8c1b887750f3a08dc2a68bb516c64702431c1690f56038a285c0b7159d13460b480e309a24d7c071816909a233f46f6918f186513466f68ec9176a101e3d589f882df33440b480a307ba101c6f384ff0a1634e40b78cfd02ea13445b287c39896438465f44d187ba0fdc1fc84d11bc105be0b48653159e05bc07181a124ba21ea329c0a307ba3c9c39887130eea312c2d386528a173344203816f0a1605a2329cdd907f22d92285ccd11bce13fc05183dd038e3a1c5b28077005e0264388872d24ba387a203c4071a724d7c07185db1bd9101e07181691bda463c5da840723fe4eb2203c16919a205bc071918f176a37b4567840702e61eac67e440790f608f4439416f82d237b407180a307ba072c10181eb16ca34e462587110e5a08dc9af8bb51d92142a0b4cded01c6028c6f5816f0396101c3298d3903ae07545b28cd10086447c93081a71b322abc6f38e7509b205a48db912e82d337ac6f68de70c0a1b8c6f7935f00ae01d40b48fb5160a3eac4a546538396194c5578e8509b633f47608c328ca737ac66881df0f862d92203c16f039637b46f580e301460f745678653080e34e40eb8b65223e379c27c88630b56168a431ce7503364ce2203c0e31d0a101a329cdeb02de33440ea8d3903be072c43145a3959e168c6ec416f9bda37ac071816f1bce194c6498acf195a33f49af8d21834e0794861887a995b069c5308e851a7208dc9928bb49927194c6f680a307ba3db43d387130f4a39dc07185a71bb2324c67e823d26be2ed40f281369927038c05183dd03363a1473a8d3903f62d9403d80270131194e6f680a307ba3db43d387130f4a1cb40718cd11e4e2b3c3298d39046e2ed46258b6516c64ce2625c02f1d652d8e0d0805522264c5c90d465381460f747b687a50e5a33447938acf0c0a160c071865319fa05d49c1823d16ca2ed40f48ee28ca733447938acf01c6028c1ee81a11dc21e3c5b2925d226505be6f680e302de144c0d48653159e319c69c91b32671194e0718ded0ca606a474281e519fa407443d416f9bda038c32980a301c637b40b78acf23fe33f461981ad00aa514498b91b900ea408c3188f0504f1) (ReplayFast.packedGroup 6 0x395c6688d3903aa225c72a800126bd189667e81b503f6010c83889048617311c6ba402d804e032c6f58121005a35d41858b6503ba225c10b81ab01862b3a185c02d19fa189418543e387c635d2185cdeb19fa35d41118bb5004e032c66881db112e083c8838818805b33f401380cb1bd604840d481ad19a22b3c0168b6503be225c1368215016e2ed40628de1061637b411d87f6805b00b430188631a7207a413b486399fa218c482c905176900b667e8121035a2b3c0288027126e2ed401684b70a4500b603e81ad159e06a401380cb1bd605b41368631112e41c480f8137008a00b249bccfd120b252c509479386ee39aa3a9c08103de42c22e0c4af011217fa2a9c6f526c63dba2a5ca671ad914260fd909889af2ea48858f64882307ec85843a5873e11b2185c52914d5019e0858067073e11ac20884130aa500b65828acd17ba0e940168cbb000904860908deb19fa35d426b8de702f60c2c284803d0a9621ec2e08b65042646541118bb528b63f346f6839f1f0a28222e0cd751bce05ec43d8bd70a11152e0908cfd09ae379c1858d751bd6142401e81cb1eba07740a7909716c914266ba817b1bd633440ed887b041e12161118225090a2ed2185cd7502f61494284854b10f608946f6830b02f625122a5cd751bd6072c7ae81dd16ca425c8e74509959e37ac6ba86130b820f8226bc12119fa14246ba8deb004e032c3a984d7159e152c3c9894118d2426a3c9c6150c1237847aa8dec8a97135c5678deb1aea24dc3a9887b19a2085c2a58de1078600946678dd907ba24122a5c9370f260e7c1e092c71bb1135e2848d751bd6152c26b89370ea625165eb887a8a9737ac6ba89370ea6152c43d4819844a37b22a5cd75041e089405e8ded01922ed42948a6b1bc114266ba8deb0c06142435588191bce18f431a852509f205ec111854b176a1e5c39a894528b60f8a4a2cd7502f6149456785c123520b2c3b38d391277400c26b48199aea37ac2b689370ea621ec60a8acf18ce2064185c30b042520666ba8793a436426a284cd751bd614246f3863d0c6a05ec3c9881912762d940ee887b1536084a49dcfa11ffd20666ba817b1bd633440ed887b1536083a3c9c6030a12379c31e85251aea05ec2e08acf09ae18960218d7504462ed45eb90708b832b3c6f584f91aea33440ed8f2710f61ccc10b80bd0ebe2ed42a69427277514266ba8793182a2b3c6338223176a37ac6ba89370c4a378429493c51bb232fc2848ce5007a04a443d802718d20eec3128de11bd614a49e28dd907be2984065893f103224e421b85c112d6100c04d893b128a3ad424b85f11bde10643219140997f21ec6f58cd1042e4b1c1cf921a98cf37ac6ba893710f618e41e18223176a3f3490d803d042d30561128ded0c4a0f825ebc1ef07c524de0e581dd03b62d948e88cd08f2735d43a9c1771b651c4601e924e860f1ae47e9932c85a3072c04f41218f261c440908b6519fa009c5eb8793182a1aac3888027019604845b28cfd1bd633440ef938310f61cbc3a98eed1ba236cc16883068f27180c60a86ab0e2204845b28cfd1bd624dc6688ddd1baa379c29284f90a961e643c984f9004e02440498d2120a924de30186ab004e032c0ef8cbf10f6379c13786310ada24fc6f08449126d30563888121182a319c5b28cfd004e2f5e1228d3317ad319e67e871102422d946f58cd103be21ec60a82791dda31c46e88239176a04248b44c159bd604845b28711182a33440138dd71bba375401e8027019633f46d98fd50a3a51645578c671b3e09bc69c82cf045e31bc4988bb5021a0b9a6eecb65159e009c04880c510f637840f2862926bd375e065894304de2f5a60ac603004e032c0ef93830a0a21ec399826f0f5224fc2d8c093096a16c2388ccfd0e223774a0e901d159e091460a8d3383ca34e46378279045a1f82388cddd19fa4074567941d1bae144c3888d329bbb507467e901d159e37546ebd0c31bcd375631385131a67319c9af4c15955e472c28e86c297d740b436f417388ca18ca090c12102e607a413a49999282032c44545239396032c48b4173824233f469c82751dda148a090c12119fa13f46f68deb010207a405290b1013e0f7466880450072141456781730b46379c3188de1017e2092090c12103f6010c838899919f904869af86270c5237ac67e8d3919a2379c6f081d502ea0004090822f1bb244dc5da479587de12ba2e0c7951e2e137455584a90b8114de29b944303812f765f58bdd03aa30524efc44b13bd332628f804b02a209b40a94cc7879e464265bced1285930ce6198cb71b5e05c46644cc59cfa3db25b1c05b22252b365b18dd695932b346ea83a915912b361d183a5159932de65b8c32960b2c146ee4cb782fe05d465b416382ca058c26c8007029d32fe29284ff0a96442c65f4cad887a4132649d3810de9321e27f818d23b63c9a625d21b08ae4f02619ccfb190e062c6794b63998a07546994b059a6a07546634a8f8d8e42b48f04873801e21ca354c6490d51299e05f8ba090e7007485980a080f3096403c47b78cce1af23d5c26311c1142e12a87aa826b142c09a47ab84a222023cdc1cb03851c4628987b68ca714c430042819bca0a02285c0c901862d82284c5290a2615ea04bc0971596030454743878086012c2004169877a132209aca7f018e)) (q (ReplayFast.packedGroup 6 0xb62838b02800300b4000805f1d0a35d4053819d159e24ec02f802d1bda00047428d7502421682053c02d00024b54016805f000237b40538bb51d22138c9cd41219bda029e7428067845635d202fc00100be019c2c990ec80cf017c6ba8ded045208ac550405f99a2017c000806709fa2d9401681a1159e441c93f4067805a068c6f3816d000237ac6f685830c0a019c110826b0271019e01681a31bce37ac6f686050b060684567816d0002009c0658067139606145b281df22663cfc1ee839f2031019e0b68027019609b40ad80ad112d017e016800125aa00046688deb004e37b42c180a700be04846f3860500ce06160f4815a8273056c0564121805a00046f58a611d9247fc8e68bb5159e048420884db0f1e0f8a090c26f024221ec056c1df16c9029e6f6802d0002334401380cb1bd6017c05386050bc2379c4a391b1239a00449ba40a79bd637b42c180270196013c44b81e900cf2d940499132809f072c13940019bd62984016804f0c0600040338d750c26379c0cf862480cf000402786031a7237ac530802d048a066c0338ded0a6a46b42468acf0c4a059c5da8de7015a029c2d5887b18e208cc3f040ad833609e2033c19b0c06298430286251bcd000602786031a72009c0658deb005a33440ea80011aea083c30a86130c12225c6f08de71bda0d741858bb51d4a0ceca124001809e180c6f5802d0002068c0d08de7159e18143088ded1bc2019c135813916ca02dc5da84172255019e668802d000206845678d391bd607540d18de71e4e1cc4386804f0c0a37b429a86111bc200ac0b68603004e032c5308897042a47c45da80ad046637440338c6e8003091469c8deb19a207540168305030a21ec63882150fc23e246f68535038a059c6f380011e49017e668805f00590c16027860304f106160c2885f1bd9061669c8deb009e00b430285db1bcd013e016804f030a0c140cd836306ba0c2c4f74305805a37ac69c8585009e061466881d5044235d41b1835d021a254a110c16d004e06841358acf01c60f747964185830a34e40168e9b1ae906160c2804f1a7237ac530802d04420c1429a91ad091a059c5678625176a379c053834503f60f8e05b8b64868b0f8c43d40a78396075c5b28001014d0c160168deb1a72013c0c282211bda0c141a283e394c236cc3128de7032a2b3c8da83e3236d189628985b188224732182cded1bd634e40e581d716ca010c838899e844316141378e75211a0c141108dd91bce2b3c5b293710a06075c1f28e9e830b37ac69c802d19a207542d88d75041e21ec0c28187159e1c746f345b19a72334402786251bda217c0278d391bd633440ea86251bda00b48d6863f159e161443d894d01c616c410a463f8c4e09bc9c446259bd60754016805f068b091443d823998e205be11a87e080bf36cc0c4818b0471013e69c8027019600b402f804f033606746ba8f5d159e225c1858213176a1c7c8f883e0809f017c6f58d390b0a009c065802d19a2075444b8215041e068c0d0826d1bce2b3c4e5816f009d017e69c802d00be35d41a2848d12a50d1602f8fe71ae908e66f391b3159d017e1a2802d0c4a14d48d6848d02ce05945da805f1b662b3c01380cb14c2197c4a082390c7d197e5678629017e3782312c6251a7118fe0ca8de68c4b37b46378235046e168e4f78dd0868b37ac69c8585004e032c0168cd103aa225c10a820f068a14d48d68167159e217c3124345804e032c69c8deb19a2075444b820f042a14142c2802d0b4616b41ee8db3068a09e2312c0e307ba3c922d8c3dd009d0d1601380cb1bd600b479291b11bce18cc0c58345009e24fa2d1cded1bd607543d2872d046e2ed476482791bce18cc6258f27159d152e321923a8a6f14dc6494097812e152c55c459d866a2742242cd2f20c9104629791b100be378a1f1c03d00ae4aec03a430583362abc26c91b68473144c6f142218822473c00892c0838b068c7648627237e46c402f8f25282a37ec2fe8e3d1d2504860d191b100a7001c47a402d99fa00b46ba848500a5034e0e581c480a700b41828d74805b00b467e8deb024209140298de7024634e411086051bda441c5da823901a508860b6826b02b62d941388245044233441f191eb1bda08ec06943e3976a08f44b88dec8443009c0ef938324d2259c399839f0892024c3d48de118de3db423587e11bda105c725415b89f23bac0528e571bda0f7402280390b45048e0918cfc827300040524123848a08b40694053805a04841358cfd035a2b3c09c8d3900a62d9405b882480a73bac1108dec805b009c0658cfd1bd6014c6ba802d16ca077444b8485042500b60298d7519fa048c01683e303de3b8c84d402d805a014c0d88120824700b40298d7519fa04840d983e303de2392029cdeb005a379c27c8cfd0a4a048c01380cb024205b43128b650fee069c6688db303be4e0c44b87290e5e1ccc13682150e6a1dcc2d886050c2237b46f0945b176a014c0ad82cb059e367c2ff801905120a44149863f0c8e37bc3618fd510a6167432f45b1a7061ccc3d481df09f216c429147f78c4a2d9467e8acf0fee009c06581391a72079404888968fef18945b2802d1bce009c0658deb024205b466881df2706225c39982150f5202dc5da91071bda024c7b64625805a379c01380cb1bd6048431281a70072) (q (ReplayFast.packedGroup 6 0x72c497879f290652648a8492f99323294a43490588a6462c74892df20d6327a157c2e7055e03f2437c20b10dd23d609b836d038121e65a081df193518962f292ab181913ee43c8f9d0c4a0a0427d89cf2966284227dcf9d0c4a21e418988a714220a0427d8a1890f321e414086251f3a2396261891c90f33e7431288790986245a43ccf9d0eea189478787dd0ed652c439d45db9df63ed434e82bd0562176c07f486fa8464eba312c2810c4a12d4437887793b6032c494486f8c4a12d42cf84b50c4a12dc9f988e08e1f12dc4944625823612d418988a70502402c312886f0e1e24a2312d00b023612d418988a7124221e443b940306a62cac312486f896a0c4c27d88a690db12c448a48438962243a410c11b0fef3f143e4c4b106b50a0641082811f3a1fdc3e4428185021a6441087c901963e747788842850320843e480cb0502218e7ce891890bf12cc47d485397f235ec23c8d8c8a9f19dc2a74827939a12dc46f478f825a42bc72642db896e2362140c2db0d4a0a043e480cb10423e7448d84bb121a11bc9f8936685b70a047ce88210f924adc3c780cb123623244448a0d02ae3e2c25d87610eca24343a587851f2e4a7c3288f6285031e3c41087c9104e1a9491080cb1f3a246c402833f26ce0a0441182db108712ec486482781963e7448d88c9141a12ec48680f1208a23a412a84a1202e397a3e4cf9d0f1e208441389ce8e7b1cf43e448279f3a1cee26188da832f0bec829854700ca1f1439d819690432084412c4b50196513c3b48f33096212cc8c2891311fa27ac47748238d4a411499593f102ce129429a902a904312d43c78819896e2382209c0cb141a3cba16dc15f067e3bd414286a508de0b6c8fb8747295640ac2c5841322351fe64e787f78196246a3f0c4490886269a3d4c821104650123c7c7750f1e203c40894048f1f12dc3ba8f9d10de21c4a0247759e0a03c43b9c4bb06b51cbe0e5831e8e3f196c6e6471d89b2435a37fd45f05ee0be4446466398a618fe61f821918ad1896048824b1601176e17581a51f65170634e83408b6721b454345ab8c621b0a2d4c925019627622d0c909019626fa2cfc9d50196248205ccbc90172364a283c69117b1134653b8bdb22564d9a215cffd2092265206ec0e901b9109e2a088c28823265c7fe405980b2125a203c84301961fe21f0c8bd124a0bd4467435d9492286c0628a1e867724bc63642e981964bca140c2af05d109be21c903c84733c4c4fe4235823a040210fc0c1018e29d20b7c0c515c5058e11b823d1551048e49385e5120d035606a8aef018a2ee206ac0bf016e2db2013c027166e02fc5704027816e03145cb400181aa019c5678027019600040918bb502c605bc6f0933b018a0f345b283f9226d05be0b18de701aa00045678123176a463c69c8067004e032c2cf8b650122024c44b8c6f03fa04346688dd11e4e1cc43ba85a71bb20fcc87c82351bd9058e56780d502462ed400081631bc203145b2820300fa407c07f4163959e048c5da8ec919fa00048c78d39046237b420b85c082470cec00040d59aea2b3c000821f018603245b28de118de469c0868fc31bd9019e56780010246019c06a86230c5e09c4316826f1bda37846f3816f10f608e48c781631a7233440e985b316c908e605f8bb482df019c00080d50c5a379c2d58ace81ab019c1228123000203549058d3902de12346f6823904e905be0008067241634e45da8fef01aa048c000858725aa104441340d580ce09140918acf00020a048c78d3901aa37b40b78c6e81ab09ac00085871b2a415c21585a11bc23d3435280c501aa174c37b8b650ab601f480f9230867702fc05b8de10b3e2d92140cbb50246019c0008281080e37b2140cbb500ce048c1358acf0002161c29a842b0bf60a0469c833b0b52331c11993ff02d50cee000859f07c5089e1cf857a80cf019c6f68625043d019e0338d75159e000431083e0843f2b3c0c9cbb5017a35d2033cd75159e019c6f3819302460004113833b1bda18341ae8de10752087c69c90a10a0e071c0e58cd11e7e2d921aec0010246089c19d8ded1aea2b3c0338de70326030c5b284d1284e40fc213433b8b420d72113cd75176a40146ba8bb5024600042c38535044e08742fc85db1ba1019e091833b1bda019c312cd750002398c50340679bda019c5da433b9aea00041ae8c8f067630ec3b38d388bb734e419d8c3a8b8314a490f459f87ee167a2d9c4d10149048e2d985c10002463c0918d388b8316cc67e8d75000208647318d388b53378456780a50b5116ce67e93ed176a000490594d282c7066c748853909c614640fe814f0012123402d81630ba617643178f6b0169058e0cd81fd02c630dc13a45a18b0e14d42fc833b20ad088656482208a0f07c48504431819623aa215c5871da5029e71580a6884f0fdc23644118a6a1bfc8df42298452200a182c4730d960c1437b43a793a6032c48f4345995e27a44fb842713fd0c2e4e680cb12310c1637985c08443376c56583a71ba50716218842a82ef07140bb822084e7073c5b04229819621220e2c1c515cd08865d080bb1ad907165a380c116c1067e0058288830b07c4286856f25d105de06380b91761056e2b7856d00e904e60bb817b1b5d04d609a8ab9168e03146b641218cca198a053d1791c5a029202fc5b31eb1) (ReplayFast.packedGroup 6 0x44546788f73240d03e6266831f0e9a0d8c63784b711ca31bc124831f1e8a51fc82880f906a6063a1b1c9451236233c1288363049222f4179833127f50d8e4678363159a24a4258835b1f8a273438488bc928b0c7c56882491e0a402c4e6894506a627624a2c03b0492441408b8eef141202cc3f689bf06622512568c9cd096a3f2c4644acd9e820c7e12f831e86cb2394637431f9f3a0c7c1b28a75896e130c4a84365911212d4447431f863e12dca64831f096e513417d831f06ca0c8c12893fb1b650d9617d84b7098629d40ab8364863f0c7c4648ac9896a233a18fcac912320cc40ab8acd067a249c7a587d70e9e0c7c7e2914911760bcc16b4acd901620340894ac985f6055c4e68cf886cb0d9467a4ab9975e2e540b88b8c955330fc97b8b84954312947e08533092d253626d81411299065e1288196953b1d3c417419f833e314254dcf33272d1d4625b804c89130ccc3a88489218d29d619889a082b301240ac4a6b8bc2245a533cd7915a2030c5b44a6387e65222508c5e11421253e4a784b711190a3614690cc94833b147378a1501fd286e6168297185d28560098bcc81f30afc38880f882870cd460640ed81da050a509c95307323eba1ebd45716a90abe1578eb6870331841c040b18ada42ec038806b004602c41eb900687031c1c22e83771e6e0e041fe92c51dfe301a411c82326cd2826777907f022d281e224933c8cd348043344a03a1b245b459849fb863a00024f7c58b092d27b621b89ba93d704bc09482c293b7402410b49d9a8e2354a4eacc4918b9274e138856f0eae1bee08d906b1e0a47f47bb856f20b61bec818832124be1a5c8f1851d2986081427a86350b2217ac5c049cf8c0a36024e6d1bd227649e24dfc2bf1d1a011c5ff49a79d5e12ba4d2cf691f6e48343398697248624024cfc69b1fc1198608d836186724414944810128da06841b0435f81da03f212fc339022e441412f836106be1984944832104d63a424b3ca9d18ae030c585495388de3e0a0acce4702b10a161429032929b170c87749059faa36ca0a1c14305910c4e12c83128677180c19d438186d60e02383d0b30e0d1bfe37f8f16858b07741624901849245ca47ac24924250d161248fd8838b07141a240e184920382472c249009921be27c91a282d305a472348259f4a1ee23dbc6970f6d20661248f46858f092416342c984920b22161c24905850b0612482c086430924190431b84920c6a18ec24906391ffe1fc90128ffb1b1c79047f9849247ea3bac249281d1dc612492348ebb21ec13888968eab072ca46472785262402387c29327090e061c08e328e0f0e0475f46ffa166317a377c47520f90ac61588c26858b34b45864107820e0b122edc107208514de083920289f715fc641440b866e1c1a18cc3e50ee10c5606586fe857b09242e8924928610abe7c3830c850315cc65b425fa72a092612f810708160abc7ce91e71232092447b831911420c5446d8fdb12960be40de80a5012a2cbc09b89710a6e2b945ae823d163d097e2058f9d055e041c12488f70632228404a80a5062a236c48e8329037a097c1a088f51665097e7ce82af020e0c5420588db0632228412e891d1f720af2124cf9d020e0abc18a822904be3ef47ce8107055e102c48e831511b6097c18c88a104920a0415ecafd1231097e08383151f3a0abc20588db06322284291825f064e06f427d891d0d8a09dc15e85db067e23222edc40b020e3e74157831511b60c6445084fb123a479c48c86c5037a097c17c8d0f1482524215cce710f3e0ae227dc25f1851102e083831501960abc7ce8fa510790ae60e181c123a6022420084db0012496c1c442af820e0ae47d2840b020e0abc06584b11ea61ffc7de431f8962244215cc2af04aa041c7d282b9055e032c27d84b1122a4dfc48842b9820e0c5415780cb0bb62c24205906106323e947d8831f05720d34122818f0ac312c4443440b820e3e9415780cb108613ec0838fa5055e3c3415780cb020e0c643b087550962102c44f44fb864e0aba18fc7611e3212c448a8f4b118d0c4e05792e6857b2914a488d12855f041c25b8fa509622362140c107216617147d283190ce63ec4a528ced0ada15840069179071240b213dc5dd14ed056e1e7827a820f3e740ad82bd0ff20af47ce828102b6286448d8313114e13ec19a81bd286a1d6c3ae8f730e7e1c9c3ea80910496078c2cd84c1020e27ec25e80df06b650cc4f58a1513da1a4428386ef1406177498f84531c6e3e54994415b82b60af4140870e82b720940ad82bd055e206415e8313114e50a4875869113490abe0ad82bd10320af427d831302360ce478f88a71f8a040469482af022e12ac595886f120a06f419a942916661a44a35415b857a056c45383131031056e27d81cb02b60c7a15ec2bd05023e7425a88e4857b3e7425a8775057a1ff448c8c3d11b51ff63ba84b51f3a032c39d42bd857a12d47ce85db1296130c3fe88da90972014065884a9297264c06588c8857b46643b9415b8626046c80582b902b60af4595811706a624da15ec3130e9a0af40ad82b90ade045c1a98c9c9283072c4a0831e928b36dc531817119a5250608d8940857705946a942b985760ae497d86c282b7402c78282bd00aa03b40ad4941839634a48a5493ba2a2520ca4b9480857b1b0c15e80fc926f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127c3f287e31256314c19e8a050636440c62b84b51cbe09dc45386510be2017c37146e7881a40dc454440d9f3a228412187e3081a225450888970636485c25a84b3089a229c44d86ff114510367ce88a1093e090c19b8f4b0fae1f643ed87850f623ccc20688a3089a12cc9888f511632226c43d853d182e2262206cf9d114212cc25a84b1230a226c45388292042226213dc4b1096a46149cb84b31052229c44c88a526c2226a121cf9d1142227421b80af081a22a437388a511ee4e5c12a889f0f0e0be43a0889526ce0554193827b0485103644e80af0bca3e744508437081a1e1c373939711491b9e057898f112e3d043a688a9112a179434a8f4b0dce1f6444c87452832102c43d498f815e3e7445084371092513a4aac437065e2074245900e91ef227444b811b099a228450888950d2650fc45493c311ed227e1a19103086e21245074885913e22844428fa511ef12d44534885913e2284442889f1126228408d889705fe0c6c95384b51152229c9878fdb114622541928a6e913f032c426c11b112d21263b087690efa3ccc8cf482986b6225c065889e82b309140ac81f6902f26cc06588f68fdf032c479452192ee0c0449f437f8cf64f6c1bf85208fbf21243aec4b70fdd1d6642680cb100d1bee41480cb0fcd1bc621c84331359036e40b80cb0fbd022e045846f2575022e4e9846f0d4e125c1cd808b00ea036c7d284e50eb9036e353846f01b5022e04586a709ca3e940af87c105d61bc41ab927b01f91bc60458fa509ca1f04353815f05d61d643ae81a70de209b4191846f072e4d9c93d84810ea217f423586fb183a255466e8dcb054230924aac99b13ca29aa3aed27b01fd1d66353815f05d613947d2927b1f911bc6353815f05d611bc1cb84e51f4a0c6c37893b5051d1bc604582770ab21a9c0af82eb0f823e947f5816d08de0e5c4e986f108fe49dc83a827709ce13a4072832308de125c1c6853308fe09dc4128633084a0fd48ad875d0196227440e88a88de3022c13b815f104a15640da86a705d63e947f580f71551119e35384e50de10d569d18d911c2a185c706408b88de3ba404586a705da13947d282eb24f603f41aa847f08de0e5c4e992bb219e125c93b853326ca3d64086875100f230e47c78cee81171a9c27284e313a63e94237808b104a3ba417592bb219e125c951839b292a13a4273846f21b232543ff8f3508fe1b4c0758f5a81171a9c2728fa508de022c79c927b01b73ba4175408b811611bc35390cf092e14cc31a808b09c643bc23792bb0d4e125c1cd8ee9219e19c404580f9072e13a427384e51f4a24243e082eb036e25540f784672782273c03c875924f6032c191846f0d4e125c1cd92bb01f213a427389d308fe49dc1f793e301b612bc36284c9096e272c4e88b191355119e23393e307ea263c23f49cf88de1a9c24b8533219e18344e78ba51b0208dc68b49cf81f211bc95d839713ca1324291495588de3ba435382eb011613942718fa504261de67f481c88c1b18346be8d850c0e361a306c60d0c22182c6c5460d939e35fa0fbcbe10c1e185470841598c1a185c704408b88de0e5c4e98fa50b8e1744045890902be4aec86792772686119c4aa408b8ba2274c237808b03ee056479a92bb0ef1056604585d113a611bc3698e232576387493b408b8ba2083404585d108de3ce479a92bb02b1022e4e986d308de0e5c04586a709d2139c95d8497095e49dc1cd80891ef91ace24f86b294330bf417f888c866b02ac12685e1037a3c3c19a92aa94231f2408d8fc50cc128261518c8093d3075c68f49e1962a3b7464a49df8bfa16624eccc3518fe077c58549d381de4aca4d1cc4f05cd268610c8cf884a7094c82c498f81b20baa432c69b10c91c2e856870a931b12948678fc092a322fc25b898e928b112c6c140f9823603e2494c5e1066a35da484ce8d225a493c79a4871934612dc468472395361f6a38fccb1251903e67dd80f88b6742f40e4448993c21222171c2e327e112264ef89e9087e27da1f0ced91e1d0ce619b883a84d74afc12fc5b3017a030c578418999f22acc0c48c8c81f3097c24480f884bf3e7412f80f904d60ce47ba425f84be03e44a883e10e3e12dc4c689a110e2286439189d314211c7e1f0825f01f209ac40888cf117a09fc78289d301be251449043e192a2097c07c8751124a22f41f0890906b61a1c38f4909901e204446789291e96046c08087d90eae41ac07e806f0efe23bc07589e700464204484486990d2072212fcf9d04bd27363088d6e92d3433479882d89007396c360475780d2040237dc8b9117e22ec58c88ae84bf130c07c825f091309ac08d8e0084bf12243a680f904be1224135856f0eae12d440286fa8913254425a88051006247445b848912d22322244c91905ea12223b9c2c901b20b0a12fc7730236097a3b9c0f912a212d44648917123a3adc3ec877f1006201408d8f0520165064037806911d2279c4819081004603ac3b949bf937e0e6472649bf884612ac08c4951867a03e41358f74928b096488a4933911e12dc4a840f9823603e243ec171154d1c261768a4527e10d8e66c8dc303122b5a18fc2fb02ae3adc19b8c4528761f5a157c3370bc20aba07cc31f1f3a1d3407c8c71063e24cc53a82491e0a3cc406f8f4110fe224443e869506621ba413f89cd0faa) (ReplayFast.packedGroup 6 0x10b421b89f686d310e4222844d13e10ce64ff844313e50c5e68a8b3486131a642e042d58b8e017a00dc2d5062e1d74184400d803e003400d801506721fb21b3d38f09050c5e18b80cb101e12d418443659a1608c470c4339a4e2202a18bc2d50df60d9419c83170196202c9388f110fd50d9619c80cb254e204a1afcf93267d0ce619c82d50df6032c17782770fd50ce619c83578196202a19cd4cb05aa1bec094801f001a04bc0798c0885df1a94095812f067e0bba19ad47500bd0cb6317821486133e7418443178196204a188c0cb0fd50c2616a8228841f083c64a805e85ab0b5418880f900be20c40968129025e0a7436c8317048a0d4c6d08309196a34ac0ea8da6861304b40948308862f0c4416a80f900be20c4094812f053a1b64096875522aa324414a81cd22a50c4637382d581f2533402f420b849a26241058f0912f109d634a8338849b12dc45c420b819622e2099c00f025a42ba08fcd691a6207446e4411781f21e7a070c0f923a500b6762927b0c9a1b82014c977019622da010c3570059005e508811f002e232c45c84b5005224849e18922802f047c08d80211422082c08b8017117e22ec0708f4b093e41ac26a87d6802f003c508811b0042047c105811701f200a44938813002e0bd483580fd0226049479883230265045e08d80f900be0cf408b910505aa0a2409b8d24826703e402f88bf11225184099420b8236008450888cd002e003c50887eb02361314835811310fe0c8c19e844d1f3621c208fc11b01f234a41af824900be047c835810104ea2cac501411f8526046c07040218fee1314508811f01f2402c0108b2b2832049402f8275126d047e0078f051e623d0407c805f10e2248c40988bf04fe500c12681bd1a5234341a98d2280433c145088f3101f20084070811f13022b2407c832100be34a49cc411f9e0a402c01d80f900be03cc06b83350221038600b84b501c2208445d40e1801e03e402f80e10fee1f9c45e84b3096222c44bf835a8043005c508891f2016008445c89a5013f12d44904021801e03e440394031a52017c8058f0511960a4c13f8f311a460d4c5f78b2b1621005e00b8020805303e402f83331e9609fc3ea81bd27510086010922f0f91008650880f900be1314410802121d221c449188f1117e0bd413f8f6106221efa010c6ab01f24f0c19e83211dde045c88282d5051200843dc800f022613cc4b44021801e03e40798687274a30044af814a803b23347a58926801f1404206800f1e124f0c00e8805142248a200ec4b7062e103400793c31e1221d400bc69101f250a402f400f801e12dc273400f813e10343f8800f062e0d9c238836906ca3e9479a80170fd2194424b811d05fe1a3c359884a802f003c1b2809f081a1fc418b836708e20da47d28f350fd2194424b82ff0d1e1acc266884a801f003c00b840d0492140418d93c30cc248a200bc40d2166082c22c80f9109612dc08f400f801e13b400e81c8801f003c00e840d2166028404f8021002e00a42e38215042609b419692d88053003c00e840d2166028402f84df005233fa26fc00f003a103485980a1013e209410a440d813e1404608436b81f2017c3f1835913b10c5e280885a8053137c0148316813f3e7404f411f89661fea04fc11f013e12dc1b5409f813e14040078021003a005c408880d0caa486208fc501023e027c27884df0d060c746f7436b823e212a18bc62f273d047e18b8805096a0c5c04f8810817302e45be409f86d6003c00e857501f20d6c08f809f081a12dc47280f928c6017a08fc57501f2017c105800f09da008400e84df002e047c85f84cf23b211442ea8c2a8aeb3a2c273cf9d10950dae0078021003a005c1b58f9d24321036258880486d74f0c065820b001e0da41b588450cb6380c2068e590ba241c21b5c0cb108e0dac10584e71c82196a273c84f0a0221541b384e709be15d46fc884086d7032c105836706d642cc3d6884510e642e442047e381f224ec02f47a99f8e017a3a6c35928251b9e07c83208cef156ca6d465b896e212a280c501099a20fa280c11d107d084e598821300bd1036105836706d650ba1b2c7f104d2202210ac21522b6017a132c2f104fe196c82582651cbd09ee192827f1b5109de1928f6704fe526a121c67729460b2202fc05f048612dc02f80cb112e3e743d4424380be032c44b811b00be12dc1b2405f9f3a228413b824311463e74450805f114a1f943f184b520e6229a121c6e7112a090c4548f9d114209ec44c849d24e5090e12188a304b21b9c44a8f9d114209ec44c844900be2294198840d1126140478e88968a030bc497f440d9f3a228413d88990486228c124840d112e213463e424380be229412187e50fc617c428046e780be22943f287e30dce1d3478088a88e9b09ec44c8f9d1142284444b87419e9e4612373c8a304f622647ce88a11422225c206cf7f230909ee13d910300be22941218391081a1f943f1849708ea02c4990427b80be22947ce88a11422225413d87871e323d04847440d80be229434c88a90d3a22547ce88a1081a22643e89184881b017c452869911521a7444a833704f61e1c78c904884f7017c4528f9d1142090c25984b104f6226c414844d06ee52e4451405f9f3a228402f888504ef12c4414405f881a22a412186e7112a0cc46948f9d1142)) (q (ReplayFast.packedGroup 6 0x410200bc1d7013e005c1a9409f813e23740ebc4b706a5027e065835b06a6027c0eb824d05e20bfc17e88cb123e222ca24874111d5075e1a980cb096a24847d28842813f0d4c1ad80cb065e075c48f809f0641075e06592f10641027e06587691e66075c04f41cb8396429a4cdc1cb1d4d1ade0e5915880bf1adc02f487590ea017a4cac1cb13c125364a6805e931f437c02f485590aa017a4c6c9db00bd262e531805e81f303e402f42bd857a017a15cc1cb057126260e58f9e80a7072c0294981839647224bfc1cb239d25f6a47805e92f3072c80f40d181a2017a2c4c1cb0b1125d69a7805e92e3434402f496ba1fa017a4b4c1cb238925860e5949292bf072c858494983963b8a40fc81f00bd24ee0e58c129273072c8e9492b9d96017a12dc1cb04b5248e0e58cc0922f072c674490fa45a017a2dbc5b700bd23de77f805e91cb072c85048b98396514a454c1cb20e1229e0e58aae914b072c7c648a383963d5a450c1cb2131227e0e59380906720cc02f489da68e017a44dd29900bd22660e592508f3f072c3cf48978396439a277c1cb09dd22560e591ca9127072c8ea48858396403243ec1cb22a921ee0e58d9890a7072c8a24137839604da41dc1cb21a920c60e58fea903b072c77546fb839639d22ecc1cb1ce1175e0e58e6c8ba71bec02f45bd8b7a017a2ddc5bb00bd081e103805e8413082402f41fd83fa017a09fc13f00bd054e0e581528403080402f41f983f2017a102c20500bd07be0f7805e83e707cc02f41fb83f6017a0ffc1ff00bd080e101805e813b027402f41f183e2017a0f6c1ed00bd07960f2805e83d707ac02f41e983d2017a0f3c1e700bd06fe0df805e8137026c02f413d827a017a0a7c1cb029d052e0e5814a84db09b402f45c98b92017a2e8c1cb0bad173e0e585d8842f085c02f42118422017a2e6c5cf00bd170e2e6805e8283050402f45238b86017a0a4c14900bd051e0a3805e841b083402f44f38396174a18dc1cb0635122e993805e881b174402f4361921e032c4e2435b93ae032c49143539f3a0cf648b82cd896e148c07c805f02360b344728d29227d0b3625b8523067a0b347e8432180f20d3a14dc42d1076122c40e41f5a82e008a0ebc0cb096212cc8c2890f11f24d844754189904a1afa0a6c949121e24442a088e6824b09fc46441158236045407c8249029a0d4c43e915900be0494418414d822a092407c811b029a017c4188c1301f2456402f828910fa092c14d414d823609241b0412590f613ca08ac11b01f205341a98115029a046c124835310f603e402f81251062062436c829c8313046c07c805f2826049608d80f9049204920a6c0f900be20c412481891cea45140a6814b25f24584660848309ba002c1ad828f03ae214c206832116f20a7c0e78b3e8313046c0c480f900be07d457d41898236062243ec041203e41c49ea487ba20a51b414448798b2613d2007c00f13191ade00786b690eb003c57f4873801e26fa438c00f1541216e0078a1290ab003c9f1484f801e44e2058c00f01611e3e007878e8a9f003c2a74113801e044a053c00f014d21360078a8e8aa7003c2a9484b801e44f2423c00f23392116007896a9083003c5004565801e1592415c00f105520fe0078daa9053003c6a54825801e3d22410c00f28b9204e007899c9023003c75c45b7801e16da406c00f1f7d202e007906681cb003c0724809801e4ab2403c00f283520160078a96868b003c1a247fb801e3dea3fbc00f26911fd60078f3a8fe3003c4be47eb801e25823f4c00f204d021600780848fcf003c89147e5801e42523f1c00f210d1f260078fc08f7f003c79447b9801e3bf23aec00f1e791d560078e4c8e9b003c71646fb801e38aa27ac00f09e9008e007802283ab1fd499a81d510f11a0e25b88b08cc3062c0ba8b1e86c70d8c330818b031a2b1a330cfa31985062607c81888cb70a7479882a68cab388415345d5927a12e449c45c785e60c044ca45c1852625a22bcc293009915d61cf85788a03122460e44f389e64efc50d44f3979e2f4414a8bca89e31b9c18e44ed9c420a72273cca91ad20a546ad44df99ae0a8c70744d5995235a41518d9286d7318c5048c34862f28fc52681cf145506264ba805e82fb0624675817d10f900861a980f90042017a056ccd1015a37aa0ebc1d7167e0c5c23c8af283af07440eb8b52838303e45834003838203e41248b07023603e402f800306d50b1626a84df052e0b145f244df97d22cb226acaf503a2075c14b8b4288e32cec20682970641077e0ef84711b2e0a7c6e3447183be0a9414b8da4881b355c5ab81cf1a4d0dae08d840d18fd0c8657a8bec83bf30846028299181d07060e081c381f2017c41883208383070c0e0840d049203e419092e1051e39bc0ecc64d0db5070e206836a8383103407c805f038202943a68b16814b03e405241c188e203e473881df00be10340ec813712e20d647ce81c1038602242578491276e3c5419c8a3883bf03e47388f9d026e25c40ef44c5947612ba0efd2391e2a0ce466b41d9898a3b7c0ec84d503be262c5a244d59aae0a546b141d983b22d6a262c9dd053511c607c9380881b03e42eb811b00be20c436c8471053a03e42eb811b08e21b6402f90e7106209242064471849231dca159250881b49ec153436996262c4219cc3690672) (ReplayFast.packedGroup 6 0x1f965348a31053e294235bc8af02dd0ff632e8a72862f124418b911f03f621ec1e4431789220c5c1e48513114222aa18bc31728ae08148be8a3f025235c45218205043a28b218bc491116222cc18b86b71142144c7124317916622c41fe845d0252128c239849108022264429803d0792228c3f285b9062d22ce1248a60862f3a8c18b48b1894622ac200820114c122be5178a5f053e293a456c25511b522ae1028a6087fb128c24883fb07fa0f1c1e288950411029608d80a48ee72cdc5918b668d5b249c25b8a1684e7330c66f86ad19b1045e16c877301b2433407040a5822e0292073cd3504e635b2052c0f9014a039c5854865898212fc48d484581e211fa16cc2c905b203823dacb9d1732182c5cb4439889a10e448146a9856649ea2ecc0ad12724f9a196c32d0419173e2c685190b9d02a62ec889f01524f62341c16f11590d0e89f80f881c303841a180f9005244fa070c34301f21e7c341834301c203e41388923005202b2070c0e106851a0e1a180f9005243c2315c6310c56085a24cc16f09310d0e0b7834309331a0c4bb434382de117c4b984c111590ba627184eb0d5105be42280cb10ca22dc12a816f11560cac174820b003600a43da88bf06860b5407286e3116a194465984991cbe22ea3dac0cb10ca22dc174820b115e22c42e487b4915f032c43284b3116d2196174820b0196116445980af019605bc455832b0052168c2664845819600a442288b128ae25ba422c0cb05d2082c014845f116e12d445e930f0b8a22fc3dac0cb02de22ac7a587db1e660ba4105801b0966461425888b1115e211445a42e9819605bc4558f9d116e113417488bf24e63adc4aa84b3093a1f6445988b1115e1c643d887b485d3032c0b788ab06563e7445b82e911762194a6589c490cb032c1a188b68f1b413c7a288650be61ee2174c2e914dd0d0e06589ce82df032c4d68343005205ba1a1c0cb067e1e344578343116e2714065833f0f1a22bc1a188b7096622c448f801b08de4aec4e7837b86ee3cdc998837b0cd60f4427a491f81960cfc3c688af068622dc45f80170bc2276c50888b30bfa247a508c0cb067e1e344578343116e22fc78787d90f621c6425988b1089a1ed24edc0cb12aa22cc22784b311610d0e06588bf068611849f9809e8f1b3e7406588b70baf1e348c2442f885e4c74606412b8256175a3fac6cd13b51fa626d87e88f87074c3e141898fea0622233c24908cd283e14993ee929b09b44a64a01a1da083a4f5c2ff141d087e212821e8bab02fc2ea49e382fe359a1bfc5cb06fd1f9e00d87e690f319343404841825a21e2419cb1704211fd64f5801a8ee31dc400d469f825e191c27a45bf8d8a206400d87f50b7e191c67b45a58b4a20ca15dc16d05750c1634f8304901b278c00b420d99fe0832354c80d0f921b7a10bcb15042d17be06583430b520c0c44743798bde38dc7eb8f8306f2210435449af813a28020e1c1c3135d2826136813d00d249ba2ebd3b50bad11c60648ad308e217545464a01827e085a0b7c32f1ba103260b780c89283103420148b9896e22022ebc07d00b6008a238c21f290a2b4a162c941058a22e4004824912c200a441d86d90bae4e2c23842c59412166c500824912c200a441d851d0bae0b12507c0cb05e22332504c8b9001231ac500824912c220ec0148a0f03ba2822507c87d005128265ac829715f1281652584ae94072d040e88b7a843f521410f4a0194021b644a04a01917200249ec824912c22cea43cc52910f127fe17f82f51327264c25b88c093ef1b144b849f382da09e24f8c50f180527b6368835a93cb0afc38880fe93ab275463149db9c8641324d2c9a50c1e185470c49a59c16182470647778c9a1b3a38acc0900511b5e46a84b311b5080610082d506b5175606080bb14f905be05f89a481932ba4064816e89ab092494042078db20c72100c4f1040e080401482491f3a03e436c86d7081a0a9c14e857f24f63cc4350849709aa3cd48428fd707620ce44ed44d580521b641538249053a49ec2728f310d421af42bf80d909aa03cc01d908b0baa3f5c8728f590ea201e22ead29d0372266412b85d488f300c407c8e9d08f21ddc38a8099019612dc4e149e1993633744eec2311919276e26f8dc093b3110c222833c93af27b44dfc44d087226e24a8c06f004523b60658a188f9f4a9c48e437381d6008a0e1c0cb11d900a61248f9d06e6070c014437383860dca341c4b711590dce25b8373049222b21b9c343063a26fc12480cb1176006c25884b3116a1a0c2408671231a4d843e7804912a2082c5c787c906e525467ce8249137e032c45d84b1116a532c4a884b30d060ca49b088af04d24b4c8c249bf819609244df89cf896a22f24dfc9bf04923e744e78f1312a1273e4df849f019609244e588ab0d263d9c2588765116a1e1494f865109661a0c79b92eb115e3d7c10549cb8492512a4e2c4b1116926fe065824905d230f44d6d44b117d153627c8525030215324d2d48515d202dc5a5499d8002229c6ba499b8a32266a48fc4351c1918762818eba8c1b1fac36144c78c3a45ec26341f78736210a0acc60d02b2184c0fb47e989c60f443f44843904a397229dc53b09e91d060659352829f14640a785c886b703e418e435396b22be414f8b7c86431a5c34d87c90ba61b82126c6bf1d1e))) (q (q (ReplayFast.packedGroup 6 0x219c249824900363e74306846d0b71219e27885970d2e092434e8e211eee00a4039806f10661b0c0d5829c90671a64249824900363e7435c86710f721b6407980d71c861fa431a846d1169165e27890910d7a478c7bb8249003646343dc8cab0b2e450c3fc80d70c1b1fa470e45978d7a1b5436c8f770492006c3dc909123c64634306806f091e4e9c079883301ae165c257460da1221af48f186d920b63e748fa93370b73122488841218b720484339860c90b3219c42c49c78cd619ec27a49c5938a18544e649c59bb6184c6b6497fa58225fa4dfc2b3261516ce79a8caa83bf16cc0ef49b78eae03ba4d6c03d113126a60e485ff21c526967f887a48a771244239853a8d6f2a940c586b691a3275c4df833c890f1e8c0d94239819608e447d4349819600a4134834d0ec21da478c8f33267e121c374834911a123fe06584b306961da49788f3311fe461479b88f09247424c25988d7263e2352208c41111c522e6124875111b121060658f9d0962246213bc0cb0052222413b88c68c873e7446c84b111b51676193859c8b6722e40e88be68af7004c889914c8a5f092479a8982878f3fd419f8754822b0454278437b8bfa38321bac49f230a0bfc77c41d988de4cba046c37b134a13c40ec808d03fe1fe436a8e230492006c1e380ef06ea01a40d743c786f6269404687f909e2076436a8e2303fe143c12486892286139432180d7078e06bc87a80731f061bba1e3c9a5011a1fe427881d900523b1436a824906f607fc2738e231f3a03e4173914301ae143c344864301f20f1a233d14301ae38747c18c58878f387403c8f830ae21d1a1bdc2490036269404687f9005213c40ec8ec50daa388c0ff8f9d01f20b9c1bd8d2f236214ba1bdc0ef219e27c4792837b1dad023612489a503b200a47628f9d01f20b9c04681e709ce119c1e3452f934a0764762850f01f20924344864305d6063c4574467811a119c0f389a509e2076436a82010492006c0d7803b274e25ac2978069004514be124803b274e1b5406b89a688cf00a44d284f103b23b140f384e71f3a092407c82e70daa080400d83c706ea119c65585b288cf11bc4b580ee86eb05b47ce8249005203e44d281d91d8a0b9c00880131a5e0574754847705ea0dd21e3c0f90a1502360ec850f134a08041248211011a14bc0d18ed70af6501c8db863100260e5475483c6811b3e74124802901f213c44d281d91d8a0b9c3688201011a119c1b988ed0602209a233ccc31b9234c45af850500f616144918db90f76478c1e083dd02fa1f0a173c0cb0ea212dc413902f129627fc8ab408d84020844136816d134a076407c808d198637246988b5f0a0a1f0c1ee87bb1a7902360d68ec50a1e092400d802905ea460c23382eb05ce040471886431022043408590010d12390c04680ee83b313c44d282010052092414e81d924f50dce0148f9d11da1f8214fc7e11a3a12dc14f43059eb22104757830481df03bc1b943758402330c6dc837507ba387469e49a580520a9c4b9c715190a143c1248e890c8e0a2c344857f0492006c459847f01fe1fa48bf496b9c4625aa4b7cfd301fd25ae0448210926b006c06b810b0eae215246fc7f910650bd64f588df05ea2302491c0310a060f9473f491f93da16a245cc8b917e922fe7ce88269113244406589c686a71d44162c7e1129e4a9c44842ad849232ac4bc81fe853f055c460420b9f3a158444441dd81c2082a0a9d48306a609140ee81cf1bd6353401482c51c36054c02382ad053d054e0ee8deb049209141628e1b0052073c6a6815309ba4e346d382991b910d4ea41824514062d941248029058a2df41a9815309ba4e345ac829916bd0d4e0148047055a0d4a45ec9b7019623ea45dc377297110e621c80cb137d0b0616093bd041522e645c82a5052e356245ccbfb05322fca45bc08700fa20ca45ac159002d02260448e66916719ec335808b09e922c68a488cd064a36a2457cf9d0ac2210a455c9a51b1e36443038d8291470a9c0144843927e032c444467592d61034816439b8cf2006c333867510860e6c27a402b8056471c8c9487b825204b410746f18de226ec22589a890af4ef416080e08fcf19143f3885381161a22330cb750cc22c6a146c117051a03822e0c0e124ca1702407c39b00c114de29b86868fcb0bec4c942c3858603822e3c5c705fa0bfc17889348b8f171c4a182f512611f8645c893e8edf1f848ef46cb940e367214fcda7053e308a35bc17f032a2a7a2d3c7990ede02542d345878d321b2c36687eb0d81123e67286c088b728042c98587041d0ff640780cb10ad0f7e232863886331a5419b848f20910c5e5328a23144e0f7c512414b92c207ea036c14b00da22cc746406d829611bc823849100da06a40d383cb08ba116c0008249114a07e2036c31708de052c823812914c209244528205040201b497281b680db128c23a83bf00da21541ff43178296067402580ff11664e9a0a5c8b30fca00f418b807302950c5e18b87e519ca0ff40f68a3f252e49d41cf831887fb1f94672847308de124c1fe851d251d0ff63f2803d07fa01cc93543fd894a1b8493a80f90fca339423784930d760ff423a8473051e1ada3f2d27501fd0c6610080f9005211cc23a831d051e1b443f2885310f6161418c487b943a28a414f8a2090a728cc538829f14a9) (ReplayFast.packedGroup 6 0x5c4698404d841601ec12481ed1d1a00f4927808f0eea054c6728f9d009a03dc0f9800302a2073c0ca81e70906184c1f28d9308f22ff20cac0291c2e0a9460f4151841607cc2c2804d00f600f412481ed02a213dc746808f0eea054c07c8195039d07ce0478775007a054c02680f7049207b492782010052386c0f98c22809b082c3ba824919ca023c01e8153040207b4746815109ee013462b8c7f18f631d42c2861300620f944fc404d84161dd401e824903da054402684d9236e18fa026c1ed011e1dd401e815301f200a412480f7009a073a105c1c5049200f40f6924f1aa21dd4047802918a603dc5f881f3854a073a0f6c08f0eea071401481cf03da28fc68f8c5301ee2fc415282971aa234ac3238c85041607cc0638d40841703dc001847f12ad07ce12484d3077e0f9c39084af00061b5476641ed8eea06740f68cef045e2eb41168d79021a315a0a9c2491132054a0f6c219033a071410e821b172a043461f4195807a0924927819501ee079c01883e51cfa16b20f3c0291bfe0a9460d41cf838a09246b48d31039e0804108803d03ce054426c8219236e33e20f3c19d134107660148af715f107360e28ec7039a529a0a9c1c502a6363c4f48b54838b07cc0e2820b03b2000c1ce81ed03ce02342a891ab07b107ce0e2820b073a07b40f3908a838b000c1ce81ed011a07140ec839d03da07cc0f383d9220e06c429a923704d5071600181d9073a07b410081f303ce00a404681b107b206e441a935b01ee34ec0e2420b873a03e47ce800303b200a4124835283b30e7407c81ed0576079c24481b11f3a15443f080cb03b21364231820a85770aec8838249003617fc0088009078d07660ec839d03da272c17941d9873a13c415d85ff0d8a000c0f6820103ce09240ec896a8913000c1ce81ed0119118e15d859309e20e7410082490036271c9be4427867a12dc46e42bb89e21b14815839d0dea1a8c00181ed0402079c07c808d057618d4171925f13310f661ce820103ce18d400b82e385c6385470986091b110e763cf8003073a13c4124879b113e42f436d439d88de02a2179c0290492196a171d3b31b1e18143098d90809b0134001804d01960f64179819513ca302423f851b1d123f6c3a84195809a0bcc01481950f960a9a0cac0cb07b201340148f9d032a0a74179846f073a250c1b580f705c605f21cec0cb06021f82179c0291f3a032c45f83010a4212c449e4195809a00a47ce8e8d1e6a26fc173404d819636cc02683d905e60e744f28def054a30649b78de7120a250c0ca8acf01ee31ba1cec0cb009a36cc1ec82f319a20a841ce8c1885e7298407081dd125a25ec2a18de70afa4aec76b857722be37bc2888f350cb9013625b8a611b66032c0268f9d0d3225dc42182f312963bec4f28426873b33445308db3019612dc02683d90d4a0e746f782a3125a109e9f8941c87b3171c4b6892d05f625ea1ceca610d4a3b141a3436d881a1b8a1b4c4e509ba1f2424543338f3e458a18bcf770f710c1e2c684f2860b054c6ba42ad91460b62145c4271195096e44082fb1181011e62086e2807700a47628bd48007092400180470076135434e8fb50c8e49ec2bf896f1481071610886350bfe441c1b6403b8076096c2aa80470006092427881150ce203fc4f28d2f02ce07140be88ae8077000c08a804700760924388871484b70a2c278800304f2000c12d80ff008e0afc36c8249020219bc36a801b060a413c779878d20a23c0c156810b11be3fca182c0291f3a005c84584e704d21f82156c699060a414212dc047000600a4124871104b603e4604803b808e0924001801b01ee00ec9d38113060e0c24360425b800600a4145804f04b621f2145c003022907167ce80cb096e20f20b9cb09019612dc4c9833313a1011e0018efb049200a435e86c30d2e011c9b784ec808f00a412480ff19ca0a2c55d40038052000c02386c301fe06ac153404789e2000c023817306360804037807320ca3ddc124801b0f721b543378665038a4404011810507b206fc2cc87151042123a0e2c24905160a3c158869d07aa1bba0b9c00301fd011e7828003808e000c278404786d200a41248efb0d7a1b0c34b81a909d9000e1b482491f3a19c436c8d2f055a05cc25580d71d5203cc2008047007646840e2905b0d82000c1ce91f5062d0e7636c817309560da433882ad0492035c75484011a5e03cc023803b038a416c8d08f9d09110c5e569836903460c6c08081e70212042c3b980b7177507167bb869d0d7247720b9c3690ce21b5415686d91eee092400d87b902e60f442008049189905ce1b486710daa0ab41248d2f0db23ddc00d87b900523e743dd91a102e606a42b786b900060c5c1ce8463038a165c2b484c50fea3c2c529829514ad0c5e1ea84af23ea0c5c40b84b113e9165e8d083691eee3e741ce8463038a15a458e81e713bd15a6251849682e7468433886d50cde1b647bb824900361ee47da86c120a2124c41084af07aa05cc001834118b204620b9cf9d02e50da67bb82490036165c24984f110ce0da435c86710f7206e402380f301ae1fa4382883286d313c42cb869704921a747108f77003600a436185730ad21fac3e4880b210a16e406b86db2286080463b858d06d116e612486c30ae6006c2cb86971eee13c42b4880b0f92421465587eb2062)) (q (ReplayFast.packedGroup 6 0x246200ec031003a008401d84b1117100ee1248751000600a417f8841122100861248f9d00621d440018029003a00ec010801b13a603fc075804d11da0bfc356864f27e6241c00b884f04da09aa026cf9d049200c43a88003040200ec41388e30822127c3ec87db0efe3ccc491933f002d007600e8f9d049200c43a88003104e00ec0108b5f158e03143918410803b092401887510006007425889151e26222200ec01d063a0804018800300760714124801b08de022c026824503f20d443b48f330966461411c837f0f921b6c45993630fd216448318401084a0ddc9cb81c2809b0084026401d863a092401a8f9d00621d44001803b004205cc03d84b104ee0074122825f021a299a03dcf9d04921d4401489931e0e238a00ec249003612cc1a5834904721d843b480171e323ccc383801d230a4dfc4784031806200ec18d81f9004209ac01a810d04923e74a259125006200ec18d81f90006008401482e705ea01366b48b5f01862b1a018c31b063a08047ce82492896000c014803126fa4a041734031840200ec01882451f3a0924a25800300520bd403d88db1232252c1a883250ec21d943a587851c520134812407b8492512c001802905ea00ec01882450402156c03d937d0ca24a04506808d06a21d943c281150d6629bc837868f119616fc37a41158492512c001802905ea22c2046cf9d000600a417a9157132501ee32184b104ed0136328937c807700ec026831b04090136026802101fd013601d8f9d04920454a25807b009a07fc001802100520adc04684e705ce06e42854115809a07fc01d8f9d0006008401482490ea2023484581b9058901ee02681ff00763e7400180210492006c03d8f2522ee228c8a180410c823874046908b022a1d5491381b910861f844a7832306e623fa03dc03b00f60c7208ac02100523e74046908b03720454499940b129d01ee0268029049225c436388a324f60a72026c31b0077046c01ac101004300d407b804d00520dac010803501ee00ec03e93d4807700ec010803501ee092400d81130ca201ec0268003011a1fe40ff803900523e7470e811f190a040c49a802305ce01ac02b87d30aa21a3c4a788430fc20dd4441411f804200d407b82490036000c3fc811100aa03bc34386d508cd029606c89d4806b00a402682a700f6080401081ff038a00d46988a59198635a46e4858509e21b54052818702a2370a01ac07b04020134014803519b60a8461140358076047c18e804d17c6008403d81ff147a071464d8029054e3024642820100721b4436a82b112d602841ee935107de307466a80350a0618743d28e7706e20e8c66c8151800625ca08fc04d00520a9c010807b03fe07141508bfd17e228d40c1858509e21b54052c5050052013460482a700f6080401081ff00721b44158896b01420f741f785af279e269203dc03b0635013601081c5049208143ba90c9023e0084102824921921dd44b0804d19ca071401482a502a2029403d81d11a8d0296124802121921dd41028961007600a45fe80a510f905460148021040a0924864877512c2013415282990076308c6d380a58e5e036471a86da80f700a40108205049243243ba8961009a0a9414c88a109b6136401d81c5003607443098bf11a561cbc06c8e35137e4df43fd8016804300840e28249168202943ba803d16aa0864594819d249e2df403d81d8814b00845af802916360a8457c807b81ee2c2a01dc021038a092401480f900762d7c03d8b1b05460a8414a8b7d15f2519406c8e6e80f700ec07c8775007a054a01dc0f9038a00a4124803b12c21dd486488a1114a13744af893b0b660a3c0ef404d838a354470d81d11b2500ee02681c501f200ec1ac8c2a809b02941fc804d00520a9c297829c809b1b64373403b838a3b1c0e690d2806307144978194804301340148021181203dc4ea402180f6071404780210402013410880f90062092401d80f70006054436a8e6f056200640b88a15039e11fc85e82791f323a0c1ed41cf80f609240108151250200ec7ce864701ee15fc7378171142a4aec36a82b1040200c4026808f003600a428d83bf0d3e307443a859107aa18cc19c4171849201ec01081511cde002c940857f007603dc64281c5011e08040268211003609b4039817120ba1a343f488b282e308040148f9d103e47d4280415180420d6a08ac0f900520dcc180891e807701ec026803a80f7013401482a701ee0daa010c04d038a023c0ea80290042081c0b882a703a603dc61a4021811e01340e2892f03aa01ec0d08029049200841ac86e70db20a9c14e89a31e6100c6026808f038a00c449781ad00f704540274031809a023c0e280f9040208440d680310c4e09e2018c1c5011e08040268211035a073c02a8031007e0f0403a4031838a023c100804d042207b43188603039e3b240188d4d1936353c6718d3f0b0605449d840318402023c5b584031aaa08047ce81f306ca01ec2c2803083e737f41188d00806303e428180310b5a1e943d38e770e263c8c3b68099073e112423b80cb130907b60e2808f0402013410881ad03cf03e413c41cf838a023c100804d042247fc0f381cf1a9e08f467141e7838a2e7c5e382311729073e0e2808f0402013410880f9035a09e431880bb046e38320cac201042105c60e28c9b005235441518d3082a3) (q (ReplayFast.packedGroup 6 0xfd4009809d07ba1b4400f8029046e08c4001820f042a045c06689e102562e32066d3cf0199045e685812b1789033600180f90a0a3a5c3d2872d191604ec0b693bd04f20b7c31881f7157100a60018dec803f000c69c40158006103436f86c70d9225f410780f922122aac0c38439002e09b431991af26bd004e001840d042a004c00a801f0006006c42a809d01e619c408b848a803f000c07c8015081a085410780131f3a126404e80f306fe006c9d3801f261e09b43838c03019a056c41387e1060200a43f38f16805305cc93c83410051056e001930f064e09b407c849911da056c3f383ac82b7000c78b401f80060054206821500263e7400d8855003e01a4000401f8006007a00acf9d019a000c33f840d042a0274009865102b61ea4107826d261e026c07c80150422058425b85610006056c07c840d042a026c04e80130cfe0054108867d0dbe0cd410c811116c64f040be421981ee003c1b141f796c64f04010416190860584065891d1206243448c8691102a126c1818f7082c3270c25e88da82b7000c009840d041e0854066867f013a026c07c815b002b0054713822882b7000c20680f90dbe1b242528855101209e40348161219e06d208bc6c901e60dfc0fb87c8803f103407c801e819b000c1b6401f84f2083a009c01322ca007c08e8012803f000c206857b0429004e001897d0006035c06c8475003e10341078245042a03e43f48219019a09b4009815b0a5a0d041a3811701d203ac34782e50d42194407086890a1e0084421894f0fc20bfc359415b800603e4206821501ae083c00f84750fd21bfc066401381ae11d400f801301ee28548a6845d22260de40ad40cd8006036400f8013048a023c13c86df0dc612a410d914d220a02ac88983230682000403181a105d6125434786a70bf2271c404841b0ea2109406687171e321ba4436891c8003000c000421b800603dc00042198006035c00f8475081a03643f4820f01f21ff410c80f7105203a413c87510d061fac50781b51dd21ee210cc00301b211d4009840d042a027410780f9229a4414889830906823f5c175923f0201084600186fe84170d5c42842078cfe12c44444205800652820ffc0030665064e18a88270fca1f820b9ca0d01960cc44c940e380060c148018f5c815b000c6ba4037800602b401b80251f3a2ed4567806701c605cc6f68003009e08dc69c81e907c505ce001865e81c7000c0568acf006e064a056c0ad004a000c5308cfd236a46dc3528539092d02b60018037015a05ac071823d044635ca071c003176608945d040ad8006055401b8bb5015a18a46f080bb16ca13f4a69408b8006038a01bc0370116000c0aa941c81c73cac668408b800600940ff802501c500de012808b022a00dc0714127895240aa071c00319fa29dc8de40378006022c01b8f9d0dca180c0e98173024e18c46688ded159e379c2c18ba901c61ca439983dd0f061d7c10292ed0a99049e04580370c06074c0018cd11bda37842c18231024e34e40f48b64840b160c10241df800614149c1919314fd05ce0018cd10006015404580250c06074c0b98c4b1bda08545b2858328a244cc22b82dd007e3f320b9c00300aa055404580250dca180c0e981731bbe160c29381df042a2d84a289383080a1ca43c185e682e7022c0b9803683bf01f49e081df243505ce001860303a637b42c1812716ca07a49af408b800600dc01281d30be2189c314848d19a205cc6f38de119fa135c56793c100aa514410a40378006116c00188b7041e07242c0843d2056074c0128217011604dc6568603040e00dc36f85c0806f0a4c01b83dd18b5081e7348b82840b149c2f34201800633f20ffc48d19f905ae001845a826f000c66840ad80064f22012c00303f2116c00180ad03f2083c0408137004a05ac75881c909c6497a0b5d3c1090d009600181f9041e02b4045887b010204dc0e4858109d61fc48158559004a180c0ff83dd051a000c0b681d3052605ac01b8ccc83ff000c70e82d8804b000c0fc8c551f3a02b4045887b026e180c0ff85590ae21fc4012930f07bd0096001820f010203e40e48581205605b40e9802504020a4c0b58ddf199a1b2c0658037088648944744201a4ca07220b5c00303a6160c107816d0526080401b83dd1e4a26340b594a88403000c650822b17124f043d1890e806f14148869306804b000c012846519a237b437a8dd907ba160c3428037052639ca0ffc1f90c69022e001808a83f302b4136893900064f9c1364137815a04dc9a28965000602b409b820f010217c40e4859525a24eda09bc003026e09b4107939b09c610f42f880b3205605ac2a48d74826f000c09b93e6815b000c10b80ad04d907ce0178ff683db032c47441dfa62e43d20ecc39f23c50756287869e83a7000c6f541d19c5e1a0a0e7c00322b907364cf87be838b000ca4f4195833a124c29d418d800629820c3c0031bc1060e001913e82e7000c9f3881d015905c6001932282a7000c7ae415180061b8a08fc003219a0b0a08dc00318dd045600185d8811b000c9f3408b9272083a03dc003159d013600180ac8077000c8a3403580060c12010c6b7004100c613681b8805332e467a81751b6900865528021155a2a8a010c18d188500761f6930c800700d408d831b04923e740188751000600a400e88db0f9e) (ReplayFast.packedGroup 6 0x33415c820712e100360b081c3001907463c7800913510036065800d03a2532c43084b1118d0746029852704aa167c19392d32071070e0298699038613c42938fb707f9070e029832502c2032c0e182550b3e111c97f82f10d06466497141c3a3ce070c178816e8387014c36280cb04f61a0c33982dc82c3058406581d108621fcc29380530386058406581ed069a23ba0f6c05302c2032c21887f303a20394473849b1fb6230c50681ed04ca0d140ee450ba3da13c20e8c1d10a160582218c16103da10c21afc49f05fe0d7a290c13d042907b60298f9d03da0584065852d11860cac7c881c30a4214ba296c05302c23e740e880cb11e214b419f8ef3038607b42268f7f272d14b60b08f9d0a7114860b080cb03a223c47ce81ed299614b21a0c0530681074608d81610196074429088ea83a304740e881610a73032c0f6852f896a23ba290d3f302c10746029816101961fcc08e81ed03a2070c4c3852c865317f401441619f3a05820e8c0530a42032c477832924121f743b581d103da032c7d2852d8962239a290c4b503d900c62b7813d0061142e06588f083db014c0f689aa89cf014c295434d9f3a032c25a88e881b7036c29684e681b71484065852f069a223402985210196036c4488f9d10864a9c2588538869b014c29080cb01b622441978f9d1086142c1a693f30ed2222c79990b5230a220a29cc8871f4a05ba296c0530a42032c7ce884301b6224478884b102de221c7d2888f00a614b206dc0530a42036c4cc825704f202b206dc05301b614bc0728f9d10860ce47a9452f80a61484065888f0a5b3e7425a88428a4f19a4278452180a63e743f043d780a60f74027809507ad14561b782d88a0b095c3e645038a2a0e72280c2f900cd13f6029874111c105860298160884f014c21344f780a60a9493c829f04bd0a36480828c89e702b4061821889e313c400d869901c219dca5785ed0bd23c6c82886bd0ade187c41586bd03aa1bbc2798c092286085a279d36f091e03fa278c01b0d32201c36044ed8c461e7c09544e985aa32cc0a844e780a621fc065893089bb014c46a84b7102d135e07480fe89ab042c08044d386e61e7c01a44c5825204b4066448b80a6006c8f3820a8913195414e40539e12014a102c20501f1121e38e880f01dd03e605680f9026d120e0e981e70c0a00a223cc79f06e511de25786d30b110da677493428007000c1b4446780064d32110c0030441011e001804688cb000c5f5446380062712196c00306590486001812088b7000c43d428d80060a32221c00310ad039e00180e68583000c160443d800619d221cc0031865106e001862a8823000c4d740978006025a174c00305d10cd600183348803000c505432180060c821f7c00311390f96001889a805b000c01643e38006168a1efc00321fd017e001805e87b7000c4ca43d9800621aa1eac00312990f1e001898e875b000c4c5439d8006241209cc003027104d6001813482ef000c0bb437f800621321bcc00312f90dd6001876686e7000c67f4371800625d21b6c0030e4d0dae001931286cb000c41f435b80062fda1acc00324950d5e001892a86a7000c8b542138006084a1a8c0030e1d0d2e001895a81cb000c07243498006332a1a3c00328390d0e00185a4842f000c10b433980064c3a199c00325090c760018aaa8637000c8ba430580062802179c00321590836001820c85cf000c59042e5800633ea16ec0030db90b660018dd8858b000c6b542c380061b8215dc0030dbd0ade0018bb08563000c5d9421580060852107c003041d0a960018a428547000c52e42a18006373a14cc00318310a5e0018ac2852b000c51b42938006296a147c0031add09de0018dae84e3000c6d8425f8006339a124c0031ad908e60018b608467000c565422d800633ca112c0031b5908760018d5c8437000c5d0421980062d920f3c0031bcd076e0018dee8383000c6cf414580062ed207cc1db03a5019e0018db280a7000c0f380f900a63d7449c830480a7079c10c8145000603e401d80431152019c5da8d39034e014c4bf94d0828b000c10c81c101f20914449814504e2267210cc00303ce176407c41e781f21e7c0f341f7800635d46328b6483cf000c1a1418380061f240be866d0db905f600187c90e9a1b7a0b0c9ab096e234a0adc0cb096e26e209dc003002617149f34117800608341fb820e819b060c009408b8006458a019d36711e9005626c84e510a5004e001840d002a004c10780f907ba1b44045801f22d630640e98cd1025e3a5c01986ff022d022e001840d0dbe005400983dd1a72000c368809f0dc6085460c81d319a2141474b80330f4a1cb41198c8b02762ed414993bd16c64a0467e949d011642b43f3409f8006374200ac003081a25f400a845f042a1b8c8b28e3900264f5c82f80f9013e0f74001820f0bfa03e4368801f005203349e781d31d2e045e3d2872d13e6322a066c00319b6181466c870b13b90056001840d041e045c10a8013002a033404e904502b648fc000415b8006004c07c897d081a083c08b83410ee2085400a80cd0dc60cd436f80ff00d206b442a8fb51ff21f9c6fd812b80064d7a08bc003081a083c009801503ce033600187710dfd0056001840d0dbe1b244be80150ca6180426c84e910e1005600180f912fa0d042068215002a))))) (q (q (q (ReplayFast.packedGroup 6 0x24fa027c053009d0d1602988368667014c4d8432f80a6264218dc05313690c5602989b2861f014c46b430b80a626ea177c05313810b6e02989b8855b014c4e1429580a6251a149c05311b50a2e02988d484f7014c47041ff80a6238a0d9c05313a105e60d582ad0ade06ac732844281a705e40d980da8013163406988e500120064210412b81d603bc42a8e8081c7038c2da83f900761e6c1b940e3807600d401d80e3041e0fd440e863881c70fd401d80e30c7100ee0ff803b008a01fc168403b825607fc253803a82570fe42da86230f3609ec37d819b025509ee3cd808a83ff0a5413d81ff052a0fcc149827b05161c842b882db033613b2145c8a5052a145c13d8479114e0a2c7b142db8c764b5c1b94295852a09ec13c803b815200ea15cc6f310250a9610c807b018a061a14ac27b00990a4e029827b0df60a4c1f9804f042d0a4e14986fb04f601340c683ec85271bec13d808b04f61e7c74c428188f61a2a13dc3f907ea09ec452851f0df61d4c0a9911f114e0a4c14a86790502417a14ac8a50d7e41b48cc8720852701e41ce828b907603fa142c39d00f109ee1fc804507b60fe40228e57011909e6237806d0e41095e196831a8457014c3ef41f980a6238c25b89d083c7014c02781e483c30f340b0416f86e600d47518936824712a415d40e58d4a3f5a03cc0e500f204740fc407980a6048c0b780e503c211541d380e503c6032c006811d00f2249a0f0c18700a60e9c0f080e4841701cc0b040799e1e014c091816f21020394267842524220584964807903c6032c0fc83a7124e178410587d90f62094c06d84b9111248bc4db927683f3039409190bf02dd039613c805303f20e9c0728053024605bc0f180cb04164fcc493800d096612c403c8889262e3cdc2fa85f3138d07e60f1822b0d5a0cbc072838f03c60cbc091816f0fba1e443759185096617740fc422b81ca048c0b7800d262a09ea111ce3b001907e60b0931700f1048e029840503c6032c0fc81230bc600341d3846100a6078c06581f9080a048c00685e3074e088c03c84b301c907e60298f9d0456095c0fc83a684af078c0658279084a03944aa840904ae249a0fcc1f901ca117413dc4b300f109e602980e5096a16a2115c0531f3a039411583a7086a061a12bc5050b360d62115cf9d01ca07e411180790852061a111c05304160e040298889096203920fcc0e503c60584006849d0d5a0cbc21741e380a622fa0f0c445089601e40e8ce3902c105be0298907019626f2072c053061501e602988bc804b0f3c8348160801b3e740298161004a05bc06d80e500f212842a3800d008e252a006c00d01ca032c0128ac901ca01e40b780db02c2151c2508fad10721f1a0dec71f078d05be0128257001a05840b7832303a209b40de81e1044601e20f0c05309fa078425a88da83c309b4122830f01221d6c39f81e303c2166c09881f88447014c1228323044614044a54223819612d44678449287107460e8816f028a043408d41d1804a05ce05683750456088c00f8029187608020b7c053004a05cc04f402584ae0034177833f0a1605bca2581d104f200920e8c6a5067e4a82012c6a5067e0bbc9b387c103a21bdc0cd875d0a0600920e8c2ef205e142c0e882b507390746177833f050a1f043528fa9205e0a0c0e8820504da04f42db820e82df014c0b7882684f30a142b24265864e3e2c06d83d50f821d7212bc18d04ae1a9453b89ef17b5095e07280790002140435580cb11960a2c0f382570afa06b4056424780a609e2103c10509f9070e21c8197a35a0d8a0a6c2590159041625a810481cb003427e80e5020b014c39d40e5801a12d427e40478e4a1dec7b3400d80a6011c7ce86c502c23b9400694cb1032041424c83df029a032c03c81e701ca0f620a6c0531326109c413827f0a82368a006c053008e3e7436286d1029a00342138259032e13741bc82b90a5649120cbc053267605841ee833308da065c6fb414d808e3e740b086ab038615040a684b10679070e355810503cd065e4c2836f05b5041636282f32551039613f828a808f3e740298fdb0d8a1b44072800d104e122c4c9904d09d213c465992d7037a4184023824701b503967ed80e5020a12dc25888d90a02231a072c6c51032006c072410580a6058419c822901ca0ccc082898505b10416029822901ca0ce440b80cb0a2a2432081c05302b6235a076c05301b60a7c0cb407982de040c19f82ef0d32032c9b3944b08322f6c02d80790dfa129436687471dd21efc42780ed02cd01e6029869926ce2f6c77882ef0a163e740b0858b091a125c03c901129560a941c4923f21524de4110410380a605bc7ce80cb038623241148161064a149c19e844b040e061c235805302de3e7411485270d3211b40828103021a0a5420a41058d320634961410380a60f3c7ce80cb0452149c456924d2526119c13c8587259a040c082895109a9081e34c8f9d05260a8423592c3082a4f1c37e41c382c246143c8876b00a6104a0b7c1611f3a032c2eb8918801b032c006886300a6032c0b08f9d0d32246c114904f0a4e0cf42258187031a4b0c235400d819600344928fdb119a070c0b781ed93d609ea0e1c05302c23f6c19386c503da0e9c223903904ae1e4497f876b062a4c0c09e81c283db032c19c885e8387014c06584b311f6) (ReplayFast.packedGroup 6 0x544104807f048a420c09a407f8f76147c094807f001e0b7203fc7bb0a3e04a401c807f06421afa03fc03900fe07f40a8407f9a2201e2036c101007700ec8238e471f4a01cc484403ba2fe00fc01c803b0f76146c346838b00e60efc06d809100fe0b54264822d00da335a048c48100f23e9406d87e707be132422182c1045a150c703407f81fa3e9400d846f00d60df404a89a7042900ee8bf803902a216ec2e182d524ae30c479c8073077e03dc06d803b099601e4116827300db37040c58e06807719c40c44039807600e40e581cc807302440e38005007200eca2b84c50b8a03342e583f707f20fc444a89ad223201b4168807f1c46048423b86c500f2005c1308d1080db2254248806d1ae210740b0823b04ba10d4151423b894e12945238a4907462812119c4a304f20fea0e6c03b09a5072e15d86c90396054a09dc13700f1024623c803b809e0614273803b0276227c048413b8276515c12b40958212042c3aa40918f3e0aea01dc0950076117c273403b812a02440b084330896112419e85c5007638dc0e04095812205840c8809102c210cc21f844b091611643f783328123024421284e7009e171401d85712662100c1e683d313110246a2b80950122086204ac1cd045a013ca2b8233012a0862119c3ed086e4af4479422d93b20fb4226846c839b11842734191889210fc1f6418f800a069c0274185834e00120bdc69909e2149c9b586c1263204a40c780da82d705ac0658f9d09f9049e093800c82d7046c13d816b085205ec467811d123625541d3818507aa3adc939844d0fb2127425987190f624c220c2c16b085205ec46787d1023a246c13d816b085205ec46789c900f225541d384b10966461448988fd117605820bdc11d02f605840b5842904f6246c8c287910ed6061406d8375153106160bd8161123646143c587b10892061434e816b08521b0482d853d1ea20f520c2c17b02c205ac214827b00f2047448d8449242d05ee0bd811d123605ac214827b00f23c4c17f85ef08564814971417b823a246c0b5842904f61a740bd8fd712aa0e9a0bdc11d123611bc971416b87fa05ec467833f001a061403c816b2056201425286cd0ab60734767416b801a4d9c29a833f281a149c41180f702d6039423984a70fc604642b3912082d7439490e86a91d8a05ac7618246830b09ec006811d123605ec4678181024e0e9c21b93970f0e1e443be871b030a17749ee825525b643cc20780cf00c623f41c6808f08ba47dca23835c830b047448d817b119e09ec00683fd0302049c1d38437272e1e443b5833f205642ac13241278be2049c3d641818d4a29dc5ed8ee50212129407290da82f705ec08e891a82f709ec12a83fd001a05ec4908527096212cc489838111f905ee13d832b1f22113403c817b074e4f742f184091092186c1a7853d05e23b3c215867925c505ee13d832b1f2201e434c800d248e4b8a09cc17b032204e414741658d7e3a3ca044137826e19cc00d866f05d220a209bc15105aa1714a2b81512146054416a820506e6061436140a784da04f4182403783722b0406d402982ca0b7c08f401f893e126c48640058302007c002802902b6139c02894568053060402781a3045a139a00fc0a7003e013400280290301007e0028181003e029c014c62f0c5a056a00fc0a7000a08cc0ad81810c52074c00f807b006e04dc16c81e7043200a42d3886e846706040d4804e803f06040cd804e800b08ec0c0804f003e029c026816d033600120f1c23303c60ada11dc18128ae00ec2734005800a019a11cc80d01960cea00fc01f014d078e05f80b70471029e2738180803f007c0c0862f0549007e0c083f9003e029c317862d1945029e2e88969112e13bc053401f8ffe0e541c883b12226007a0efc3c902c1070616d80cb1205060612580ac813f1f2436d407d88ba0582028c45d0802058201bc1e700f60604100401f80f6061c05f8144800b08b400f81e700f608040c380bf018a0ea4028811b028a0864086807d013e278c39b87390e1a1d7c0028f650532074c4bc8202803f08b4317862903ce01ec10081d300520144292803704da06d409b886f04621e5c3ce801f0e6a1c348d48005059e0a640e082b3106104de1cf84010076391a01bc1d309f2149403d8603009e077c1d583a103c604dc01b8c871d7a0be416983190529078e0f28231003d077e027886f04621e6400f872b03d2078c0ef8136845b08043138029047a051408d810d0476027a09cc13905c9087602781fa832306440bf825e82f709dc10e817b04590b16124828f07460b120adc3cd02b507d68a681f489d3129443444d583fa100a18dc39102c10c564ec8315089a0c6a267c05b0231126634c86c10a9e1af2245c43f08db23e4065831a85df104c71e84068443242c06582ee82b708840b0405380a6056a233c0530edd115602984988327014c0c9444780a6167214fc053053d0bd602982f484b7014c12d443580a61bc21fec05307f910c602991f2885f014c4c9442b80a61a0a214c05310ed108602986d686c3014c1b0441580a61d62209c05311a1101e029933a8613014c184422980a608a21f6c053102d0f6e02989fa87b3014c4a543d580a6167a1e3c05308550e9e02985a08677014c19d438f80a6101a1bac0530f550dbe029899686b3014c4c2434d80a6)) (q (ReplayFast.packedGroup 6 0x6ea018c031002d0ade2e4801685670c0c03342af8a360902156c0d3092d0a96293801683db09b400b418d819e08aa0b9c31b02c1014e0e9847e802f105400b8f9d00a601e434c81ed054a11540c6811b000203dc191833f092e0f8c1a886c102e6143ca1042a5802e014c03c8f9d067a479c151c4b502d507b624c940080a7005c0378f9d067a1aac02988cb03da077425a816b1f4a12c41b0429f8636107214dc19d28ed0026096800882df00e40b7409f84ba027a0c1c4c50305005600a907a82fb13140be41f18b9e07c2001c03900050a6601c8306852b12cc432428f807210f213ec039128109ee01c899a84ef09741ff421d834e087213ac039066909ce12e82ba84df00e42e84265807225c212fc03907c9097601c840c84af00e416a4075873e01d2129c39f08d509161cf838284830e7c1c4423f873e0e12116c39f0af905861e5816084570f140b04221889e0582108c45702c107e61de816083af0efc0b041d386ee05820dec3b902c106ee1da816083670ecc0b041b18ae205820cdc56d02c106062af816082ab155c0b041458ac6058209fc56b02c1040e1dd816081db0f040b040e587860582035c06b02c101c6038816081a70e540b040cf87260582065c01b09e902c619780cb1189024e1888344811f00e415e407389ae008a006c0e50019004e7ce801280bf15040f34013896e004c02f80cb038201cc352800d248e024a039c265019612dc3a88fa5012501be0068181206d017e00980cb080a3e74057805f00de01cc191808f1dee12dc0fc85e50dd60a6c3ec84dd0efe51040b080b102d642d41c084bb055902c60658707012712f4156408f815e0512039c07300de02bc7ce84b7088e2eda039cf9d00de032c0fc8093011e179425b807281273e7403780cb080a07e42f284b7015e3bbc22380b50dd61f643bf944127d20582047c40500de04240478e61099e12348cb91130426066c10a408f880a04247ce806f019607e42f284b700263bdc02f80af011e18042c884470dd60a6c3ea87d909ba3dcc3bf92332882058447b82ad05da124c3f484bb02d5023e35382ec80e7111c6fa406f80263f6c132405f802610142688f9d0196017c21385e304b2101420980af03f209bc3d786190b361c5c067808f103617f425b84470ea2189484481bb0a42091a02fcf9d080a004c06584270bc640dc194403b8ae60582009cf9d096e08b401d80cb00de06cc19b805f0fb21d14009840b01b5004e01d822d019601bc0d9833700be1f643bf801304ea279c26e816108ba01cc2b883cd0796038c724826d036d01be00980cb04be0ce4132405f8bca2b12009c01303ad014e7ce84268077004c065805f02c200ec1858e4100260b3401dc05f02c201bc0698053045a4af406d81570722115c065822b03f21a5419b825101da137401d809300f215b41e580b1236a45dc59440eda62e040c2ee86ec80771aac95e80cb045607e425b8e6909ba03b401c82d50076155c3fb84731fae366c0a8403b9d0600ec85d40ed8126036c17d86ab04a20cdc0ab80cb02d60f1c2bc90c507ae1f5c07082ad0f0a1d3c23780f105ae1ecc93c827d204a2ca4677865103f60b1a069c06f00be058406580d308ae0e4498a8e3b0f5a4af425180db24f208b40ab84dd2796024c17340d380a601be02f846102c1017e009805f00de034c00b84590441034e1cf800c80df017c1cf80cb001a07e202fcf9d00a61b941a0826500261b9400b80cb045610bc1cf813700f203b410880130dca005c01c82d5019608ac2178337096e137423380931be601bc2ac82f316d2054402f93b906b237c2037c155019608ac01c826d085e01bc1368f0701c204f40de406f823221cc255800700de04fc94980d282ab00e416a84170696046201ec42d24a5004e7ce803d001a06c4081801300f212dc0e98331047e055406d423f848a1d0c3c28a9c8207032c05580af1c7a040a0d8c0cb04bd00f60e980cb03f2004c03c831f01b600f40aac60300e6000201ec1d3019607e40098079066e2c640b04013896e074c30180cb04ae07e475b85e1066e1f6438c87450f62004c1a68963053e0abc11f80ab0376091c2058103007a0bbc71e825302c100f630180cb09ba0c544ac8ffb0c3618648b3816102d614f42cd8063207e01b4107401384ae004c06584dd0ea2466425c88008027095c0e980cb03f20cdc75b87d90e321d143d8825d0bc2180c20382590c32166c009803d0ea2001409e403d807a069c03181551fc6084a0aac069019608ac0dd8241015609ca009c1d30196095c0fc8eb7066e1f6438c87450f62097430184070bc2096430c859b1ea214f411581b109ce004c10a81bb048208fc0558155036a01bc034827386821d52009c1e900260996261816a8363083c0dd823f02aa06c212ec5730196097412fc4c109b9097612c80cb03f212dc3018c170382104c05785df0626206c067859b0376023c10a813d0ea1095e00686992122096430180cb048e13da122c157061a43742ee9317038108f601c89f6847700e41bc42398c060002116c0cb085d074e0658f9d085d07365b4934b176d04d601c87c90269072e01c805e826b174c161412188c6074a048c6150c0e359203fc239002d01b601d80ff00fe091403690471f4a147c4848279025200e4048836900bd024601c803b0f76) (q (ReplayFast.packedGroup 6 0xb402f81590a66005c007807904b237a438e81d30455024612e800b005a017c0ac801b0122000c11e8dfb0269024600d851d045d017e016800f00f2005c005825d00a609dc7ef83d1018a017c38e85fb0691017e13e8c0b03a500b6005805f005a014c0d48277019a0f441e981c8805b005c005825d005a14a4455402d802610ac02f814b002e09640a8835b00720504005825d04661044007801b013e1f2404890bd01e6035c69b8f8305ea17ec016415180be00e40a58141001e005c005801b02a2112c0c0809f0122255a0a8c01704b2002c124414b84ba005c12c800b042e251401c809b04ba0d0c287805f00360604117409184ba271c3c9901a80bf003c12e8039048e0dc4941805f0136072202fc00b04ba09f4746821680a700e40d2402d9b7602446de8d5e801f003c005825d003609cc0a886c9221219bc3dc81d9104a087a007c00b04ba00e400d848104e605443648e99221219bc3dc809d104a090410f400b802600e400782bd0ca210ac01680db00be002c0f7805280bf017c09b830100f104ee12382168017002c09d8013005a036c21580790602005c13382bd0ca2003c212825d00724a943e287b11f9e17740be84510442052c11681d482fb09cc36384a5057a003c12e8039043611ec81681e9015904ee00582bd001e19c4655817c8017002c0098c090855017e22f807d08a604dc09d80790d620ebc3e38839038100b602f825d007200b413682170136003c0bec27509d209ca016c01300be10ac15e800f0016097401c827504e61294604802d03b240b404d8868805b00b413986c7094a0af4007801b0442086c0e9867b046e072a016c2bd0cde002c3fe802c8297097412981d92139017e01c800f03de0a3c009842b0016017c880836c80bf0af428e847b00bd035603e8246801f09740a880cd001e4a54029ce8d051d003e066851d001e006c11880cd00161ff428e802d9eee05f2007c25d02a2004c12e80d508de00b4066800b0072006c28e866b249e19c4215805301360fd40a5847f01de01a412e801b04e605f40078ee9090e0b64298805c80a7097413a846529aa07641b6402d819a00b40e980531e6a0afc28e866b02fa08de10580cf819e06040ef42318e3a08be3e4827280bf09cc00d86c90d8e0c5c344402d819a0974139815102461b1c28e838702fa1a247bb924e8017097400d82bd00be09cc0168e6f0d92002c029822f019a255c18b924e845f0af413986c90afe0f7c02f807d0442191c12e801b04361a741b2821f819e31ca10dc23b04ba048c13a80390d121c74287831d194e393c0eac1e905b1017e15e8f9d04ba006c13984a50d9200b4940821f08fe017c09b89570435017e00b8253072e1ee40ea805f00f1087e13982bd1cde002c94086c90036146c4598240843b004c187850703fd04ee2a285470276005a10dc6470ef2033206ad12d222e0852038c07101a9071e94887bd00d605820d2c1e903f603320b1c459002d04fe427829e81ab01ac01140c98c06091a063c03b0d7d031625482c28183082c07f40bf8a322602013c017004e031c12384e701aa07a405f80c503460ac43038b9b04622e4a05fc017004e031c27381e901aa091c05f80c1019204fc303860b046e350a09fcad90c222b52064c1a302c62adc1178ab0818f005c12c8027018e02fc0608abf0c0e2af40e382371569031e00b8259043503160138017018a183c303860b174e03545de40c5804e005c5df86170c222eac06a8bc28183009c06080c5018e364400b824709ce068406a81e901921844683822f1a890326684822f1a91031e21880c11b2103160608027084a005c303860b018a071c06380d50192069423e40d589ce080a064c1c70191031e0e38247018e032611b8d18818f071c8d9847c818b0314123815923662162062c0c502b2069442c40c589ce06840d681e91a0a08bc6a14027802e112c2228027043a031406080bb018e181c30580c916e210c45a740c98192091c5a68a1f0a1a16c442e40c982da03545a680ed027e06ac5a4820d01922c3a06ac4e7034207ac0d68b25045e2ce2063c0bb0182005c5a8824709ce06840d68b2716e618441178b7703d62cf2062c425002e004c013821d088a031457780c71756091c27381a702da06b45c58bbf0c2213fc5e187c303d61ed2062c0170c0e2f1400b860b0c1e10942258027043a11140628247175903160b680c5174e03b40d5813f174608345c380c9853232f2062c01709ce06840f581ad0f6a08c45c84027802e109406280bf0192035412384e70c0e182c5768aeb03d6068c013823115bd087600b82e30c0e182c10f80bb0baa2a0c540824709ce07ac0d1821d045e29e210fc0170c16181c10f8a8d15262a4412384e703d6068c10e823115110b8e54280bb1529087653d80bb1515061622481c0811b033c0b040838106515c1fb8939009e061404640839272132416f8017000a013c10e89891292082c0c3808d010611242198623083e070216fc60309cd0b76225818685b70fcc05142d985c618d400b429380260a4a0abc15707b10b5600987c28517004c14542d3802610aa167c63d002d06c60d8801682b3056431b8016859b10ec220819b8336005a163c31b04223d0a14fc3cf053d0b0602b8074824f117c00b406f824e01ba15ec25d02a10aee3e9849700ea) (ReplayFast.packedGroup 6 0x90479c812b00d21d5c03984eb00e207ec042856f2686016c04b408585ba005a039c0130a3e1edc0654027803a01b400982d30a3e019c09485bd004e209435e4027802a05aa00ec51f0096004c0338e8d04f204a4013820903fa01cc120848526b2082c322847101fe021400e407380da009c2de85c90a3e004c74680590cce3ddc06540599f3a004c033851f20ee152c83d80590001009e03680130a3e019c00580271db61a1c83b854b01fe0166036804b04f204a424b885b00b1009e009806d00163a34025851f0252009c12081d90cce419403880cb03f6215407f81ab220213ec0ac402780263a34036800b0096019c13c81d3041600ec242935919c205cc322810101fe03cc65580d70f2a009c9a1815908e2084c82b91971fca394a013c013199217ec05a802703c501c600583ff07a2032a036c06d02d2004c746851f0096028c06087bb00e21b0c03c407180263a3428f804b014603043dd839c80db004c746851f0096028c105806d00f200ec38086c280db004c746851f0096028c105806702d60b4c32b806d05fe1c04138406d8026081c033c00300d9018e28f804b00263a3410580a3048201a40d382790252044c0fa80fd021e03ac4db88550266213c1e9821300be12bc2e483f30ab601fc1bd40138026411c71f801304f245fc09e806701b5007e35f81b3092d004e039801301ee046a009c129009601cc07d806b01da075c0e98f9d0a3e04f413c801f041207ec42a81590576004c07e80951041004e025827905761a3c06d8063026201e4009863d002e099c2a1812f0832034a00fc07301f603b40eb851f009604f413c8129003e053c1ff906307a20f4c03880dd050e0aec27a85310c65007e094804b00e603ec03581bb03ae074c7ce80630a3e04f413c81310576007c07e8825012a16f41e88e99095d007e34780db002e099c03c80130a8604bc0c986a70d4247dc0c18247020e0f741708283027e17f400f412f83321cf435a40fb8a3e012c1208f630ca204f47ce807301b6147c0258241233201e42a384a104f201d43e9868f0d5e1f1c799918502a901ce03980fb0096147c078824103a1034e181812e80e7000409e804b029e147c09480731c7e090403e8e9903f6034c31e837f02bd034e025851f01a618e20afc4ad027a012c0a7851f04f204a42c782b90eee499c36780dd1ec61924120807d055a215474c4073827a012c0a7827900e6057c31c817d04261e54080810b23360d4a0bec1ef220e11c20afc04b0a3e034a039c13d0096053c28f812903ca01cc9b18553108e057c31980d381a601f20afc51f04f204a48678ed502be13d2039c13d0096053c0fd851f0c52189c1ff83d300e6034e71f824080e704a40b080d300e5057e408864b06820d4a033c29b0402079c0bf806682ab0acc149415181020b4205ecbaf017a2b1a0a5c355002d007e00b80e11aee01fc18d8f6b125227f2009c013003d05160098d60826b004c17a412f8026096a092c0130841048e0098124823f004c66240e180260dba06cc0130fd902660098098819b004c18740c580262432061c01303fd0246009891c811b04bc0968352805b09b40a082168037144c20d400f843201ec0618d9280171364001800f20f61a6c016855d26f6002c00b84970a660d22007c00b002e006c0908013001e100c001800b002e024404e842b003600b426c8509018a004c215829d019a0a9a00dc01309ca00b400d84e30fd606040058017000610ac0b580790cae112c707400f802600b4005801709ca138c001801b001e06043f5808d085605ac03c86570896137c6df408d801e14a4016800b002e06a4455400f802600b4005801709c61364001800f085605ac06c8159034e0624046844b00f2150432b8e0481b3004c00580170856000c0b585310d7601e432b81871c2e184470d400f8026002c00b8003005a024421580c5054e003c02480cd80360364079812b00d206d2062c4e502be1222048c17102d500b60058017005a024429481208123002c4558016805b002c123401580f2195c0ed400b88be325c005809f02a9002e99980e109ca1364001800b0122142400a802d09ca13640018366802b1364999800b0a12024406283fb07a6020c26c850901c2000c13680db002a11bc14e907b0d364fc421c401580821394271801b01b238845ff802307360052062c4e509b2000c345800b1306047a048c00b2666038427284d90006332404880c50d16260c14e40c588be325c0e9809f80be061a048ccc9192e117c07080030122074c02f8c1c8123332407084e509b200b634582a6801718cc99984031992085407084e50006002c007c4e509b23024140829c80173fa42ff400384ba002c001812304ed000e005800f0006097402993328007002c12e801b005a000c13281350d923a64884851f00a60c12016c00f08be0384005825d003600b4048827d04ee3f7c28d81d907a21a7c4e382af0096017c5ef4091805a003c22f813704be0384005825d00a601e40488159013e17ac02f821d05fe089204fc25d0016014c048815900720274016800f04be006c4e382af216e1802048c01b0a1e08ba02fc433030900b6007801b005a0514117402d801e002c01c802d00a60fba016c00f001644a2007c00b04ba00b402f8159057a003c04880cd04763b9a007c25d0016)))) (q (q (ReplayFast.packedGroup 6 0x1c443c864d041e4d64126828480a7000401a809b07ee027401881ed08b601a401182d300a607bc0ce81ed0cc5014e0528bd4806300d40f6813d022e00041fb845b013a026c029803100d2008c04a847510d100c60008035013a0fdc0f6845b0136010c422813d000606e401885db01d2008c031813d00ee13ac931807480a700d40f6800107ee116c025809d013607b402993c1016a016c487405383ea01a489a4003806a000c09e800100a6023a021c035000d00ce3018042802f00cc00b40898c0643e2043c60307490216301846880ff0b1c00b407d82f6005a03dc137002d01de053801680eb0a3400b407381c6005a038c179002d01b630189d880cf088c00b40658c0610c2031ca09002d0166301827a80af180c137405584ae005a028c60327e9013685280168097114c00b40458c62005a016c627002d00a63118016804f17c400b40218ade005a00dc633002d003e31680168003011403e80350002173401680db00ca006c229802709b23a440078149005201ea007c215001e0082022c027006a00042e684db008a05049cd8214808b00d400b80010b9a136c26c80db0276144c28e81e70a8a150c11080790d761a642fb8482804f00d400380010b9a53047c08027042a41e44344027804e00d4000814101b6052428e8513008a01f4025826b058204e2025c5ab0509011601a80010282091c00080350282036c00b8267028e0b4c2e68513000e53047c08045023209ac07b81bd06b649640cf4045802e099c7d34027800200d400385cd1f020442000c11b009600040a68016800300d4003828f02d6012c00b8259004e3e74212824702da0414026800100a2166c1f485bd0442011403c84a10a82131c5e98090808b091c0268f7706ae011421883da808b1b047688825084604340464001806a001c7c0902d0096091c0b6828f002e009c7ce804d00a200044a980f7008a006429b8f7706ae120a028c035000e0f7403f82530bfa37f465e8cdc809b069c000404b9f3a00d4003845300fa172481694c1051e05ac082804b065a084c094826d0c5218c406d9363009a01e44238825091e0142025c04b04da07dc279800f00f5012e06d804b0c62079402680791f6a49e421c404d8c62151c1818dc28097098c0564027804e0434046884b1026105c872910706a613449da8290804f00d47ce80270a7a012c026807d20a201e42a380db04da07da026c253009a091c0fb404d84160002025c53d0442114c00b854120a201e2013c02708a6013402581e6809b009c2298f9d0001012e21881f6804f3e7401a8007004e01f42e4902d03ce18c4781826b02f601141134027802e094c12c804b1b12009c1058246809703940004045835606b410b4043a19e15d201ac03509ce18bc02180830099010e0c7803580960154021837300aa010c022803480ab03e41fb89368097012c02281510069011602283f711ca09aa022c20502520114025c37307ee054a022c205112a245c0b78045017e163428c8621032a02a2022c917006900ce2e48032807f002c26a4037815a079c30b81868067100c00582168053015403a401599ae340c0ba8e06802318ec0a540078022001c0eb8234802703c423d82d302ca0a72008c01101b60054009826d000e00a200ac007002a0844014c1d700010056005800703ae07e41f984690c5e00da008c00b000e075c0fc8362800f3e7400580150022001c02c8241002614440148000800f002c00383ad008a00547ce8001083600a6136836301b5001e0228007002200547ce800b074a4bf412284d90a4600b40314011802a004402480fe802300547ce800b00b2004c00883a51a36028c033862904da0e6426c84e10a3602cc439802900c1004602c8013002a046c7ce800b07ea085409683dd08de00cc008809510d201dc000862904da18c406d802700ca012a008c01110d217fc256810b0df203840e6403388de021c0848868802b00fc0058f9d023603dc00c851b014601643818215055e004c02b801504a5006615382c905a5005607b8771007e091c03481a1012a11bc79c895310d200543228681003200cc2ad4057801600fc02c801304da18c406d807500ae10e2031c06301b5019e05184d91b8a0164005801304da036c03a806382ce0082009c00b075a004a02cc51705b5012e5438aa715b62b74017811e804f2dd45e080b715ad005628d82af014619fc0014013842e083c0229130801f021c83f400b802601b4005800f002a009c7ce80630201009e74683e707ea0fcc28f804b00ce09e401381d908f600ec40140278252419407f801d034e156c32286810425007604a84ae802b004c746800f00da002c1fa83f30a3e012c13c8129003a09b403e856f042609040c48f39037e21a44db80f700290076009800f1f3a1b0c6728000801f004c033816b05a601e432b81db001e004c03380590d0d003e009806700da002c1f383f507e6147c0258e8d04f204a4136807d042609040138071042605ac16980790cae01cc034801d095e41dc0074073812a12bc43c907729aa04cc05c407180da002c1fa8f9d00c6259a013c55b095e022400e80ef00462574880401d80d2259c00ac10904d5002e009801d00ce002c0b5801505a5002e00e80131d1a002c105803b018e12540b0400b80263a3403680270016007428f804b0252) (ReplayFast.packedGroup 6 0x4404980e92956213c03080d88027000c003805b00b20c6c10581df000a003406780370a7a009c000802100f24e5c3c587b1003617743c087890f0a127c022859b00260bfc16984192956015c10a812d109e4c1401140138d6a296497a400580b6016418d8003000e082c0ef853d004e0004010800d00f24e5c3c587b1003617743c0849f008a166c002801180960b4a002c13d2956015c10b40038072005c0b540018002000c002800d00b6010c0238327289e0a843b0833f1e3200bc048400581b60144002836b05a50016028800300021a740218047004e0c9c384833f012200bc02087d902d61ec433980308007000402183d90656000c06d824f02ae0bdc3b0874b1e320b5c7a58091097e048c02f816a8007046c00083d90086011c013800d00b6001403480f70022000c0d38c1d00320b4c33982948007009c6af8a4900060bc488e80d105a500460d68d82800b0004006805b0086011c07f8005002249040628c7905a60bc411240118092002c016801300a5003601d820b01fe0014006816103c212542488029003d003602c80070636077a000c043000200441ec4001804a0054193802b14ee37cc02c8001297e0032015c079004e00aa012c079004a00cc1ec40258086004601280108067009c19f802b95fa0242012c0791ece1d843b287850ec61d243a586d1004a0c9401e80db05f21a4c07a8035041603fc06d869305f200d410582cb0072037c25c80c51f4a03ac169828904fe0aac14b82a90cb200aa012c03300ba0094195804d00f100960b5805d0066009402a8f11007e3e941694025a99612c4012405fa3ce0b4a019c03300bb3e740214033809e05ac7ed801500aa485c03c84b126ba0092018ce8f0a7a00c2007c033001d00060008089001d016e0008087001d016600780010109015e00080a080ab00044fe4053800208fa028c0c9001d013e00080b0809b3e44007404b86be003a023c06d001d0116263800e808700041f6404187c2003a01fc0011ea500f6417800e806f014400740359ec2003a018cf51001d00be787800e805b0004814402980021eea013c269001d009600089f480431134007401d8a8a003a00dc61b001d005e000800f00ae05c200ac00f000211142268f9d07d9003e00a8017019a000400a828b001e030c01e877f0fb2050a00bc00102c6005409240038002515c0014015802e01e40008f9d002a0fb403d8294802f3e7400a800f012248243ee876b002a003c7ce94bd0121005600a807900f60a8a00ac001002a0c0c06d82ff03ba12d40b5803900aa07b409e8217041e0204050804124da3d4a00acf130002003c25989fc801f003c05682550011003e00780150012046c19383e2802b3e7405580af00ce0702007c00f03da00e4151400f800212cc08d8f9d001e06440a2807f004e019c2549354801f036c007807900124e5c3c8876b064e3e2a008c4bf02d5003e0008f9d054a01f4828838f04520b34022818680133e7400081248007000401c80e7039e07c45bf4001800200740048003002e00440f6803f001e036c00d8197000200740048003002e00fc00780150cc202ec55c401b8012000c15b801d0002005c01f8215220e0046004800300020adc007801a8007003c00080030042032400840218002132411c816d0006082c225801d0012003c00083dd002220b45b78e07007e07ac29f8cd705aa3502001c0010042000c0008021001e381c00e8b6f00120f7401f80c919ae05b401784ff03e60b543988d410e261e8404c4021801e000401b844b0042082c064401d8002003c00e8009004a0adc167402584b202b400ec0010992002400e81ed01b6080c0fd800f0002070c00d401d80020b74064820b0471002600e82df024e01cc027800f0002056c0d3820b004a100c04580290012027a012c083003b003c000801d00e600940f0820b00d6036c0c6816702710096125801d000201cc00782c4803b0004007801d04c2118c6c7401d838a003c00081210002007402c820d110a05da00ec00f00020d52007c01d001e00860008239030e112c0e8401d803a06b40a6800e803b003c06d826700ca02b2007c12700020074007802d006a04540f680db004201e40aa8031089210dc01282b3019900860cd8031003a049c01a800f022a07b406d802d00be01347648346803b010c010801c8087010c00ec01d01b5010e03c81270a7a06c425080310892017c149804707b230f40378090806b000488f81a9009e00fa018c001030d000e12c8d828003000c06d8001003b09440564001800200d40fd800301b6027400e80310582010c02284388087000c06440318006035200ec001006a07ec00180db019201141b140038006047426680038236000c00e80f70471000e001816b008611fc25a84bb0189007600e8031000200d40f6804b00060274021805b037206bc93e802100a60edc3428f3480b700d400081ef028202741fb81ed08b6026c00e80310006010c93e805b0042200c0db8001006a0fdc22d809b01fe010c79a80ef0cce057474a917106120d4a02dd27d05a6016c0298f3501de152c15a8e9500ba0bac09a80bd1ad1014e169816b00f2195c029405b85a605ac03c865708fe014e34381da803b000401a803107ee07b422d800307d6027404d804300d2008c23a805301ee007423f91010ab6)) (q (ReplayFast.packedGroup 2 0x9c00680f7000e00441218a6d092e003c0288d7c801f003c08140118d3a12cc0274007800e31e401f400d800a036c17e82d3000203fc078803e800b00040028021030d001600080210006009c02c805b000e0c6c105800d03be01e429e849f272e1e243c587850f621c9400d85dd0f0200140d180ff0026) (q (ReplayFast.packedGroup 1 0x5fc00e853d060601e417e82d300020084001800700061b0424984950d3a071c115800b1911003608d800501b60c0c03c82fd05a60bdc00080210006) (ReplayFast.packedGroup 0 0x247ce8001000a009c0288d688003001406d800d0316)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31477 : (runProg 6 (evenMask 217) (s31477,get4 s31477 0) p31477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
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
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h46 h64 h72 h76 h78 h79 h87 h92 h93 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u79 (R u76 Z545 76) 79) 107)
  have good : Claims4 f s31477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4168 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1136,Z5844,Z1136,Z1136⟩,⟨(R Z1994 u110 110),(R Z7239 u30 30),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2839 u87 87),Z7833,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z226 65),(R Z5078 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1278,Z6726,Z1278,Z1278⟩,⟨(R (R Z2204 u108 108) u110 110),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,Z2992⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R Z5172 u78 78),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨Z1428,(R Z6920 u16 16),Z1428,Z1428⟩,⟨(R u49 Z2527 49),(R (R Z7551 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3324⟩,⟨⟨Z999,Z5620,Z999,Z999⟩,⟨Z1775,(R Z7055 u16 16),Z1775,Z1775⟩,⟨Z2681,Z7675,Z2681,Z2681⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4350,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1153 23),Z6058,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2047 u111 111),Z7288,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2869⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5097 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1321,Z6781,Z1321,Z1321⟩,⟨(R u43 Z2250 43),(R Z7425 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5188 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z6950 u30 30),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨Z2574,(R Z7578 u92 92),Z2574,Z2574⟩,Z3418⟩,⟨⟨Z1021,Z5700,Z1021,Z1021⟩,⟨Z1847,(R Z7109 u30 30),Z1847,Z1847⟩,⟨Z2748,(R (R Z7711 u64 64) u128 128),Z2748,Z2748⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4556,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1172 23),(R Z6454 u92 92),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2063,(R Z7320 u16 16),Z2063,Z2063⟩,(R u49 Z2902 49)⟩,⟨⟨(R u8 Z363 8),(R Z5128 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1354 u92 92),(R (R Z6828 u64 64) u128 128),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z7451 u92 92),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨Z922,Z5378,Z922,Z922⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z6970 u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2645,(R (R Z7622 u64 64) u128 128),Z2645,Z2645⟩,Z3536⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5773,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1879,(R (R Z7166 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2772,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2772,Z2772⟩,Z3860⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4656,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u8 Z1217 8),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2092,(R (R Z7358 u16 16) u92 92),Z2092,Z2092⟩,Z2970⟩,⟨⟨Z478,(R Z5155 u78 78),Z478,Z478⟩,⟨Z1399,Z6888,Z1399,Z1399⟩,⟨(R u113 Z2510 113),Z7489,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3209 u110 110)⟩,⟨⟨Z972,Z5468,Z972,Z972⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z7003 u30 30),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2665,(R Z7647 u92 92),Z2665,Z2665⟩,Z3614⟩,⟨⟨(R Z1116 u30 30),Z5792,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1956,Z7200,Z1956,Z1956⟩,⟨(R u23 Z2796 23),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩,(R Z4128 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4176 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,Z5854,Z1140,Z1140⟩,⟨(R (R Z2017 u37 37) u47 47),(R (R Z7247 u64 64) u128 128),(R (R Z2017 u37 37) u47 47),(R (R Z2017 u37 37) u47 47)⟩,⟨Z2844,Z7837,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z237 65),(R Z5083 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1301 u93 93),Z6734,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2214 43),Z7405,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2996⟩,⟨⟨(R u79 Z752 79),(R Z5176 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u29 Z1477 29),(R Z6928 u16 16),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2531 49),Z7561,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3351⟩,⟨⟨Z1003,Z5643,Z1003,Z1003⟩,⟨Z1781,(R Z7073 u30 30),Z1781,Z1781⟩,⟨(R u113 Z2712 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4430,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1157 23),Z6094,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2051,(R Z7294 u16 16),Z2051,Z2051⟩,Z2876⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z5101 u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1328 u30 30),Z6793,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2325 109),(R (R Z7433 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3047⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1576 29),(R (R Z6958 u64 64) u128 128),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2602 113),Z7586,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3488⟩,⟨⟨Z1028,Z5754,Z1028,Z1028⟩,⟨Z1856,Z7114,Z1856,Z1856⟩,⟨Z2755,(R (R Z7731 u64 64) u128 128),Z2755,Z2755⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1203 23),Z6470,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u8 Z2067 8),(R Z7324 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u8 Z372 8),(R Z5133 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1359 u92 92),(R Z6849 u30 30),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),(R Z7456 u30 30),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128)⟩,(R u109 Z3139 109)⟩,⟨⟨Z928,Z5403,Z928,Z928⟩,⟨(R (R Z1647 u30 30) u64 64),Z6975,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2649,Z7627,Z2649,Z2649⟩,Z3564⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z5777,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z1887 u108 108),(R (R Z7172 u64 64) u128 128),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2776,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2776,Z2776⟩,Z3864⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4696,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u8 Z1221 8),Z6646,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2099 u72 72),(R (R Z7365 u16 16) u30 30),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2976⟩,⟨⟨(R u76 Z488 76),(R Z5160 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1409 u75 75) u92 92),Z6895,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u113 Z2514 113),Z7507,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z986,Z5501,Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7015 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2669,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2669,Z2669⟩,Z3618⟩,⟨⟨Z1124,Z5807,Z1124,Z1124⟩,⟨Z1972,(R Z7217 u92 92),Z1972,Z1972⟩,⟨Z2815,(R Z7791 u30 30),Z2815,Z2815⟩,(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4184 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1144,Z5864,Z1144,Z1144⟩,⟨Z2025,(R Z7255 u92 92),Z2025,Z2025⟩,⟨Z2852,Z7843,Z2852,Z2852⟩⟩,⟨⟨(R u8 Z261 8),(R Z5087 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1306 u93 93),Z6743,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2232 107),Z7412,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R Z5180 u78 78),(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,⟨(R (R (R u29 (R Z1491 u13 13) 29) u30 30) u61 61),Z6935,(R (R (R u29 (R Z1491 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1491 u13 13) 29) u30 30) u61 61)⟩,⟨(R u113 Z2551 113),(R Z7569 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3375⟩,⟨⟨Z1007,Z5664,Z1007,Z1007⟩,⟨(R u107 Z1815 107),Z7090,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2719 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4458,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1161 23),Z6206,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2055,(R (R Z7298 u16 16) u30 30),Z2055,Z2055⟩,Z2885⟩,⟨⟨(R u79 Z341 79),(R Z5119 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1340,Z6803,Z1340,Z1340⟩,⟨(R u46 (R u45 Z2330 45) 46),Z7440,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,(R Z3074 u64 64)⟩,⟨⟨Z883,Z5353,Z883,Z883⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z6962 u30 30),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u113 Z2612 113),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3495⟩,⟨⟨(R Z1037 u92 92),Z5761,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1864,(R Z7139 u30 30),Z1864,Z1864⟩,⟨Z2760,(R (R Z7739 u30 30) u92 92),Z2760,Z2760⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4578,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 (R u8 Z1207 8) 23),Z6506,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2077,(R Z7330 u16 16),Z2077,Z2077⟩,Z2946⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5137 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1365,(R (R Z6862 u64 64) u128 128),Z1365,Z1365⟩,⟨(R u49 Z2490 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3158⟩,⟨⟨Z933,Z5410,Z933,Z933⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6979,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2653,(R (R Z7632 u64 64) u128 128),Z2653,Z2653⟩,Z3579⟩,⟨⟨Z1099,Z5782,Z1099,Z1099⟩,⟨(R u109 Z1924 109),(R (R Z7178 u16 16) u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2780,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2780,Z2780⟩,Z3880⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4704,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1245,Z6694,Z1245,Z1245⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2984⟩,⟨⟨(R u76 Z501 76),(R Z5164 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1414,(R (R Z6900 u64 64) u128 128),Z1414,Z1414⟩,⟨(R u113 Z2518 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3250⟩,⟨⟨Z991,Z5595,Z991,Z991⟩,⟨Z1754,Z7027,Z1754,Z1754⟩,⟨Z2673,(R Z7656 u30 30),Z2673,Z2673⟩,Z3635⟩,⟨⟨Z1128,Z5818,Z1128,Z1128⟩,⟨Z1979,(R (R Z7226 u64 64) u128 128),Z1979,Z1979⟩,⟨Z2821,(R (R Z7802 u64 64) u128 128),Z2821,Z2821⟩,(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4276,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1149 23),Z5868,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2041,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2041,Z2041⟩,⟨(R Z2864 u64 64),(R (R Z7850 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z272,(R Z5093 u78 78),Z272,Z272⟩,⟨Z1311,(R Z6766 u16 16),Z1311,Z1311⟩,⟨(R u43 Z2243 43),Z7421,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(R Z5184 u78 78),(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,⟨Z1563,Z6944,Z1563,Z1563⟩,⟨(R u113 Z2555 113),Z7573,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3395⟩,⟨⟨Z1015,Z5682,Z1015,Z1015⟩,⟨(R u107 Z1828 107),Z7102,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2731,(R Z7695 u92 92),Z2731,Z2731⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4476,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1165 23),(R Z6270 u16 16),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u8 Z2059 8),(R (R Z7311 u16 16) u30 30),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u8 Z356 8),(R Z5123 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1350,(R Z6820 u30 30),Z1350,Z1350⟩,⟨(R u46 (R u45 Z2334 45) 46),(R Z7445 u92 92),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3080⟩,⟨⟨Z907,Z5374,Z907,Z907⟩,⟨(R u79 Z1604 79),Z6966,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u113 Z2617 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3506⟩,⟨⟨(R Z1041 u92 92),Z5769,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1870,Z7160,Z1870,Z1870⟩,⟨Z2768,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2768,Z2768⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4588,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2083,(R (R Z7344 u16 16) u30 30),Z2083,Z2083⟩,Z2961⟩,⟨⟨(R u65 Z440 65),(R Z5151 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z6878,Z1382,Z1382⟩,⟨(R u113 Z2506 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3202⟩,⟨⟨(R u23 Z953 23),Z5438,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1665,(R (R Z6991 u64 64) u128 128),Z1665,Z1665⟩,⟨Z2661,Z7641,Z2661,Z2661⟩,Z3593⟩,⟨⟨Z1107,Z5786,Z1107,Z1107⟩,⟨(R u109 Z1936 109),Z7191,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2785,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2785,Z2785⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1252 u72 72) u87 87),Z6717,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2175,(R Z7388 u16 16),Z2175,Z2175⟩,Z2988⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R Z5168 u78 78),(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨Z1420,(R (R Z6916 u64 64) u128 128),Z1420,Z1420⟩,⟨(R u49 Z2523 49),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z995,Z5613,Z995,Z995⟩,⟨Z1769,Z7032,Z1769,Z1769⟩,⟨Z2677,(R (R Z7666 u64 64) u128 128),Z2677,Z2677⟩,Z3654⟩,⟨⟨Z1132,Z5829,Z1132,Z1132⟩,⟨Z1988,Z7234,Z1988,Z1988⟩,⟨(R Z2835 u87 87),(R (R Z7826 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4158 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4170 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1137,Z5845,Z1137,Z1137⟩,⟨(R Z1995 u110 110),Z7242,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2840,Z7834,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z227 65),(R Z5079 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,Z6727,Z1283,Z1283⟩,⟨(R Z2205 u108 108),Z7399,(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z2993⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z5173 u78 78),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨Z1431,(R (R Z6923 u16 16) u30 30),Z1431,Z1431⟩,⟨(R u49 Z2528 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3326⟩,⟨⟨Z1000,Z5627,Z1000,Z1000⟩,⟨Z1778,(R Z7065 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2682 49),(R (R Z7677 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4352,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1154 23),Z6074,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2048 u111 111),(R (R Z7289 u64 64) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2870⟩,⟨⟨(R Z296 u72 72),(R Z5098 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1322,(R Z6783 u92 92),Z1322,Z1322⟩,⟨(R u109 Z2322 109),Z7429,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5189 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,Z6953,Z1572,Z1572⟩,⟨(R u49 Z2576 49),(R Z7579 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3420⟩,⟨⟨Z1022,Z5701,Z1022,Z1022⟩,⟨Z1849,Z7111,Z1849,Z1849⟩,⟨Z2749,(R (R Z7726 u64 64) u128 128),Z2749,Z2749⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4558,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1173 23),(R Z6458 u30 30),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u8 Z2064 8),(R Z7321 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z365 8),(R Z5129 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1355 u92 92),(R Z6830 u30 30),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u46 (R u45 Z2339 45) 46),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨Z923,Z5379,Z923,Z923⟩,⟨Z1625,Z6971,Z1625,Z1625⟩,⟨Z2646,Z7623,Z2646,Z2646⟩,Z3539⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5774,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1882,Z7167,Z1882,Z1882⟩,⟨Z2773,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2773,Z2773⟩,Z3861⟩⟩,⟨⟨⟨Z141,Z4674,Z141,Z141⟩,⟨(R u8 Z1218 8),(R (R Z6626 u64 64) u128 128),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2096,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2096,Z2096⟩,Z2971⟩,⟨⟨(R Z480 u12 12),(R Z5156 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1401,Z6889,Z1401,Z1401⟩,⟨(R u113 Z2511 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z983 u87 87),Z5483,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z7005 u30 30),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2666,(R Z7648 u92 92),Z2666,Z2666⟩,Z3615⟩,⟨⟨(R Z1119 u30 30),Z5797,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1959,(R (R Z7201 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u23 Z2797 23),(R Z7787 u30 30),(R u23 Z2797 23),(R u23 Z2797 23)⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4178 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,Z5855,Z1141,Z1141⟩,⟨(R (R Z2018 u37 37) u47 47),(R (R Z7248 u30 30) u92 92),(R (R Z2018 u37 37) u47 47),(R (R Z2018 u37 37) u47 47)⟩,⟨Z2846,(R (R Z7839 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z239 65),(R Z5084 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1302 u93 93),Z6735,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2222 43),Z7406,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2997⟩,⟨⟨(R u79 Z753 79),(R Z5177 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u61 61),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R (R u29 Z1488 29) u30 30) u61 61),(R (R (R u29 Z1488 29) u30 30) u61 61)⟩,⟨(R u49 Z2532 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3352⟩,⟨⟨Z1004,Z5644,Z1004,Z1004⟩,⟨Z1782,Z7079,Z1782,Z1782⟩,⟨(R u113 Z2713 113),Z7682,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1158 23),(R (R Z6098 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2052,(R Z7295 u16 16),Z2052,Z2052⟩,Z2878⟩,⟨⟨Z300,(R Z5115 u78 78),Z300,Z300⟩,⟨(R Z1330 u30 30),Z6794,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2326 109),(R Z7434 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3052⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5322,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1577 23),Z6959,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2603 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3489⟩,⟨⟨Z1031,Z5756,Z1031,Z1031⟩,⟨Z1857,Z7115,Z1857,Z1857⟩,⟨Z2756,(R (R Z7732 u64 64) u128 128),Z2756,Z2756⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z6474,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u8 Z2068 8),(R Z7325 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z5134 u78 78),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1360,(R Z6850 u30 30),Z1360,Z1360⟩,⟨(R (R (R Z2483 u108 108) u110 110) u111 111),(R Z7457 u30 30),(R (R (R Z2483 u108 108) u110 110) u111 111),(R (R (R Z2483 u108 108) u110 110) u111 111)⟩,(R u109 Z3143 109)⟩,⟨⟨Z930,Z5404,Z930,Z930⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6976,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2650,Z7628,Z2650,Z2650⟩,Z3572⟩,⟨⟨Z1095,Z5779,Z1095,Z1095⟩,⟨(R Z1888 u108 108),(R Z7173 u16 16),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2777,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2777,Z2777⟩,Z3866⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4698,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1238,Z6658,Z1238,Z1238⟩,⟨(R Z2100 u72 72),(R (R Z7366 u16 16) u30 30),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2978⟩,⟨⟨(R u76 Z489 76),(R Z5161 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1410 u75 75) u92 92),Z6896,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u113 Z2515 113),Z7508,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z988 u87 87),Z5502,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7021 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2670,(R Z7653 u30 30),Z2670,Z2670⟩,Z3619⟩,⟨⟨Z1125,Z5808,Z1125,Z1125⟩,⟨Z1973,(R Z7218 u30 30),Z1973,Z1973⟩,⟨Z2816,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2816,Z2816⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4186 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1145,Z5865,Z1145,Z1145⟩,⟨Z2028,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2028,Z2028⟩,⟨Z2853,(R (R Z7845 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z262 8),(R Z5089 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1307,Z6744,Z1307,Z1307⟩,⟨(R u107 Z2233 107),(R Z7413 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R u79 (R Z773 u75 75) 79) u111 111),(R Z5181 u78 78),(R (R u79 (R Z773 u75 75) 79) u111 111),(R (R u79 (R Z773 u75 75) 79) u111 111)⟩,⟨Z1556,(R Z6936 u92 92),Z1556,Z1556⟩,⟨(R u113 Z2552 113),Z7570,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3378⟩,⟨⟨Z1008,Z5667,Z1008,Z1008⟩,⟨(R u107 Z1818 107),Z7091,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2720 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4460,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1162 23),Z6218,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u8 Z2056 8),(R Z7303 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u79 Z344 79),(R Z5120 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R (R Z6805 u64 64) u128 128),Z1341,Z1341⟩,⟨(R u46 (R u45 Z2331 45) 46),Z7442,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,(R Z3075 u64 64)⟩,⟨⟨Z894,Z5358,Z894,Z894⟩,⟨(R u29 Z1585 29),Z6963,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2613 113),(R Z7598 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3496⟩,⟨⟨Z1038,Z5763,Z1038,Z1038⟩,⟨Z1866,(R Z7142 u30 30),Z1866,Z1866⟩,⟨Z2762,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2762,Z2762⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4579,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z1208 23),Z6510,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2078,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2078,Z2078⟩,Z2947⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5148 u78 78),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1368,(R (R Z6873 u64 64) u128 128),Z1368,Z1368⟩,⟨(R u49 Z2495 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3189⟩,⟨⟨Z934,Z5411,Z934,Z934⟩,⟨Z1653,Z6980,Z1653,Z1653⟩,⟨Z2654,(R Z7633 u92 92),Z2654,Z2654⟩,Z3585⟩,⟨⟨Z1101,Z5783,Z1101,Z1101⟩,⟨(R u109 Z1925 109),(R Z7184 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2782,(R Z7776 u30 30),Z2782,Z2782⟩,Z3881⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4706,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z6710 u64 64) u128 128),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7379 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2985⟩,⟨⟨(R Z510 u78 78),(R Z5165 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1415,Z6904,Z1415,Z1415⟩,⟨(R u113 Z2519 113),(R (R Z7522 u30 30) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3252⟩,⟨⟨Z992,Z5609,Z992,Z992⟩,⟨Z1755,Z7028,Z1755,Z1755⟩,⟨Z2674,(R Z7657 u30 30),Z2674,Z2674⟩,Z3637⟩,⟨⟨Z1129,Z5819,Z1129,Z1129⟩,⟨Z1981,Z7227,Z1981,Z1981⟩,⟨Z2827,(R (R Z7807 u64 64) u128 128),Z2827,Z2827⟩,(R Z4154 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4284,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1150 23),Z5982,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2043 u111 111),(R (R Z7277 u64 64) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2865 u64 64),(R (R Z7851 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z283,(R Z5094 u78 78),Z283,Z283⟩,⟨Z1315,(R Z6775 u16 16),Z1315,Z1315⟩,⟨(R u43 Z2245 43),(R (R Z7422 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u79 (R u76 Z809 76) 79),(R Z5185 u78 78),(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z6945 u64 64) u128 128),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2556 113),Z7574,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3399⟩,⟨⟨Z1016,Z5693,Z1016,Z1016⟩,⟨(R u107 Z1830 107),Z7103,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2734,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2734,Z2734⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4494,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1166 23),Z6326,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2060,(R Z7312 u16 16),Z2060,Z2060⟩,(R Z2891 u128 128)⟩,⟨⟨(R u8 Z357 8),(R Z5124 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1351,Z6824,Z1351,Z1351⟩,⟨(R u46 (R u45 Z2335 45) 46),(R Z7447 u92 92),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z908,Z5375,Z908,Z908⟩,⟨Z1605,Z6967,Z1605,Z1605⟩,⟨Z2626,(R (R Z7611 u64 64) u128 128),Z2626,Z2626⟩,Z3512⟩,⟨⟨Z1042,Z5770,Z1042,Z1042⟩,⟨Z1873,(R (R Z7162 u64 64) u128 128),Z1873,Z1873⟩,⟨Z2769,(R Z7755 u92 92),Z2769,Z2769⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4604,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1213 8),(R Z6570 u30 30),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2086,(R Z7349 u16 16),Z2086,Z2086⟩,Z2962⟩,⟨⟨(R u65 Z449 65),(R Z5152 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1383,(R (R Z6880 u64 64) u128 128),Z1383,Z1383⟩,⟨(R u113 Z2507 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z960,Z5440,Z960,Z960⟩,⟨(R Z1672 u92 92),(R Z6997 u92 92),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2662,(R (R Z7642 u64 64) u128 128),Z2662,Z2662⟩,Z3594⟩,⟨⟨Z1108,Z5788,Z1108,Z1108⟩,⟨Z1939,(R Z7192 u92 92),Z1939,Z1939⟩,⟨Z2786,(R Z7782 u30 30),Z2786,Z2786⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5073 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1253 u72 72),Z6718,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2201,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2201,Z2201⟩,Z2989⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R Z5169 u78 78),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z1422,(R Z6917 u16 16),Z1422,Z1422⟩,⟨(R u49 Z2524 49),(R Z7534 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z996,Z5614,Z996,Z996⟩,⟨Z1771,(R (R Z7033 u64 64) u128 128),Z1771,Z1771⟩,⟨Z2678,Z7669,Z2678,Z2678⟩,Z3656⟩,⟨⟨Z1133,Z5830,Z1133,Z1133⟩,⟨(R Z1990 u110 110),Z7236,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2836 u87 87),(R (R Z7829 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4160 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4172 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1138,Z5846,Z1138,Z1138⟩,⟨Z1996,Z7244,Z1996,Z1996⟩,⟨Z2841,Z7835,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z231 65),(R Z5080 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1284,Z6728,Z1284,Z1284⟩,⟨(R u43 Z2212 43),(R Z7401 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2994⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z5174 u78 78),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R Z1434 u12 12),(R Z6925 u16 16),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u49 Z2529 49),Z7557,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3328⟩,⟨⟨Z1001,Z5633,Z1001,Z1001⟩,⟨Z1779,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1779,Z1779⟩,⟨(R u49 Z2688 49),Z7678,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3756⟩⟩,⟨⟨⟨Z35,Z4422,Z35,Z35⟩,⟨(R u23 Z1155 23),Z6078,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2049,(R (R Z7291 u64 64) u128 128),Z2049,Z2049⟩,Z2872⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5099 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1323,Z6788,Z1323,Z1323⟩,⟨(R u109 Z2323 109),Z7430,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5190 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1573 29),Z6954,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u49 Z2579 49),Z7580,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3452⟩,⟨⟨Z1025,Z5705,Z1025,Z1025⟩,⟨Z1850,Z7112,Z1850,Z1850⟩,⟨Z2750,Z7728,Z2750,Z2750⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4560,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,Z6462,Z1201,Z1201⟩,⟨(R u8 Z2065 8),(R (R Z7322 u16 16) u92 92),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u8 Z366 8),(R Z5130 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1356 u92 92),(R Z6843 u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2435,(R Z7454 u30 30),Z2435,Z2435⟩,(R u109 Z3134 109)⟩,⟨⟨Z924,Z5380,Z924,Z924⟩,⟨Z1630,(R Z6972 u92 92),Z1630,Z1630⟩,⟨Z2647,Z7624,Z2647,Z2647⟩,Z3540⟩,⟨⟨(R Z1091 u87 87),Z5775,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1884 u108 108),(R (R Z7169 u64 64) u128 128),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2774,(R Z7763 u92 92),Z2774,Z2774⟩,Z3862⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4676,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1219,Z6630,Z1219,Z1219⟩,⟨(R Z2097 u72 72),(R (R Z7362 u16 16) u30 30),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2973⟩,⟨⟨(R Z483 u12 12),(R Z5157 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1404,(R Z6891 u92 92),Z1404,Z1404⟩,⟨(R u113 Z2512 113),(R Z7502 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3211⟩,⟨⟨(R Z984 u87 87),Z5494,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2667,(R Z7649 u92 92),Z2667,Z2667⟩,Z3616⟩,⟨⟨Z1122,Z5798,Z1122,Z1122⟩,⟨Z1962,Z7215,Z1962,Z1962⟩,⟨(R u23 Z2807 23),(R Z7788 u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩,(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4180 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1142,Z5856,Z1142,Z1142⟩,⟨(R (R Z2020 u37 37) u47 47),(R Z7251 u92 92),(R (R Z2020 u37 37) u47 47),(R (R Z2020 u37 37) u47 47)⟩,⟨Z2847,(R (R Z7841 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z244,(R Z5085 u78 78),Z244,Z244⟩,⟨Z1304,Z6736,Z1304,Z1304⟩,⟨(R u43 Z2224 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2998⟩,⟨⟨(R u79 Z758 79),(R Z5178 u78 78),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u61 61),Z6933,(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u61 61)⟩,⟨(R u113 Z2549 113),Z7567,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3357⟩,⟨⟨Z1005,Z5645,Z1005,Z1005⟩,⟨Z1784,(R (R Z7081 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u113 Z2714 113),Z7683,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1159 23),(R Z6134 u30 30),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u8 Z2053 8),(R Z7296 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2879⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R Z5117 u78 78),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1338,(R Z6796 u92 92),Z1338,Z1338⟩,⟨(R u109 Z2327 109),(R Z7435 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3067⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5342,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1579,Z6960,Z1579,Z1579⟩,⟨(R u113 Z2604 113),(R Z7593 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3491⟩,⟨⟨Z1034,Z5757,Z1034,Z1034⟩,⟨Z1858,(R (R Z7117 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2757,(R (R Z7735 u30 30) u92 92),Z2757,Z2757⟩,Z3823⟩⟩,⟨⟨⟨Z87,Z4574,Z87,Z87⟩,⟨(R u23 Z1205 23),(R (R Z6490 u64 64) u128 128),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u8 Z2069 8),(R Z7327 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u8 Z376 8),(R Z5135 u78 78),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1361,(R Z6851 u30 30),Z1361,Z1361⟩,⟨(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),(R Z7458 u30 30),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128)⟩,(R u109 Z3145 109)⟩,⟨⟨Z931,Z5408,Z931,Z931⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6977,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2651,(R (R Z7629 u64 64) u128 128),Z2651,Z2651⟩,Z3574⟩,⟨⟨Z1096,Z5780,Z1096,Z1096⟩,⟨(R Z1889 u108 108),(R Z7175 u16 16),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2778,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2778,Z2778⟩,Z3868⟩⟩,⟨⟨⟨Z177,Z4700,Z177,Z177⟩,⟨Z1240,(R (R Z6670 u64 64) u128 128),Z1240,Z1240⟩,⟨(R Z2101 u72 72),(R (R Z7368 u16 16) u30 30),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2979⟩,⟨⟨(R u76 Z499 76),(R Z5162 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1411 u75 75) u92 92),Z6897,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u113 Z2516 113),Z7509,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z989,Z5588,Z989,Z989⟩,⟨Z1731,Z7024,Z1731,Z1731⟩,⟨Z2671,(R Z7654 u30 30),Z2671,Z2671⟩,Z3620⟩,⟨⟨Z1126,Z5809,Z1126,Z1126⟩,⟨Z1975,Z7223,Z1975,Z1975⟩,⟨Z2818,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2818,Z2818⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4188 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,Z5866,Z1146,Z1146⟩,⟨Z2029,(R Z7261 u30 30),Z2029,Z2029⟩,⟨Z2856,(R (R Z7847 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u8 Z263 8),(R Z5090 u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1309,Z6745,Z1309,Z1309⟩,⟨(R u107 Z2238 107),(R Z7414 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R u79 Z774 79) u111 111),(R Z5182 u78 78),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨Z1558,(R Z6937 u30 30),Z1558,Z1558⟩,⟨(R u113 Z2553 113),Z7571,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3380⟩,⟨⟨Z1009,Z5669,Z1009,Z1009⟩,⟨(R u107 Z1819 107),(R (R Z7094 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2725 113),(R Z7691 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4466,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1163 23),(R (R Z6230 u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2057,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2057,Z2057⟩,(R Z2888 u128 128)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5121 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1342,Z6806,Z1342,Z1342⟩,⟨(R u46 (R u45 Z2332 45) 46),(R (R Z7443 u64 64) u128 128),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,(R Z3077 u64 64)⟩,⟨⟨Z905,Z5360,Z905,Z905⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6964,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u113 Z2614 113),(R Z7599 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3498⟩,⟨⟨(R Z1039 u92 92),Z5764,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1867,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1867,Z1867⟩,⟨Z2763,(R Z7743 u92 92),Z2763,Z2763⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4580,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z6518,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2080,(R Z7339 u16 16),Z2080,Z2080⟩,Z2958⟩,⟨⟨(R u1 Z414 1),(R Z5149 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,Z6875,Z1371,Z1371⟩,⟨(R u49 Z2496 49),(R (R Z7473 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3191⟩,⟨⟨Z936,Z5412,Z936,Z936⟩,⟨Z1654,(R (R Z6981 u64 64) u128 128),Z1654,Z1654⟩,⟨Z2659,(R Z7634 u30 30),Z2659,Z2659⟩,Z3589⟩,⟨⟨Z1102,Z5784,Z1102,Z1102⟩,⟨(R u109 Z1930 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2783,(R Z7777 u30 30),Z2783,Z2783⟩,Z3882⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4708,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1250 u72 72) u87 87),Z6713,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2986⟩,⟨⟨(R u43 Z532 43),(R Z5166 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1417,Z6905,Z1417,Z1417⟩,⟨(R u113 Z2521 113),(R Z7523 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z993,Z5611,Z993,Z993⟩,⟨Z1756,(R (R Z7030 u64 64) u128 128),Z1756,Z1756⟩,⟨Z2675,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2675,Z2675⟩,Z3639⟩,⟨⟨Z1130,Z5823,Z1130,Z1130⟩,⟨Z1982,(R Z7228 u92 92),Z1982,Z1982⟩,⟨Z2830,(R (R Z7816 u64 64) u128 128),Z2830,Z2830⟩,(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4294,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1151 23),Z6034,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2044 u111 111),(R (R Z7282 u64 64) u128 128),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z2866 u64 64)⟩,⟨⟨Z292,(R Z5095 u78 78),Z292,Z292⟩,⟨Z1316,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1316,Z1316⟩,⟨(R u43 Z2247 43),Z7423,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u79 (R u76 Z810 76) 79),(R Z5186 u78 78),(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨(R (R Z1568 u78 78) u93 93),Z6947,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2557 113),Z7576,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3412⟩,⟨⟨Z1018,Z5698,Z1018,Z1018⟩,⟨Z1833,Z7104,Z1833,Z1833⟩,⟨Z2736,(R Z7703 u30 30),Z2736,Z2736⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1167 23),(R (R Z6346 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2061,(R Z7316 u16 16),Z2061,Z2061⟩,(R Z2892 u128 128)⟩,⟨⟨(R u8 Z359 8),(R Z5125 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1352,Z6825,Z1352,Z1352⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z7448 u92 92),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨Z920,Z5376,Z920,Z920⟩,⟨(R u79 Z1608 79),Z6968,(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨Z2628,Z7614,Z2628,Z2628⟩,Z3515⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z5771,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1875,Z7163,Z1875,Z1875⟩,⟨Z2770,(R Z7756 u92 92),Z2770,Z2770⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4628,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1215 8),(R Z6578 u30 30),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2087,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2087,Z2087⟩,Z2965⟩,⟨⟨(R Z455 u75 75),(R Z5153 u78 78),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1385,(R (R Z6882 u64 64) u128 128),Z1385,Z1385⟩,⟨(R u113 Z2508 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z970,Z5449,Z970,Z970⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z6998 u92 92),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2663,(R (R Z7643 u30 30) u92 92),Z2663,Z2663⟩,Z3595⟩,⟨⟨Z1111,Z5789,Z1111,Z1111⟩,⟨Z1943,(R Z7193 u30 30),Z1943,Z1943⟩,⟨Z2787,(R Z7783 u30 30),Z2787,Z2787⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5075 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z6719,Z1254,Z1254⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z7393 u16 16),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,Z2990⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R Z5170 u78 78),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨Z1424,(R Z6918 u16 16),Z1424,Z1424⟩,⟨(R u49 Z2525 49),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3263 u111 111)⟩,⟨⟨Z997,Z5615,Z997,Z997⟩,⟨Z1772,(R (R Z7036 u64 64) u128 128),Z1772,Z1772⟩,⟨Z2679,Z7673,Z2679,Z2679⟩,Z3680⟩,⟨⟨Z1134,Z5831,Z1134,Z1134⟩,⟨(R Z1991 u110 110),(R (R Z7237 u64 64) u128 128),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R Z2837 u87 87),(R (R Z7831 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4164 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4174 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,Z5853,Z1139,Z1139⟩,⟨Z2006,Z7246,Z2006,Z2006⟩,⟨Z2843,(R (R Z7836 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z232 65),(R Z5082 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1290,(R (R Z6730 u64 64) u128 128),Z1290,Z1290⟩,⟨(R u43 Z2213 43),(R Z7402 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2995⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u30 30),(R Z5175 u78 78),(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,⟨(R Z1438 u12 12),(R Z6927 u16 16),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2530 49),Z7558,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3337⟩,⟨⟨Z1002,Z5638,Z1002,Z1002⟩,⟨Z1780,Z7070,Z1780,Z1780⟩,⟨(R u113 Z2708 113),Z7679,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4424,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1156 23),Z6086,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2050,(R (R Z7292 u64 64) u128 128),Z2050,Z2050⟩,Z2873⟩,⟨⟨(R Z298 u78 78),(R Z5100 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1327,(R (R Z6792 u64 64) u128 128),Z1327,Z1327⟩,⟨(R u109 Z2324 109),Z7432,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5191 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z6956,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u49 Z2588 49),Z7584,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3456⟩,⟨⟨Z1027,Z5753,Z1027,Z1027⟩,⟨Z1853,Z7113,Z1853,Z1853⟩,⟨Z2754,(R (R Z7729 u64 64) u128 128),Z2754,Z2754⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4568,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1202 23),Z6466,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2066,(R (R Z7323 u16 16) u30 30),Z2066,Z2066⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z369 8),(R Z5132 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1358,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1358,Z1358⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7455 u30 30),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,(R u109 Z3137 109)⟩,⟨⟨Z927,Z5381,Z927,Z927⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6973 u30 30),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2648,(R (R Z7626 u64 64) u128 128),Z2648,Z2648⟩,Z3553⟩,⟨⟨(R Z1093 u93 93),Z5776,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1885 u108 108),(R (R Z7171 u64 64) u128 128),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2775,(R Z7764 u92 92),Z2775,Z2775⟩,Z3863⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4680,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u8 Z1220 8),Z6638,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2098 u72 72),(R (R Z7363 u16 16) u30 30),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2975⟩,⟨⟨Z484,(R Z5159 u78 78),Z484,Z484⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z6892 u30 30),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u113 Z2513 113),(R Z7503 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z985 u87 87),Z5499,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7010,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2668,(R Z7650 u92 92),Z2668,Z2668⟩,Z3617⟩,⟨⟨Z1123,Z5802,Z1123,Z1123⟩,⟨Z1970,Z7216,Z1970,Z1970⟩,⟨Z2808,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2808,Z2808⟩,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4182 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1143,Z5863,Z1143,Z1143⟩,⟨(R Z2021 u47 47),(R Z7253 u92 92),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2850,(R (R Z7842 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z247,(R Z5086 u78 78),Z247,Z247⟩,⟨(R Z1305 u93 93),(R Z6739 u30 30),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),Z7411,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,Z2999⟩,⟨⟨(R u79 Z764 79),(R Z5179 u78 78),(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u61 61),Z6934,(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u61 61)⟩,⟨(R u113 Z2550 113),(R Z7568 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3359⟩,⟨⟨Z1006,Z5646,Z1006,Z1006⟩,⟨(R u43 Z1789 43),Z7083,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2718 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4456,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1160 23),(R Z6198 u30 30),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2054,(R (R Z7297 u16 16) u92 92),Z2054,Z2054⟩,Z2882⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z5118 u78 78),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1339,Z6801,Z1339,Z1339⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z7438,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5347,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1581 23),(R Z6961 u92 92),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2605 113),(R Z7595 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3493⟩,⟨⟨(R Z1036 u92 92),Z5758,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1862,(R (R (R Z7136 u64 64) u92 92) u128 128),Z1862,Z1862⟩,⟨Z2759,(R (R Z7736 u30 30) u92 92),Z2759,Z2759⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4576,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1206 23),(R Z6498 u30 30),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2076,(R Z7328 u16 16),Z2076,Z2076⟩,Z2942⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5136 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1362,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1362,Z1362⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(R Z7459 u30 30),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,(R Z3153 u93 93)⟩,⟨⟨Z932,Z5409,Z932,Z932⟩,⟨(R (R Z1650 u16 16) u64 64),Z6978,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2652,(R (R Z7631 u64 64) u128 128),Z2652,Z2652⟩,Z3575⟩,⟨⟨Z1098,Z5781,Z1098,Z1098⟩,⟨(R u109 Z1918 109),(R Z7177 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2779,(R Z7770 u30 30),Z2779,Z2779⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4702,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1242,(R (R Z6686 u64 64) u128 128),Z1242,Z1242⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2983⟩,⟨⟨(R u76 Z500 76),(R Z5163 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1412 u75 75),Z6898,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u113 Z2517 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z990,Z5593,Z990,Z990⟩,⟨Z1742,(R (R Z7026 u64 64) u128 128),Z1742,Z1742⟩,⟨Z2672,(R Z7655 u30 30),Z2672,Z2672⟩,Z3633⟩,⟨⟨Z1127,Z5810,Z1127,Z1127⟩,⟨Z1976,Z7225,Z1976,Z1976⟩,⟨Z2819,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2819,Z2819⟩,(R Z4150 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4274,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1147,Z5867,Z1147,Z1147⟩,⟨Z2032,(R Z7263 u30 30),Z2032,Z2032⟩,⟨Z2859,(R (R Z7848 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z267,(R Z5092 u78 78),Z267,Z267⟩,⟨Z1310,(R (R Z6747 u64 64) u128 128),Z1310,Z1310⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111),Z7419,(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u111 111),(R Z5183 u78 78),(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R u79 (R Z775 u75 75) 79) u111 111)⟩,⟨Z1560,Z6942,Z1560,Z1560⟩,⟨(R u113 Z2554 113),Z7572,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3392⟩,⟨⟨Z1014,Z5675,Z1014,Z1014⟩,⟨(R u107 Z1827 107),Z7101,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),(R Z7693 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4474,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1164 23),(R (R Z6258 u16 16) u30 30),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u8 Z2058 8),(R Z7307 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2889⟩,⟨⟨(R u8 Z354 8),(R Z5122 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1343,Z6815,Z1343,Z1343⟩,⟨(R u46 (R u45 Z2333 45) 46),(R (R Z7444 u30 30) u92 92),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,(R Z3078 u64 64)⟩,⟨⟨Z906,Z5373,Z906,Z906⟩,⟨(R u23 Z1590 23),Z6965,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2616 113),(R Z7601 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3505⟩,⟨⟨(R Z1040 u92 92),Z5765,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1869,(R (R Z7151 u64 64) u128 128),Z1869,Z1869⟩,⟨Z2764,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2764,Z2764⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4582,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1210 23),(R Z6546 u92 92),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2081,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2081,Z2081⟩,Z2959⟩,⟨⟨(R u65 Z437 65),(R Z5150 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,(R (R Z6877 u64 64) u128 128),Z1381,Z1381⟩,⟨(R u49 Z2505 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3193⟩,⟨⟨(R u23 Z941 23),Z5413,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1659,Z6988,Z1659,Z1659⟩,⟨Z2660,Z7639,Z2660,Z2660⟩,Z3591⟩,⟨⟨Z1105,Z5785,Z1105,Z1105⟩,⟨(R u109 Z1931 109),Z7190,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2784,(R Z7778 u30 30),Z2784,Z2784⟩,Z3883⟩⟩,⟨⟨⟨Z194,Z4714,Z194,Z194⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z6715 u16 16),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2155,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2155,Z2155⟩,Z2987⟩,⟨⟨(R u76 Z602 76),(R Z5167 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1418,Z6913,Z1418,Z1418⟩,⟨Z2522,(R Z7526 u92 92),Z2522,Z2522⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z994,Z5612,Z994,Z994⟩,⟨Z1768,Z7031,Z1768,Z1768⟩,⟨Z2676,Z7664,Z2676,Z2676⟩,Z3641⟩,⟨⟨Z1131,Z5828,Z1131,Z1131⟩,⟨Z1985,(R Z7229 u30 30),Z1985,Z1985⟩,⟨Z2834,(R (R Z7822 u64 64) u128 128),Z2834,Z2834⟩,(R Z4157 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1152 23),Z6054,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2046 u111 111),(R (R Z7286 u64 64) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2867⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5096 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1317,Z6779,Z1317,Z1317⟩,⟨(R u43 Z2248 43),(R Z7424 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u79 Z813 79),(R Z5187 u78 78),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z6949 u92 92),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2558 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3417⟩,⟨⟨Z1019,Z5699,Z1019,Z1019⟩,⟨Z1837,(R (R Z7106 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2743,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2743,Z2743⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4512,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1170 23),(R (R Z6446 u64 64) u128 128),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u8 Z2062 8),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2893⟩,⟨⟨(R u8 Z360 8),(R Z5126 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1353,Z6826,Z1353,Z1353⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z7449 u92 92),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z921,Z5377,Z921,Z921⟩,⟨(R u79 Z1617 79),Z6969,(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨Z2640,(R (R Z7617 u64 64) u128 128),Z2640,Z2640⟩,Z3531⟩,⟨⟨Z1078,Z5772,Z1078,Z1078⟩,⟨Z1876,Z7164,Z1876,Z1876⟩,⟨Z2771,(R Z7757 u92 92),Z2771,Z2771⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1216,(R Z6594 u30 30),Z1216,Z1216⟩,⟨Z2089,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2089,Z2089⟩,Z2968⟩,⟨⟨Z459,(R Z5154 u78 78),Z459,Z459⟩,⟨Z1397,Z6887,Z1397,Z1397⟩,⟨(R u113 Z2509 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z971,Z5451,Z971,Z971⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R (R Z7000 u64 64) u92 92) u128 128),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2664,(R Z7646 u92 92),Z2664,Z2664⟩,Z3613⟩,⟨⟨Z1114,Z5791,Z1114,Z1114⟩,⟨Z1955,Z7196,Z1955,Z1955⟩,⟨Z2795,(R Z7784 u30 30),Z2795,Z2795⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5076 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u29 Z1255 29),(R Z6722 u30 30),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2203 u108 108) u110 110),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,Z2991⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R Z5171 u78 78),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨Z1426,(R Z6919 u16 16),Z1426,Z1426⟩,⟨(R u49 Z2526 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3317⟩,⟨⟨Z998,Z5616,Z998,Z998⟩,⟨Z1774,(R Z7054 u16 16),Z1774,Z1774⟩,⟨Z2680,Z7674,Z2680,Z2680⟩,Z3684⟩,⟨⟨Z1135,Z5843,Z1135,Z1135⟩,⟨(R Z1993 u110 110),(R Z7238 u92 92),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R Z2838 u87 87),(R (R Z7832 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R Z4166 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31477 ok31477)
