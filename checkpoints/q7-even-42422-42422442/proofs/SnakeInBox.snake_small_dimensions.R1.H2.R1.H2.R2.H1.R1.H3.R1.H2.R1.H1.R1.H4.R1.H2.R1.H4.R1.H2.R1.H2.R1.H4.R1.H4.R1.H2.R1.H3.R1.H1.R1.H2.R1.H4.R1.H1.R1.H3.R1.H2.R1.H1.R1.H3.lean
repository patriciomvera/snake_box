import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s41802 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440927) (lf 8560117990604973473806) (lf 90117)) (node (lf 57727112241189) (lf 954873085252239432) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013001) (lf 1117005965339246638) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117020816129425608) (lf 116011228807210) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 40134926082057) (lf 3457353) (lf 1071953479075741744) (lf 40134926082057)) (node (lf 4362477609) (lf 7379517368183718068248) (lf 4362477609) (lf 4362477609)) (node (lf 16174948553) (lf 8855392020763685584954) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913457) (lf 122609506697296) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436219401) (lf 3424633) (lf 140748628918310) (lf 5436219401)) (node (lf 9076653868811560468630) (lf 927841584031383592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 1004393985495842824) (lf 15101272217) (lf 15101272217)) (node (lf 16712114405) (lf 8781388844198808289288) (lf 16712114405) (lf 16712114405))) (node (node (lf 119309428007049) (lf 131952939393136) (lf 1153049061915164752) (lf 119309428007049)) (node (lf 141300197744801) (lf 1080966176693944378) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990851) (lf 140751649488910) (lf 1990851) (lf 1990851)) (node (lf 141304224719085) (lf 1098966279404814348) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3195179) (lf 8781713106670514438158) (lf 1597579)) (node (lf 57728185999369) (lf 1135023665269669972) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027415749) (lf 8264979114614571089974) (lf 14027415749) (lf 14027415749)) (node (lf 16846250155) (lf 1004403883784994864) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3539287) (lf 17181179964) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 7600923333064909127704) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470204565) (lf 8265069192104676802624) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363537) (lf 1099008065611399276) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 46730922074117) (lf 3539327) (lf 104465416290352) (lf 46730922074117)) (node (lf 12953526455) (lf 954868679756480552) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 1044957718224109576) (lf 2056415) (lf 2056415)) (node (lf 16712130743) (lf 855780695350837256) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805797005) (lf 123158389325870) (lf 10805797005) (lf 10805797005)) (node (lf 1613893) (lf 954876382243618894) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 122607895838776) (lf 15638241477) (lf 15638241477)) (node (lf 141304224555201) (lf 1153019370537369612) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 104464611803172) (lf 11074084997)) (node (lf 95119232770189) (lf 819738698689347608) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920481182758551622) (lf 8265069186607118663734) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104396091565) (lf 1004403883919212594) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988677) (lf 3260771) (lf 1099005863165591656) (lf 11610988677)) (node (lf 16443187365) (lf 8855392002071987912728) (lf 16443187365) (lf 16443187365)) (node (lf 1777875) (lf 8265096218100487585864) (lf 1777875) (lf 1777875)) (node (lf 9445818464107209818288) (lf 1152998479547695112) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14295408773) (lf 1116999920173121560) (lf 1153051258790969392) (lf 14295408773)) (node (lf 11585104750433446215706) (lf 1117009263874179112) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1585320401323098192) (lf 950360685840629772) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956283577) (lf 1153022668803866632) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 303139) (lf 1135007172595253302) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 864791188308672558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 1004396186398179364) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 104464343220238) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1071947981517602854) (lf 9597689991)) (node (lf 26941189316623) (lf 1008900884732313624) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 7822284280641524072506) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 1071979319209607224) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301985295) (lf 3285391) (lf 8560118002699601379364) (lf 5301985295)) (node (lf 101717107957927) (lf 123156845821992) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 9298239990318203011150) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 801728703729385480) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31337759285257) (lf 11543101475) (lf 114361960628284) (lf 31337759285257)) (node (lf 105565935583414) (lf 136350985551918) (lf 105565935583414) (lf 105565935583414)) (node (lf 876647) (lf 1004392886386851854) (lf 876647) (lf 876647)) (node (lf 16980599027) (lf 1153055654153191432) (lf 16980599027) (lf 16980599027))) (node (node (lf 1368103) (lf 1116999922454822970) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 900825483422728238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 1004403883113906214) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375377) (lf 7674593210272011567118) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 140747018305550) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1117002671837872200) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 1117009263874179118) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 1004417077522071594) (lf 7449976939) (lf 7449976939))) (node (node (lf 83572078723204) (lf 3440975) (lf 936846589766008882) (lf 83572078723204)) (node (lf 11216124835161333678120) (lf 8855256894083166552088) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 696403) (lf 9150593969139103825978) (lf 696403) (lf 696403)) (node (lf 62129722499121) (lf 134155385421940) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1225023082331226120) (lf 3187075) (lf 1153049059096592422) (lf 1225023082331226120)) (node (lf 66524816023607) (lf 1116992771199516712) (lf 66524816023607) (lf 66524816023607)) (node (lf 9150593986187708924056) (lf 1004399483054063624) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9298276040563618513108) (lf 747672308961034248) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7969822190145161576584) (lf 136352529481848) (lf 1153051262549065832) (lf 7969822190145161576584)) (node (lf 141300197630113) (lf 927847087897952320) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315726437) (lf 122608298393620) (lf 7315726437) (lf 7315726437)) (node (lf 139105000128748) (lf 7674584201973245181964) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 872488965) (lf 3326251) (lf 1153055654555844622) (lf 872488965)) (node (lf 10994736881380318601250) (lf 1080987063388209219) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15906513093) (lf 7379562420672666271798) (lf 15906513093) (lf 15906513093)) (node (lf 68727060930661) (lf 122608298623024) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624254603) (lf 3473755) (lf 130854635700334) (lf 13624254603)) (node (lf 12550824083) (lf 7600959361861928157208) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 8855392024062220468288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 140753462091886) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1243039678253408260) (lf 819744752580083736) (lf 936853187909517360) (lf 1243039678253408260)) (node (lf 136902151184567) (lf 1135012667535654952) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728667) (lf 140752454746120) (lf 1728667) (lf 1728667)) (node (lf 2039929) (lf 1153018270757289992) (lf 2039929) (lf 2039929))) (node (node (lf 10335977612) (lf 864791194952532022) (lf 10335977612) (lf 10335977612)) (node (lf 97926681115941660810297348) (lf 1135020367338766414) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 116012436684880) (lf 15906676901) (lf 15906676901)) (node (lf 141303419248833) (lf 936825693676208140) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 1071946882005975076) (lf 13221601413)) (node (lf 130304007577765) (lf 954846689523728408) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920480632667160590) (lf 8265096208204882935862) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906676909) (lf 1062965522482430002) (lf 15906676909) (lf 15906676909))) (node (node (lf 3154239499) (lf 3211625) (lf 1099009161700474990) (lf 3154239499)) (node (lf 134152768077988) (lf 9150593950447406153752) (lf 134152768077988) (lf 134152768077988)) (node (lf 1777815) (lf 8855446071655795523656) (lf 1777815) (lf 1777815)) (node (lf 7986896947) (lf 6493893499862860808200) (lf 7986896947) (lf 7986896947))) (node (node (lf 1677910023) (lf 11544059944) (lf 936853188043735090) (lf 1677910023)) (node (lf 138001528610987) (lf 1135030259721961512) (lf 138001528610987) (lf 138001528610987)) (node (lf 141302345441489) (lf 116011228561420) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445854497302812360920) (lf 1044939576282251272) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1351843) (lf 900822184887795747) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 1008906378532012078) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 122606552842276) (lf 16577847527) (lf 16577847527)) (node (lf 3326211) (lf 6125057700878335901710) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 104465014456362) (lf 10134610055)) (node (lf 61026049810471) (lf 819738698689396760) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965263) (lf 9298023806540972556346) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 14161526844) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13825597578) (lf 3457393) (lf 8560226089090658467876) (lf 13825597578)) (node (lf 135802102669479) (lf 100059182383144) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 9150666041026793046100) (lf 6510288969) (lf 6510288969)) (node (lf 13724936103172250681444) (lf 936836692550746120) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 84628054252196339615170568) (lf 102266124582947) (lf 140753058463804) (lf 84628054252196339615170568)) (node (lf 12886466742) (lf 900819992575541302) (lf 12886466742) (lf 12886466742)) (node (lf 1892581) (lf 950356287928270862) (lf 1892581) (lf 1892581)) (node (lf 16846250171) (lf 639588116927201292) (lf 16846250171) (lf 16846250171))) (node (node (lf 88859811084653856798556166) (lf 954868685058244672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485861384) (lf 1080969471201902638) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 1004417077253636134) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178773) (lf 6494019603950962294798) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 8560226076996030562318) (lf 1335429)) (node (lf 26940786647049) (lf 1008919579315667022) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 1135030259721961518) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 1071972721200316458) (lf 7449960491) (lf 7449960491))) (node (node (lf 109961364447366) (lf 3375445) (lf 936849888300892216) (lf 109961364447366)) (node (lf 16107577516) (lf 7379535382582227583000) (lf 16107577516) (lf 16107577516)) (node (lf 1728659) (lf 9298276008120105762874) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 1071979320820219984) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3422724115) (lf 3416479) (lf 1153029268155433002) (lf 3422724115)) (node (lf 35737953443865) (lf 927843783054671912) (lf 35737953443865) (lf 35737953443865)) (node (lf 680011) (lf 950360685572194312) (lf 680011) (lf 680011)) (node (lf 8121147495) (lf 1153012773199069192) (lf 8121147495) (lf 8121147495))) (node (node (lf 221195) (lf 109955994992675) (lf 221195) (lf 221195)) (node (lf 1153027620231053472) (lf 1116998272247857216) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7852630117) (lf 116009618112550) (lf 7852630117) (lf 7852630117)) (node (lf 25636585582) (lf 747674507984289804) (lf 25636585582) (lf 25636585582)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1044923084413141012) (lf 1409392645)) (node (lf 129205167038635) (lf 1135030262339436640) (lf 129205167038635) (lf 129205167038635)) (node (lf 129756332376260) (lf 9150449851752004452406) (lf 129756332376260) (lf 129756332376260)) (node (lf 1639378441600868452) (lf 1004417077924724784) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 140750643003460) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 9150485864056349065240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729111) (lf 9150593972437638709312) (lf 729111) (lf 729111)) (node (lf 132507057660081) (lf 720652915320127496) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220755) (lf 878307490654584856) (lf 8707800048277673082928) (lf 1220755)) (node (lf 16711622809) (lf 1080973869248479272) (lf 16711622809) (lf 16711622809)) (node (lf 1126021966727823514) (lf 1004392886252634124) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 13872496543863466164280) (lf 828737102253850632) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 19193348110) (lf 927841584031490102) (lf 19193348110) (lf 19193348110)) (node (lf 13490495621) (lf 1135023665873649748) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 129757338665068) (lf 1892455) (lf 1892455)) (node (lf 1157563658807279808) (lf 1153029266142167052) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 801732003874881574) (lf 7231862348606289805445)) (node (lf 1062946280693907620) (lf 1134990677302902808) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405532684431) (lf 8855446061760190873654) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211051) (lf 122607895019576) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723143) (lf 3178861) (lf 7674593222366639472676) (lf 5301723143)) (node (lf 1499191) (lf 9298275989428408090648) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 9298239987019668127816) (lf 1827015) (lf 1827015)) (node (lf 16443662515) (lf 8559928836122088685576) (lf 16443662515) (lf 16443662515))) (node (node (lf 450583) (lf 100060054863912) (lf 1153052358436831282) (lf 450583)) (node (lf 1126004372998013082) (lf 100067101294638) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1013431976446263456) (lf 1004417075508805644) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 9445854497302006923448) (lf 8707800026287440527368) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1351717) (lf 927843788759089210) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 864793387331960878) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1071979317867429924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 7674584203072756809742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 801737501433020464) (lf 13356032135)) (node (lf 11142328842871013457934) (lf 927825091356901400) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 7584096337) (lf 8855337977568157040698) (lf 7584096337) (lf 7584096337)) (node (lf 131957436268750) (lf 129756532932668) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 3288457229) (lf 3178869) (lf 792724797909237798) (lf 3288457229)) (node (lf 135801968418983) (lf 113254932529192) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973286937) (lf 9298240000213807661152) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028083) (lf 1098966279136378888) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88520954929289) (lf 105564660326464) (lf 1044949475510779984) (lf 88520954929289)) (node (lf 175926223011896) (lf 1080963977670688822) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876131) (lf 122605076447246) (lf 1876131) (lf 1876131)) (node (lf 68727732019261) (lf 1152999579327774732) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 100066766635142) (lf 1080971125838446656) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912455614601) (lf 954873077803057198) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 1099000915765919782) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293461) (lf 7231916388498450808846) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1153035863346249742) (lf 1335431)) (node (lf 57727112224777) (lf 1008922877850550356) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925323) (lf 7084387493895012302902) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 140752455024682) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812045835) (lf 3539285) (lf 140749837697080) (lf 1812045835)) (node (lf 1466419) (lf 8855274908481676066840) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 8855337980866691924032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 1062977070374420584) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 3408255) (lf 7231952435987167510576) (lf 12013723795)) (node (lf 11511056563710617518104) (lf 1116994970222805032) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 614427) (lf 122608298295304) (lf 614427) (lf 614427)) (node (lf 974951) (lf 1153014972222357512) (lf 974951) (lf 974951))) (node (node (lf 1532059) (lf 116561319460910) (lf 1532059) (lf 1532059)) (node (lf 614467) (lf 1008916279237279816) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 116010289201200) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751841) (lf 8560081960708442816524) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 1153049057888632852) (lf 4630683653)) (node (lf 1053944578863022218) (lf 1135043456478969976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129756332327052) (lf 8855337975369133785142) (lf 129756332327052) (lf 129756332327052)) (node (lf 15906726061) (lf 1071979318672736304) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155211) (lf 3539297) (lf 1098992669026058320) (lf 1155211)) (node (lf 12013838485) (lf 8855364980474223640600) (lf 12013838485) (lf 12013838485)) (node (lf 974919) (lf 8265069196502723313736) (lf 974919) (lf 974919)) (node (lf 141303419117745) (lf 630578718649188360) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14295441557) (lf 954870333587488792) (lf 8707908134668730171440) (lf 14295441557)) (node (lf 33539064487979) (lf 1080977167783411752) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 950356287794053132) (lf 1843423) (lf 1843423)) (node (lf 141303956300009) (lf 8560117987306438590472) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15100813465) (lf 1008913531129298998) (lf 15100813465) (lf 15100813465)) (node (lf 8412670170696942895236) (lf 1117024660526923888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 17181597856) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 738678309348737038) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3244349) (lf 882796797167697958) (lf 2617368583)) (node (lf 1062946280693858444) (lf 864785696656195608) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125265038) (lf 9298239977124063477814) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856700463) (lf 1044957721445335096) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3154239499) (lf 3309933) (lf 1153014974101405732) (lf 3154239499)) (node (lf 11437512781245968695318) (lf 105564659515432) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1630359) (lf 9298113889528636407886) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 738678308946083848) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 136352529055784) (lf 1044939579503476792) (lf 12282159251)) (node (lf 1423205656265465914) (lf 113261241024558) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 843877) (lf 1099000914021089292) (lf 843877) (lf 843877)) (node (lf 8389615675) (lf 8781695088973470040072) (lf 8389615675) (lf 8389615675))) (node (node (lf 1315106069256880132) (lf 1008913531397734458) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57730333745221) (lf 1008908577555300398) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454227529) (lf 950356289538883622) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244301) (lf 1153011674090078222) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899020805) (lf 3342661) (lf 882802294725836848) (lf 4899020805)) (node (lf 3288719401) (lf 1116976278525034520) (lf 3288719401) (lf 3288719401)) (node (lf 123709085573321) (lf 8265069188806141919290) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 17180549180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5436219407) (lf 3309941) (lf 828753594928267302) (lf 5436219407)) (node (lf 9076653869361651925158) (lf 138546786975784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 1004380791356112904) (lf 16711885013) (lf 16711885013)) (node (lf 16443662549) (lf 738665109706276872) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094446217) (lf 116561320181844) (lf 140753864474740) (lf 101715094446217)) (node (lf 106115691389089) (lf 900822191598796858) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892515) (lf 1044957718626762766) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347548) (lf 828750301762093068) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1035927981061849222) (lf 927851487487967304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 1135017065582231598) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 950357389318963242) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490073) (lf 8781442890692871716878) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 936826793187835918) (lf 90119)) (node (lf 31339370061863) (lf 1008916280780783688) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035209) (lf 1135020364117164078) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621465800) (lf 122608298573866) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 79791760605869319544422404) (lf 3539273) (lf 1098975076840013872) (lf 79791760605869319544422404)) (node (lf 62126769446953) (lf 7600878297068635340824) (lf 62126769446953) (lf 62126769446953)) (node (lf 16175079633) (lf 9150539925943575281722) (lf 16175079633) (lf 16175079633)) (node (lf 62129856716849) (lf 127558315655272) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1225005487863463944) (lf 3449251) (lf 140750240399398) (lf 1225005487863463944)) (node (lf 1515577) (lf 954863182198259752) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 950352988990685192) (lf 16711885001) (lf 16711885001)) (node (lf 16712114389) (lf 9002749773083725561864) (lf 16712114389) (lf 16712114389))) (node (node (lf 6789122479188201341064) (lf 136350985551907) (lf 8781713142954398154832) (lf 6789122479188201341064)) (node (lf 106115288670369) (lf 1116994973712973882) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990819) (lf 140752454795278) (lf 1990819) (lf 1990819)) (node (lf 1153060609606975724) (lf 140748226920460) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597587) (lf 3244331) (lf 1153051256509267982) (lf 1597587)) (node (lf 1400875) (lf 1135023667417153620) (lf 1400875) (lf 1400875)) (node (lf 15906463941) (lf 8855274924974350483510) (lf 15906463941) (lf 15906463941)) (node (lf 15772246187) (lf 116010288382000) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3359067) (lf 114361961283664) (lf 9597722763)) (node (lf 12550856883) (lf 8855301930079440338968) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109380) (lf 8855365002464456196160) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419363505) (lf 1099008066416705644) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1243006692703223812) (lf 107212584583192) (lf 936845484885508144) (lf 1243006692703223812)) (node (lf 12416639129) (lf 1008911876090232872) (lf 12416639129) (lf 12416639129)) (node (lf 1826971) (lf 1062972116733624328) (lf 1826971) (lf 1826971)) (node (lf 16577880247) (lf 7674638242969750470664) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805747853) (lf 131954482479150) (lf 10805747853) (lf 10805747853)) (node (lf 46734143692805) (lf 1008919577772163150) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 14966587452) (lf 15638241445) (lf 15638241445)) (node (lf 141303956250849) (lf 855785093665849356) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 936838893184614436) (lf 13221568645)) (node (lf 130303739125925) (lf 837753097467265048) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322785372643846045710) (lf 8855364996966898057270) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16175177901) (lf 116011228872754) (lf 16175177901) (lf 16175177901))) (node (node (lf 1417357) (lf 3309923) (lf 140753058922600) (lf 1417357)) (node (lf 16443187349) (lf 9150539907251877609496) (lf 16443187349) (lf 16443187349)) (node (lf 1827033) (lf 8855392028460266979400) (lf 1827033) (lf 1827033)) (node (lf 9445818463007429755056) (lf 720654014831771656) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1745045) (lf 1134990677302861848) (lf 1153052358302613552) (lf 1745045)) (node (lf 11585104749883086422042) (lf 1135023662652096552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556802136) (lf 1004403881369075724) (lf 193520556802136) (lf 193520556802136)) (node (lf 141303956185305) (lf 936823494652952584) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 319523) (lf 1135014320695902262) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 900819985864507438) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 1004399484933111844) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 936836692953399310) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 1098969579281874982) (lf 10134560903)) (node (lf 61026184060967) (lf 1080958478770372632) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465225) (lf 8265006138411358617658) (lf 5436465225) (lf 5436465225)) (node (lf 7449731119) (lf 1098994319904112696) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597698182) (lf 3342703) (lf 140748494700580) (lf 9597698182)) (node (lf 105015777091751) (lf 131952938975272) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385289) (lf 9298276019115222040654) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867093) (lf 828750301493657608) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330428896601853558792) (lf 100067101294627) (lf 17181425724) (lf 10330428896601853558792)) (node (lf 105565935583414) (lf 138550008840238) (lf 105565935583414) (lf 105565935583414)) (node (lf 942183) (lf 1004393985898496014) (lf 942183) (lf 942183)) (node (lf 16980599019) (lf 720654015100207116) (lf 16980599019) (lf 16980599019))) (node (node (lf 30239724216359) (lf 1135014320964337722) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754491495030974873608) (lf 927847081589604398) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 62129453998121) (lf 116009617293350) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440913) (lf 8560036925811680657422) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 936853185627815950) (lf 1106053)) (node (lf 57728185999399) (lf 1135017068199903304) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 1135023662652096558) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255283307) (lf 1044951123436044330) (lf 8255283307) (lf 8255283307))) (node (node (lf 900803497552822404) (lf 3457359) (lf 1044932980823097394) (lf 900803497552822404)) (node (lf 132504104607917) (lf 9150404799263056248856) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 9298167921729048674362) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 17181597886) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1225023082331209736) (lf 3219847) (lf 140748897353770) (lf 1225023082331209736)) (node (lf 31339772715033) (lf 1135007169977434152) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 950357387037261832) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 7674593206973476683784) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161560200) (lf 138550009159804) (lf 1153052362060709992) (lf 7969822190145161560200)) (node (lf 869299194036617376) (lf 954868685662224448) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852597349) (lf 1062972117538930708) (lf 7852597349) (lf 7852597349)) (node (lf 140754468897004) (lf 1153011673955860492) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 747685509006147604) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 1080987068958376032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027366541) (lf 7600923349557583544374) (lf 14027366541) (lf 14027366541)) (node (lf 13429788193594314408036) (lf 950367285326413872) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3318163) (lf 134153170583668) (lf 11476787339)) (node (lf 16308986035) (lf 7822320290746845429784) (lf 16308986035) (lf 16308986035)) (node (lf 1098995421161226388) (lf 9150539929242110165056) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057856689) (lf 140753864646772) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876947) (lf 878301993096364056) (lf 140750240481328) (lf 10268876947)) (node (lf 136901614297241) (lf 927851479636181032) (lf 136901614297241) (lf 136901614297241)) (node (lf 2056395) (lf 1004380791624548364) (lf 2056395) (lf 2056395)) (node (lf 66528440295481) (lf 6789203534629336137736) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10738630796) (lf 878307492667850806) (lf 10738630796) (lf 10738630796)) (node (lf 11953940565910645915652) (lf 1008922876307046484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 122609506451536) (lf 16443547845) (lf 16443547845)) (node (lf 1157563659344281824) (lf 140746884087820) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11074183301) (lf 3227961) (lf 140748495519780) (lf 11074183301)) (node (lf 130304007577741) (lf 1008889885857480728) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 8855392018564662329398) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484269) (lf 1071979318806954034) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301723147) (lf 3228009) (lf 140753461575790) (lf 5301723147)) (node (lf 134152768077972) (lf 9298167903037351002136) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728711) (lf 9150593976835685220424) (lf 1728711) (lf 1728711)) (node (lf 8255332403) (lf 6789041405042750504968) (lf 8255332403) (lf 8255332403))) (node (node (lf 3691192343) (lf 13087637544) (lf 140750240497714) (lf 3691192343)) (node (lf 855786745484361882) (lf 1117024657037197352) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345441441) (lf 122608298328076) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445854497302812360888) (lf 140750240153608) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1368227) (lf 900822184887869498) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 1080963973643681838) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 122608298524708) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 6493992582353198022670) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 936842191719497770) (lf 11208351879)) (node (lf 61026049810447) (lf 837753097467314200) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192777) (lf 7600959380553625829434) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796814) (lf 14966833212) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13825597574) (lf 3482023) (lf 8781695104366632828964) (lf 13825597574)) (node (lf 105015642841255) (lf 102258474074152) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 9298239993616737894484) (lf 8120967257) (lf 8120967257)) (node (lf 13724918087124272316500) (lf 1044923083607834632) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10330573028832560988168) (lf 102266125443130) (lf 140753326932028) (lf 10330573028832560988168)) (node (lf 12819316918) (lf 927841590339813430) (lf 12819316918) (lf 12819316918)) (node (lf 1925349) (lf 1004399483456716814) (lf 1925349) (lf 1925349)) (node (lf 1135045111048913082) (lf 855762003921321996) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 88859811120682653817520134) (lf 954870336271843392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 1116998268757737518) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 1044957720237375526) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195157) (lf 7674611224670521081870) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 8707800029585975410702) (lf 1597573)) (node (lf 57727649128485) (lf 1080977173353726030) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 1117024657037197358) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1071979318270083114) (lf 7181262891) (lf 7181262891))) (node (node (lf 109961364447364) (lf 3391829) (lf 1044936279357980728) (lf 109961364447364)) (node (lf 131954281685164) (lf 7600896311467144855576) (lf 131954281685164) (lf 131954281685164)) (node (lf 1744981) (lf 7600959383852160712768) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 140751650029648) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3422740499) (lf 3506557) (lf 1153049059365027882) (lf 3422740499)) (node (lf 66524816023593) (lf 954865381221548072) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007699) (lf 1004403881100640264) (lf 1007699) (lf 1007699)) (node (lf 8121147447) (lf 6494019600652427411464) (lf 8121147447) (lf 8121147447))) (node (node (lf 483355) (lf 109962102112302) (lf 483355) (lf 483355)) (node (lf 1153027619828400288) (lf 1135012670757371968) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7315693637) (lf 122606687879206) (lf 7315693637) (lf 7315693637)) (node (lf 25636552814) (lf 6789194529629104635916) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 7674638249566820237332) (lf 2483134469)) (node (lf 837764100167843978) (lf 1135030264486920288) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114362766885004) (lf 9298023804341949300790) (lf 114362766885004) (lf 114362766885004)) (node (lf 139104396091627) (lf 1044957720908464176) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3473761) (lf 1044949473497514064) (lf 1155085)) (node (lf 12416606373) (lf 9298059816646293913624) (lf 12416606373) (lf 12416606373)) (node (lf 680007) (lf 9150666030031676768320) (lf 680007) (lf 680007)) (node (lf 141303419314385) (lf 6051162634893771505672) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295408787) (lf 900827138058944536) (lf 8781587024572645507120) (lf 14295408787)) (node (lf 136902151184537) (lf 1117002666804314152) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321749) (lf 1004393985764278284) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466033208) (lf 855785093397413896) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 19193315342) (lf 927848737836482614) (lf 19193315342) (lf 19193315342)) (node (lf 117111478853765) (lf 1080987067414872160) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 130856850292846) (lf 7449944167) (lf 7449944167)) (node (lf 1157561459784024256) (lf 8781587004781436207116) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1105927) (lf 3506491) (lf 828753601639153702) (lf 1105927)) (node (lf 8707655931444491223180) (lf 94568200912920) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 9150593966940080570422) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211047) (lf 122608298688568) (lf 7584211047) (lf 7584211047))) (node (node (lf 385039) (lf 3195245) (lf 8560036937906308562980) (lf 385039)) (node (lf 31339772796967) (lf 11543101480) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023647) (lf 9298276015816687157320) (lf 2023647) (lf 2023647)) (node (lf 16846348531) (lf 1152999579059339272) (lf 16846348531) (lf 16846348531))) (node (node (lf 10268893331) (lf 109955994943523) (lf 1044936275599523896) (lf 10268893331)) (node (lf 1126002723126591642) (lf 102266124582958) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214564909216) (lf 1044957718492545036) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445854496202495295672) (lf 8781587002582412951560) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1315073083908046852) (lf 927848738104918074) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 57729259986953) (lf 900822184887795758) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 140752454975524) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 8560027918612425900046) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 828759099197292592) (lf 7305658333200028598407)) (node (lf 11142328842871013425166) (lf 954846689523777560) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14027448521) (lf 9150485882748046737466) (lf 14027448521) (lf 14027448521)) (node (lf 131957436235982) (lf 129757338239036) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5435940877) (lf 3195253) (lf 855780697364103206) (lf 5435940877)) (node (lf 105015642742935) (lf 116553870065704) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 9298276029010826690656) (lf 8120901657) (lf 8120901657)) (node (lf 136905641320661) (lf 140748226887688) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 101715094462601) (lf 107215270019136) (lf 140753059168360) (lf 101715094462601)) (node (lf 175926223011888) (lf 1116992774689718326) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925351) (lf 122608298344462) (lf 1925351) (lf 1925351)) (node (lf 68727329366077) (lf 738678309214519308) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 126456052375714) (lf 1116999922857476160) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595147913) (lf 1008916274136809518) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 140752454991910) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375385) (lf 7674638246268285353998) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 8707908115977032499214) (lf 1597575)) (node (lf 31339370061833) (lf 1080980471888609364) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663115) (lf 7379535399074901999670) (lf 1663115) (lf 1663115)) (node (lf 16846282987) (lf 950357389721616432) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 3359063) (lf 12751994940) (lf 2885787659)) (node (lf 11289668611578869858322) (lf 9150422813661565763608) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762089264516544363790356) (lf 9150485886046581620800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 1071984269629177960) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7674674293757002055728) (lf 7748434236364146507923)) (node (lf 11511308769138242404392) (lf 1135009369000722472) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1007643) (lf 936823494854443016) (lf 1007643) (lf 1007643)) (node (lf 974903) (lf 6567833598545164107784) (lf 974903) (lf 974903))) (node (node (lf 12550627475) (lf 123151745138723) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1080973873275338824) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 122607358967856) (lf 6778560549) (lf 6778560549)) (node (lf 141304224751809) (lf 8707655913298387664908) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 747687708834709540) (lf 4630814725)) (node (lf 97318390292645) (lf 1135043458626453624) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 9150485880549023481910) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 140751649767472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988683) (lf 3162467) (lf 140751448309840) (lf 11610988683)) (node (lf 16443138213) (lf 9150512885654113337368) (lf 16443138213) (lf 16443138213)) (node (lf 581655) (lf 8855365006862502707272) (lf 581655) (lf 581655)) (node (lf 9445818464107210014928) (lf 855760904141242376) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268876933) (lf 1008913529116033048) (lf 8781695110963702595632) (lf 10268876933)) (node (lf 33539064422427) (lf 1135020364117164072) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827023) (lf 1004399483322499084) (lf 1827023) (lf 1827023)) (node (lf 141303956299961) (lf 8707691939896383438856) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15101075617) (lf 1080963977066709046) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 1135039059036438640) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 17181696160) (lf 7449927719) (lf 7449927719)) (node (lf 3195139) (lf 792721504877281294) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3277117) (lf 936839992696242214) (lf 4764852231)) (node (lf 26941189349415) (lf 900814493675225112) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 9298276005921082507318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960527) (lf 1062965522885083192) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723147) (lf 3342701) (lf 7674638258362913259556) (lf 5301723147)) (node (lf 93696104703966975552176150) (lf 109962706092072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023575) (lf 8855446074954330406990) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 747685508200841224) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 138546786926627) (lf 140750240546872) (lf 12282159239)) (node (lf 173731159187514) (lf 116559775957038) (lf 173731159187514) (lf 173731159187514)) (node (lf 876645) (lf 140751649472524) (lf 876645) (lf 876645)) (node (lf 1007731) (lf 1153049057083326472) (lf 1007731) (lf 1007731))) (node (node (lf 11611185285) (lf 1080966172666970147) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 1080966172666970158) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227497) (lf 1004399485067329574) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260685) (lf 6494001589552452780046) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2751668233) (lf 3342663) (lf 936845490254381104) (lf 2751668233)) (node (lf 4362477615) (lf 1134990677302951960) (lf 4362477615) (lf 4362477615)) (node (lf 132505178595529) (lf 8855364999165921312826) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 17181597756) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3288440841) (lf 3252619) (lf 7674674288259443916838) (lf 3288440841)) (node (lf 9076653869361651925142) (lf 837769590141796392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368537) (lf 122606285029384) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028069) (lf 7674584199774221926408) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 119307280490633) (lf 123156846370912) (lf 1153049061109858372) (lf 119307280490633)) (node (lf 141300197744825) (lf 927843789363068986) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 1062972117136277518) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675216444) (lf 104464343203852) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 26940786663461) (lf 954873077803057187) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 954876376337989678) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579048063176) (lf 950360687853895722) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522841) (lf 1153018271159943182) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 1044913185855340558) (lf 155655)) (node (lf 26940786663433) (lf 1080973874818842696) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906121) (lf 1008922871206674478) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621449416) (lf 950367284923760682) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 110511187370119) (lf 3244363) (lf 140749300826160) (lf 110511187370119)) (node (lf 7583703081) (lf 7822239225953552613400) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353737) (lf 9298113878533520130106) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 129757338910828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080049508360) (lf 3473785) (lf 8560226090190170095654) (lf 1225023080049508360)) (node (lf 35737953558569) (lf 1008906378532012072) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564270233) (lf 1004396184519131144) (lf 14564270233) (lf 14564270233)) (node (lf 16980549861) (lf 1153011673687425032) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576596) (lf 136350985904248) (lf 1153051260938453072) (lf 7969822190145161576596)) (node (lf 141300197695665) (lf 1135009372222488634) (lf 141300197695665) (lf 141300197695665)) (node (lf 8929278100447367282850) (lf 950352989795991572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140754468946164) (lf 6789140486433576091660) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 9003083042754686468110) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 1080987063388209187) (lf 32438747488267) (lf 32438747488267)) (node (lf 13624713357) (lf 9150422830154240180278) (lf 13624713357) (lf 13624713357)) (node (lf 9224444023324234301610) (lf 122607358148656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3391835) (lf 127556100817000) (lf 10403029131)) (node (lf 12282388627) (lf 9150449835259330035736) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 9150512907644345892928) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507191877809) (lf 140753327775852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981044251920580612) (lf 107213927677976) (lf 1044931877553012784) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 1080969471201902632) (lf 16711622839) (lf 16711622839)) (node (lf 1728715) (lf 1071979315988381704) (lf 1728715) (lf 1728715)) (node (lf 16577781943) (lf 8560081958509419560968) (lf 16577781943) (lf 16577781943))) (node (node (lf 10738679956) (lf 136352529055790) (lf 10738679956) (lf 10738679956)) (node (lf 55531042021381) (lf 1080977171810222158) (lf 55531042021381) (lf 55531042021381)) (node (lf 16443613413) (lf 14161526944) (lf 16443613413) (lf 16443613413)) (node (lf 141303956250817) (lf 7674674273965792755724) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 1044925284241702948) (lf 10000375941)) (node (lf 130303739125901) (lf 864774695634141208) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920481182758551566) (lf 9150512902146787754038) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484325) (lf 122608298639410) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 3342691) (lf 1071986464424575084) (lf 1171471)) (node (lf 16443023509) (lf 9298113859841822457880) (lf 16443023509) (lf 16443023509)) (node (lf 1777863) (lf 9150539933640156676168) (lf 1777863) (lf 1777863)) (node (lf 1990771) (lf 6051171642093026263048) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 1134990677303123992) (lf 1153055656837546032) (lf 1237015)) (node (lf 105015911276715) (lf 1080987063388209192) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556802128) (lf 116007872462860) (lf 193520556802128) (lf 193520556802128)) (node (lf 141303956185273) (lf 140746615652360) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 352291) (lf 864793393975787578) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 927841584031383598) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 1004400584444756004) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 1071944681774759950) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 140748629737510) (lf 11208302727)) (node (lf 61026184060943) (lf 1116987275789402136) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192783) (lf 8855301948771138011194) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 140751649833016) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 113259295359110) (lf 3375473) (lf 936853187104210980) (lf 113259295359110)) (node (lf 135802505339063) (lf 136350985551912) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901717) (lf 8855446078252865290324) (lf 8120901717) (lf 8120901717)) (node (lf 66528306045013) (lf 87970057519112) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330573011789929414664) (lf 100067102187574) (lf 140750642249788) (lf 10330573011789929414664)) (node (lf 105565935583414) (lf 837769597792239670) (lf 105565935583414) (lf 105565935583414)) (node (lf 942187) (lf 950352989393338382) (lf 942187) (lf 942187)) (node (lf 16980598971) (lf 6493893502061884063756) (lf 16980598971) (lf 16980598971))) (node (node (lf 88858040197222780681601030) (lf 900827140743299136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754527523827993837576) (lf 954868679756480558) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500509225) (lf 122606687060006) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457297) (lf 8707610878401625505806) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1071961174449176590) (lf 1138821)) (node (lf 57727112241161) (lf 1135017070347386952) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 1080987063388209198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742795) (lf 1044957720505810986) (lf 7315742795) (lf 7315742795))) (node (node (lf 109960357789828) (lf 3490127) (lf 140749435043890) (lf 109960357789828)) (node (lf 12886352044) (lf 9297978751853001097240) (lf 12886352044) (lf 12886352044)) (node (lf 1728707) (lf 9150666026733141884986) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 17181696190) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 3375485) (lf 936853187506864170) (lf 1204243)) (node (lf 66524279136297) (lf 864793387331960872) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007709) (lf 1004400582565707784) (lf 1007709) (lf 1007709)) (node (lf 8121147507) (lf 8560036922513145774088) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269787) (lf 102258474074147) (lf 1153055660595642472) (lf 1269787)) (node (lf 1153027620231119024) (lf 1008911881190768704) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258181) (lf 140752454844436) (lf 7047258181) (lf 7047258181)) (node (lf 210014909153390) (lf 6494001588452941152268) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 792721505279934484) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 1117015863829921888) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15906513037) (lf 7822284278442500816950) (lf 15906513037) (lf 15906513037)) (node (lf 1639371844329750628) (lf 1004410480854859824) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11476885643) (lf 3375457) (lf 17181425824) (lf 11476885643)) (node (lf 102816619585683) (lf 8265042148516679974936) (lf 102816619585683) (lf 102816619585683)) (node (lf 729159) (lf 9298113881832055013440) (lf 729159) (lf 729159)) (node (lf 141303419347153) (lf 140753864745076) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268876947) (lf 837759151089598488) (lf 7674728336952530599984) (lf 10268876947)) (node (lf 12953526425) (lf 954873077803057192) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 1004384090159480844) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 7674647250169005228040) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 157231907782670) (lf 900827140072210486) (lf 157231907782670) (lf 157231907782670)) (node (lf 14295834821) (lf 1080980470345105492) (lf 14295834821) (lf 14295834821)) (node (lf 16443547813) (lf 127557510103144) (lf 16443547813) (lf 16443547813)) (node (lf 1157563659344281792) (lf 936853185493598220) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 765703206855852070) (lf 13221666949)) (node (lf 130303739076749) (lf 1080947480969150488) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 9150539923744552026166) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368016167084) (lf 140752455090226) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 122887) (lf 3309929) (lf 140753864228980) (lf 122887)) (node (lf 134152365310100) (lf 9150666008041444212760) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023635) (lf 9298167929425630068808) (lf 2023635) (lf 2023635)) (node (lf 16577896691) (lf 855762003652886536) (lf 16577896691) (lf 16577896691))) (node (node (lf 188435) (lf 100059182333987) (lf 1153029268692303922) (lf 188435)) (node (lf 1126004372998078634) (lf 1135039055815114792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 141302345375905) (lf 1004410478438940684) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445854497302812229816) (lf 7674728314962298044424) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1400995) (lf 900827140340645946) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 1116992771199516718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 1044957720103157796) (lf 16577781927) (lf 16577781927)) (node (lf 3416479) (lf 6789140487533087719438) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 1044928582776586282) (lf 13355835527)) (node (lf 61026049777679) (lf 864774695634190360) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 7822320309438543102010) (lf 6510223433) (lf 6510223433)) (node (lf 131957436268774) (lf 122609505796156) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 113259295359110) (lf 3506545) (lf 1153049058962374692) (lf 113259295359110)) (node (lf 105015642841239) (lf 105557411610664) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288921) (lf 9298276022413756923988) (lf 6510288921) (lf 6510288921)) (node (lf 13724936101522781798484) (lf 1062937482117349384) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330573028832560971784) (lf 102266124656698) (lf 140753461166140) (lf 10330573028832560971784)) (node (lf 1581121) (lf 954863188104085558) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1004400582968360974) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 7674485122781442850828) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952352403462) (lf 1008913531800387648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1135012667535654958) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 1062972118746890278) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227925) (lf 6789194530728616263694) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 8781587005880947834894) (lf 1138823)) (node (lf 31338833158153) (lf 1117005970372755534) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328513094792527882) (lf 1135039055815114798) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 1098994318964588586) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3424597) (lf 1062950677867495480) (lf 1138699)) (node (lf 16107700401) (lf 7822257240352062128152) (lf 16107700401) (lf 16107700401)) (node (lf 64327672045589) (lf 7822320312737077985344) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192107241) (lf 140752455336016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 3359103) (lf 828759092486406192) (lf 10134659219)) (node (lf 66524816023577) (lf 1008908577555300392) (lf 66524816023577) (lf 66524816023577)) (node (lf 679963) (lf 116007604027400) (lf 679963) (lf 679963)) (node (lf 974963) (lf 6789167505832317108232) (lf 974963) (lf 974963))) (node (node (lf 1269907) (lf 109964249595950) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 927851485944463432) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 116009886548010) (lf 7315693605) (lf 7315693605)) (node (lf 210014909153390) (lf 792710504258076684) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 140747420958740) (lf 4630618117)) (node (lf 1053944578930204834) (lf 1117024662070427760) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 129756332376204) (lf 7600959378354602573878) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175177963) (lf 1062965522348212272) (lf 16175177963) (lf 16175177963))) (node (node (lf 147335430619140) (lf 3490145) (lf 1062963872007028816) (lf 147335430619140)) (node (lf 12416606357) (lf 7822347312344609701912) (lf 12416606357) (lf 12416606357)) (node (lf 974931) (lf 9298239982621621616704) (lf 974931) (lf 974931)) (node (lf 141303419314353) (lf 6493884492663606050824) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268876933) (lf 927848735823216664) (lf 9002947953457562779696) (lf 10268876933)) (node (lf 1116998273120780440) (lf 1135017065582231592) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8389402717) (lf 950352989259120652) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543862660726840) (lf 7231952413996934955016) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 157231907782670) (lf 954863187500105782) (lf 157231907782670) (lf 157231907782670)) (node (lf 15369674949) (lf 1117015864433901664) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 134155385176180) (lf 7047274567) (lf 7047274567)) (node (lf 9482761497348356702400) (lf 1153035863212032012) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1006706695) (lf 3178813) (lf 91270203015206) (lf 1006706695)) (node (lf 1062946280693907596) (lf 819749700382408728) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8191291231262545068174) (lf 9298167919530025418806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 1004417078461595704) (lf 7584211023) (lf 7584211023))) (node (node (lf 647183) (lf 3244397) (lf 8781397866791225835556) (lf 647183)) (node (lf 31339772698647) (lf 100067101294632) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826967) (lf 8855392031758801862734) (lf 1826967) (lf 1826967)) (node (lf 16577880243) (lf 6789068426640514777096) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 113262784528424) (lf 140749836877880) (lf 10268893319)) (node (lf 68723839311931) (lf 105564659515438) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564843680) (lf 1062972117002059788) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056315) (lf 9002947931467330224136) (lf 2056315) (lf 2056315))) (node (node (lf 1315106069458231330) (lf 954870335869190202) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 57729796874309) (lf 927843783054671918) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 950352991003951142) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293449) (lf 8707601871202370748430) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3260741) (lf 96767761154096) (lf 1122313)) (node (lf 1450033) (lf 1008889885857529880) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 9298059835337991585850) (lf 15101206735) (lf 15101206735)) (node (lf 131407344877774) (lf 130856044576828) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3288457225) (lf 3228021) (lf 7674638259462424887334) (lf 3288457225)) (node (lf 135802505322663) (lf 123151745138728) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 9298276037806919712880) (lf 15101272277) (lf 15101272277)) (node (lf 16712114419) (lf 6125057697579801018376) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520954912905) (lf 109964250415176) (lf 140753327603820) (lf 88520954912905)) (node (lf 175926222979120) (lf 1135007173199233078) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990887) (lf 950373880114577422) (lf 1990887) (lf 1990887)) (node (lf 68727329235005) (lf 747685508469276684) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 126455045701766) (lf 1135012670153392192) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035269) (lf 1080973869248479278) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 950356289807319082) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408153) (lf 8560081961807954444302) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 8781695092272004923406) (lf 1204363)) (node (lf 57728186064937) (lf 1117009266760155220) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772278987) (lf 7600896327959819272246) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1004400585250062384) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3424599) (lf 114359947362364) (lf 5033271307)) (node (lf 11289920815357227327522) (lf 9297996766251510611992) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102762974726248130400632852) (lf 9298059838636526469184) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 140753059438696) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 3473791) (lf 8707691961886615994416) (lf 1220629)) (node (lf 11511308765289750265880) (lf 900825483422728232) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12765696388744587329562) (lf 950373879711924232) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 16712130803) (lf 6789194527430081380360) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 123156241842222) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1117002670294368328) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 122607493185586) (lf 15906709733) (lf 15906709733)) (node (lf 141304224686305) (lf 8781442889593360089100) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 792723705108496420) (lf 9463472261)) (node (lf 97318390292621) (lf 94568200863768) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028331806735) (lf 9298059833138968330294) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177957) (lf 140752455073840) (lf 16175177957) (lf 16175177957))) (node (node (lf 11610988677) (lf 3195235) (lf 1062977066146562152) (lf 11610988677)) (node (lf 16443138197) (lf 9298086838244058185752) (lf 16443138197) (lf 16443138197)) (node (lf 974871) (lf 9150512912042392404040) (lf 974871) (lf 974871)) (node (lf 9445818464107210014896) (lf 7674476113383164837896) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14295441557) (lf 1080953530968047640) (lf 1153049059767681072) (lf 14295441557)) (node (lf 67624059232299) (lf 1008922871206674472) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 950357387305697292) (lf 1843297) (lf 1843297)) (node (lf 136905775456441) (lf 8781478916191355863048) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123708011454617) (lf 1080971125167358006) (lf 123708011454617) (lf 123708011454617)) (node (lf 5302198343) (lf 1135043457082949752) (lf 5302198343) (lf 5302198343)) (node (lf 7986798631) (lf 1004393987374891044) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 828750301896310798) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3309885) (lf 1044926383753330726) (lf 2617434119)) (node (lf 26941189349391) (lf 927836091439497240) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 7379562422871689527354) (lf 1712209) (lf 1712209)) (node (lf 7449960495) (lf 1062972119954849848) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154239495) (lf 3162479) (lf 1153019372147982372) (lf 3154239495)) (node (lf 11437512781245968597014) (lf 113261241024552) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9076798002143725928598) (lf 9150593980134220103758) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867123) (lf 765699906710355976) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 819738705199775878) (lf 138546787147816) (lf 8560226100085774745656) (lf 819738705199775878)) (node (lf 173731159212093) (lf 123156845821998) (lf 173731159212093) (lf 173731159212093)) (node (lf 942181) (lf 140752454778892) (lf 942181) (lf 942181)) (node (lf 1007723) (lf 1153051256106614792) (lf 1007723) (lf 1007723))) (node (node (lf 15369347237) (lf 1080966172667043898) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 1116994970222805038) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 1004400584578973734) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293453) (lf 6789149494732342476814) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4899151881) (lf 3375433) (lf 1044931881311469616) (lf 4899151881)) (node (lf 62126769446959) (lf 6863008534118911098904) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353743) (lf 9150512904345811009594) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 17181696060) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5435924489) (lf 3375481) (lf 8560118003799113007142) (lf 5435924489)) (node (lf 9076626847213796245654) (lf 864791188308672552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 1004392885984198664) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028053) (lf 8560027915313891016712) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101715631349897) (lf 123156845822019) (lf 8707908152260916215888) (lf 101715631349897)) (node (lf 106115691323553) (lf 954865387127341114) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925315) (lf 1071979316391034894) (lf 1925315) (lf 1925315)) (node (lf 14020088513050138345532) (lf 936836692819181580) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 31338833174565) (lf 954873083104755784) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 1008919572671741998) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465828) (lf 1004403883382341674) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359007) (lf 855785093800067086) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155659) (lf 3522847) (lf 1071934784022216718) (lf 155659)) (node (lf 57727649128487) (lf 1117002669690388552) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 1080980466318344238) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 950373881993625642) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370117) (lf 3359055) (lf 104465551327282) (lf 110511187370117)) (node (lf 7583834161) (lf 8264961083723387158552) (lf 7583834161) (lf 7583834161)) (node (lf 1080987069898670280) (lf 8855446063959214129210) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695729) (lf 130856850538606) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1225023082331226124) (lf 3506553) (lf 8781695105466144456742) (lf 1225023082331226124)) (node (lf 35737953558553) (lf 1080963973643681832) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711884953) (lf 950356287525617672) (lf 16711884953) (lf 16711884953)) (node (lf 16980549845) (lf 6789149491433807593480) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969822186296669536392) (lf 136350985551939) (lf 8781713156148537688168) (lf 7969822186296669536392)) (node (lf 141300197695649) (lf 900825490133680192) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 1004399483859370004) (lf 1876069) (lf 1876069)) (node (lf 140754468946156) (lf 738667308729532428) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 1089541) (lf 3309867) (lf 1153052356020912142) (lf 1089541)) (node (lf 10994520702000933650442) (lf 1080987066810892384) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15906463885) (lf 9297996782744185028662) (lf 15906463885) (lf 15906463885)) (node (lf 1941613) (lf 116011228856368) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3440987) (lf 129755124072556) (lf 11476770955)) (node (lf 16308953267) (lf 9298023787849274884120) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070630109332) (lf 9298086860234290741312) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419347177) (lf 140753327874156) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1243039678052057092) (lf 107212584632344) (lf 140749300006960) (lf 1243039678052057092)) (node (lf 106115288719513) (lf 1116998268757737512) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 140751649439752) (lf 2056403) (lf 2056403)) (node (lf 1117028513516142774) (lf 8707655911099364409352) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10738679948) (lf 138551552344110) (lf 10738679948) (lf 10738679948)) (node (lf 11953940559313576148996) (lf 1117005968829251662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 14966833312) (lf 15906676933) (lf 15906676933)) (node (lf 141303956119745) (lf 8560117989505461846028) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 1062939682751217700) (lf 11074117765)) (node (lf 97318390243469) (lf 900803493189976088) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758518798) (lf 9298086854736732602422) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 139104127590573) (lf 1044957721042681906) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122891) (lf 3178857) (lf 140753327358060) (lf 122891)) (node (lf 101167016476820) (lf 8855446045267516456984) (lf 101167016476820) (lf 101167016476820)) (node (lf 2023641) (lf 9298113886230101524552) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 6124958618387998687240) (lf 7852679219) (lf 7852679219))) (node (node (lf 204823) (lf 1135014318682636312) (lf 140749434224690) (lf 204823)) (node (lf 105015911211163) (lf 1117015860944044072) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556769360) (lf 122604942229516) (lf 193520556769360) (lf 193520556769360)) (node (lf 136904835801273) (lf 936853185225162760) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 417827) (lf 878307492936286266) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 954863182198259758) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 1004403882979688484) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 140748226936846) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 792727003643379754) (lf 13355786375)) (node (lf 25841409253391) (lf 1135001674298916888) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223439) (lf 9150449853951027707962) (lf 6510223439) (lf 6510223439)) (node (lf 132507192090831) (lf 140752455139384) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113259295359110) (lf 3441009) (lf 140750240383012) (lf 113259295359110)) (node (lf 101717107859607) (lf 138550008840232) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 9150593983432754987092) (lf 5973385241) (lf 5973385241)) (node (lf 68727329300565) (lf 104464343171080) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330573028832560988180) (lf 107214598930486) (lf 140751447654460) (lf 10330573028832560988180)) (node (lf 12886466746) (lf 864791195556511798) (lf 12886466746) (lf 12886466746)) (node (lf 106994141370981130044981282) (lf 1004396184921784334) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16846315707) (lf 6789041407241773760524) (lf 16846315707) (lf 16846315707))) (node (node (lf 88859811120685952419553314) (lf 927848738507571264) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99135754527527676485877768) (lf 1008911876090232878) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820840) (lf 122608298541094) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522833) (lf 9002758783581515202574) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 140750240202766) (lf 1204357)) (node (lf 31339370061861) (lf 954876383787122766) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769480) (lf 1117015860944044078) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 1062965521945559082) (lf 7315742763) (lf 7315742763))) (node (node (lf 900803497552822404) (lf 3539279) (lf 104465953980472) (lf 900803497552822404)) (node (lf 131954281685164) (lf 7084387477402337886232) (lf 131954281685164) (lf 131954281685164)) (node (lf 1990867) (lf 9298239979323086733370) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 1062972120760156228) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 3391869) (lf 140750240432170) (lf 1812111379)) (node (lf 66524279136281) (lf 900822184887795752) (lf 66524279136281) (lf 66524279136281)) (node (lf 761883) (lf 828737103797354504) (lf 761883) (lf 761883)) (node (lf 991351) (lf 8781397851398063046664) (lf 991351) (lf 991351))) (node (node (lf 221203) (lf 107214866432046) (lf 1153052362329145452) (lf 221203)) (node (lf 1153027620231119008) (lf 1080969475228827712) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258149) (lf 122606553661476) (lf 7047258149) (lf 7047258149)) (node (lf 25636585590) (lf 6789149493632830849036) (lf 25636585590) (lf 25636585590)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 104464343269396) (lf 4630585349)) (node (lf 102815948431499) (lf 1117015865977405536) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906414733) (lf 8855301946572114755638) (lf 15906414733) (lf 15906414733)) (node (lf 1639378441399517284) (lf 950373882396278832) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624500363) (lf 3408225) (lf 936856485370658884) (lf 13624500363)) (node (lf 133603213631667) (lf 8855337958876459368472) (lf 133603213631667) (lf 133603213631667)) (node (lf 974937) (lf 8855446067257749012544) (lf 974937) (lf 974937)) (node (lf 141303419347121) (lf 5239505895649074839560) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 117108257235091) (lf 878304192119652376) (lf 8560226095687728234544) (lf 117108257235091)) (node (lf 16711688377) (lf 1008916274136809512) (lf 16711688377) (lf 16711688377)) (node (lf 2056347) (lf 122606285062156) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164312) (lf 1153019370268934152) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 19193348118) (lf 927841584031383587) (lf 19193348118) (lf 19193348118)) (node (lf 15369576645) (lf 1117009267364134996) (lf 15369576645) (lf 15369576645)) (node (lf 15369543845) (lf 127558315409512) (lf 15369543845) (lf 15369543845)) (node (lf 1157563659344150720) (lf 140750240186380) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 792724804620124198) (lf 13221798021)) (node (lf 792728653582860428) (lf 1116976278524985368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 113813078204559) (lf 9298113876334496874550) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 116010825252920) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 3342697) (lf 6789149506826970382372) (lf 3154239495)) (node (lf 134152767963284) (lf 9298239960631389061144) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728663) (lf 9150666034429723279432) (lf 1728663) (lf 1728663)) (node (lf 16846332147) (lf 7674485120582419595272) (lf 16846332147) (lf 16846332147))) (node (node (lf 188423) (lf 100066497314856) (lf 1153049059901898802) (lf 188423)) (node (lf 1126004372998078618) (lf 1135043453861691432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564909264) (lf 950373879980359692) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 9187586568371679461560) (lf 8560226073697495678984) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1466531) (lf 927843783054671907) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 1135007169977434158) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1062972118612672548) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 738668408241160206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 140748898172970) (lf 11208417415)) (node (lf 11142049619144025096206) (lf 900803493190025240) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 7583965257) (lf 8265042167208377647162) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796814) (lf 127558314950716) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1006739465) (lf 3539313) (lf 1153014974235623462) (lf 1006739465)) (node (lf 135802505322675) (lf 109955994992680) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901705) (lf 9150666047623862812768) (lf 8120901705) (lf 8120901705)) (node (lf 13724936103172250566740) (lf 1071944681372106760) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 84122774184073) (lf 107214867365946) (lf 140753863868476) (lf 84122774184073)) (node (lf 35738222010417) (lf 1008906383632629814) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 1004403881503293454) (lf 1876163) (lf 1876163)) (node (lf 68727732084797) (lf 8781289767206029213708) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 127005875298439) (lf 1080969474624847936) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035271) (lf 927851479636181038) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 1071979318001647654) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277077) (lf 855780695753490446) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 9002947934765865107470) (lf 1204359)) (node (lf 57728185999397) (lf 1135020368882270286) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695947) (lf 1135043453861691438) (lf 1695947) (lf 1695947)) (node (lf 16846266603) (lf 140751649718314) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3490133) (lf 1071957877122252856) (lf 1006739467)) (node (lf 131954281685164) (lf 8264979098121896673304) (lf 131954281685164) (lf 131954281685164)) (node (lf 64327135043605) (lf 8265042170506912530496) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1062977069569114216) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013707411) (lf 3383707) (lf 855785096081768496) (lf 12013707411)) (node (lf 66524279021593) (lf 1080966172666970152) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007691) (lf 122604673794056) (lf 1007691) (lf 1007691)) (node (lf 7986896951) (lf 7674611221371986198536) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269899) (lf 113262784528430) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 954873083708735560) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 122606956314666) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751857) (lf 7674638245168773726220) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483200005) (lf 3195187) (lf 140750240251924) (lf 2483200005)) (node (lf 1053936882281627786) (lf 1135039060579942512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 129755929673868) (lf 8265042165009354391606) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104127639725) (lf 1062972119417978928) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11610988683) (lf 3514795) (lf 1071971071261786192) (lf 11610988683)) (node (lf 16443187379) (lf 8265069170114444247064) (lf 16443187379) (lf 16443187379)) (node (lf 679959) (lf 7822347338732888768584) (lf 679959) (lf 679959)) (node (lf 132506789224625) (lf 6789032397843495747592) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253525) (lf 954852741401444376) (lf 1153035865627951152) (lf 1253525)) (node (lf 1531963) (lf 954876376337989672) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 1004396184787566604) (lf 8389369941) (lf 8389369941)) (node (lf 13872496542763149099064) (lf 7674674271766769500168) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12953329817) (lf 954870335600754742) (lf 12953329817) (lf 12953329817)) (node (lf 14295801989) (lf 1135030262943416416) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 17181179987) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 1153049057351761932) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3195197) (lf 104464746020902) (lf 2617319431)) (node (lf 1062944631225090188) (lf 837764098891923480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297806) (lf 9150666024534118629430) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210991) (lf 1044951124375568440) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3260781) (lf 1153012775078117412) (lf 5301985295)) (node (lf 30239992635415) (lf 102266124582952) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023623) (lf 9150539936938691559502) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 7674512142180183867400) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 131954482479144) (lf 936853188446388280) (lf 12282175639)) (node (lf 173727132655674) (lf 109962706092078) (lf 173727132655674) (lf 173727132655674)) (node (lf 9445746397715736690848) (lf 1071979316256817164) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1024123) (lf 1153035862943596552) (lf 1024123) (lf 1024123))) (node (node (lf 10773348921001831055364) (lf 1008908577555300387) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120437257) (lf 954865381221548078) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 1004396186532397094) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178765) (lf 8781388847497343172622) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666164743) (lf 3293509) (lf 104465417109552) (lf 22541666164743)) (node (lf 35737416622121) (lf 1080947480969199640) (lf 35737416622121) (lf 35737416622121)) (node (lf 16174948559) (lf 7822347331036307374138) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 130856849883196) (lf 1974385) (lf 1974385))) (node (node (lf 5435940873) (lf 3277173) (lf 1153019372282200102) (lf 5435940873)) (node (lf 7010591510958326464662) (lf 131948911902760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 1004379691844468744) (lf 14564368585) (lf 14564368585)) (node (lf 16980549875) (lf 6789140484234552836104) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715631349909) (lf 116559776604244) (lf 140753461821550) (lf 101715631349909)) (node (lf 106115691389105) (lf 864793394579767354) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 1004417075643023374) (lf 1892547) (lf 1892547)) (node (lf 68726792364093) (lf 792721504743063564) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1035927981061849222) (lf 1135014321366990912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 1117002666804314158) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 1004399485335765034) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424537) (lf 8707655914397899292686) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335435) (lf 3162411) (lf 1153049057485979662) (lf 1335435)) (node (lf 57727649128457) (lf 1117009268907638868) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893197963) (lf 7822257256844736544822) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 950360688256548912) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3473751) (lf 127554087092284) (lf 2885804043)) (node (lf 11289920813158002606098) (lf 7379562404179991855128) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974708232082422267924) (lf 7822347334334842257472) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074417) (lf 1071986468652433516) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46730922074131) (lf 3506559) (lf 1153022671488221232) (lf 46730922074131)) (node (lf 11511308769138242289688) (lf 927847081589604392) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1827019) (lf 1004417075240370184) (lf 1827019) (lf 1827019)) (node (lf 16712130791) (lf 792708305234821128) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805797013) (lf 123151745310766) (lf 10805797013) (lf 10805797013)) (node (lf 1663171) (lf 1135017068803883080) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 116010826072120) (lf 16443580645) (lf 16443580645)) (node (lf 141304224686273) (lf 1153018271025725452) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10000343173) (lf 3326259) (lf 828752502127525924) (lf 10000343173)) (node (lf 130304007577771) (lf 83565971046424) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197556295) (lf 7822347328837284118582) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980517101) (lf 950360688390766642) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155205) (lf 3228003) (lf 1071984265401319528) (lf 1155205)) (node (lf 12416491669) (lf 8265096191712208519192) (lf 12416491669) (lf 12416491669)) (node (lf 12618104419557378146326) (lf 9298086864632337252424) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 8892402629997261095088) (lf 8559919828922833928200) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220741) (lf 1080971123154092056) (lf 8781713125362212110384) (lf 1220741)) (node (lf 11585104750433446281242) (lf 1080980466318344232) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1585320401323098192) (lf 1004400582834143244) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956283625) (lf 9002839845076273135624) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 123158188531864) (lf 1116999922186387510) (lf 123158188531864) (lf 123158188531864)) (node (lf 6912811079) (lf 837769590141796398) (lf 6912811079) (lf 6912811079)) (node (lf 6912794663) (lf 950352990869733412) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 87970460172302) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3326269) (lf 1062940782262845478) (lf 4765048839)) (node (lf 61026184060971) (lf 954857689203769368) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412361) (lf 7600923351756606799930) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927759) (lf 1071972722139840568) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301723143) (lf 3211631) (lf 7674674287159932289060) (lf 5301723143)) (node (lf 105015777091763) (lf 116559775957032) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 9150666037728258162766) (lf 1777753) (lf 1777753)) (node (lf 66528306159701) (lf 792721504474628104) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1253401) (lf 138551552344104) (lf 1153049060304551992) (lf 1253401)) (node (lf 106115691405495) (lf 131952938975278) (lf 106115691405495) (lf 106115691405495)) (node (lf 827427) (lf 122606285078542) (lf 827427) (lf 827427)) (node (lf 1007675) (lf 1153052355618258952) (lf 1007675) (lf 1007675))) (node (node (lf 1026915284114751620) (lf 1080971125435793466) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 1135009369000722478) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 950360687585460262) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326221) (lf 747675607495917582) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4899282953) (lf 3424585) (lf 1062946279820984368) (lf 4899282953)) (node (lf 7583703087) (lf 7084369463003828371480) (lf 7583703087) (lf 7583703087)) (node (lf 15101206729) (lf 9298086856935755857978) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913489) (lf 122608701390916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219405) (lf 3408249) (lf 1044926379994873894) (lf 5436219405)) (node (lf 9076653869361651826838) (lf 900819985864507432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 950350789967396872) (lf 16711950553) (lf 16711950553)) (node (lf 16980582645) (lf 8707601867903835865096) (lf 16980582645) (lf 16980582645))) (node (node (lf 119307817394313) (lf 123158389948512) (lf 8781695128555888640080) (lf 119307817394313)) (node (lf 141300197744817) (lf 1008908582655885370) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 1099000914155307022) (lf 1925283) (lf 1925283)) (node (lf 141304224768245) (lf 1044923083876270092) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 22542605918217) (lf 954873077803057219) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 1080977167783411758) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110461640) (lf 116009885728810) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408159) (lf 7674674275065304383502) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p41802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490a92cc06b03e9495e75e88f31e4603c47675255921620c2927d1d511e63c8c0e4924f066e495c785925503ea005403586731d9e09947a9525791e63c8c0e4826304c23d4c76780ab0ce549564798f23039215cc2e582391ea602ac1328ecea4a70b441698f0b24a307c40f980150ae608e2927d1d5249a090475e88f30b5a090c9238f2303920b1416082bb1dae3cdc796803106de071c088835710aa215c42c87b90f7a1efc41a88c90fda48dc150812305a20b4c2ae856306160c3c78585e703e6171c7a7524da3aa16b44798f230392077c16282c10576003476b8f371e5a0dbc0e3924b06ae21543dc923f106a3c2c1699236a497072419b8232a3ab16b44798f2303923c5c0e288db23aa077c16082bb008e3cdc7968f431d7a0dbc19c9232a3ab236c78b81c511e63c8c7a191d5242a207c16087b91e6e2154903c36f06ad475678b8339240d236e78b88f31e46475412e88db00d63b3a46dcf1711e63c8c0e491d504be07d42e58f528f971f2c46d5243a4860a22924c9091029491e7a88f230cee1a1c8cb8f4f1eae49162e0873f0bf9490e41981e710331efc40c48c58ace1f2c46252418c1e08a291dc6770cd948b630a866ca447161401281ef0b0a0094392815b05fd485690a82291d7a183c1268f50a42b026c113520b902e242c41048f3a42a072447992211e2e3d1c90581df001607c41758f2d24460ce47a15223a42a23cc9108f171e8e072490581df001607d42e58f530c2207c41758f2d008e3af404d82d12482488c76b923710721efc411822ca417488c76b85ad1eaa485447992090b46102c916920b1e6e3d3c39685870ad2488478b92411e9a00e41ca81c903e607d4029806b1d9e027c7a382eb1e5a044436380090dd648ec3db5221839248fc0ef85690ad64882920d215039207140e38f171e5a48fc0ef85690ad607cc1518234a47f002c00681f50ae608da91ec8352477242447852398c3208da91bc111053520ee3e1883a91e723cc7a35235808e077a919c09b06ae089c918d22510a948a60e481de91e723cc7aa92290b5a48540e481df008e013c21c52299eae4854914520785763cb2479cf0b242a07247a388f31e9e168c90481df008e10e43559206a45f48943eb48f3a42a3d1c7a188f30ee63d447ab922986fe48a2479d21524163cdc396858b24463b5c10585b711e617ac1e7922d0dde23dc3e188750bce1b6c9118ed7245e3d341ca8039075548be7a392231a3a0e6c02785af0772129c27c84f50cee3d5c1bf87b2a45b124c24b8f4d24570e6c02785af077123ce90a920b1e6e1cb42c588c90f7a215c46988f30dd21594915862f1ea148ae7a1835d06da3d5c914c6af05251fc627c84a88f8f1f1c3f852259212207a911d2150392012c9118f510b52077a41bc817121620da911d223244a3af2913c0a7046d48960d18ee8a447485490480b30c4e10e2910c1f5002a08da90fc4c905fd487620d8434a437470c0d4521584923d447a182471d7a08ec78b809b0c1e485476b92131e5a0aec7aa85911eaa1dcc76b80310136183c3179219816a23643eec8ab0fb9485e27b84a6a42700c404d81c52425485630781c5057e0ae41628f371e5a3d5419c85910ee61b1c116881f10461ee43df885511e220e41ac86e906120a72909c339045a47f68fe881ea4231f64907c8fb10e547f63dc91fca41707249048f4d24160034013804b1dae0acc1608f2d1eaa3d0c0e381110d8e125c09387e90f7220d41508337067208cc78b520d813602d2905d2091e9a07240ef82bf05660b042b585870b523b5c7968f551e863d440888497038e1b1c3b986ed11e21ee441a82a1066e0ce411a8f16a413072402785af03bd481e149837d1dd1481646a920391f62032900c06b01c547fe2ca803703b147f63eb80b4917f1efc45f8566a3f7187c11b51f9903e242446851f789ea15428fac1c500b2099c0f451f38fc247c648b87fc81d712fc4008903113903a6074801501d547be1898309062a290253fc30d062e29fa8f6c0570b6e07a28f5c1db027e0b3a8f4c4c30982479e0cb80af0a614796368859f0e11478e7a0872d1ec1478626184c1014a065c0d451df8156186411c51dd8b96185433a51db8e1e1cd48ecc37523af24044818866910323ac44051d59e163c8c12d8f168c0b1acc301c6050ad2180a8e9c27b14ed474613f8b8ea39f14e427f87a30aa546ce29c8475082e11521fcc53b23650fae1fc83eb09b938b630f866e9c5738b471584dc9a9335246a584dca39b188411b51cb86d2372a8e4c61d0cd5471e1a984118ed21d9c2c2440b88221314205461d8c3a186c29851c58a0a061a8e1c195032e00928e0c505031146fe45791bd9222224a8ddc911115d223620f845a8f9f1f3c44651b9897a1e3a8dbc53b0786105c2398454a36b14e423c91b3878611628d8c53908fe153a8d7c7650f1146b620b84308ce7187c11c46718ce615cc33851ab82d646a63fe89170fe5469e1958507031146960c9875f0362468e3c791a1900a0d3645b891e831708cc11b81990c42188c2984183831613240c1434b869a14bc1a5519f8c1e18aa323c5b30c22199231bc6370c8e16128cec4f3061e1cca8cdc4e10a66150a8ccc151035d465e7a98f510cfa3c8a8cac471232713b42a340a989da14fa052c0a5015214c28c8c1c103ad) (q (ReplayFast.packedGroup 6 0x1bc637886fb0b094a3645b8804a5171e642a95289916a22dc48352878ffa4a1648b8862a5070c2484752818eae1dea93fc28f04fa421293ec5a303bd47de29c91f683af00ec0eb527b89ee129293cc3ad094949de18a84f302d549d63ab87908b9f029c8fd45cd8b9e173426e52738c3e19b22b9c57f0ae601940fa5271920e22dc3fc526f8f862022936c59d0bf949ae2d083eb0c01203633b922c8fa31f4440652698a061372933c619046949960e782eb0b8e07ca931c33706ad4986308826b013e08aa92fc01d01c520862e39258902b016413381c1102a07a42ac856103aa493492b48158382205440b89091216202441081d50ab6495a92ec2d106d1496e03484dc90b7238442d5257813e099c11552558d460dfc14a5253901a23ec46a862e815b02b4298524f815608da1d5c39507554936912880890ef22ac43b524ba49220220ecc1c103b1490e21385309e1708047855215884a14c28eac37705293d3633c8f4ca32f1dcc3154f55878e00921d4c395092e0ea278bc25d013e3c5a7a9c1c10b3207527a6c6090c553cb640688fb10b20d5a78bc1c1044d3b5e33b85fc9d7b0fac2ff4d1d8d2a17fa68dc5950c5523e601988f38382163c0ec474b8e96131c3a948cb91f6232a46dc19d0336009240fc5c10c2a1a5433647b9903e1ee442a835c906b208c40c91f48ff715ec33647b78f6e00223f8c36d06cd1fb62e0869b0cd91f6e0e182d305391eee3dd80088fa323ec42c47cd8b661a042f347c78c4214c23dec8fb11a90cf61ca8597092e0eaa092c7ed11f61f62050c4230a61009e3de8f5501423cdc19e812500963b5c3de8f55009e3d3424b8f43004e00340508f3703b60acc79681c70222049c3f487b9106a0a8419c924b1e2d1f0e48488348f7f05ac3b7c7d10ff504967ab87bd1eaa028479b8125067b1b1c19e412581423cdc092833d85663cb2092c1251dae028479b81c702220cf43dc883505420a7c19b82d11e8e0dec1b1455f8a5610d22aec6ed024e1f1c47c433d867a23448cb433d824a3b5c0508f371e861ef47aa81c90b52077c12182b31e2e236c79681c506721b1c08882a1242a07de41c88fb1045049605082bf1e6d02867a187bd1eaa072468e8d1f01423af419e85a9024a156c2ae855f0b16165c7a78f4d2412090c78b88db013608ac40f88230f721efc3eb88390ede3b5c15c8f2d06720a747ab82d105a61a9c0fb8f0a8edf3af404d833b806202d2092c33d0f7a3d544798f231a3a3d5c092804f00963d3476b849706763d3c3538d1d11e63c8c3de8f55024a012c76b804f1e9a125c19d8f4f072a009c7ab833d0b52072468f876f04063c2c0fb85c70bfe0f3c1d48f531e5a0bac7a3476f8096013c0ed84ab15bd0cee025804f043a1cb40ed87f0824b3d0c3de8f551eae0cf42d488f31e460dbc0e48d1d1a3e47541218f1711b6071409282b91e5a1b1c19c9215103e208c3dc87bf105e20e414e82d105a63ba47a38f0b07021dbc0fb8f4f043a2bb20fbc5c703ee17f403780710e861ce426e412581423af419e91d504863c5c04d81c511b63d0c4798f2306de3b5c0189233067604948fe822a8edf19dc3538289043a3d3a309c06d09b904967a187bd1eaa04943ba876f1a361844309851d114a1f3448c8790824b0cf40508ebd11e63c8c7a1836f024a490c8ea824305723c5c76b809b00620d7442d87c30fb602d2921c33d11e63c8c7a1836f0f7a3d54013804f00963d3476b8395092e0d7442c87bf10e623d41d486ef079e1ca43968f4f1eae1a9c301412586061ef4796812523aa012c1654125838e0cf44798f231e860dbc1218f1711b604927a8c07109b90cf64798f231e860dbc3de8f551ea21dcc19e81dd0b220d7442c885b0f7e1f0c47a88d70c5e18c42b29242a48f235c3e1885b06b9465e3de8f551e863d443b9859111e63c8c31786310c0e19dc34391971e9e170433652438dd219dc34391970e523d3c47bc5c10bf91f4e43a849591c223da19ec0a1241210e2050c8f31e463d0c1b787bd1eaa011c8ea8241049a3c5c46d8f51038a1dcc0508ed705723cb4092c339242a48c41ac40a19e86011c8ea824d0f7a3d547a887730b22090478b860f038a236c0598d1b024a125431788d10f72207c90a822b06760cf4050809f0a3a228c3e987e1020904964798f231e860dbc02391d5049a1ef47aa8f510ee607742c882411e2e183c0e288db248608741018f4f1e16491c31588d111aa1ee43df881f0fda23d411586ef0002001c18b8124a48f171c3de8f551e863d443b985910c1e07140e486770bfa1ca437788f10f72207c115809f24b23b3a921c7bd1eaa3d0c7a887730b22183c4798f23248619dc34391971e9e17042fe87290dde23d43df885906b9490e315828924aa234a8eac8f31e463d0c1b787bd1eaa07240ef85a30b523d3c7a88687043a1dcc5718ad915ce1e7c36147f195be1fc45724f5382221b1c0e3886f10ea1ee43e188350fde23dc14f86eb061e04923decf4323aa16b4479924d048609049238ebd249e3d4c4798f23058a0b0415d8ed71e6e3cb4018836f038e04441ab885510ae21643dc87bd0f7e20d441887ed246e0a2418581229ea70cdc92788f30b5a47549268243248e090479181c924ae02ac33982391ea615cc92c8f0b038616ec16082bb1e6e3cb41b7820324a6) (ReplayFast.packedGroup 6 0xfbc57081df0f322b9c3ab92bd123e22dc40284ff0a7215440d980d508ea2b721f7c1df07de1e94571879b15ce1d5c91f8535260a22b448b891525d22b4a971c19325c514fe1af838a894713a4235853e87df14f41f7935b07de14f425181bea607123c29852e18b8e17fa251d23f09462b9c3ab8535260a22b448b87fd122a46e497044a395b2077c91f879715c60a1c23884a309c22b7c7b0c48b2605128e0ef879715c64c6491f931d15aa1c843a785d30a8e22d445b88ed0d26189c3c485270eca128c56b43ef9ec228f40a383ef09f22b7c8cd88ad1297245c3fe92e087df3d8451e81df263a2b54390853d263248fc3a783ef0f621acc2fc8adb012211b403e8ee887df3d8451e84ed03be4c7456a894912961e5c571931707de133c0ac815b09462b5c0cc8765034a069c02280a5814a0092251d23f0ebe064c97192e7122e14cc4568adf0a8e128c23583ad15b50fbe56c8f61147a4c5c0ef879715c64c7456a8721263248fc3a785d309da0a5c143919508e2366483d88b109ba240c1dd83ef10fe2b6c992c07d07cd4c5e0ef879715c614ec56e865525fb19c46d94f61a63a2b5498c813725b5077e98c923f0e96174c0ef92a515c24c5c0db8a3d09da051c9928ad50e421d3427c850325fa2b7c56d8091116201f423689031ec221fc3fb83e9092e0592992c1df254a4c74570531783be4a94570923f26321d2c1c982910bf21adc98b8adaa57717b43c187610f09077e98c923f15b2077c570853909fe1d342a9872103722b5451e83072575077e56c923f263214f40ef935915ae4c8c573932515aa1c843a6935b8a0e06fa9acd319247e1d7c98e819315aa4b8c39089170e9a22b427c9357a3362b7a93fc4b907cd077e91f93190e96252484c9357147a0c1c56a87210e9a13e456f919b115a245c3fe8147254e2b5c151927f05960b242f9813f03bd4d5e98c923f26ab141c3a684db26a704dc0c253518e421d329a7c75725794d36241854e8f0717cc3c18584a69712ec0b2534980fa05923c1c6330ec61e0a9a3c757264f4c9c8cc5345916e247c95e534389d211b42a05341922e245495e52f990c621a448b88b70ffa22d497c81ae851f2b4c56c8ae3051e09f4839533fa572051c99ec8b9035e201e4368806a6772b4c146827b223d4c661979318a67314bc3c2533785b24cd64818842a66722c4998c9030fed4cb638f871d0b094c661818ad9265a4c64997d31d15c21e643d18ae715c60a1c3ab837526364af298ed23f263a4af448a891f122e22dc4568805260a143c8cc532d95b20c0c98c92bba47e05449958ad726462b9c3ab9325257a2b8448a891f0a7213fc48b88b70a9e218c402837503660a1c06a92baa6571d7c994d30f264f468495e5325a47e1d5c29a92bd25964c12991c7650f094c864318869122e22dc3fe88b5035e4c7e2878542a63b48fc28d850d23324a74982531ba50a245247ac6e910b223ec47a5319864a2b5298bc46d21754c560a59314a53b4a743fe531589da064c97fd2ff035d4b4e40292d306e54c4e24584a6a6230eb42515305a336150c56f84df09da122c982530f82a24a9a986c869251a06c2985d08f06de41da984c48b09454c1e45b88b4a4ff2b8c1b6927f15a54c1651e93038272129a980c3250e994bfe8d481668127051c95340918122002c04952fd8a0e13e427f8503147a2b7c5708adb0a6611b405452fb860e0dd268ec5c10b3a347297cc4b10a854bde13d8ad2a5eb174c1818750a5e71bd43808584a5e309f41ba52ef85460d2a976c75906aa1dea975c2a3069d4a8e2838184a47f48fc95152e98cae1e4294ec917115948fe36d923f15ae1c0c56f929d15b24a94570853709c21d7c0c992e78a8622b4972c91725c71ff448a9294a5b7141c949529d8a6e0d54940929d121e12f448887ff254d48fe3818adf25b648fc51e85070dfe1c045738949033204dc96c8ae1259a2b540ab82a3030e0b1c96ec04103bd4b660dc81a4a47f4a8c91f8ad9028e1c0c56f84e725b6122436d853725b20c1c56a870125ba127444989110ffe4b860d992df81a62b4a96cc70315be14dc91f8ad9028e4b6c36d870125b22b5494c92dd823a0a8c4a4819924694a662738489253148d60d49235058d4b6e91f8ad90e062b7c18186ff06620c945738a3d15aa4b663ab84e7028e4af448a891f122e22dc43187f3100a0dd40b592d781ea06ca96ac8b525a722dc434528b8a7206e4945523f865e1c0c56f92a515c214cc27084890db6252437f870115ce4b348cd8ad5115e0d7c39082a312220d2c17c8893247e12740ef811d058d4b4628185f90ea14a6e94d8892a59f054c0aa8024a54b14e427f92a4a59b1d5c8cd92bd259722b4964c91712294b1e3b292c58c7e1e1a961c2a3064a0bea960c11d03494afe09b81a487230e443a0838aa57b1c6c3c752a583764a9295dcadd08fa2b8a95cc4ed0a854ade3c78915256b245c4318370a56714d4940929d121e12bc48892b1915e150a957c13502560092956c53925154aae29c8552a553244448752a7832606ba952c7a70aa54a8e37f8ae6912b240c44a52a18912138424e929fa37e466a94ec75725021e3c487929b9222246294cc49d02ce4a5e44989110fe94a568dc81aea51713fc94551bb8ef6150c8dd890ea527055c0c2529185460bea947c0d50211))) (q (ReplayFast.packedGroup 6 0x50c38384ab24120b3c16f82cc92932b840ef8ae509d61c3c571894915cd2b8e29a87572609252656981df15ca1c3c56c84eb0eca252451e8315028e4c841ba827d15c61ff448b88fd26e61cca3fec7fd122a06bc9c6c51b0f1d25265698ad9051a09ec069894926af14ec913c0e91ad5252614781991292489c1518137246b48d416585ad058d489e1478ad3129609ec3b2819912920c0c0bb82df06ea06a41a98869014e22dc0c588b509164d5a4a5d22715ae252c5738759051e064c9c681df15ca1c3c3c7891f116e20149c281af028e28f24a5d22715ae252c9c68539247e140451e81470326077c9c98ae4a65314dc994539582ce0be6938873285ef0bdc26d82f8a6531d5c387848909ca1b8c994527fa4fe1cba9c6d22715ae064c0ef8ae5271a28f40a393938e1e4e463af938fa34606ba9c6c94b051e489c56b819315c2077c57284eb064e1d7c973853315be4e2e09c9388a44f252c147894906be0664151834b069e069c3b49226a713055c9c3c4fb03094b8e3af92e2a6f31224371849c95bb1c1c253494b83be2b9456c9387147a0c540a3894b15ae4a9c3fe891710c62b74573936386aa0dc256ed387147a077c57284f3028e2b6418a894b15ae4a9c3fe89170fe605ac56e937909fa01f456d494b95b206649c38a3d028e077c572831509e6252c9b1538795ba4e14147537995ba14e42a8855315b21e749bc8ae2a70b14049bf4add95ba2b8296fc11d26d12b760ef8ae515b213ac56e8a3d062a051c96f8ad7254e4c841ba87fd122e1fcc456938382d64e060808546a5bf2b7451e814715b2077c572831509d606640d2811d02ce1fcc3fb891712061ff445885430a1e4b7a56ec1df15ca13ac147936515ae064c9c084c509f6141456f8adb233622b4458891712061ff443f8323026e4a9c0d892bf030612ec062852d00ea130c23680d507ce2b742ef845508ee2b8a9c0c28f26ff055c1919352a6fb06bc9bdd28706e94de614b828715a6034c32b8fbb21024dde22680e8a6eb13ec989536d8e1e4d9e3af878ea6bb1c3c39952dfa5be06b2997c2a306460b2a994c49d1126225c48888b711fe246448991bb8e5e1e3456ac6790ef10f4e8de88fe869b13ac29a91ba851f0d34573828f03be2b9456a871302a24ca40dd81b715c228f42758535061e0f4c2a188b5116222dc48189070fee1ccc0b586db0dc601f456f8adb0916485a994cad502a20a3c9978ae126ce28f41e981a5031a14a49ae932921424db486643d395aa077c572830f09e61c4c08e83d302ce49c48ce485192222142994c34d15ce077c57286db0dc60f4c56f84f5094d4c7648b8840a22f23fc39943d3869a2b9c0ef8ae50dc6050c56f434d95aa077c572828f07a606dc51e830f02a206ec57084eb0e2636dc39a931d070e1e7c1c0838915c6445c8ca8681116a0d343c9531d83be2b9456a8713051e0f4c0db8a3d03762b842758151061e36dc8ce86db26461e1456b8755265136de47e8901120e245c48188b70ffa22c43fc81b30a8e03dc0b543d3851e077c5728ad50e264cbc5708539247e1e8426f84fd0a0236dc56d8a3d02a20c3c84c931d15ae064c8cc87fd1002245c48188fd0fe6227439a83d302d54db64a48199032e065456b823320de0ce484686d105614cbe0ef8ae509d62b540a8932f034a047495f8a3d061e4d160b3933ba6e21fca997cad5031a06648cc8ad7100a1d7c9a2531d83324c8c16181a4a56b4b2447e511d922e226c25f4843a56a4c3a147d11d15ce2b5456c828f263a06e451e814b03be2b9418487130eae4af448a891b122e240c47e87f310864cec14c82d8a23b2b5456c828f263a077c57281b9147a13cc19a853906124cbc2a5854d0f3a2b8c14b828722364cac8ed8e1f08d21a142378ad70ba62b7488e8adb03321d941e180a1080d4cbe56a8ad9051e4c740ef81b9066a4cba98ecad503be2b9456c83090e262b84275936d147a0cd40a5931d15ce14d42a188b5116222dc48189070fee46740b386db0dc6047456f848b09564824167531d95aa2b849b68a3d263a077c3d9932b15ae1d949b881df15ca1c4c47e919d26e71b6c31f8788a63b2b549b681df066a2b9498e8ad8a6db2b549b69371922e1ff448a936fa332146c95e536d83be2b942758ad515b20c2438988fd115a1ccc8cd86db15be4dae245813909f6129a9a0c539090a13f42a7428f95aa077c5728ad9061205449b38a3d066a13cc941909926d60a3c3ce836515ce1d5c0cc9340a6d72b8456a8ad903be2b941849367147a13cc19a928326d606641b2536b82a206949b1811d122e059c3fe87f72332240c28788b10a854ad63fe835525694da60cc81a4a6cf2b549958ad726cb066495f5341a6824d8a435c86d10d54d8e3f992c102cd4d8613d8374a6bf2474445c8eb11154d763d0934715cd4d6e03e816aa6b31c1c3c2533b95aa077c5728ad906121c4c51e833509e6059c8ce811d0db60b2a997cae5263b0c2499d8ad8a6330cb40c15317882e114a982c78f2596150a1e9c3d3097d4a1614c830f05b148fe3d0855287df13bc2ef873483bf0fbc57092a515b213fc98c923f260a2b54390874f03be1e6457387570f462b8c4a4828724fa2b5c1aa92e3250a0dca93ec2a305960b2409f927ca60b0fbc57092a515b2077c98281b9265e0c1c51e530582a2) (q (ReplayFast.packedGroup 6 0x2e241de83e7043a0a3478744a794b20c2c5b387210a0617e4253875090db24543cb8b930eae1c840ef886d0db6243c3a784c3262e087410b8d1f0d5a1ae479387731e3d347e0138efa921f174c3598d1f262d21b6244849d023a50dc97147e78166042a253cb8d14b213b43cb8b930a6a150c45c886d0fce22bc488890f11261d5c1858b670e42140c2fc84a70e9e2e2c36d848909321de41d088b5273e117423393c7080d4e7e52c807b280122d631383a101664e7a3fbca5903be1d4c1858b670e4201ec5c68b8f052e46541428471116a22dc47693a50a061fdc3a88f29080644da9d2cb8d14b22e3c8ca88b910da1f9c458890310fe22d445b88ed08e2077c142829700f602447918d0927b62b5e20b84868fef2e345c784710e4225c44b985030f621bfc3a785d30be217dc349876315ad1d4e52c81df00f62e3427693a528823d0404885030bf21d443a9872116ce052ca03816b17161fdc37e8903172622c4a21c5350a8551065c693a514b2077c03d84ed0f2e2e4c29a943f8a8622c448187f7287b051c0b553a594b2077c03d84ed171e0a5c8ca828508e222c471093a522363c7470f89030a060fc43fb816b028a052c26e943b8e422d9a95dc6ff25761d2a1f2c5d307c950e637e874ca86f25c4a1ac19928670a8c91a543189f2129aa17c5030dfe1d343a587850e3e17dc3b144a78916050c25347fd8e361ff2a16c3c509b921065c693ff108229642768b930a6a150c1928b6702960c0c45889030fee50ae0b5942980f6077aa13c1ad284b146422144a78e06129a44dc8ad122e226c244871b097d02a6276816b266602a2a03c4ed0f7e466a420d4071081508620b8434a80f13e45c58a5903be501c5c38081060613b41928b672336052c3dfc7bf1171501e281884194b2077c181832515ba2d9c5c5919b115a245c420814b0e36501aa09c7970dfe1d243c2940f0ec54ffe5c68a5903be2e44a108b930a6a504c9ff5417a56a1ccaa0ac6e31716122ca0b5413a84a14d418b84ed0a86505445a88b1171622dc481848b120e1fdca0b9412a84b13dca0a8b8aa8432e445c68a5903be5094a108b86a84b2e34a138b9114b22b74a125427971a2e4452c84f7284b2e2c8cd88ad283b245ca0e5423807a0222a10c5e5062e13b438787351202240c458941f88da151aa0ec70f028e1ff2a0ac4ed233622d445888b71206241c3fb9414a837167c38494198aea17f2a0bc6db0286129aa0ac3170dc6504e39984bd277150463878734a5c74b8c5bb4add8916050c56e540f8c761c143c5540d8a760f0c26e540b88ce2e22a04c3f309b9501e9438b5490e714e423f85508f7b1ef44395405912e244a9a6c5392699500e2d185fea62f138c1f383bb09720ef43c68b890c9e11dc98b5401821609e45aa53ff970e4f3e95c88b5116222dc48189070fee13cc18b80810bca4f3a56cc14715b14ff62798317010217949fdc16b24e21cd29fcc32327154fde0a381aea7eb1bfc3a653f3a6360dd29f8d30116e14fbe08e8184a7db218c1b947638ec61d842c253eb8a5e1e229f4c90310fd4f9631d93e4a7cf13c40b553cfa79e05aa9f2c6330b09154e29c879d0aa54f8e39a88fd27c3245c48a878e907323ec41c53dfa5121cd2980c7210dfe4c029eec75f25794f6e5c7828508e214f45c3848709d201fc2f183e702121a441dd80c50c9e116a973d2e727b312c4257938ea7af1c841958750a79701fc9e553d589d61d7c97353d3861a4f4638987349ec313ec7b0449b8912126a9e7c4bd0e694f361898374a7974e6408487e390fe240c3f153c9877a0f9a9e3c3c317114e4e27c9392a78b072416453c380ea0a1408453c1a36e2e2297bc70f0626051c27992f70ff94efe400933505b91f1600488ab0f893d863838f60a3f707348fd53bd828e059a9ddc1fb20e54ee603d816aa76f122408e849ca76b055c5b34897916e225a9d9c60321854ec643687e69e1f077c04893a11e513c067ac8f0104023c3a443c917110d4ebe3b293ad8dfe1e129d5c03f01114ea62e0866aa74f2d7c234841716b14e960ef80911e3a4e8603d807f14b548e638793a082db073491c416382da12c40b153a38f3a4d029d0c6570d221e4c96488e4a73f120421c539da662219a9c9c48b27254e6e25884af05b94c462459310a4f3122c93c53998bca13bc03f83bd08c60f9a474c8eb11d11d2638f85ed0e914e5e2f08734a42f122c3839216a72b09dc1ba53938dfa129a9b9c86306e94c363cb92c4a5ef245c43188fd0fe60dd439a821f02d54a1e0f182dc95cb11ec1fc482d91d620b256cc7590e1e4e3a4a5c14706e24a1c9534865a61a0dca147d2a910c9077e147894b0376077a51ec4f32729077e0ef8ae515b21c3c147894b037228f418a81470ffa245c43192f706e92b861e9873295a704740b2428f95c2077c57284eb051e1c3c4a581b7147a051c5698ae781a61ff40d98917100a22b445b8543123e14343c74adf89b2135c17d4adb882e14c256bc6270f110b7e2098530851f077c5728ae109d61c3c1478ad70ebe1e3c571891515ce245c456919b0a8e2b7c24581430e0e129c27b846d15b50a3e16f8ae10332077c572870f09d60a3c5718ae7260b1d949754949817e06a216fc1df15ca2b84275828f0e1e2b8c573894915ae1d7c3c78915122e22b48cd8adf0916) (ReplayFast.packedGroup 6 0x4d7c3c65495828e03540b29493a662515aa48c919237a1272a24c47b2891523e24284fd0aa152361de80d5291a515a93dd27b093952369f483e6a6970fa41f3849726954ffe28184d909b610349ff874ea91714f40df54898a5610daa43c485037d5216021808aa9071d5ca3ac70f28e952060a3947f81aa509aa3ec91b02961f22a3dc88b10054ede36d93b6a8f313dc0a19278a8ef12f439954758caa1e32a07c63f258a503ca39c52b086a51c62188049077151be20c8584a8db1c8c15386d8a8d71104a34c5170f19519e27a8adc897f12fc44083e6a783031406a93c0a8cb13d42a7441d883a199c22954638c1216242f4862d11762322a30c75728bf1c3c3c651a381a6468c0d9545da57a4ad47935271a87649c49e8545b807e022a988c76f124105660ac9310a87b02e4a1e5459815647eaa2bc8011112509aa2ad43b24e23c9aa29c6290ef151469ed92bca89f13b42ef83e907ce12ec25c8165092e1cbaa26c6270d1d512e387878ea7a30c3c9e8544987861152a23c4f715b951163ab8778a8831c2c57153ff8db64ffaa1ec41b086550ee0a5830f02d550563878ae2a8230ef422154018bce22844644b5596aa0a4c4698f22a7ff0e8424c53fd883214c27a6c15b1e994f6e48f93d7a51a06ca9eac4ff0f46153a9e5c4ff0f32153a9e3c5330dc64eae8cd91bf09314ac68de92b091db126c8de88af0a811f3e3e788eca74b050c384539f8e1e4e163ab878ea62f174c3a75311854a046a971c64f2533105c229511789ce1b8c29b849d253246f425e9116a5bb13fc2a852db8b1e464295dc5330dc64a862a091bf09394a5e2e581f8a50f1f14451527ba52e059292cd2590e5d48fe44e923f24ae0e8436d84aaa4cf1edc3f452618dc63c9a928c16b2662494292cc4b907bd495e2ef8736a4a322c42a3524fa3e249064568546a47f4fa444e85df07be12e439a523785460bda919c6570f2548863138434a3ff1d5c97451ed8786101a8efc03f008612928e8c15b239b019c26e4f4d82b200923c1c5ed0f052b663cb92ba94ff118c9e54917838a48ca0c5c1cd031524460c98ad89217064c9ea49098e364a1a481c5332541075e2cd81d69203073492848fb8b123d32475c1cd24cd238e0e1925691c3164c1d548dd862629fa469c27b23a1233e0e39236918708348f648c1838a490245ec1c123fd07960e181e4853f071c14f429d838e0a72150c1c705410a6e0e3829a83d3070c0f441ed838607b20f3c1c303cd08ae0e2822a844f0714113422d838a08b2114c1c504510e9e1ca83a6893f122424f41d58382075224ec48909391266244849883a707040e9484b91f6212a450c90b11411eee48587ba90e3242c43848579216215a3f5c90b0fd5202e485880a9177242c46947e591d61f923e4c9030f9122764818900910b24444424861922e2272427c917109d20ae48b882a878321841e048ab90c2238a454c861119d21e643088788fab22ac3ea484d91c221323f7c8e10fdd229648488a48f6f24243db48a7921223722b3c8c10acd229645d85669147230c2b348a1917a159a28ec8a90a39227e453851c913b228c28e4885914a147225fc89f097d21ee45084be8f93227425f4415910a10521e0c87b078100263e480088f831f0400451b18e1e469e3af919d83264e3a88fc5b703d7070c0f5503389ee4c42793c71323393c3e28393d69df706e49c24d0786564b6a52cc48b24f5245629c923e867b00e419e490f838a498245bc1cd249d224e0e592588b9f07342e7488d839a477a43fc1cd239921ce29d888c8ce7073433943b987360ee236cc48f0db1046e248811a83f3072c0fc4233839a08ca2aac5390aa9154629c85508a9f14e42a741f5839607d20f9c1cb03e507c60e581f08957122c25544a589161292254c48b0951115629d84548aaf14e42ab43cd873a0f3211cc1cd047108d60e68234846f073411b44578a76115a229c53b08a5116629d845888b714ec22d42b1839e0ac2436c157234d208627e8872900b072c410461d84764882253c4fd23610be62538a5903be18745c882f910091fe638793fc85f30c5c03d82f9170e17943fc42f989e613f49d18b93282a50f438782f8900b18745c881df171e178452c831700f61fe62799411120e22dc3fc943c8c3b13fc30e87f78f464d3230ec1df171e1fdc14b82850c3a29640ef807b09fe14e4787854f1e52447c201830b28761d4230ec1df171e2964142807b052e18745c3809108de3b7c2a68f228c3b13fc43987991726077c5c78a59050a01ec14b87f709fe14e44b8854d100a2d9c43f94311716224c2348b89078646cc20b886d078614e420b84530e4213fc4b88973081e102468383eb0762056c8e1861d0fd9224e3908f231c5e224c39f83f307fa44d426e912d092e056c9d5903291271d3c8978701042e4b7486d487f83be0a1452c807b22363c742348b89078646cc20b886d80c2022405f8841808610ca402c147050a0c2c9a7911b123e11a445b8b89100a0f0c8d980c503651ff600680e48fef077c52c807b064a0c0c52c8b67029650c45c584e702d61fcc48b87fc8e931d343a587490e3a1e0a3a9c5030bf21d3a253c84127fe29640ef807b171a13b43a9830b16ce1fdca188b8b0a66466c45688af1162245c4888903112621fc2538b87012211b44368f5708ee)))) (q (q (ReplayFast.packedGroup 6 0x50ac88c94bca99304140d680b3031a06a2a63d4c30365531603d8147015152f68cd88ad23e222bc1e7946aa233466c45c93b108e20b7ca158b8f297a4462a61c0c501aa46dc5d354c181aa0412a5fc0d5035952f60ef8285061601ec084947f818a03548db8b6aa233466c458933108e20e240ef828500f6446c78e816307ee125c88c546b8eae024ca20d2a9237a14dc24c849d0ef61de401c83570c52216490783a6a85750ac52f84ed175550ae27384e114c12e3e1818b8f14be2eac5c8d19511624cc40a3942a971f2e3c18183211722077c4838b8b260e1b8c8cd8b6f14c201eca2a4b9186060c840ef85e10e6e4f4c3718b74971f0c0c1978bb514ca2ebc0a39429280d2e2e5ba8a67176e052c5c4c07b280d2d9e0ec82f990f2204a16fc2f916ce04e416f43cd879a137216fc2f905be51045b3850123ee12945c3c42b03550f4e1e9872e96cf2e2c244944105f20b7c28088210aa22e1c22e848308ea138c5c78b89077a2d9c9568b910bbe1c3c32a8b931112246ca354b93913a4fa43e4873507ce0514181947e96cf2e2c5b38b92a97701840734b67a8820b7c4108b8705f214042a8847517120ef427184891df62d9c0a8934f0e3652e63e4891aa8830b7c0dc82f8a76b4c1c2a14b8d82aa023216fc2f905be3d845c98b8d0a6a0be416f84fb0916077c09c84a5074252e45c384e908da4d0c03f88ad11624b249f483e107760ef4a208b890a7613749a793b4a9730b7c17c94a589f604e493c547f80ea0622a1bc3c308a5496644e93e924b1509e38e86d8a817136c0c253998a5a10d2958c5ab07712dde06a81b085bf529416f4971a562127245ac3b90b4e10d23a4c7970e911fae9f581a487470ef4a3f42df92e20b7c5c38b8d171613848cd88ad116247c496493e908da22d4a058b91286e0e841d1863f235a2e249cc83bd16ee2e34299919b115e46f4270849d115a221c8f8848905f2057c06a9427097a1faa5bbcb8d0a661b6c5bb54b7a9121e22a1bcb8b171a138429982df170e25c48cd88ad23e24b2445791bd11624fa423688b528162e4424c86db12e22e345c58533286d52a62f281dea86f18fc5bbcb8d0f121d944858b76a817502ca1b83a10c7e46b45c483bd243a0f9a8d6c477235950de90e83e8a8171e5c2e982f91e1e4dbc5b348b5971a2e2c27082df170e466c458889d27d211b45c9940b17221b8c93f93c707464aec24488b507a20be40af870f0fd722c444e88ad0e6644740a8814d0632048c3f58848a4ff01fc2f2927ea8172e345c594a90a661d5c9668b67286e2ddc0c992e6a783131426c8186a43b01fc0ef4b558db64c8a4b8cb8d05be2e1c5c7846b171613842998541116623a445c93b111624fa40ef807f0bc60a141f381090d220eec1de80c50c9e2e2444dc41708b50b7e5aa8b8d17160be416f8087010a226c9e0813712e125ce31f8481017248724b8c97112e6529a9e0c97112e60be40438085238601d40ba863f09024f04a058467171246dc20b84350172038aa05c53309c2150445c93b1020a02cc0d4489b85f204dc5c68b5505be226c5c553ffa166416c100904291372e4c4b8897305f2021c04291c3034a14cc270889b0ba617e45c886e30a8622d6458889d0e1e1cba44dc2f9278205f424081df010a01d4282853309c2226c5c893c70a860e8445c943d080e4ec41e18b8901ca119c7ff9011043a042244dc2f900ea141429984e128821d3c36d8543115e22e43ab91bd25524ec43bc8499074222d420393ff02090b7e17c889b0a0a2e2c4b8897328260be49e084810a0a14cc5c882df08ce2e241e184171216103c2298b770d364b1a16fc4810c7e0be4282853309c225c44b98541115a22bc44391bd05be102420783a1075e17bc24c87630db61e2216fc2f90a0a25c44b984d909ae0eec26584d107860f145c48443082610c41d7926b0ec60b7a9ffc3c32815226e5c58b9305f2141427084811136119c5c483c30812103c1d085f9278e2e4244dc2f927821204282853309c2150445688b123e2221c44e94a511362e4437193c7074210241e194b71711226e45791bd05f214142fc93ff081e0cac1dd8b6702a2226aa53d1c303494f0e9b888ac96ab2e2c5aa93c3171a2e3c23884e10a661504456888723e24f04a53847329662e22a53cb8d27822e3c2388b9109c214cc2a088ad110e47c43d9890b29663a547498b77171206643b28ada85bf102c20783b10776132c1e391c305be110a9e1cb8d17162e3c2388b551722529427085330a8222e49d888b1113a22b444391f117261ed437193c707424f049e193c105f21414a538473171252dc20685d30e5e12f425c9426a96f13641dd91c5284e0c0ca3b54a7a94e40625aacb8d171e11c427085330a8222e49d888ad110e47c45aa54b58c4e52ba5aacb8f08e24f04a598b8908e64f0c5aa54b38caa52c62238445097614640d64b55971e2d540ef8297050a44da5aacb55171e0be428294b10812103c3a281df052e4824142911b042a436aa58c3bb07862e2432a8446a95f174c349828503bd4f0e9e181dea95b4b244438757295719543c684b9088d52a619882f8a94f1024a1e83c7078603929ffd3ff2389529609b82f8a9470e8436d9308a89f01f4a2754a18a561e22a4fc0d523495276570849ca937193c3c65405a80a1de2a4cc441292f) (q (ReplayFast.packedGroup 6 0x46f4964888723e24784385911d072e4dbc5ba896316d21d5c03e83a3077e1e34a038b6b0ca24c5c24c87790742189c33e84170fce10da98bc6e10dce4d2c2b385e3109a0c6a8f0c337028e14cc8ca88b9276222c499893e9115e4aa445692c923e211c49b78b7516d221763ab807d280e059494281210ef60d5c425c85910ba212c3ee91e0a50b1b6c98b934aa3c3533418d519d81a606ca5c8c303298918a68cd85d583260f06a8488ac844b0b7c2ea822528560f0453081470a062ed43148b6f0e1e0c849488b8fa34e2dfa314c147250a0de41c3919c8783140c5c883c114be2994299919b115a22bc8f892c9237a4dbc52a94b51216127452b811d171d0f062818629078253da88cc70f29e925f645692c923e253ba1e0c97d233622bc8de88ad0a661224a7886db093a126408e8121023e0e541e08b8f898613040cc876506be0d4429891e10c4608da4bec14723364f0ca734629898613048ca88ad23e251fca7e81990eca0d7c29883510687188c0578236844b175428184c9098e0f3ca1582df171e44644be8a6117562edc5da86e328822dbca6582ff05f6078414c8b5d04fe034c112929116fd08960a3853709121d640c981ad0ffe200c42891bd255222144168343093a12643bc8273044a183c09086290cb2535c1d35441828e1b8c79388fd23e252f40d95119a856175428183cf2232297c5338a650a66466c37187571216510288cd42b0baa0b7c5c785030992131c88c9195115a47c4a6d946b176224449488b7ca8d7465445691f105be4a440498b850dc651aa948c4c9098e4a42a6dd4fd25230d7c9485441a88222ba88cd195115a47c496494ef28fe465445692c923e24dbc88c547fa6e22dca88cc147233622bc45691f1079e2dd4371947e8bab446416f94db0baa29849428b6f29d22dfc049875f251a247c9748b5ca50b051c4bd897f0e36469c5bf81990eca541c94287850db650bc5da8f2728ba23f428d9509a3e24662942c76507021e6c1a792851769541e4229335251a540648d936e8bab0b7c88c94db28560b7c2ea8a5f0a665404a82ca572a07064c3af92e6aa03297c8cd88ad259247c49b794e914a952d68cd88ad259247c49b78a55116623a423885330db652d453294f9921653cea748a568bab0b7c2ea94f3232a22b48f894f929ff024ca748b7ca9f317548ca88af237a1224299849d0932048408f839529f253a48ca88ad23e21bfca7e83c1a32a22c444e88b9276222b423883cf028e04748f880930e1e25a41e054fd81262e0aa7dc56b046d53e68ca88b311d222b48f88471296a53ac8ca88ad29e34b248f894f0a9e70b7ca7985d4a9ef1c3c0a394f595ce2d6aa79c2df08e21b6c8ca88b311d252d445691f129d6465445692c923e21b6ca78d4f10f0a4c8c3aa809325d22d4aa78c14723e20e04982870f01262b9c5a9530583324c12a75c093170653a60cc835f260917561e78471232a22b445788b1117247c496491bd113a4ec4a7784890a6653ac24e8499023a048408f839529d24dc44b181470dfe2dcc38783c1a23a1cbc39985d502c2532406380d5019a0f0400454e9a32a22cc47488ad08e252d49b894e8a9df4dbc5b654ed81262d92a75c471232a22cc47486db296a4f0ca74cb73028e539e3878ae716a152d63cd874b296a1e2aa72c1b301a62d42a6dd42b06f20e1c5c88a61028e4676a6d919d234e2dfca71c1990eca538615b834ea33b4c8c3c28b7f0eaa4672a6dc70f0e362ed41948b6e97230c0ca6d8b9114bd536e8cd88ad23e24b24a6d936f06422952a6dc5330606536aa6fc5a529bb18542c254db88e2531288cd11914be2eaca6cd195115a4b245d891ff16b5448603d83170151446616f942b171e44645338bb7233622bc8de88ad259247c4299898b2242127408e94d5012650d45c254d5a6de2dd2890cbb7233622b48f886db27862dd48908093170a0d7c151838d29a70bdc164927d8c3a0d2a890c6db131619dc3d5872101261d3c93e8b84a23314dc16f942b171e0f3c88c8a61233622bc9668a5522425354a6954d7a41e1052a6ac6db0dc64d445325121879e0b7c9668a55233622cc47488af08e214dc1c483812242534ea6394d18eae4b9aa57c0d314a5228e4518877074d448636d86e314ca1c843a781df295e0a143b99120a23344640a394bd16ba4f6c8ff54cb86be2dfc5ae91ff298746840495261801a02e490d511985be50ac88c926128d546ee3ab870f237551ae8cd88af115a47c41e7814728d549868cd88b311d222e49d8847128562e3ca6586e303be0a1403d94c30211446688c82df28562e3c33b87ab05be0e248cd88b311d222e49d888af255246f42388537079e498424c849d0eae00e43bc8629074e21e43ef81df299b0a1403d81090216025c05a546ba98e06b406280d501a646dc5ac52618e421b6c3a781df295e0a1403d87731e3e100c8915119a85644645b7814b03be01ec185934f262205aa88cd19b115e22b48f8911905be50ac5c783cf028e51aca66926128ff51fc0d694c78a36064ca205261a336051c458889d115a47c493094c6a99b11c43718b73299a533e18581dea99b14dca62d4c503bd51ae8cd88b311d222bc45691f108e20f3ca3594cb8db61d2ca5781df0ee601ec8b384031e89446688c8b6f02961d5ca2894bd818a03548db8ba2a233) (ReplayFast.packedGroup 6 0xc5c9dc53aba7561e7c99186db233622b48f8814727ee06cc28d80d316c251745a85435814e08da9d5cb71262f4f0c8cd528188ee115a209d3111716104a88cc06528452e2e3cd86ff0c7e1e2a209c1470a6612245b88b810e361d7c04981930ffe20048f8928d110a1f24456891f08260eec425879508ba119c3278453174916e61cf8530884b50ac11282df084a16e45c58a5f14c2299c53285330dc6540c8cd8a57115e06648de849d023a50d25c5cb8b176e2ed40a3870f0eae4c5a5c5c147171644645d74b8b828e2e2c5de870f15ce2d8a5c5c5330912051c8cd88ad115e22c48f892a9113a2e2c37193c723621c3c940911d0e661cbc1ab83170b1a16d49d5543586be0c84151834f059650ce1638767279f16b43844b8b828e46745b045b98b72297c5308a67259a29522dcc4250b722eac5db8b6f176a1d5c371945c8b731094a1582250b722ec45d78b6d0e262b8a2dcc5b916ea2ef41878b8b03bd16e629981472a0614cc244919b115a22bc45892c928fe4aa444e86e3278e1c3c3ab878d25024474399872f0b720d5c18b858d27570f442f488cb10b14a16944919a884b0b7c112842514be29845338a630a661e949668a552336540c19487211172295c93893b106be296c1c68a5308da09d406981df171f01fc084498181aa111a212c225285610945c782df13022ec45d58bad0a6a4a14a818b7c93030b7c112942b084a2e3c4c08bb317321e9403e93ab06fa2d740ef809104f23ca29d5c0911e954d2e1d08432930314cc4c0928526964d0c45691f128654d2ea818b78a50b1e941af81df012201ec7a54b9191724ec408449818a66051c4c08b9b2a0601f49a18b8111624cc45698962971f2e3c5c88b6f1732051c03e8b5d233a200499894cf02d52e462999285268622b48f8814729ca051c8ce92cd16c5109616f8225084a0ca43909271175a2e445d952718f4a4b425c8c721065214cc5c8927125a24782938c7a523c3540c5c04b918e420ca41af8b9125a20a441c64b91828e1e948cd88ad23e246745af4425a85610945c7cbb117562db44bec71b15c510960a3850305be50ac112848912fa2ecc5db8b6f0f4a17e429b87570e3610941978b7f25a21d2c049819309ae1b6c3ff8801251a46f444287c9123e12643ca83a1087e101c23d8ba2884b2edc29b814728561204212497d8a06089416f853312fa1e942fc8b8f08ba0cbc968874b09ae1b6c20383a1275510962fc87a50a06066419792d10e96133426984d70e3e1b6c203840f073616ac021807524f604740d484250a62104400c8088971f17e416f87a50a66140c5c8884b25a21d2c45784d70db646f424c83a10902101a4becbbb259a2dc2425c5330a811f9e94e919a844b0b7c0dd8224877f46843c9422585be50ac11283bf0fce29845d58b99028e25f45b7884b176a2b5638794e9171d212e16f8b6f028e11bc03e876d0e520ca4a748b7f0126064c3af87ff1002200c42893310fca05940b5811d02421bfc1658299067e212c1ae497d80fa25f48f08bb492fb1e6c0a3871b275e2e3a3f3c3bf044a0b7c3f3897d14be14cca8194f292fb0b7c1df82250fce2b548ca88ad23e253fc8ca88b126624fa444e88ad23e225f493894ea95ab0efc16f82250fce50ac3cd832926962e5c238814700fa151c45688b1117247c499893b1012605945be811d15a94d2e16f8225077e1f9ca15919b115a22c445c847123e24cc49d8897d00fa0ca43cd814702ca0474a198ad583320d7c0d4838d016609d4085497d915a47c4a74934a8fcf50ac3f38a5b14be295423585330a8222b40a891f1233a294a3f3c7e712fa466c45688b123e24b24a3f889d27d24cc49388ad48fcf465445691f10fce4c463cd93ae95ab4dbc5b443bf877e0b7ca158a6117562edc1128b9900fa051c23793cf16de1d5c56a8b7f26222ed4387931695ab1d5c0a385370126064c3ff8801251a4e3c95493e92662247c25c81650f220f841f3849715a94c460a3897b12c604745ae8165262247fa9e7c1470eae1c6c98bd1a316b9217637194548a1309fc0698108877f217416f8225077e142498b94d90652466c45691f125224f3c0498b84a867051c9fb81b30326034c5a953cfa3e24b2404991ff16a54d2e0498b78a62f4c5c4bec97d23294c5e8cd88ad23e24b24a6a919b115a4b2496691ff16a14a165b492cd173d0efea1583bf250a297c533853323361b8c45688af11624b24954889d23754a16112928517622e5c29a93cf03bd4a16a158225233622c444e93e9266249c45cf919b116222749f4933124e222bc45686e323e2051ca6381ad01a62d5a938c471289d47862ef9270877f0894a1583bf10bb297c533919b115a4b248ff8a52877f0b7c1df885d12ee2ebc5cb9195028e01f445688b123e24cc4049816516fa04744b1c329286921768cd88ad259221745de91ff16c121768cd88af11624cc40a3847111724ec49f492a9115a47c429982d105be0ca4390896301262de442e8b8492c70b7c0cc83370e420ca40a38471233622e49d888b126624fa445792a9115a4b2429982d112c601f4a038165250a0474090884b06ae4a044c5943292c72e7c8ff8b56877f465445691f1259253bc8ca88ad23e20efc3f3d37129d90efe0a39195115a51fc23885331722122445c93b111624cc49f488af2552))) (q (ReplayFast.packedGroup 6 0xacc1a98d3f0672192c58d47758a461dd415f81a88eeb351cae48d590eea13542618d4306de5734ae7c137030d57366ae8d471a6e148c29084d309aa572c15c83531a7e570c19c8a43161a13b41c0926705f62beaae5c523035157266a38cf71a6e148c29084d509860b0415d82c5030e350c1a98d3f1a5a058419c8a42ab8356a469b85230a4209246aa8d472b820d4c69f83392b922c6c3b995c51ab1572629185212b8f1e24ae2c2c5035157066a38d5519ee148426a84c305720aec1598d2d0f1235640c395c11a85570e6a38d370a46148429c83531a7e0ce458a55c18ee6058452855bd8a461484ade55bf81d235da425c4e1109556f61518352ab77119c2a355b98a7656de06a8af0ab6b14ec06a8b10ab67172c33a55a9ab5220baad6c2bb05f556a629181a32af1465e29d80e89b6b22a440e4db19b3a37dc1238d369b3b08ec1208d3a9177148c0d2482f9a5e090412682471b2e36c46d18d9b2b5236841b7882f1b66366c6d18da106de56b2417c60f04be19f4144882f1062489445d82290672367415d8db50b22465aad6c60f0a7656b4ad88289105e4894115809f01d2357aad8c53b2b5f19dc33855ad84ba096c6af8d932b57172c44955a99b4636c46cb85230a420acc1608d9d06a636d43c483390ee62c6aad3c03303a5569629d80ab2b4701ac076559dab3a396471082131b8d568628092aaab3f141c3a8559dab3a38cc10b8dc2ab3b083c10e8dccab370b2425082c6ab3300b48c855978c3208fc45b55958b2a5644ac9d2050c59564601991908ab315642b0862cab1f026c12d822aab1b06dc0d5558b8f364fd2ac4c0d508ce493c0d855878cc61e42ac2c501037a0612a2dc06302de516aac1c4f90dfa4c22334c6690792114a1dac41708ee18f41da8430ab030ff42d08043077155fe0dc948eaa9b13a4aa6557d89d2151aabdc75f25d14cf625684bb267a1502abcc0c30351496627785df24b11f6e36387daaa8317842ef8b2ea17f43148408687217d43f63879540a1a704e42524f0d9e1a438486982091df93c3687e81fd042a3c3287ecf3903fe43f2abbc3cf0bf555d62d385ab0f1555ce1678117822e0ac2ab8c20103a955be34a926caadb06dc112556b945e177c501556982ea0222ab3c5a92451559619c910ea543138495054af89c252baab1c4750a9d55860de8914aabf07240e690d8aabb13ac2f093df0a85556e27a92aaaa131c3ca84555989d6150aaabc4452aab142c2a0555381ea3f1aaa8c04b009e12929e1c1510e2613aca6d9267a786150a015c02b27ee06cc28a8191031e01543e48127072e499aaa7c45d0a8d0b6e0e181c705b5553629a8540aa971fbc09355499006222c40080d5077a1f242888442aa8f13cc0b355458332069a220c5170881550e3ab91a2aa831ccc95a878caa7f0de4842553d883e009293cc4f724f154ee0228049094954e63ac877aaa6f028c0735535a26e03ec7da55338bd254c64548812aa5f1d7ca5e552da0e241d419c9066aa571f9c8cc5285a50a3c9aa94c4711531549e3cf92c492e314cc4b8552585f20e9aa91c64b0f0d28f636d8a3caa4319043c3551f8cc63f12570c6e315c1547637190cc897f0ef425f551b8bbe430a2abc4fd090a155aa8cc07508112b865708498aa2f4a3442253918e364e42209c413036952561de9494aa2b1c4ca4e5513a4061f62a88c24f111a0962a87c64104b1045608a815caa1b177c91c54fb89d653eaa85c64104a14bfe0a392feaa131c6c545549580fa5252a7fc50d0a8553f69658540a9f713942798abe8b8b17142e184dca9f314cc24e54f789c2139c2718aaca9eb2b0c2768ce6a3d3167c8f454f3838a075a3e8c1d506bb1f441ae54bda97a1502a78c70f29393ab675387731d59505e3ab94170f1d53be279889d26621cd425e816690ff0d3c43f834aa9db003411b54eb88fa1552a73c24502d9539605394faa9b7143c286938ea9b308c42c2549d89ca1b8c29b949ca9af120c2aa54d589fa4aaa99bc71b266e246aa67cf631d8603ec7dd54cd878611ec2074a5988e215121d9c15126420dc20a0c3b302822962a65c7cb0c5951ce9d184830c7e51cc96254c7a61e2e12a62c3290e4249c2a5ed3e1115952d64858a56a95f4a74425547b8c7e10c2a35c6e30e65517628185f9080d515632b83bf27ed513e8d4930ea8834aa43ff535186524d42a15c27f0cae1a429f8c0ab00494eae1af838ca3d316743c54db784fe04225aac44d090d21be452886e95ab1c8419492910c670a8c3a782cb0592012c2d19228844b0b7c0dd8224884b1ac42a74413a8f6111a112c22505be1094a1584130c662d545308bb5028e2b525aacb5514be299429994f896ab2d545d7814729d246c45be4b55a9d2513a319cdb708261c84194879b16aa297c531853325a218cc52d8a572686064c45691f1295e06c25aac41323d225e44bb8b55175947a65c593aa8c671c84194879b03321d941af878706a20e3431986ab046e47a43a853ab8a661e6c16893111702024c8f888ad26862e6c28193f0882750ac2098a611b6e2ed40a38b5d233a200499894409b6f25ec5d9897f16ab0cbc56c44138826297c98b8a548827104c5b68bad028e1c6c3cf8b8b175e0c3c6db91a70e662d545be441388264eaca27d19b028e22b445891f1266253f4a20c1df2773) (q (ReplayFast.packedGroup 6 0x69a6aecda31b360dbc6d04d57857206a26aac1f5003616126a6c1ef05f934ce29995029a6304f45894d2d80ae576a695c26504c635ccad28de690671d3c3d7483180ca1b262e581f4800b1b2441980050a7603d46a680e91afa19c43508d82902b015c0f5477587ba17a2144c5210a721ec43d986ff0f11001641986c904ea34c43ba800504a2093c14491970a7620548ee88311ace096c6b1483184ba09846eb48159c2609746be42899a56384c73b8d25232e35f440a8def007a34b474d858f03aa2024405922510623c5c19b83391c963a1c175836506da0a24345842d1d2134b6032808d080603e47484d2b8a7657646958e0d1a5a03a46bc4d2dabb214ec40a91dd1bd534ae29d8d2b1a0a465c67c881523ba3402695c53b1a5610b4074858f03aa202c4188d5d05121a2c7048d77102a37a2695c53b23b9001641986c91a6200141228d5719ee57646a9858f03aa20249248d2d1a5656cc6994d2b8a7616dc0f4805300b234ac69bc0ab01d934b629d91dd1a66098469b400590661b2413a8d310eea09640538d2d1012203c409880b24921f0c42d87cb115220c46aa8d8b000a349472a80d31af90016053853b2b660014680826101d233e2002c673066e187c29d86750b6219c433b95b32b8e39540028ded0b2a379c1a28ddd1ada0a742b2862c9adb0b441b4836d06ad001619b82611af635cc6bc8595068a17a46b683cf1ce607ac002829a9ce70b4416983691ade39b619680909cab14eca5d4d8b8a7639dc68b95b31bca0984a5d8d709aab14ec29c8d55051219dcad88d251d3e1a1c3448e9b1d22100c2434d558a760db46aa8e731cee39ac2ca861f2b6619d41b481d51bca16c416888092492079a6aac53b01d20db4696836f10123564924836706d208c41688d8b2b6619d42d881e71aa9362e29c8e611b660c8c0df4d598a72369c68c8d591ca534b60e081d703a607547a980370b1e16546964d5d9aba35c407c8e6c9abb0db429c836f1aba03e46af8d591add357629c8dab1caa35660be81be9aab56e46b14833818620ca6a8c6090c59353629d81012b7d352e29d95de9a8f18441154d3f8b1e1a042d9953303a934be2d985e89a5b362c74c48338d9209d4698877504b2351c1278d591a7e19dca878d2f1066480c0e98d2d03a934be29c82891aba0db41b787af1a8634bc19881be9a7f351c26884d30a7213542618d5503aa34fc408880b10ee20c46ae8d4b06da0dbc3d98d491a860c941a283649a9714ec29c8d4b0d0635442438429079e353401d83a69ab3098c1328d332b4a34aa6aac5390b1e16646a98d591aba1cfc3c087aa9a5b16646ac858f1aa6166c6a6802d006e33dcaf18d2c9a9714ec6a582889a7f07544078813092a22a469f8d5c9a970994ada4d3f9a7e14e46aa8d5905921b1c70c876d0dd21ca43d9837b1a95386629c87ab065e1ec26aac5390f021eac394873f0f9a354a364cd310eea1344269853909aa130c3648e8f1012204c92487cb1c3208fc11e8d551a921654af38d332b66355c3048d5d06fe0da417582e3059257a43d886ff0f6557a66aa86770c59579e11e853b232e34ac02c95d11aae571c3388d530516497488f55d180b209b4aed4e199a621b247478809244a14ec70c8e032ba23a1c48795e181d235caae8c53b25fb19c43518e8c9c3334c47478809244a14ec715828b06fa0dfc07492fd1c32243c6c14e2baba20da2364cd310eea14ec69d86c904a237dc715880924924894af08e39121e35ac05180ed00d6014c6ed82692bb5578629d91dd1bb6205491346c99a7634c41228e370b2a075440487c31c5257841b6836906ce0b4436455e19c6e16540ea880f10b638a4af383372bc1579e1ab8e24abcb0e046cd55e186ce366c1c08e3c8d930cdc1a28e1d053a0a6c36481138d96044c0c7938e9c57070426884d309aa130c0eb842f1c553a8e14587aa9d1f07040eb81d303aa00b401b858f0b321654af08d8b0496353467b8d2d2bc635626c5cd231b163a8c74795e389425602af0ce990496354aaefc0e91b0557761918188abb716ec0f455d98a761a5433855d1ab7a0d9a698c7751a625744ae591cb2b7a0d9c6e555d18a725744aebc1bf1b1d5746ae88d8eabab0e246e955d1aba2372aae9c53b01aa2f52ae8c3811ba5572e09b81b71175572631c85849b3b19043d94d318eea34c46ce95a51ac256cc11e8dc31ba20994adc55b38a7656ca6cec23d0a7636746de8dc304c256e2ad9c61f2b65571e29d861f0b8219d26cec0e91ac120be19082fe8eeb1dd41208d9d066e20bc26884d309aa130c6a495c906cd570e3508670ab5302ac3394d9d8eea36741208243105e56a429085232b860d3c6aa8d472b960d7cae3853b09a61354ae88b1f15da2ca407087731a563564ad282c105f9574629c836f1aba350cae6c3250f5d572e1b495c987023572ae1c3451a9556a6ad48cf70a7603d4adac0e91a5556a629d95b51a6f34ac05594ba8eeb20bc29185212b5234dc3ba80751a8e572408e82b902ea0d4c69f95c30672290c0a384ed02ca4cc4458814323362c4aae4d5a92b955706233847116711dd6ad495c11a7634dc41785230a42134c2618d4704aa57246ac87752b9a350c1b795cb05720d4c69f95c306721b1c58d8359161a2164ac5883916324f0c14e55cdab52351c69b85230a42) (ReplayFast.packedGroup 6 0x1e241698bce83db208c412881910b607b41ac82d1066e0dac7144d179b26080c6d0482f89a6135441748cf9c4a345cadf8e508e8301ac0f846478e82191c00288cf1b7a37b48cb8d63040607ec6b78d611ae60acc19085230a420dec1b5953306a5386629084d328da1b64155836a9bdb1d0432393569b7b14ec91391971b7a35e42e381f303ea0c840328d6f043633e26dec21d043e35bc67c83212bb535ee6bd8e6f1a4135fe68c821f1d0535ee10f821b1cb135c66808ddb1a1207fc6e14d019a0207ec1028cfc9a0334041088dbc919f191c29d80e91ae60da47158e770c8e14ec074876d0a72360c3d78d5f064a57b23a0c6470eda001429d84d30a721354467828b01d235c46f68d7b0ee635fc6c187af0d6a1d046bc8d6f0442085c1058cf91ac2358c032823b057607c471582fa9bdb14ec074828b049639cc6af48cf8c8e0a5429d80e91157357c1c48d828c8f233c32388ab1d1a355e1c48da69a9314ec45dc0d517fd22ae45588cf1cd6191c291852111760d4429d95d306aa2fae06a8be29157233c7358647000a14ec45588bb1c0609ac97e8e869177134426984d5098608ec11f823d1b963a146a4859500663a340ec82890d46204c33b8e870f963542455c76d0a7614e414586711d0e09b41358de71c06187411f8dcb1d0a1dcc7448e8d070a1eac729873f042e3a0a323c8cf1c52233c3b680051cd6191c6f3820303f6081c7298dcb1d060b0474487731d1a3a143538e188c8f233c45d8e031cd62fac291876d000a134c26a8ea71d0e243c4118829107222ac7568e890ee63a3474286471c3237846f682fb049a355a323c6770d4e1ab47418e81087a191a756cead1bc2372c16182b7042608446c48e452bc2044419c82d105353ab626984d505820aec17d8dec9d4f39ac002853b09a6135474f91dd0b963a140f987731d120b04ad64beb9c52097470148bb97d61db429c88bb1d4e0c84ae64ea7919e22ec002852309a613546f082fb0482355a45dc8cf000a22ec6f64e6f843a087c6894ded9c52372672982030436087472648bb97d6233c3b685391b921ebc1c38ded11753936af08de69bdb2fac3b688cf1c3200142918521057e0ad4161834f120237ac6c686a71bda38a40fd8dca9b9300142918521065e0cc43a28dc9057e0ad46f5834f1201372645d8d2b8a7206fa5f5c8cf000a54cc6f08e9f1a562facaef8e3c97d70c8419183251bca2fac6e44de58a4614849754beb9bca29b44888bea9bcb0d5473e4dc997a22f7497b8a6a919f1db400285391cde0da4715959d064a0b8c3d79533119e37cc71e81fb1ba536366e48e2503f63792467ce6f1c560da4ace876d0a720c943d7953306ce0a8c19b82d1047e3ab46e982c31c9a3a9c6c688bd24de233aaf7cdf31ba6080474e559d9cde38ac1b3836905461db400285392b3a57b4af782c7059654cc11d87af1b361cfc10e8daeabdf0da41b382a309aa134c17e8e2b0462001428f95ef1bc208fc11e95f105121ae421a55f5abea088410a8dccabeb348410b8cfcabe700fc04655f19c5600141b48367054657b426a84d305fa374c10b82152b3d57b66ee95ecabdf07343b6852109a614e426181dd2a660b143d7946d2bca1d3aaf6c5232bd30b1c12081a8ab3b39bc1b48367054638ac6d08ddd058e090411d8d4301e23882737ce6f06f656741c08da0ab3b0014ace821d0436080c73783812b3e364a6f8c2eb2bc137b66f687731be157962e38d54abc714ec34d8670ab3f33ecada8daeab3b39bc1bf95e49bc35674acf8de11c4207f410a95eeab3f5674af18dc29cdf001473795e92b3e09d4ace8de12bc7371c101821b1b7a56d467e4de183f6083c1088de12b6a344aacfd5e91cde1db400295e32bda57c4acf8dc306fa363aaf8ce2106fa3682acfc00503fa0854af7837d1b26134c17582c70592169467d8065007e07d4acf8088abdf56746ed95b51a1157b60028e671ba63ab43b684d303fa08546f982eb058e34a4032803f03ea02242b4959f8aea171cacf813d0e1157ae03281f4abc757ac1be8da11b1e085c0fe82152bc557aeace8dc31c42174c0fe82152bc2376aaf4ce6f000a0ddc19095e786f2366c6c781fb04260844af1cd932bc307cc0f885c700ca3482aefcdd303f608446f98d292bb701940f84e6f8a461484a998e6f06420acc1a9836aab7f080c6f24e6f800a39bc12495b99c7a399c10d821d040634a474e95b51be539bea9980050a46148426984d51d5a0aec1a9836b05fa399c7378e3d06fa36eaa99c005048608eca998df31d5a0b0471e8e671cdf086c10e8d2900ca07d42e38e9c9a2f3894728821b043a345c73795b580ca56962e381f49d5b3ab473e55339cfa38f41018ead0582399a74fce9f04a2571cad98dea9d3f14ecaec91dd1bd73a7ca998dbd042637aaa99c20703f6373274fcdc31c6608046ed4d4b8a425482002c0051d3e14eca8780e91a95543e06995b8a977195c32a8af09e2f2bdc3318b389a97352c1c08d5e9d3f14ec74f919701a635ca74fd5b92bc13a461bc837b1b750a9626984d505f60a9415392228253124c0944e8fa496574273bc34506cd34ae7438d2b1c5135de29a9502800b00140598d771ce7148c6ee81a89cab1ebc6e94e0990121f0c14e4de99cce0dbc71e4ddd8a72362e09b81be9aef00142918d6d8166))))) (q (q (q (ReplayFast.packedGroup 6 0x86cacf482f800a002c0868321105e0c0668b827506011ee674d821d1cc1174615c82fb06030e04adc41efab96043615281dd0392002c13a8005060204340f78323119e33e41b78e2b1b42090473941ef800a002c08682750a721ee4467836f037e3682086c10d06461ee2086c30105a20a940ee81db0392002c13a8647000a233c67c83671c5639dc19b822f046256cc1ac8859107204340f78d550d8a386414e86f70ba2392a086c1f50aee171c012810d0536390410e8e4699f3134c26a82fb054e394c10e821b1d0634642b995e48f730c041718d2b1b4d0c063dc832506460c023dcc4d309aa0bfc17e8e771c550c06152852109a614e426a82b305820c046958e2b04861e243d78dba854b002c13a80050a7237843dc832106460a940fd95d699ef051c9fd42a5800a002c13a8de10f720c8c19082a50a7206fc6c947b9800a002c1528cf703f61ee41b48de68f73002c00282a519ee07ec3dc8de699ef001400591cb1b961ee613a95e71bc10a9615281f303e2171c03287b91b9a22ae10f8cfc8f73084c10895e0854b09d46f082e31b96084c1088cf88017191c26984d500160a9445587b91c5639dc17e95b319ee3884730823b047e08f46e38e5d1a861654304803303b2204c3e5862b1cce19dc1444cf780161ee471588ab09aa134c1528e7705fa56cc0e68367046208bc19b86470a4633dc0ed81dd047609041218e1d1c7238dc6918d552b8a3862691c2d10aee171c0f780251c66043447d829b1072235267bccf700161ee471588ab09aa134c1528e7705fa56cc0e68367046208bc19b82d10c8e00146f082c7059237146e8823f1b9e348c69285770b8e07bcafa8dcd007e23ec01288d1021a1f0c14d4d2583ea3554032859f2be9348e29c86f70dea395267bc8ab09aa134c152800b0f7238ac73b82fd039a0d9c118822f066e0b4400281d1042e08546f082c7059208fc11e8d252bea348c6868cf70b8e167c2ca80331aaa07643628e089a4b019401f81f50aee171c0128e991aa6391c086859500660a6c93781d88f7322ac152800509a613543dc82ff1ca6372c10b821519f33a0cada8d1891570a94005800506d21ee47298dcb03fa085c10a8e4c8f7338a400582470f710a9600582a511560da471448ab80160a9432380050a4214e419288ab0f661ebc33b86410f1238dc16082c31d3e370c6c38e390b2a22f43048ca790261f2c31548ab801638f4152c0050a760a94338869f0d4622ac1b48e2b05c608ecaf748ab8a7222ac19181bf1b4d22ae18181ed1d06379c1068d58854b0a9474382a5052a22ac35a8e9b000a0da471582e3047637bc1008dd091573aa4152c2a5115608f47158e8c915739cc6dd45d18a762fb43318ca6854b14ec14a80e90cee191c002852109a2134c29c86af0d6a0a940e6823b047a39cc3dc836906ce0c94171832304621ebc2e887890e0a1bdc2c2801b002602246c98d8f03fe33ea3dcce731b4d0a967158e851c063a0c6b98589233e47e448741ed8b9607ca005c00b03da366c1c38e3c83db0ddc1c18da68017002c7128e7d0712368a005d19706da191c00281ed001635ac6f08e21054a38e44558e330442342403281f10f7237dc1218e37248e23ea455c00b054a38e40028de1232e35ac0f6836d0c8e171c0f981f500ca34243dc80ef1b611ee6487882510b60d6419c8e2905d63872152c00b1c42465c6b581ed0c8e001429d86712b66172c6fb81f303ea56f40328d09044238ccaf18d4b071a0bac70e833904d731fc0708bde801707b40e591970c8e001429d85230a3e0a2c3388d611ace09ac7308dd103b6091c00580b11d360884692806503e207d40448577004a04b40ac426ba32e07b46b380050c8e358414587b90b8e07ccade800b1b8233e413595d31b960ce49328dc48017171c0fa801b002a002c0f9853b0ce2072c290851f03ba09242fe862525e6355470c82a48f73465c45580050c8e0db48cb81ed051635846b387b9049235241358e0306fa365a6a4c53b0a42134c2618d490caa300cac5878718020e242f08dae8f7337043dc8cf89acf00143238d610a760a2c338836d03a233e46b38d6f1af2085c10a8e0d2bc209acade95d31d060ce46f88e469af337f43dcc7b9121d35be002853b051619c46b385c703e607d4ade80651ade08546fe826b2ba6394c19c92651c8135be682826b2ba6346419c92651a19359e6b38e609ac314ec1458671047608fc11e8d611cc237446b3c217042a3a6c6b1d5b51a4935866b095d51b1d35866b18e5d1ac2350a6b1c217042a358c03281f50b8e354c6b08e989ac733dc6918d61806618242ca925303b133e66b78d61042e08546bc95b519f107b68cb81ed000a14ec14586711ac6191c6b388ab0a76134c29c84d50986352432a8bfd1806562c60093c3178a0bfc1be837f1b75359e6d9837d1d0d358e6ed8d631afa37bc1338e129ac7358c13682691acd358e6b1826b1bad376e11d8ddb1bda379c1bf8df29bdb09b46b781fd1ac1376e6f78e6103fa37420f6d197000a35ac7108ddb041638cc0f6826d04ce38e4ae38df683db38840028ddb041638cc323853b0a7207b471c86712bc61a746a58e311806119c60841eda32e35ac6ed8059000a37841b686470a4616ec0f6890f1bee090c12081a91bb6388429084d309aa0ae41628e1d05fa) (q (ReplayFast.packedGroup 6 0x3a4629781a69d1b018401e808c8dcb06540e782b10b02470a36fc6e50dbe0a8441d85669d13055caee47318e6212bc39b4de989ca37a2743c2cf058e1b441584e8583323a0e0a181a49d0313f423c85509cff13142a84e7789ea39ce0a193129aab072c6aa4e6f8396579269fc2131a7d39ae3ce94729ccf13cc9dc4e6182a2514272ec4e924ad167e2cf92449cb300fcab44e558e3648ca729c533254139462c795709c9b53eca7a4e4b82a24672723c4e1278d391627993d0882b13cca1d4399873210526b8c5ab1ae139062e0956e9c7b02ac11941d786424a420e0c1c103ad238601a88e091db138429988ec894b13d42524e398372568271bc5012ac138ce19381572b09214e19f885310a24a3448c8dc49c57116422b83cb2a7938a60de955a896f47c43ac92a7032612dc4304e25859e0b1c36887089b6f01f46db4e21873638760a184a49c331e84aad4e138f36383637f878a9c134cac4dc4e0389da139c50c4dfd8f4a0e4a6fbc32d071537ce09b8d069be313d49844def8dc646326e6cdcd1e02083410c90d49bdb0e6c6ce4deb8ed614c26f4c6e31af9379e0a187070fd5378609b81aa9bbb45f4897867d22fd376e336845a9baf195406a901c9ba325042ef89329b9f195433189a29b9b3d6488381ff21d5372eab58a2a9b9314cca5e4dc787360e74282840c9b8b064c94a4dc3897a06ba054c07b01510d1e1a385309b830e7c2468dbd83321d942984db188ee368a6d3c45d1b470e6c1cf947a9b3b13ec8694d978c821e2a6c7c39b073a51726c6c507091a0e74390815709b93626a5781ae9b0f34141a94d7f862a551a6bec537280a12726bdc47b23d935c625083b89adf170430d85849ac303540698b589abf13ac95d4d5da49e06ca67ec0d5036533e6286851b267d233e40389210f2122ae00281df19fa17444558297119e0e1c67c4cfd8ba222ac67e4cf99b1e33e46cd4cfd9ba634a41088e3c91570a5c6ae83210ba222ac1c38cfd1c7935762e88de09aaf195406a8d7c9a9701d40854d1b81aa2ff22e8cd1b0ba23a3268dc5d11aae0a5a417c2b9069d174600285d106fa0a323dcc0e10cc635f22e8cdbb051200141bf82de852f0a2400282de85130db414482970ba2357214bc2971a360a241b687b91ac2348c4174d2b846e0d4a68dc5230a4234260e781cd06a5341605394e69a0318942c248c38386230a2aec6c70ab933ee29c87450f6520ce93782a085130a243dcc36d0ba3001414642899ade0a244198cfb0ba20c94aed87b90e8a38f267dc5d106620a244198d0906da14e4aeb821122321ee43a28d2899f3084467d45d1851220cc6b7829706da340415b82a3066a17440be88ab9a0a366a2e8c36d0a421ee42e388ab0f0a1742455c5210a721ebc67c87888f7322ac3dc4d018a4614846af834e90670a5c68480050a46148402382b3245253941a942899a120014144803d008e35c40ef4289800a35bc41982891ade0c9414b836d0a4614843a28deb0566352a42fc37526361e4a31dd32106e90a2600281df052e0cdc1b685210a3e14e469587b30f5e1db431d8deb1b1a1a9c359835b0f12217c38387cb05123404ac084308c770acc15f82c10c750a2633b8deb1b860a243538e391c6e182468d4d2b800a077c419cdf31c7a07ec10282071ba634a46a18e9c852f0db41b382968c7700142908789059a18ec914482f800a148c6ee9234852f35bc4178d611d1a34241b6800509aa130c7298da71a56377414b81870d6a1abc01e88331d06085c6e58d198b5a48a2417ce6b1ade34241b680051b4e34ac0be81771a3236244178dcb042208647148e8306da0a5c35a8e8c905f001429084c3008e48241609229261239fc74485a9092e1e244178bb09af3011cab34d738ad648a26b7c00503bd359e2d18d63808e48a26b0ce6b1c520dbc7294d5f85c60da26acc5c703e5354e36382a09a970da41a74d498426077a690c5c705c607ca684cd211a11350e2d18d2490671484269853909861e244194d25808248a2691c2a306d134861b68e729a2f1f544084d098a46069a455c8ab1a4208446e648ab842622aa682cd8f03f6084c6c9810d1b5d33f66e981fb042637cc0868e9c99f31a9c93648cf919e33e46e182151a1133e610d820f19f9233e7108dc70422344a42cc403011920be74487731d090a26aec869b0511209668b8d9a8f73370c68482191c6517462e885390f5e38f2323cde91cf917466dd8dd302fa084469443018f0a36743c442a581aa357a132d24d03b107be0fb829e821b171c03281f88017183c1154005821a17441b480050c8e002c15281ef04ca0c022e8c0050c8e002c152810d1b9207be13284c305660b0415f931303de379c7448d891c8a081410386c70222346474195811cfe00e424b85970ab909960f981f10b8e01946bd8d7f03df3a441b4410d854a002c13a80050a46043442c81ef048206a419084d309aa17420f7c00500160434190882f0c8e07bc67c87b904ea233c6de826506da0a940ed8d0d1a0a086c6fe8611013e08ac412885b06b20ce472982eb1c81343603280889a0b3414308809f0456209442d8359067234641758d0c99f30c8413a85cb03ea01946bd95e32b710996132825d0f7256cc2e58dfd03ea086c0328d048f7339843dc821b1ac52166002800b021a0c844178da1043a) (ReplayFast.packedGroup 6 0x31dcb2b8c1eacd72144b2ac5010aa204f45c3cb87094912de3ac92ed096e4a9c1a081b106e60cfc3be86dd0c1a053404f825d2caa0a7aaa3c865187d5106a2092ec95c34d9442842db8906154202dc6e30a6e13942448713061205447938ae1293a23f41ca803923e24c7488e919903660b6c02d529386464a4a8e5c22f06a521468e59547273e246495491bd10a214dc37195cd25da04740d580c314ad2146aa3939f124221ac48c88510eae1c3c1b687292cd62a540c98355234a0d041b9825d14e559de0c98b76aa8f4e7c48d93312cee0c540a392df2a8d59de1b687292cee59ac0cc81a70186297ab3bd39f123246f429b92df2b9959d606a80e91f8d59ce06281b0ace3166c0ec52d3a5a606ba98fc4eb0e1e051ca0e8cf9115a4c7c9c7566f89d6510ab36c5372b9959ae8fb955b09061eb2b34c4cb0a61599e29b92ec90870c244214e7f88ea39fc94c4865850e035443253ef828a4fbab32c4750aa1598e2808550acbb11b4abe48458e26054416c8845260e4a34b2e56619e4e23f4483965fa3e24c1cb2ed31f2331596e06181a6acb3190c06184348f9f1a443e78446acaf0354277871302a255240d95477896251dab2ac1f70455594e8428ef30422412a1efc5df09de22741ef84b907dd5576189955caca30c4c1408374ac9f0c4c1848b0291df1a4c9d888eeac9b06e49b2564b9f3e3ca40778ffaac931c3c8be84b106e14cbe09b932ea85b1c94a16564781a63d62755c7b51d5559162e78350ac870d948565641833206a2b1fc1392c7b055c1918186ac77034c06a8a70a93f1c3ca4f52778e1e4b247ac92770f2558e627e84790a9d58de287850d036258d68d0944aa3b317843984371a3b21cca147c35525da0a3c1b856338626290ab18c4110a6148d613d9234ac5f1c3c8d2562d83ba09427aac39d1ea958ae72294c8ac531f840845627a02a15347e256258eca06641518d86ac470c540a394a3850e45f239bc8fd07dd0f7e44e93e90e6e528c1ef5621850e3342b0fc86706e957be18a84f30e1e57bab0cc0b71e9949de062864f23691f06a7d9277157d016e02d818f03221f043f78122a4ef1b8c387939f12362274399831314953c9e38983090e65391618a889d26624cd47228f271afe49dc16c82dd0d8e0444b0c561d976609f45ae561bac3630341418af4ac3709dc13e8b44ac330a8441b88c2ac2f0c54b0ac1472c19169616785a51c49584e371877aac233414691c3531a460d42b07c52d0351206e3e2881a80570c540a384f30e1e1d5c3c7941d1236247c47e87f3251a1ccc93b81670dc600aab06c27b244d582e0cb8530ac1314bc0d441f98b9a07e26f5c5810afa0e7c6f545fb8ade15dc2fd51d1832e14a40ab8e991d4e47449574ddb8aee0e742be839f1bb515e62b885790bf9581eaf58188ac0b02dc1485603848e359ab00c0a32bf557fe282808cabfb06dc9b255fb80c2038aafcc1b726d157de03f8a48abeb178486155f181223bcaaefc1bb0f420e4a9f1c70f0ebe4f8aa70c1990eca577c1c3837929c24c8aaefc19926d2551415a95deabdf1ccc47e91f125924e349fb4cf780f633daaf6c4030c0557a61628788aae755cc16452398bbe48e2af3c147234557960f881f300de1732af1c1f500de0beaaf0c1430355577e3b28353069e34141bd8786815f02bc11c55dd8392073412742ad839e0ab491155d99e9a0beaaebd45114c157561bf9098a47309fc91c55d3a3424e7aae6c4e526f1572e33b87aaab8f034c13f8106ab7f186411c55539de6554c84255bd80fa01ec59655b98f5256ce1458392a9a70d7c29f82a329a556b63b99188ab431b3c3b5559f80c20222acec56b0af61c22ac5c4e509e62b02ab8c5ad048e358aab7c317213155ae12881deaad3051ca5f42efa6562c5a176c2ef05da1372a22d2bb121a5112ab3c299058d55861428b14aa870c5c0ef4cc189ca13bc660553d8db6394aa99c11d232d54063f991f11c963012a7ac895113d539eaa18a74a9cb169438454c990025402a57c30f0e26227499a8f2705b21b6c14c82caa9232004a3dd3311ccd51ce1e5845aa8bb01ec58a544fa89e399aa28c147236150ee0a389110e1e1d5c8d18bd8a817468c5e4540590ae21229fdd58915054f46145838ca43f131c90f53c7843a08840844159832a05629dcc70f28964e7c926875f15394dee0cc82a32bd20d2a9abc14723394d164dd89bd00494c660df9368a61314149bf52fd836e04dc98c52eb8a0a00f417f92d780ca023295dd2c9273d4a8603e8b30a4fb0c841af82a3071a0bdc93e82c6a5230c3c9de526fa9221e3a936c1c9058d495e0a3811d02c25322929c51b249f034c0d8524d99f21e3a923d3bd26664ae2922c147234d252e1aa894aa46b4fcc9cf485f84fa1c3c32b885ea44f034c9bd81b2a2af423c2a69156a3b745f425891daa3db0a040ef51dd8506077a8e5c147062a45f49cf891b123e4cc494692d724ed465e0a59344a26b4514841854d226945fe0c9937ca2fb1c3c1ba937d10c6146c9f05107a7e64db2875d1270a9a448a86ac147012646a493b50d3820e1f847acd1f1259206c428d944a9c3b13d470e4cf789e633da780c0bd027e06aa756c197016e069a753c39d091a1372154c2a90237054c08d4e9f898e502a74dc15500e5107e0cb841f01613a660e781cb05f9))) (q (ReplayFast.packedGroup 6 0x6dc27587290a7a5a0cb5385d70eda14d4a2187ab115a22bc45892c9237a4aa444e925b08e246ec37193792d0e050c8c25379a7862a1292dd27d023a050c9bc91ff14e5175eb539683036e1ca4a9e96b109865a0c0db96a70e5254f427584710a8e22c444e88af237a1c3c92d87330e5e177c2f085d708e20db427593c3150a0c642998e530932212401c8871074d496e3949683036e5a9ca9e96b10db646bc325925aad634f0c546553d8a7a0d7ca7482a306421eac1a582f724fa0e34238861d023a050c164953d15895a860a384eb0e1e4f0c5738bcea30b1b6c255842f0856459c3b99184a82b13aca0a44c38eca1c1c56e84c32d41109e216842708a55aa636d91baad4b5a94a215683836e13acb53968308e2151c45692c927864db453e5683ad4e06dc27584710a8e22b496493b92d521c1cb4156a989d611c42a388ad259206dcb549683ad6214ccb4156b1a6da2a52b41c4eb0a8e22b49649682ad5f192c9f59578ad5b1c1cb5456ab8a5a068421b56a9828612ac19082cf2d5214bcabc9208ad531e243259208ad4f4654b52c8ad259235ca039c4d700e54d2e08e81a32696126a2dac53509d612249bc8e47223a00e42c685b507a217a41d3887111915a8e08e95790449215e42b8816a9630354a5856a18332122cb438143242a12aa0acc13102b1513620b84732d2e10d4327944ca4af495c0b2569f81a636dab4ec0c30c9209642d78436908321040d4569b8326493ab4cc07f07cd5a5e20b8473286d573620b864b01861e1c3c5843508e65732abac07d0211555631f841708ee46b433492c52aea1d8a221c80323e2222c456955508855a5629d866926055a4e295843509025736297852b2b9a06a2b48c1b104e220b44015631876a58c2b47c477082e19a429d83c3083a4c0c31e83af23594c0e2c2841126055a362878540ad170eb493c81a30865555e40191f1111622b4aab568988ee4a62b43c1432c815a1624c849d07420474b07d60f08655a0e275870f0f2654bc32b8a6aad032c2c2f08c58a20b3d3c87481ff22090f4e1e9849c814b133c0aa80a4acff0f2426e567d8b8a17f2b3dc323026e060a9e9c5e127a559e60cc8d08acd7412c0fd9064acaf01d41f356498b2a0752ae6c4372a8f01346b8548f8e1e1cdea0e8736a8d721a4983957ca7df4be41b9490788d6151a1d2c8fd074a241a46bc35b10b6235a9f1c6b321094ed69da8868a77f18fc8d753819de6412c0ff9064822704b4089530b89d64c2a99fc15103654c2e4318869074b4b2498383a4a5ff047497f528383b6093a93bc2051a59496e9e18a54a48f03148db5221a616426a8edc1cf039a0d2a8dac1512332078c9df47cf8cb21f3a447c88f100e06b24adc461077a03844ad51078b4e19326f4d279058640ca6b9c70f2499357e09b958c9687246c44e872e95c34e7c94d966c908314b442091c292bb14b40d3495b8cb2104a4a2c06d24b5250e6af8de908ba488237cc5850df251b241fc535267d1f1635a87b48f8314d492346df80c20092330c4e528d5066e9959451151903660a38151151900ae01580d927020364015819b16164cac58d936500560364585836d0e520cd41b492828337066c06c870f00560a041ba917d23b6218c0a885e5259230f43c99277188e198c5e743a5a9fe512a154cb0b27862d220cdc0d906da1ca43d78ae08227066c15440d980561f04189831514a23bec01587c106260c5452893f9168613944ae895b05a21c3c1b687290f5e2d248cd8533115a22bc48591f125923d648de8b1b28961e4c151851b0eba1d6c8468af9035e044c06c80dd0cc2053441e883f0f8a1b7c46283a509311f063e0870f00560db43948375220e45f4b2491db10c621a42588147029a162c9648f59260e512c3c9850d0eba1d6c2a189430646426477d87ae928716cc32780c505a22b2c5288a9d128625142f085e50546159c5678ab3107612148da829b211210f455e47c180561f046b98313062a3bec5284d738f823bec3e0802b1ae646c4258814705064f8c528948f0bca2aca6b9c02b1ae613cc97b941d16361fcc96f93bc8f830db439487af0f820dbc85047c18e520db43d7802b21320c8c3e08b49263e29423e0d2f70f81044e14d811305394e061898309161522d645a8432a6c33944925911e9ae71f045284c0382a24df2141cc0304fa0a0c57c4c03982a09dc5a648f1914a23c2570c369215929fe0698bce93af011c05382411ae608da41bc86326c11fc606a8c0280b70c5402d47c184ee29ea02dc4eb028e024c86a917f23e222b49c0402b86da1ca402d87af215a0da401593650fe242b2015d39f123e4c1cb378837054642340e3802b1d0a1f0241bd39f123e4c1cb37883710870d54850483793ae00ac54b46dd896e13aca2188b910d622c444e88ad263a47c4389830902a22114b30919905ba1cd41ba81b30dba063c02c85b7040e0984150883703d112de42184eb288622e443588af255222b442791f10a6a064c1aa84b690a3030c0d5428f823a53ba02dc8510a020b6c57088510a02057caa3805b1df60a3c61188211836154423a8287183a035453f8afa851f1b8c29b92ed051e2434489830323e2225c95393ef2b99551e42885011df6154423a965703260d54421966b2a8e312ab2bc8510a02154423a845d10422b8477d966b18da) (q (ReplayFast.packedGroup 6 0x3d649b6879301aa31d43278cbf03322702b39d28d2ce55a96b209323023a5a8636d94f8ad1732b423696839b3a0eb464e566188da11c464c564f88e232d2b22c467193d1a362ef868c95af10dc56b8438a4db18fc2408430a3db5aac0d449e98332030cb22497389d625cca0f89e913eb22b4964936c93d329cc09b82a913d25904456964717a127a615493fa938b073c9364973824a29cc1918157026e056415484eb138a510c8cd854708e227d493c91c5195a32a44f489eb010a021c4b9802493eb32747b08c94938b22b4964936d23da22cc47488b9276222c444e88af255222b49648a73024a0aa4275964f13ea14d44e2564f8646055c09b964118ba11c48e28b0d00ea0a14084944d2b37035462f49c58646055c09b8159017202fc4e296a9265d47b645692c926da0494539832302ae04dc0ac82a923da27d4b208c6518ba31a44b991c5010e27124fac32302ae04dc0ac80b9018602fc4fa89c5064604dc99782a328f71c149dcd229058d27d664e89f713ea51ea8f6c8af026e4ee49fd964118c2319462e848123d927164e389c528f63172aa7c085238951ee8e2808500494fee06182dea7730c8c09b8d9d24f231740cc82a32af24b16904959aa4b3105c22b51ed8a6646f427586e32d093a2e3258788824b4f0c0924d7f88e2151a539c2a9291526be21c843509425282314c7072d5d12de0a38d7e824b14f415481bf0c5204dc4d784b71ec229cc09284eb0c965abc06195792d561b6c0c6852d074210d422e8547115a22bc45891f1237a22740d79477206e593a092c13702be18a415484eb0e5214f45b884710a8e22b48f88e8b031a06840924875874e048c3f78874a06f14cc24c41258f660492745c4eb16e211c42a388b9276204dc0d480b32b8e2d42616c491091e0ac2614c4172cd2116a539c4b70a7a0aa40df8f610c5226bc60c8c2d233622b48f88a72896f0aa4314853d037e26bc09b815f09d61ca43da8c29096e11c42a388ad23e23a2c0619579031a04961b281b1035e3ebc81b80c7029a00c40918125016912de61184b718b13a2e275870f15c62dd2614c137186630bc60c84710eb20b7cabc8c290db61b8c9b58c2c985313aca2188af255222c429a87790c4e5aac1d092591c8e30a493c8c2c935f1ca40cc81372c820a5c4d787651d15434e9d88d4b030d3a2e29e87b30f0e490c1b48e8a935f04dcb2080b3018626bc16f4c2b850e2dc25e0c47108ce310a4d7c4eb0e1e2b8c62c828708e229fc8694629855213ac29e86290c7e2f044d781510612598499083750db61e2429781bf026e55e48f649af8c520aa429e81bf1ec204dc31f84eb18565abc06195790db614b44d7954f086930ae31f84eb16da466c45689af259226c636d944b0eaa1e224d7c8ad135e03347ac49af8e1e19dc45688af116247c496496471eb246f444e944b0f26031406a80c70e5e146c286875d0c9e16cc33281af11be05349408c3f135e26c424c849d00721eea5e0d3c3055218a429e81bf135226ac31f84eb1ec204dc616853323361c3c45788b11172540c8de889d276230640899641235e02cc05c80bf0db60094399872f0932055418183a1235a30ac23380d5020a01d41ed91c51851211620b8477086918a6387853d055206fc09b84eb282a2f0431492c502a20c24b30884526420dd436d829926d60b348f68643018655e40ee81db0a5a5aac21a848107714b166138a7f234918a66198c690c524c3c93c91f1193a22b4a0f4bc1a82a14f415481bf026e13ac0cc957917822dd40a88309264247b41ba4bc185524f0c6194a73ad362f024a1c075030d18a66198cad0c5231a2154c2a928f6250a494d19b1529175e5358d3314e50aa64a185d70f3e4b143b282a9278606dc275892b125229f4aaa819327f5250e15481b712864ee4a0a8a9d1a662b129dcc4eb028649e4a0a93b91566247c23693070a8d49462758ae2928706dc15492510e1e13acb1b89432c8e2b8c456919b158954f624086be92870d7c0cc81b706420a8cb1b834f0eaa14ac9bd811d034629cc4a18a7aa4a34f0c38784eb18172b8c54642a98bae06dc1b682a90f3e18fc962878b2d26030c11285b58e0e1e2a154c70f0bae13aca9e8199181616d457182a8938311dca59839d25310aa60a393c309d614f44e089c32966311c233854711624cc473382a88b6b051c38784eb15ce4f0c33b96a10b6a2f1a605d53d2c6e1c3c60584eb2886051c45893311cce175c33b85b515ce2bca605d53d2c6e051c38784eb15ce302c8cd925115f158de1af832102864deaa9ec4eb2d4a54f2b18c0c52503105c940553d828e1c3c2758ae723622f7a2dac4eb288622c444e88af237a22b4371872f0e660c5c2da54b3891614ec20b84770cd258c256dc53b15b54dee151964126f60b1c1658d19817e3462a3dc5d70f3e18fc3c592c52d26030c0db836d2d5a08929bcc53b082e11dc33491ad0c7a18d49815251a8f622c22ebc1b709d6175c9288a7701a6591c45696370a8549462eb84eb028e494438793c324b72b9c5e5525189d65a942eb925b24a1226e32783bb1135496e387814709d62b9c8d894e917b549460a3870f09d62b9c60a523f882e11ccb4551bb88da01f4928518581aa52ca138c27f01a6195c1384a3da4f240cc08e8a3c851f13ac2ef890708d622c4147923e8baf) (ReplayFast.packedGroup 6 0x4d2e20b9472a623555c0d9527d8a6a14cc676525780f6495a8dfc65719f21e4448f8e6fa60e4a34729d2b90a1e4fda573c4ed028e1c6c9338cf90a1e4e3a538d19b237e5a924edc597005e4a1a137c26f0986002429e81bf29d24c444ed8a8b2a122b0c53c815109c22b9a4edc14714e24ae44ed88ac94e3143c2868533189a1c6c9c7492789f24c4a439c4ed0f8109be1378e6f0a7a06fc1af819905460d3c3aa852706422b7c6f281d700124d2c45691f1110e4b244398c090e4213740a2815b03320a8c1a7852b15be0d2c17b91db02b2467453b892708e246149bd81f514e204fc2e593f108b5302653c92e9159921ce4589331115e46f445691f10a7a06fc0048147233a13b41af819905460d3c293832115be0d2c17b8de523b6075c6048721286213740ad937b03ea047409f85770b8e172c0b28f4d0e9e01ec05588730db62bccae08e5298130d7c151834b06420bdc29e87ab24fa0e3408e81430c3a3024b5082c8a84b164c9434e6f84de00249a588ad23e24b24737936f15122a348ff8a68a78346745e54e6f89da0024137934b115a276c0a39431115a4b248f8936f1cde01ec8ce8ae8a697466c9a593cf28624f042388ac0a79f23142388acca69713b48ca9443283e50c467a5257861605aa737c14711624cc40cc96a302c92cde0a388b9276222c499888ad23e2495c0b5493781aa119c45691f1028e20ac28781ac84df09bc49b46678a76105c23b86690cce2f5c98185f30c7a1d2c4e0c5ab086120ae276814711724ec44589331115a47c403d9257015109be29e81bf06be075c19082a305ee06641a787690ece20ac004826f138120ae19087a50e424d443a887011cdd09be456882b06be0a8c1a5822306420bdc0f08199069e14ac004963726f62cdc53c8a4f01a609e41374b37823a22c499888af237a00240a384ed02ca01f403d8b4f16822ccc29a8481269529ce06a8e60926f002429e81bf033229cc8cd89c10f4a0cbca1893c108ba119c9e784170cce2f5c59b8a2112e624da9e7cbfb156a30fc0698cf91cc14f068cd85470a8a13b429a8ac49383466c0cc88c508ba119c23689c1082e2f5c7ac8a1d28f2281a7acd68f29663312539c53d037e066400488ad13b61e94197943114e6105c23b8bd70cce2cdc00c801f0022271407181a3289222d2333c7690cce1cca5ebc01b00420e740718454966f19a4b4a92f3150717cc3a54a73a3e22a0c233937114e52a0e96491f126de47c44ee8a73978a4d5c54149dd910e47c406a81b3036212eca1249dba3e24dc45e693571515273e0a381b29383338c55d897389da510a462c5470a8a13b429a8ad08e6714ec20b84772cd24a621d2c4eb0749197e09f81a881b7036c32f92868beb17d4399487581de3d2a3f4c27902111cce2f785848c8b0c241ba40b1883602c22eec64b04ad16e624685b884d7034c5eb414f828e0c548bf41258c8610d2004c26b138229cc4b9812505521fa4394853d0f6604dc1918a0b00121b6c3c2878b2d5e0b3c29786451ac606a2004c70f09d600242a1919b0a8e143c286878f1236247c44e928d0e6606c418980c508e2035423689cf1985002638784eb115a22bc45891f125923d648de889d28964db43c987330e5e146c3ad875d0b660c4c0d7814f029a21d42ef85dd1902276c4ee88c5120640dc063803900111fa64b9826b138229cc092863f0e1e13ac09b832314161fa436d8789059e5abc3aa852b0f1e247c983854708ba482421847e98e1e13ac3f485432336151c287850d0f1e246c48f889d251a1ccc0d8831308da031406980d517e2273e8db8b368fd31c3c0af84eb115a22bc45891f125923d648de889d28964db43c980c50e661cbc28d875b0eba193c94083130b6606bc0a688750bba4f044819037072a00e409187e9114a03544e753c181aa31da43ac15f1626240c81b80390b1a21d2505c323026e0664b20932f054655e405f947a84d727045398125141613ac3878ae3283e22b48f892c92896146c0d784bb0f26193c7ac80c526da22c49f48729026e0c8c6959433279e09ac647841708b611acb2b93c0a8674b249b693cf0bbe323aa0fd19b0a8e11c467553cfa5923d649b680c504d646dc63a4a0b8e5214f415487af138229cc50581249a570c8c09b8d2b265e0a8ca1951c5a79e0b1a505c4eb0e1e2b8c505941f0e1e1ca445692c91eb2512c9b68793018a1d54327928104d634ae0cc8137265e5904151959d0172030c6954a0b89d61c3c5718a0b0a86466c2a3850f0a1a331c233878f19b2247c20b96732891282e275870f15c622b445892c91eb22274a25936d0f26031428d864f2502282c8e286db265e09aa8e2c4810c9e1ca4399872f0606174c35d863d0c86055c09b85a5238a021c9144a0bab1232fa4e0c12514e627047b08d9d07424dac36d94a5027213ec50552c586463674b4382a301864b126a5c0b31a95282e275870f15c6282c2a3846d08e23342505c4eb0e1e2b8c0ab88ad116247c4964889d27d2512c3c987330a360c0c0d78187097601d45058cd10cae2fe24e0ca731ec229cc4b981251b3a0e849b586db027213ec0ab84eb1382507c275870f115a22c48f892c9113a4fa4a2587330a360c0c0d78187097601d4505c46d07c12706275870f15c64dac36d94a5138223f4399831316692706505870f2592)))) (q (q (ReplayFast.packedGroup 6 0x10d41cd86350642271437c4a219442064c5f691f1115a597461d934719a52fb6987809315152f9608380091782119c46288ad23e259dc54d931117b92f0663e8d7719c5288654d8ae71849282e32a96b68e671954b5c45f386060dd2137c0d501a63002083c10704de282c39981070eca09bc0db83690be5250e3f088ad11ca466cb2e8ca917ca3254238827f2b8e02cca264733820e09bc0db8a210e665b244a14a7fa3e2494cb59494394e21d949868507033229fc4a1919b2d4e30fc66a871b02a2536c52c49438eca22b445c886b27625b049b88bc1188626cc1438375060606646848113052e04dcb2080b3017e042c05289428e67041c13781b70012282c3994a73a94a32f2399c765033214f45398adb0e66132c3d992990f0e04dc216964094e729cc456919b2cba5a9c65e94a519ad29ceb5f937118892886083876504de06dc0cc8009144229cc53fcadb099629fc94c4ad78156480253fc765026e590437f842d0f1129ce5388765261a29cc456919b2d7a32a464f96450a1e142c32a8547111f12c44474a73a3e24b24b5f8ca317c6494c9744a7182724e4a510c765033214f45108adb0e665a5c265848b0f66326c94c8cab0f0e13a42168a70944332942338a21233655f451cccab294a326a510d6c1194927a62878544911f035444784448ed35a54a528cd88c7b189c56b45f393d20abe09b9640820f09bc0db80090be614f43d8863d055e1da451096c9286228e42838113026e0cc44e296412d8a02cc05c80bf14e64dc43f088ad2336507c67584e908e20a1c6639247020d29ce62c89c31856313c23880252336055486988b89473336498b8c46944332d4b278a21115a22cc9b888e918663c3c2e9942b17d928868cd8a21294a32b23b4c53d0f625b240cc94310eae28e4270919b259a2b8c456870b097a47c496481b30f2203143278a730a76105c614845b0ed20e741e48507026e0cc44e292f30e9929ce7ac8b6a94731d5c29a8a3914e629649a18c4b1986491c7304a73915a4dc47ac8b6c947314d466a8a39187d0abe1578cf508e229cc45693711ae2316a539d19b2afa33b4a528cd2855f35c429a8a7326f2466c157854494e704e4a5296c514e6510c2748b9c947311c44c2d3712d4918f629e87b10876261431e8a3901d20a0c14a80d51ff528e6a188bc719592886b27957d1939261631e89848ccf0ef422145f394fe17cc333826f0332002451d8a3919c652cc6958a2094ff199c1378009130a17ce13785070cce17cc53f81570e420cac78785ed05460bf40fa80652b9d2f163218436930b119cb6196bf24fa22b4a52957d19a5199e1378bc502ae17cc0cc863d130a141c390832b1e1e50c49688e990e9a17b436d82a305fa07d433380652d76061ca219631023a240a4c2c00904de2f1431e89851a5535c69628d2a978b17cc13781b70332002431e8d7128624ee4b628369178a05dcb3953b98eae4ee48cd9443096212bc274878f123e4a340d980c52cd14ee63ab88ad23e24b249b887912372193c0d980c525022daa6b8c63d033226146b8937994e63d6609b96c49ae3466ca218a1f143a335c2748f5894e751fc4564985833204e46f696c5174e2614a59463d8a6a5b0a2f9c26f036e14f43d7863d14fe09bc195872102ae3a6428394312d9a5b449dc81990a0e04740d1813514e617cc2fc968f0e9e542466c4a73a6f2336448186db14e517ce6b883b90be61d3ab68cea70a76285ab67d58100860ee42d5874ead9b5b04b53c4670a8e151425884af29b529fe0cc943114435a9c53f88ad233628845118cd92d1e59746634a7fa3e24b249b88a7f2d9706c40d9851b23715a9eb5f88ad23365a9c6275695acba32fab34cba1082e5a52b18c757115a47c496491b90f2259a40d9864f2c6118f613781b70a7a1ebc31e96c9826e4ee2b61c4670a8a277445653b986565b14997964105461c0405f93b894e71d3c35986a7087118f613781b70a7a1ebcb6187550a561da4a188a730a6a18f4966926726e2398427488ad018a151422e96592d2b2e84a248b968c7b18f4270919b15c622b425e91f1259206cc3c880c50c9e4a045e2463d833226dc4da8c3f08ee5a5431e843501862db2539c26f036e14f43d7943114e55b1e321848108695b160cc9578ad8709bc0db853d0f5e50c41b496c314e62f163ab96c523364b3445696b317895b1661f8bfb01a63982539c75728f629cc5e3d6c1233529ce5398bc6ad87066420b84770e661a5c4f48434ad8322b4b5fc46713b95af68cd96450a895aee27484e1196d4c4627681470cc6038498853e1a7c2218ab5cd19b115a5ade8f892c90f221e4c28d8dc2ad6b218c434932125924c1ca7f91b8ad674b248f891b923395ac68d18a76ad5b0e041a74c0980121db43ab93cf115a4b2460456a980fe178c7ad56a781aa119c73089dd0a1a5a964568544a6674ccc0b256a3a336151c157c47119d10ab615782acad431d5c3be5673a3b6199ab34d19d17f5595e7b680fb1fe558de3b29526ab832b9c62d55898f221e4c28d84bd0972104aa39c30506e909bea39826eaa131b6c481547b8eae561c9eb891f096251e69839442a7af4f5cac343b389da0c1c1d954738a7a0db40df53d7923e03849eb4e538fe64cc48f888b11ca550ce1e48454a7e31fcc0b5537b874240da484c30b1211) (q (ReplayFast.packedGroup 6 0x246c44e872f1042177c5ab492d96b64b7c994487f9ac22d6432a8fc48ed31e7c9e846f985ee15d439195e28cd3066405c80c310fd18f60c981b08a8b00242da863d033e1da40db81072cba466c49686352a064cac29a86690a8a29c44a187970df115168cd968b0a8924b662e94a518c11da60db965d233628e237ccdb12aa919a64d481570e42274231ec8ad0c6a041c0cf81b713fa22b22dac6692336041c496819f0c7a119c23684710b6a064c333876914e2283c66a8cb726561e5c2fc8f0f0df116d623385b5294a466c63b46698cd22b0e31a88ac8cd3041c31e8467033e19a44968ac316ee31fa4e8c32b1d31151642585452cba14d4b418cac8c7b067c08389b50c7a212c4e88b8b83261d7c9ec854693a331dca52965d18d518f64568635116623a445c93b1115a041c0cf81b7136a24b4283853d18be274c4e89371183a055c390832b158631fc5388b7718f60a1c09b818700ea2c4408580b3035218f40438085238518f663d8c6b2d9e178c31e869296ef27444e9850728252cde96491f12d952b0e083819f0cce2dec0c681372af129ce32a8c64944306cc0d884b12d19287644391f1296127f653f8bd093bb0a045c7488f9006555c44584ad088d142e2a285470a16223a4c6c5350a8924b6083800913ba24b4004819f020e27740c9875f25ce4b9429988ad19ae5974539492d925a26324eed6cd18f926d64ee898d915a5a9a496d1f12ced23160af819e822b01a408a46e583321b9242ec4e129f120ae27090368c4713ac660459f8d36167a057c623015d1eee2778b928f6f13bc93f47838f2e1e0a333c53529a1175e23195488887139442e43a388c60e8a20ec4e724f50ed6883843284d7064c06a846716ee4cf4221414189d209aa099c3ad028249e427b943d023a04cc7aa951902c909ae23680d50ccd067e0cf83b504d6175c20e4625883218922ebc5030a7a06fc99595030ebe18d429a8533115a5a9c2eb87b7158a2a143cd93008f6f48fc1d695831579175e7379195123e1e44327969719aa338437e9032883b09ac1da819f0a7a06fc99595030c6a14d429988ad2cba10745558a81156613e4496441d8c6a22b4b2e95030a6614d49958147232a469c61c8cc319a21c2c19484f90f3650e2135c3b5033e09ac08387b70bae2a548cd841d1159175e3db81070bae11c4640919b115a29fc5ed45d789da041c2a388ad14fe175c45691f1028e46dc06281ad0a1e20ac57545d7820e175a3dbc107247e0eb4ac186690bae2a645498a9d01aa14d4a5696a48cd311c42338c7a8baf13b42a388ad23e2221c53f8bdb230a2f52135c107076a175c33488ad04d6107653f8a6a84d7041c1da85d70cd222b451091f1033e14f40df836d028e467420e8bd504d61e6cae6822484d7041c29e81bf076a175c3348a21115a47c40a3919d083a2f543dd8bdf09da041c2eb807d166e031400488ad26e2105c0a391f1233a22c49f492c906da1d5c46283e1072a13b459b8bdb04d626343db48c5877612e4a4d845a8f7722b40a391f111891ede276814711724ec44589331280e059459b811f0242031c06687bb0f6e21243eb831b050a02d4085492d8f361bf49a845d788e211b4638441d910e47c48c283a318e10ed60cf853d037e1e941da88ad083a175c2408d8f143a53144968937896212bc8d3492da336510c2a3846726561be662789b52aaa30fa2ebc3b5115a59748cd853d037e067c3d29431155627f450084ed28865a9c6639555196d10761da88ad2336067c29e81bf020e107450e94c5152a2b9c60f441dacba24dc54886f909da510c63a43b58c6a28840cf8107076a17e4281841d236e35eca6683b12b3d107620e919b152a31dc27695ba883b120429e81bf0f4a107454980d508ce03a480c441d828e4dc427688b1266222bc8de841d06060ca40b5807b15f5107628185f90f4a49c43a584d70e421b6c203937b183d0ed629e81bf033e1e9408383b508ee175c6d8841d125a555249bd19b2cba31b22ebc107144224dc54e87572d66175a49bc1070a7a06fc0cf83b508ee10763d2893708da01f40488f56876b2e2c20e91f1028e46742da8669076a2f52510d431033d287627c84810bf20eb493c840b080e019c72c4937a3e22a440a388c5a33a2f4a37cc7a50c7e1bf43c54669acba151c2768a908b6b119c2368c6a883b2a4c54e947b14d50ed60a3888723e20e8c49b8b0e833f14f40df8009033e0ed42da88ad2336287450f8e4d2d465a9c3cf955519ad0ed60838009083a16d4456965d0cd248fc37c83b5100e24844628abb159a035423386552b11231627691950a8e119c66f46f9953646546464669999e465455843b5acee0ed22dac5b50c6b064c96491f10ebe4a522dac009020e47c454d8147233a2f7220ec53d037e067c31f879f0b690ed60498aba833f00240cf841d24fa0ed445692b9279d10760048107033e10745e0923f076a22b49e7965d232a333a1dac009020e067c8f883b5012600246048ad0883b035423388c5115a47c4b3b8c91295a32320cfc1070012067c93e841d115a466c95c8ac2883b540c1dacc910eae5acc5ee419f8012041c5f2923f144214f40df819f0a76122c2978deb08ee0c840ac8143138a06a405c80bf004a0f2c20e95a10ed61b5c165419f876a122c20b84770cd22b6c0cf81a10866) (ReplayFast.packedGroup 6 0x1d7c7448c0f06fe0df45e08a750e420ddc1458c0d00f6024c77988070122003449085032bf61e443a8864f0caa100c1fc8bfc85b33a2460785d12aba49bcaab8a7502961d7c38d85d106fa0ddc57a830b0f1e246c99a81ab05b255c4ab3526faaae29d43af871b1d12303c2e886db023a1c0c602853709ce49baabad15521c607f4880555d8dfe3042aabc2d1066e3a2460785d106fa0ddc37a9353291e4e060a982b0a35701ec27391ab01254d562828183030a06ac0d28087193f135464f4e899d12555a9a9c1371abe55c41634e899d1229d41878bc906be51445ec4e899d120df41bb8af5061a17945e48bf302ae14149a94e898ba21b6c1be8af5062e0c3453a8bc927f20d7c6028bd909ca2d0e3878b4326d917461be837f06ee1744744874b181e2d74145824915ea30343c585e11822424caae95ad23193a262e8837d06fe3a2412492658d560a42744d0cd21421e2c8638773182117462e8837d06fe0ddc164955716ba0a2c57a8c0d2aea49947448c0f26aa29d41858bc926a2140c04893809d132bd4394830d062e180c5e48a750a0a3a241f98db905d955d63a595f5181d55768b7872d22d12d9e5b383a6aaaf0ddc1be95d4aaab0ef4231841381aa104aaa5c64b235d55260bc9548902b00b440a924b2321552601f959eaa5f1654ac8551984c61992a86c4ed15c52e3611780248227044c283832f036e04dc6af92fd291e0e4c74f803d00c62e3401292712c0953e63cd8765187e4c8ca75c2bd1a5551e6a3c89128aaf1ea42ab53b58f52535a429c75f0326214a37cc6d10df1383632087971c1923c69da83728dd723c437554db864a04dc0ab8507058e061c17e81db25ad53460dc802a80ef01dc94354cd8f324ebaa56d6b710c509f613e950ca5871c84961549b80e207d2a4cc27d06e54b3e0db8d5f291e3c0405b92cea92f041c9b2548f826e4a8e19892a295b30c9456c547f90c65ad497c92c9271b12bc9c654698f2e4eba921c7650332490caa2544d89fe50e63cc9300a83f1e143a5874d0b861d8aa09c155010a4702921d243187d4ade3878315256d39ae240954697172b0c5c549c1890618fc3ce87870f1639ac29589c0a7b313fca0948a38e0216743a54835817603040124833872a228a2adc83511c508a611382290002001c2ad8565106607629e8c42f09553406246848f0a4a149c68046ef8b2e1bba9e7d5bd2bee2aaa3e9c5a107711bbe24b83a90fa61bba9dcc49707521f4c3755393867241a29c5c60f04594dee90281d8a4ff0ff493f4e8f9d1e46429bcc0f31eed4d6e8428fc701e23e0a006c015001a022299ec67d1aa14c4633d8d50a61b06042028090a5bf552c40743ff8e8e0ffc30152d183fa464240ec81d10524b160f48003045549fe2d08600a4f713f42a7525389e24d6a923c07d2be148fe3d494eaa38b0184a9b51a7827e02f40d44b8d830a2e340c1483794fe20da8c7c1392bf1441e7a283db22c9434e140828517d140de3408687231d3a6e2f08b12988f579474d4c45988a311a819c19302a206d27e2c41708ee5962722c5890b6e0f7434285e8902f163446183a710e2205a6dbc17d0111361e1438bca9287250c5ad8d87263e2d724a1cdb705be0c544a1948f16ad250e16f86771d02250a6dbc2df0e1e2d74299955d03bd361e33b87292ab6361c5b187ad0a2221fe43f8a529b0f47dcaad86770f420b7c6c38b5708f2250e14989429b0f556c3d082df125a3d84529492d862a523a43fc92d23ee11d433b867101d221fa496c92d12222d4a6b8cb5d00b62d82695c1991b0e5512684c9f519c133b625e93e099c313ac2a34cd9910e4b242224cc18eae1e448d093f6995b1b8caf74cab8b9647ec00a81f4994b06dc193938a876f367427d8139036e0cb46af81a5076e061464fc52f032a0292541c71f0e3a16143788a8288af13fc2a743cb88a6115c1e580e298ff141c3a64c7784265642630c05904c207a2623d03d207e08748224c45988a084c1079092988b41f410b9072879b17341e642dd8e360b7261fc7650f0d30ceb048786983b11bc6db44b388da55d221fc4b3087e2212222c447088a12e4a3440eb81d61e3c48d891f0f924a3428a81b481d7146c28980eb036927a645692c926da22e4435931d11620c54387814b05ba1e4c1ba82631c89142e2338a1d115a27a428544bb836606c425d84bd0a32146ca4b84489813119c447d6bf111e28864568a20980306ec9554bed87b60e9a5f2c3450ce52f56b308c9708de32ba5e0c3330a0e055c4368d070e423c3c9a882bd2b6a0bf25c9c7a900560b7a5bbcb5f06da15444e8c29308ea250e1438b590ce21954840405b80b64c7c529405b8012016c4a193c316a1016e004805b16a64c7c9b28a5280b70b7c4e8805b14a5274616f89d1117228e643589fdaca2077a4e8d65d23362d5ca528b5a9353471416549438e1e0c9c9c58b5b09ca250c5ae853326122d5c4d48b5f0946177c23588b12a5e22745a9872f29d21b8c5b149a9864e4e2c5ad89a90db61b8c5b1879f26724afa4d4c32727162d6c4a18b5d09ca14cca81897125be2d4a4a1c5111c721ea45af45118a221eee9528b608a2338dc5b187570a021c3c4a18b5b23ee1174410847516ae2d642ef865529060ef448d94990a221eea4a1ce3716c61b8c99484e5023a38cc5a8870f269e))) (q (q (ReplayFast.packedGroup 6 0x17a46da91f4a95b1ae43da54839f7642049c8907a875300e41d4548180c605cc0444d538222354aa39c5390f6551ae16281aaa82f0f3c045455d892e00e4088855ca8230a04a3953c18372598a222c8071242200c44580d50caa11129cdd24f23424ba26e2c9190ffe1d7c6e242f985f207029acc4af02d54cd63cf9520a4b718d41aa93ec8a1329fc3f085089bb304e427d818696ef054438d8b76888f0ef4231844698b31d7c3c84c5784f60dca628d3352735312ea35837498731394371870f282d30be70f8e1b05a63762611c76128d92f2e383814309564d643c5842f2c112dc63258c3e829301540a4816492e31b8c4b84b5f89ea11e474083870a9d249e3818926960f11d42194a8988c65042538c5070662061a4cec70326d5252e2e285fe876f2d7c62883b71896252c544931f133a315a4a5c94b1ec231621dbca7116be31441db8c570a66252c62c93af2a06308a1dbc3b7185e466c45c886b2ca22c1a538cb5f18a20edc4a58c590f6626745448a71189614cca819497184526761db8c2f16be314427696b52862312c8cd88ad166e30e46288e53028e13b41db899d185d2d7e5af8a89037237840618b7096bf252c62c8b5f0dfe315c36d83b72bde30ba5afc94b18b20edc617925b15122d7c97c8c570f324ebc5e58c22a5f3051c18a917ca4b7252c62c81b92cc604dc6f0842d0fd53d660dc92be9797252c62c83b7185e519c625928b1512310c583494b960e252c6118b711eb20edc617828115120c445e55227a662587a5e5c3b7185e051c9138bca9887051c4ddc3112355252e0c989bb076e30bc1aa894b151206e4628853525f20dcc1408b0692970edc617894b18730c4458349bb876e30bc1aa833706c6426a26fc7ad1c710ede1db8a891376200440393311242137c61c8c51254a1e8462b939f18b130e61db8a891376200499884df18864c7c62c879b18ad26ee0a393c089bf0edc544925b18a206eca6a8c3900fa4aac26f89bb028e059408e9355a6d20daa92dc9bb06d6310c62c83b7151206643b28c3f26462314a7581a498870edc54484ed188526f60c9883e93770edc54489bb0376231462849bb876e2a240a389bb18a24a9462b84f32362308c41093691872047403e8165137a1fca4ddc3b7151213b44dd8c591887510c45689bd94fe2f2a4ddc3b7151213b40a390ad0f36315c387925a876f26ec4de8c43076e4d5462843b78a720eda9aacc43294a30e48c78c2309d211b42a388ad23e25202621c1b71896310c62c8e3718a2466c45691f1026e4da4a414c43989606dca568c570dc613949aa8c512cc6208423a8c3918860ef406a94b7023a2b8295dd2bb112152de38781b726d2308c9b6891b01d622740a29477060656129aacc4b295a315c27286e3036e26ec4de944312e222c408e889d27d20cb49aa8c39160e11b43db54ad836e26ec4de8d5f291e04dc05f8155294d520e6119481ad362f2a9e4c6630ebe1e529d3c64b296d4e462268670a5e3257421b4bed8b4659f22b1c1cf03960bda14fc58d17d9000e003800305a60a7c2b181eaa58b16ec308826925891586924922523ea158447144d189a2131426c84cb0b8a0fcc2ff52eba5d643441069104a5d7074410c9104a5471c3c3c9526f8cae52b49785269a2da442c1349100a4bb030cb49521d82a604b495152118c3a0e2a894c7070f4251946f884290f150b660db82d89d13217c2e84d8786aa2e0a67bc0b5245e08aa5e0d1bd2cd906260ab82ff0312061403295f28f9f035c3e74b938332596a5bbc5d703692d7e13d8d8696bb00ac4c44b579eee03bc76f49d1a42202d24a1c155239902960a980a4922b1ae414948e78cae198c5d245d196ba14442e881b914a51e9e2f0831719ed17465ae8511028e1e9c5b081bb05be0c542e8917d2bde0a1c36d8b5f1cee1e7447347a78a2217442a687990f461e9c5b18b5f05be1d5c1498287028e250c894925d1229250e5af846908de4e9c5ac8b57236e50dc062864f119e06ca48acb5105be0a1c192911b0f770c440ef45d18ba22d843dd891516a2250c5b182df060e051ca188b5b09ce4dc43ab88630fe639844cec37501ea05aa4a1c91516a2051c2e88b61275e2d4c0c99390922b17445b08721028e115c22e84ff28620c945ad875109ce174c23f8b5700fa523423a8b588f771eec2e8c5110376174416f934116ae01f486a934d16a613d496388e796b632b45b145d185be2d7c39484a716ae177c14982870c0644f2288c51114a620845ab84f111ce2d7c2e892ab0aaa13fc22e847500fa2d845ac85df077a4f2443e91f1110e520243fc293050e42122e8c8e716be17445b084ff0f4e15444e882de8ba3239c5af85d116c6144443f48e7a9ae4ed48e7879d05be00ac5b045d18a22294c3d089428a2317442888b608ba31744280855317264aaa2e8cb5f1042174490e8b568ba314042a8845d0a222d84410847516ae2d6427785df077a0f9c43e93e92592239c2e88b63122a0b7c32a82870d211746288948316c1144628091cf16be14445bb82de87d7170c2e283eb077213e430144c78bfe17f4390926885b3055c196937f25fa357c26392ea82270dfc1be85d11d12303c16c8bd906be2bd45e483f918224d3c48d933102a226844ce87030226301453a84e724ad0fe6a7c936885b32d7457a82d91792) (ReplayFast.packedGroup 6 0x16042b781bb26d204749d28df115c2283a4fcc9f913664cac4e949f993f224d44e98bb728a228524fcc9f91422274c6158a171ec2283c5db8a150e1e466c61188ac895313ec2544c2b93f228446bb89d293f33bec4e98bb7142a24d44fc8911142d27e60dd89350026008400d87a129aa03944fc808b132e01f40698ec298474b249b34bbd8a7213fc7534bbb9b4e11c45094bb7a862283c9528a11176e4c5c4d94bb7976e285c3cd86ff0f0a14849d789d3254a2844a188a0f1b1a4c0449a85030326051cab389f8976f50c450792a5142214cc5db89d3259a26cc1af8de51b1a24d495c88ad14fe265a5dbd2a51aee28425d8c5270a4213725d4c6090b2a18ac9029598974b051caab4b9f847634925cdc60f2b1d2e560789008970b491c5774b7581e23ac25b4cedd1dc20ce47724b6396c628fc03e8aee96c701ec03f8a6e94cf04f49c34a53a886259e25793848c8b0cb49f345d78392073c86e81c921c60ce4aaf43efa6624d2213ec3ef03760fbc13e813305be06e42eb864512ce298c4e0c79d27464d3424184f5281d259e16f81510a7a0c1c4b2d60d0ba124b63898151265658aa322c1b912ce25941db8a5527461e745b4807d0c8a4f645b94645a1aa4b1c5b245d785be19dc2eb864514aa30ac97c464585be0c240a894a28baf0a1c2eb8b7314aa4f2c0a3948316d611e45b487bb06ea4e7492945d78a7a175c18396150ba1175e2eb830503bd175e0a8960d14a5154e913816a87df04cc13e85d70a02154422e855307de0edc8d8847516d50fbe28085510aa638dc16f92ad11ce0fbc995936517050fbe0a884ef0e260fbc23a8ba5077a035407543ef8e260c2414383ef23ae19122ebc133255a09f44968a6514aa52dc2eb87a10f3a0b7c5ca8a628baf4ab4532871311ce13bc29c85551b7211d49218a5d14ae175c987492d925a239c4c5c3cf248d24b695688e70f421e7416f898b076e24b45b9498b828e4dc418395ce922b103c20583b11ea911061de84610caa1104a2f46f78dee308a13ec133122a09f2469d1a1249d09f613e88d30f3a38e453293cb254a299c16f48d384fa14f42e888d31c6e4f040dc928b052611745dc957d1735234e29e85d114ca298c3cc93cb254a234c4e0427d8a7a174413e82df0f4238dc0dd88e70aaa1174a6b923914c509f6387853d0ba20db413e879d1df6298c919891d123e20b494682712d36493c1118a57031a1d94691427d9c7214f42e8836d04f6262c53182930cae450c338827d2c72296a13ec46f04f9262e71c870f01a646949638a56922b14f42e889152c2e04cc48a944d1315299e14693a0938319dc32b8293228611d4338498b86da14f42e88147233a200c403882d1242519c4e08bb904e255ec974822317061d54ae149158266057c29e85d105be1e848948321044a0e4c473855504ea11740698a7f00fa58a242fd39121951ede18a885e826704cc5db8915177a1edc5b14133ab7a1edc533814709da262c3f988ad2336151cb2e8bb108ba04cc5cf47b78f6e2e14ae38bb68f6f2ec43db94a5173d1ede5c28bb72cba22b48f887b7194a463ca638b748f6f4dac36d88b910d622c49f4889d170a2edc27482df0f6e2ea4a188bbc97534dac36d8139170a2edc793800927122dd23dbc7b7177a0cac0ef941116e91ede5c28bb708da1edc0ef44a9827a12a25c2cb85122a06e4af184de970b06f4af18bbb0a02154423a8ba90caa239c9b28efb170a2dd40c981512aa9578e28082daabab14043d48c00a9230a8c91b82fb0e4a581a5b1ca67028e2d8ca4881deab9f1fcc929550782a2541c16e55c7a33656f4456491589fe24543fb8bba922b24540dc8a67028e4a945b180d30366200c403882d124255ec9748271170a1d5411195c38332348a9b9d371060e4dcaadeca7f16c54fb631a93eca90711a48d84915a54a0b7c48a91cf177524561b684ff0cee0a1c2a892ab177611745b189151737034c32b9482972b0a1c184917c91cf20844738501172a0b6c5cd4b9591ce4f0422e8475172a46c632a844501aa12ea473d1b105be208452d88e7173a4be429e91b12b770b7c744c27b0ba1239e41088e7239e2e6a473d1b105be20841438a5b0cee14f47448b9d09fe4aac2a88475172a1744ae1829311ce4202ad6c14701aa11140d94e89862a3a22925d24b2b3146c641091b0a9a70c84a6951b194b64a945ce8147276a2e6cad68b9f23622de49b4811d26523a145cb55ad8f42155423a96751729239e21d88e696ef03545bb4413877a195420955898bae1f2428a94bea69313c49a4549381aa118c1de81472926494a60ec14701a630740da557d84fe2ee2a46c4632919555e278807d29193d463898f51267d21ee244887a9ea305442eb43cd9ea20f3287ac5372aad28860ab82bd05f9050606a81412d7e28823a8c71f0bda1d42868d0d1223643ec0fd90dea1a343d486d820321a143d60fe820f21e930768f98c1caacf11b46c4429f805e0a7aaaec01b00460574753555789c612729f3c1371389020604093e6a743077c29e85d104ee11f40748d612741548681d821320b9545e108903aa9f30b8c0f654eb89da495e0a592569213052c4849517233911ee23d9436a96f054452a5491a922467250ec0d5143a58a29d0c1df268202449d08ec8a3eb0f2c07441f989ba0ba40fc4db58b6e)) (q (ReplayFast.packedGroup 6 0x1ed414787090bf60d346e58a331bde28621a6c5810ade1e74323826b12b606843da828f056e1c242fd839b08ca0d345068a230bbe212c8bd918d1162125c81c8137128e0c54a77434d8c8e09ac4ad81a10f3a1ed414782b708ca188c1aa85350a8222bc45c92a910d64bb43718954856f281451a8a2b146e286c22f884b0dc6283c457428f84d6191c1cd828f140a28d45158a3708be14d4aa688af11724aa443592ed0db612a449f831526c50a3e135864707360e7c1478a2f141228ec232954d0eb20d5429a88af25521df4313848708610a3e147826b0bf6191c6f6893b1266374422f848723010a3e249826b0bf60e6c18a828f0eb20d540a184ab0db60d3415b915e869b0d346e5428f862a28cc1478a0c856f25d41cd917b0b0215bc9d282b7058240e48a790ed0072044496f81d892eb0e6c8bd85970b36463416090ec8f3b068413586470f3a527c51a479d84d6191c3ce8a09077a11844dd8655123a222c4c0479d8afa06842bb866b04d617ec323879d0bbe191c010801b01ca375a3ced36d123a247c445928d012624cc9e0845d230906864ad897504d626243ce8337091a14e46f5839b073e120c21f843303422d724c4c539066e0e6c1cf848d1366120c21994d7034237aa4bac989087e25d24dbc39b177626da4c4cbb7087e191c22f826b1311265e35c86af132d262668489889777050c2554bb7887e25fa510c0890811256e13589f31263527c323492589ee3882432c19312b51fa627a8e20887f0e6c1cf80c317890cce06b87e884d721941358333087e251c709864b124910fe323843f08ce13b456185469257192c70948659aee10fa135c43f10ca09ac6bb89f684d710fc1998865126213b4323839b2b0627ac299826a887f191c432892b13da10fc5198e132cee255c31f8a2a887f24ac510843e9157426c9c99086887f0ccc495893b10ca27b432380130042006c07280d52cee10fc40389b9124222ac4ab8a2b298a022c4af8a0292af03543af8956944314dca188a189387051c4d6d3d7134126ae0c9956890f7063441f443f8e36051c0c9875f01261ffc40389210f2a10fca188e0310f62862455c7a52a0626ec5154391a14241bc19c908c866726ac4558391026e06dc19983370046160416882b12b1a0b1c16595710e7e0e4a1c8c9ab036e0ccc19b80230b0222ac16882b10a0e26b426d874f26a60dac1c849ad935606dca4749ab915624ac4328647073627b4233875f0e3636744f584e11b9122ae49588650c8e008400d88ab13da26ac6c680e50a8a0a92455c8ab138624ac4dc86470026006c4d6808d142712046c749ad88ce05044d685f91b8d270e3d283330a0e004c2bb801b02ae1c84a629351011a07d45108186915724ac32388ab290628aa455c6471156284c199857d0b0215dc2b781570e42355417f48ab8666141c32385770036270c1c08a1302ae3634390935103ea0bf415d88aa9387191c4e18a13876e27e623489b493870ccc2bb801b02ae36343908d0703ea0bf415c88aa92572194323892b254a270c94589f693871d6429c8d8d1356035481987f713e2255e23489569257064c4328647125603543fb92a5126227c44fb814708d21d644ab94be925721943238021003603943cc80130036129c045892b01aa1e6495289e512bf01f47694957900e2484401888b295524ae952893090cb255c4af84ff10ca4cac4e18947287224aa4e1d32b10ca257c29c8d8d2516270a432c95f12ae191c4fc835503261fdc432893e93f3257c32389f906aa064c29c8d8d1c721e8c43283b693f3064c9a3495f92be255c49d8bb71c11257e3238d771716540c23289f90a66257a4fcc64708be11746d38d8f1419257e1cd8a1b2b0628da4abc64712be1d644ab814703264f5c41f89a092af12344af876d066e14e43238deb031a255c66086550fee50c450d49578fee310c4ab47f789fe1fda4abc5371426255a4afc6470126201c490895f13771d7c32a879092bf024c8f888ad2862257c70189bb2336151c5118da7143526ee5198a2b1c1a25fa4afc64709fe14e4a188093100e24840af875f0f222eec32a955d13f250e40a389bb12bd27e65118a1b0f2e27e25ddc70b0f1d27e69808a2293cf03bc7a2499787360e7c2184955a93226622dcc539033216e249ac7211779191e4fc89e70c8e24d44aa9615132d2556323893513f2279c1888954942f47fc50ac91f251a4672509c3550c6a496c0c9890d1982284633e96a093a70a246e049b38906368a323c647142206e450989b32656274a509c6471df62842507d2a92ccd191e3238a150736367450785330012540c4e9d36513a5191e3238a1713f2279c50989b3176f0a246c64a13873636749668a0e8c8f0e6c6ce8a0f1776212c45691f1259227e44f3936f2d7226cc6c686471426195c4cb464786561e5c78786470d6e3a524fcc9f91846285c5db8a11185714e46e04bb79d4e1b6c6f88a0f185624d46f289b3176e4a1450a4ea7985624d46f289b3176e285418789f91846285c99187a114223704a7082a91b4137c66118a17098627e26f2cc23142e53a44fc4c2b9846285c5db8a151c6e3d845088a0f233622b4b2389969847308c5088bb7142a0aa44fc8e85184628445db8a15055227e40cc92c1176e28545078c23142213ac4b84c238eda27e45db8a150736) (ReplayFast.packedGroup 6 0x14fc1af838f132e1eaa147c4eb0e52251c06a846703423f0c7e38a0d09021eaa0ded5fd0025023e009964d0046004c076808e8343118ca4a408f8e5216042bb856f0fd21c240dd94d30e4e14e4aae839b073e15f49da8b930c9a10c42a4808f2199050607680230e52191c2c080210ade006c0a081a113ee27b43f4870913d61b8c07280d520521eb424193c1202e0a3c23189e48343050407680130046068401581bf055e030c4bf41a181da008ca6880130b721d5401180ed0fd2191c0de89a7034258544a341bd834206f40a38cad27ae26620decc391271068618a831312450506011872901da14f432380210036002407280d50f5e3f1a076c0130046191c010801b01da06840a0963713da370400480e5054906861b6850b002503b62be85770cd603b400986471b82373c6d941419856004a076c14100261d9407685b9145503b62be85770cd603b400980230c8e1954498872928e637020a0c009004503b601182a901da15f42bb866b028206ec51541418026050432340ed8afa15dc009866b0046191c010801b0f4237041548a2b01ca355a009c1a10c8e004c07684650046004c07681bd0e520d340dd87aa869b06844f1801301da0d3432341bd834203b40098647037a11963d0879f13b2277c232883e837b0684323801301da278c0de834d8f522764a3d898e837b15f40d0801300461ca4323857713be1eac33586550fd2278c39485810ade275438486e3219103b60d080230c8e03b4b6689d881db271c0de892f062a524c4e6828f01d906f628081b905b603b6a4189de8027068407680130046191c4ec89c71c7224bc18a84a729262732076c02300120d32009c023034212ac24280ed00461ca40d086470b0200842b7801b01ca004c7148e37037a27544f187092a39004e4e680d50026006c497808b12bd121624281a1004612ae4ec82a9069b191c010801b069912160d089df00461ca460081bb09fa27342fd951a8827222448d84408513198c3c941418caa24c2076c4fd0736004c1ce801b0aae121420481bd0111008e01181410826191c2be80210aee006c07682890f4627c4335865501ca03542349626851303b4323802301aa006c01080e50282104c3fb86470afa15dc4f8866b0caa409a076c413254a0502011c413028214e401181a101da0a2425587f71b8228da255c4ff2872278a144c7570282104c0118935028a191c06a81b3100e24843c887f71b9d03b6a4186468047104c0a086470026008c010801b01da1fdca41934481db05440a085390342191c076898f1b82269c9a7891f251a33f2076c64701c20db400d8577004203b4323857d0cea0da42554141927e050414489ed034227643dc87570c8e25041af89a1137203840a8871b27b61e524a0c93f0c8e15f401085770036039406a8675201924fe0a086470cc626823dcc141051227b4209814114661e6c0d093af13b10a260a081a113b2104c323857d004215dc00d893f051228cc3dc8dc085131d5c1448d8d138624ea49fc9b902a2274c51987571359111623484448f73268407686750f7124ce66c96a492633aa46e0483f907e263a492c58d2801223e13d92fa907f0384331888e84d74a744c64141882620fc08386470282035400d802101ca09aa0a0c0d508ce30240a08655132a284c4d1483f8c8e068441f89df08ce2494456888723e24612492c39b10962754ac1898d13c52196456965c907f068421f896e8f3b03840d84541915e4ae2285c2971b81104e209850b0376191c2be80210aee006c4d280e70cea035ca8f450b882614e40d089e11b8216042b787e90e1228ec323857d004215dc00d89f3134a039c33a80d70cc609ec8039027204a3fe43d687730d5e4082255c6632019104e3238a2f0a16198c4d2426b8afa15dc33a951e834309ac49884ab146a104c0d086470a8228bc0dd8e370f4253544a08a09028e21944d2454184d624c42558a3513f2191a255c93104d6191c20984ab145e0e6c1cf8da324da11740a08a08882724c41358413145e28ec0d086470326150441f89408a830e6c6ce8467143e212c45c8d5f25fa4ec405980752981104e49881a104d60cdc323848d0a72104caea8a351bd6063406a89570361104e498826b1282191c1358931095628d40d081bb104228242308539066e12346f5818d028e104a255c1a1095306ec9da445f828e46aa1a6c0e501aa3f1a047c7e903760e6c009801b216253542fd90c3011e3bcc9e783db0dc628320d0c93103410ade1438374851f0e6c009839d003613f42428a20834309ac1478a2f0c8e06844928a1f233622b4964875f2b0e2692147c26b0c8e068414789412afe520c51a428f84d6068414793a30c8e28d423495ac851f256c13581a1124a287c51d8537051e24348f88092851f28ec1aa875907360e7c3be862708fe10c20d0c28f0342050c1cd8707095506860d0879d056e09ac2fd86470afa15dc22f8a011436177c1a6445f83421e7415b864708be280c502846513ea212a22fc79d03420adc3118647095214cc22f89f50a8112a63ce826b034217ec6e5857d0aee28ac323834d8cd61ecc32a918a856f09ac3238a2f146a287c232884b115a4b244dd428f8f3a09ac0d085fb12b6191c3da828f056e0d345048a3b0952178c4ac44a986aa45a21a6c5810ade1e74135895b0342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dd64028dd4884b340c0018dfb084a1dd414a428d851a385a4cac3db085238123bac4c107060e149554425805a19dc2128e0f0b2a2654705821903a6204c4548e170d461ae47088e070b661dd24cac4c10d6a1adc2a749898b822622146c54d1b2904364ca828d0219265e17195da8f8b1d143e2481787b6205a4cac10d131f000c4ba8dfa884b1304357842492eb0e0c6ca43a98a5206a21c4c17d1b2904366fa810d1a92382a086c10d1baa07ec0ef410d800637ec0ef82111a0604341718e008007000c6ea838912ea0ea24c4c48f091a1674a6e43818702385a4bacdf512de20146b2496f81e203d407c8d351a06381c242c03d00ca21621d4c3891bea083c0e8956b1b2a121468183891bea083c705858f03aa204c45487cb075225bc1fb842f1c0e03fc69a43a9871237d470581d11c0a0ea41278d488753068c6c283a907aa10b470343a9871237d4107858f03aa204443b80031baa072c247848d1a7e0ea47088e150b96537a242ce0b071237d410781d103be25d412783db085e38121c4c389090a384470b86a3052924d633b8294890b38043278525099624d41c48e170006375418181d11312382c2d98485132a19544c780652bb60bac1638e591b29263e10b858f0606074424584cf0982340c01692db102622a42f385e90e5a0f3c1ee83db1c2a381c70286b92562551c4c78be8932b382c10b8af0890b262470585b30cc6197432b8484931f01242148187062a095c5314485842e163c59c86b90d5e381c70781d510261f2c45484850bd126260018dd50b8e1ad4af58d03042a52ec78b4935926a116a1c4c3891b2926061ed83dd1c0a10ac70349758006375469f80f51c2256ac6b2496f8086122c95883b91c2a169c3968e0f0d0e15642f3495b9bea34d407d8d028a170f6c59940039c02122c001859b0b2a163c7028e0f1c1610bcac089751a69000e700850b000624d64a38d94800725bc00182d31bf2123c1688491056237fc19b880f10b624d2285c96f00060b4c6fc848f05a212441588dff066e203c42d850b126b481c6fa450b83fa25bc2858e05007635947478e111c02495470b4003800637fa1bec1011c0d000e6ca80031a6a25bc2858e050076203c4268809249238040fe89350632068c6c2895b02c2340c36f8d6500b23a3c88f81e51c22382c1308df506fa1a7c14a493592de142c702803b1012492470081fd0a4e1494265836d06de37d470b89471aca0164747911f1c22382c34f87ed0ce2185422a854d1269000e4b7850b1c0a00ec407884d1012492470081fd03a202cc6ff89891c2a000c1688d951302122c18d83190e5a057c7058e17044a0e0412782570d560a52001c1fd12de204440492490f86203c2858e05007637fc4c48491091e1f740018df905620cdc70a885b06ae0d6c1b6836f0ee637d470b8e0f0d5e0a524c4c1fd12de202492487c310221f742858e050076000c6fc80b30a520af40d4498186da0dbc6fa89471aca0164747828d03d6384412b85b10d3248b2001c0030169142e40988a91c0207f40e8850b1a6a26044ba848f0916560470585b71312381c4c783cf0bd217ac34287290e5a385c7078e150f0253924c7c525091622d24c4cdff0a4e122c1fb92b10852385470782570f121dcc09949819c02010c4bacd0312e303bc07d8d651b2a251c6fa450b902622a440887d503fa122c024842b1c0e25d470595810fa6340c1e7802d00ae142c4b84975891610bc70780490b6e1a142f485e7079e1cb49588e1492e3257c6c2496f92de07f42cd85951c0a383c21795a71a6925be96880370066361469a895f834636521c4c3891c2d1b7e01e848d0922028c36f495b860627124acc2172b2925560ee82c88cdb15a42b5866c889f14ec265844f0a61251e1be829506fa03a47e2828c92830dd498d8790927f005c92f493b805a074c68b8082902b16ec40a49398c2209a4696920b04550d1e1a48346926b1ecc3d8873f0f1124c61ea84aa8fe3034c3f8492f84f629fc06996288c53004c00d84770c511fa629a84eb29fa5182010c5df1dd5006e3f480210036038a1aec35d03b1248e051844d2b451bbe01c86ee824f00c40934817805e205a02dc05b0ba1241e27891ba895700ec255488989e64a4241fc0ab2bf5165e0dd95b88abb165c2ae41a189e20682323c0210c8d0eae2cd83aa8753165c1d44629873e18a2015c76d00551fa66ed80128f8309346bc47b99b62004a06dc65b01b51e560a594ae8f1b158c91147318a464742393c46923090f4e27283d28cd714ec6144647803e4982314cbd7002517ee0a186288b7313a4483458189da4ef21d5c03b075515f63c68447a6be111a2bbd0852132080c832456f832614d41aa93ee8aaf4c1c52c450b82c2020a255c59b2a4a0702242c46f0c5911962ca919084bb097404f800a869b234446a92252406002c00081d88553438410690ce854b165c9dc428f8b2a5662136d0bf04da19f434090bc84db41fc33c907c837b3e347ce826d1ec9050686590bb0cf6431a076d0a7215219ec851408f8ada5062009c0130281008e3718730802703b400980230c8e008400d808f037a03941478a331276051c387875723462682147c4eb05524da408e828f12e20a947428938854b59bc458933105524da408e84eb12e21ca42c0856f274a1f049488303136e) (q (ReplayFast.packedGroup 6 0x1a442ef882115dd1c9e38786570f2647dc22e891d123e222c474928d2856177c41084750e4e2caa372c2c71d0e069400b86e493f327649b28d5f026e091c96c81951d0d27de4f9965a93eb064c4f649f38a5e548a3fdc5750ff51a3e53f865711ca1a3a4f8c23d06a127b63af939a93d7088c13849e581a6064c0d8929d19c1278e1db8b0508e2195c4f0c85f2175277eaa2824b187d27661bb838521592756796952e93a70554aa742ab85561b624e6c5510aaa13fc3d649c790c621a44e1d2c9260e294a3cad3310f2a047444449bb8b26269c3de862e846f19ec341907e846b08dc1a18235033a14c24dcc98f23de0c441828a8a936f141c19893f4936701842268d36935b19e46a849a78b2600d41d349a58cf2518a4d1c9a301f2040476149a39dbe03dc7dd49a1a0f63ba407d8f7c932b47dc1c39464931f263c52291ef149d263e4c78afd061e2c9a4c7c30723de2c224c0c249241125d62c78219232125c63ec920311e525be30882690455257e04d81ff1271256e4c48452926b168c2fe48cd9c9a53ec27084e7159122362db855a907307242d7922b285a16123eac1852bfe060a3bac475082e51c4a1046df9b864e12302cbad0caa2e822f5c59526f618b22aec5952b2622f2285c2cf0f021692246c3371119079e13181e6884b3a5c750872d1cb50e06201860486fb1494245922b07ea10d21b1c20706f90a36175929684bf16640ec41e78b76079a113c54d0f5d07de6a981f7044d043641188391aa5039e12f8d46810721dc46c88cd0ab217a2001c00312be0d8a001c3631bfe020c6fa80031b7e14a4293848b1b0a039c086836f06aa37ec15982c106a638543b98e0f049a10bc5be84971c09043614693fb06c5039e14683631bfe020c6fa80031b7e07242938381084a37ec1b782df03ba142c3c48787057604342ae8e0b043a12340738d0313022c72246c0031b7e011c0e4848d0922019405d80248abb167c2e38d008a17020c6fa80031b7e0724594821d0406086c7058dd51a061b7c4b78d64884b0e040018dbf0a4e0b043c4813301860d8a1c0c36300061f046df4363800636fc1b180411a6a020c6fa83a91b2a05d4acf80f11ac90d8e041895a851b36541c08e00821b37ec6fc80831bea13342678dd505fa080c1698afc81cf132c260840d0856103a041c0031b7e039c1238d350106340c4b88e0081cf000c6df852901ce0b14ab881a881cf020c70a80e7000636fc0258e151a06132c26684c124120afc9148e051bf6168c705874f081a1cb4110850a81cf000c6df852901ce382c6b381a881cf36140018dbf2412381424b80831a06122c26584c10ba60f6c2068b96810704346fd80031b7e149c26684c101ce0b1470a80831a4a350c2b485a91c161d3c6ff87891c1e1cb43b9828d169d020e0018dbf0a4a122c12382490106149421b40e7800636fc29480e71b0a04346fd80031b7e122c26684c11a4a350c90485690b5a382c7028e150e9e125c3968b41051b082caf58dd4821b000c6df82c11c2a0afc6c2810d1a4a48242d482b31c0a383c6ff8df90ee61572086c0031b7e0afc29480e7848e06a2041d22b07ee10d2001c5290a4e000c6fd8083051a382c0738d8502f200fc15a8353021a55246868d651baa080402c8e511012492488f82d11c020ddc1b1410d81ce361408681d112be093a073cd95006e0a34705858f0106000c6fd817d01ce0e0c04883cf084a375410085b703a6204c45489350bd1109604180031bf605f40488383051a132c2608d0d0086101ca43829481cf000c6fd808302fa039c6b28037051a382c08681d11bea093c109803d03a62024924837d1a1a37521bec5b718c1039e041810d000637ec0e8806106fa36540be80e72846093a073c0031bf6020c0be8061051a13041c1800d0122039c6bd829486fb020c021837c8713163c10085b70bd10a361c4828d1b090e26041848b2b0238142cd803b000637ec0bc8091079e2d9a146c083000637ec1468e0708060e24048428d821a07441468df5049e109407c8d64884b020c01e837d800637ec1c4959e851b0434041848b2b0204740018dfb0a520a340d480610a5200f46db81a4851b11742928d6501e634d4125843084a70f3c04840839a060a34703808301ee3592041cd030106094c6fa88051baa07fc1be802d03a6204c3e5828d1c0e0a54355869f1c1e38442ca931086fb094c4c78df4851b094c6fa80031bf625d404182531bea1adc14a40839a0604340e88e0b01060f744c08e07132a095a041ce0b1a0600b410c81d3102622a42c782531bea0a340018dfb06fa381c0418e110b6617a42f586770e52385c1c287b286fb340c016821903a6204c454858f04a637d408680fd01ee34d46b2824b1c1e1a1472285e91baa16c444940839c16340c016821903a620443ea82531bea0a340018dfb06fa359402a80831b2a057c1c181be86fb094c6fa86a51c16340c10c828d021a074426584c1089a121c4d0840d0852095a129cd0306fa340c12980f51ac9094e68182750eea094c70584250d3a0f3c1468b54884b340c13a877504a603d42128d648eeb340c3ba80fb1a691dd66818211134110967058d03005a08440e98809249238444cc877484a704340e88981132a094a146c425051a340a4d0c42b09563812146cdf5051a0df24ccc26324ed) (ReplayFast.packedGroup 6 0xa5471347cf877a1f3a48bd0c704963e0a347c27f0d1d24067cf8f7101f23ed247dc8fb19aa195c5fd48fb8cc6195460348d39d36320242fc52b0a5a0d3a426c52b0f09111e9e4866301ae111a424c6db29a5211e32a8a1c8fab574c92740cf865a0d7c06747d191a648ca2bec6550af91f3e13f87ce8f7311bc91c42b789d60ada2eac5d51afd1e0e31a88ad126e35fa18fc355063d1d2e29584328df30c8c90482cf0b563892285c0fb20e5132619287210f721e5c98086f70dfe132474c850a8de34b2c4c646eb9c964a746bf46d1a5123c9a2d8c5a30b5a1d3a2cfc45b002515562c286492c59030606092828a171e5c3c1874a894b04749a44453885609621d5d127070e41d21c8c4ed257a0c1c18d814b1236247c998930727050dfe32b96b6856f35fc96a82b686b30544500431f8eae4adc29a84ed2566510c57188ad115e1c5438c92c925521e44b5085910c121baa18dd2bd060e4fca17ac2011e0d0bce17982f507990be617c83aa86331294215946485b33d14871821922d10b561ce839f08a6004a135c61f0ce907aea76922883a759ac84241298a0e1d443788a8318fd0466a9a8f56822f09d408080f52cad03b6002838a811f06641a84021830a054c743400593b200141c7828b01da0d7c010808f0232045c094418988e209aa094c1930ebe4e6c57a8d7715f104665758b1501a6195c23889e11f8d045e010808f0326045c23889ed15e9045e3b689d9000a0e3c076828b06da428485d8117218e1e2c08c904b04760aec1c841198b2a1f4208bc249049608fc8258f8320de0e4401981d305d620248329249244a1584962885f1f8d023e01089d9000a0e3c076835f0516023c0948aea811f008400280ed03261d7c9cd94d51df6023a010c28b13b200141c780ed15ee0d7c58b969b23e222b4403892113b2001414589f700422d345298b44804300849528b4d273e2d2a010ce37255a29340108b4a81db2764002909901da0e3c1458119022e0eda08cc005023203b414581298cae432c2aa9391025104660768005051604644f1812981a63f1a08cc9d9000a4264076838f022f1c6c0698e4b06d63f1c4038741124241943c982d304d242341a2906e81db00141458af715d24dc445680ed15ea11c42dc89b521762bbc2398af081db00144fc94d5011f2e1451f400d88e22e448ca4005800a0dfc145836d2136003419b808f047e08ec11e90a7208227547bd408f866e426c0af906906960a8c0478f7b01da3b9caed9057022e567c7e08267122d045e01f81aa81db026c07780fd1f82428c3a0939120ae24e4854408f848e092c82090a70b2a3cb40ea400d86fe2764002828b01da429c0068f7b048e08f4820859503aa203c42d884d06fe423c84d815f06da1f441ab876d0ee622ac04790ab057a1b4418d902f05a205841588ee7002e003c044400d86fe03b4853909b06da02cc006825720d2026ca3590ab0ee6045c0d5400d86da0a2c1bf800502be03b485389d9211e426c11d90410b2a54bc019835d1012203c3b69249109a00343398239215215ec047831b05a2281448082b120ae24fcae88fc0811f057c047400d801a02ac7e080ef1dcd045e853909b04ae41a415c88ab06b248c49c540ed86fe0924125823f20823decad3803310221f741bf920d20d1023e39480210f5500161bf89d905160db40028249049608fc84790411ef6569c019880f0fde213442d831f06321ca416880ed011e142c094902e811f1ca484d81191156045c15e808f0df1046608e8a4306b22b8469840eda4c6426a067c1d702ae5242002c00506fe2764145836d211e0c6442380cf01da0b6452640ed85160dfc002836d13b2423c18c8847019e212440590a71b4a426c08c845d0d0a03b485286710cda170447b859f0bfe1e6c2818739215650343b9815714a1046606790a3031204648544189940619e485281eb2bda100c2838739031107ae0ab886d2382180a08cd3911f82046482b88311dce03bc1478f7b048e410208cd2490ac201640f540cfa4920edc5748657215207b482b811921464e447e080cf0ac207ae0f590690b6249ca08cc47108de2c144108afe800b0dfc85382d5000a4cac521400585aa27641bf82d1211e0a2c00290a903da1fec82b82d3210e0ac408b8017001e04643ea400593b2423c84d82d1000a0a2c5028a0920ae24ec47d902f141a3a1c820893f0b2a00dc7478fc0941b091c6af48fb9b4a0ae415e811702de05ec82090ab0ada1b5426e859503aa1dcc2688813214a1f2c47d493b83063b9c15c82bd022e015c82090ab0ada15d449d8773079e2ea42ff867921492826aed81f3030615d408b4a0585a2421c16990571ab2240485288ab0cf22c5a16ac28b05aa4d94501ca3f0cae293216ac9d906fe0b4484790a903da415c16a9365051628fc5268a01942a3952396c4710d251c9e2e695ea8df3423c852872d2155008650088210e4e024430180210cae280c7798ee31dd63bbc1bf87a1061e1cb42ef866d15fe3bc437c87089407195c27993cf00fa280c3d08b350eae4ca4371816121f9280e387838f21320c3c9198aff123e0d7c9468093161d2806500837f29aa491c598472784ea556c1bf87271403208404892a11dcd1c9e70c91f70e4e2be450094bb08f20244301802195de2d8c0104a01a3ee1174a30891d11d2))) (q (ReplayFast.packedGroup 6 0x1747d581e722da20c488082070b6e0b5c885826393662e520f3d16b0106016417c805d1f56079c89391690d0e18242d989ad11a2492491288a707a24404103826306c64b1452c81e92012442c21d80531a6d0f4602092d683cf020c8938d491a0501768b59169085601742c491270d0e20c488082070b6e0b5c88582410b9d01768b2916b22d2449c73c916d07d644041318207038616cc30483950b121a1c4d289ad07b20f4446888d52492229446581e703d21c5c3ad85e700ba52e4a2543eb808245ac8938065011a02241e78589134a26b410e88d522aa483c0bc83f085f301640e480830b46350c17c825507d617040f2861f08720e6cac0927f0b0a1bcc49384f9265a0afc3a643eb85f2016404185a3008239ec73e84d50d8210e4ac083fd0bfe180c1f5945b124d135689382f91f56020c02c8041080634b217cc08300b2030c6a141e5880634aa02cd12700b2459c0f28c2a85af183c12d94cb10390796893805922ce35e4041410fac024022045cd6522cd01668b5912721c601647d582590066022c880810f22d21a1c10984d52b2a2044304860f0fba45b488580b5012a47ea045c033224e165404181fb08ca202440992250f962e6c045410fab6a020a045c0f1267a33848854059a2d6449c8718595010639e401e842b22ca00ec02c91690d0e084c23284ab05f220244078813079e49243f787cb115226b42ac86310c5a45b42f385370c1e182c306910b2c2626cc48689132012218444b83632cda4404087812300ca057c0454059a1c600ec8b591270b2a174c242910103f6119425582f91012204c27192490f964cf48b6956b08ba01d473c80a713664024130805918c2308c0f285bd07ce21f488e82d722c62f948a3408381063d148938923185119be8db866e924710b463b40839e8a449c0418c7687af0d1c71e40839e8a449c614916b07ae3d14893842b22ca164c49191690d0e087c8838083053d248e893916b124645b434e85c1085639ec73e80f52142402422696ab2391248e21591650b264cf446888d5249248949078999053e44048b485c71ace0904885825d1a8d0f5e7a29127124631dc89390e3042210b4217916722ca0f5c25549239e8a449c63b912722d6438c2ca8f45005a084423288130f964cf48b6892322ce1a24316860f2216030c2e74923a24e45ac87185951e8a00b4108846510261f2c99e916d102221dc4049225085645941d3829f079e45a46c680c31246402412e85cf2215248e8939459089a248c8858487220214f412d85d09b1b19dc34e862d0c1245b249dc091011a0194880820b127534ae34e8d2a927724ec8aa4d85a9e62024912890f1d1a40226bdc2e322c50ba617484dc87e30e9c01c903483f3520404683f1080207e242cc03d10b135e6b008d6581f24022697c6791a5d355e07790089aab026c30790350c5a00c490c4d51848648a26a4c3cf0b26269c43b80ff13a203c446c9167013640246a4910a9a9b16a41248d2484cb4024132890e93a300d44e84d49880626cc8b489ad22d9351e44990089a7f44040778805201134b60788d2d201134d60789009016a026c41f910a9a63438c2cd803503b134b6030808c9a571704a0149d193a20e9a68bc17d02f206aa604c09b012e30248854d0387ee459267ecf4521c60b640ff859d25c24402670d16d1366402266ac0fd22cd09de13b827b050e2bda13bc36d04ed31de07d8faa985703fc7d54c298202459a611c5bf00be07a2604d597201130062268e2c97f7251c8504bebac3632bc13f8be697af00f4acf4b5d8cae2d725e2c0d316c52ef60698bea977701fc5564bb783264b4a5d4d00901e63eaa5d2d4c32af52e464189100815b186405780ad04711f1e05787c6970b45548719575042a20c47a24b75a45e039a5aec65517f90efe3ce8663077d2d5e5da936d123e4a34b4d85d096ab3a8c1c74a7394e6317a2bec38507064282220c47525c5104e2ef84ef08de1c3c2be8413077a11049f480f507cd0e3614587a507192d061458dfc90771c3c91992b527a5159e41d865d0acd2ce6321953c86130c2415b48e584f62bda220c5df088109de13b90d28883195434888e5110e4b242204a838c86497252cc5bb2a310a9601c82a482f705e40bd4a5385aa38aa4d6c589135926e61b689b88f8b0e143e24975841a3912323c02d12e90aae3b382aa89ab163c63b40df802a191a06dc0df01b50fae2b483ea814b13540524a4d8eca34aa398c46f2d3d05ee0bd8730947f01d497549a58b66269251dc463174928dea678b5701ea2dd251acf55081d06760ce841b260528ae0788ed28f6f1edc5ef4a23a25603c480747258a761c94b3f444b889613722cfd27919a50e7e14393ec873b0e741cf859e9443540c54d43ed87da023250fc07b1dc5287603d831102d5286e352916694331c7c996841127f9285639083250e9d04be097811a860314bc18049f993f20b224aac231045e161401287251a991c16382895493c7278c17f4a138bf20e846bd4a0f86224e52506d32b190d28260a69286940b278c17e4a0383b60b3a500c98d087210d41d7946e93bb03544ee49f9a76e0b1a4f6c4752531278e26e89e18b9a526a4ecc5a10bfd236e0ad8f4d11b6472a4eac03b0bd526d62f183e8931b1924ae4493f88ea508249dc17d214104962418124926f) (q (ReplayFast.packedGroup 6 0x3eac6ab805902da00b202bc02922d200b4871805705b208045c8405780b200b48b5802922d200dc7d580332a5e20443ee80b5012e017201bc5890146442c0e2860f00ae438c12380832ae248248b79165072a043c7a28831220216dc01b410f841a0884880915529f2458a041c05721c6091c051910b0b12020c7a28831220248248b282910cee1a948b383d51b6a043a041c05721c6091c041910103ca459c4ba88c910e20a7c904916483cb028c885842b22ca205c133900902db1a949c84083ab56402407b8a1b0521015e051910b0c1e015c7a288312202080441891010b6e028c885860f0b12156c80480612a6e11348b386850c5a235490181d480af16243238811102621dc3e5829f0c5a4594342842b22cd00a68b5802d00b21a7c2e080832202015c7d5816d03d6500c0f28059005a168c0f4910b0136170434f89350052082490691550fae48949c5833722c60cbc192836083d7016401680832202015c34f81eb04ae0a420f5c059005a062e2e0869f24e505b602c802d0106440402b8fab0b821a7c8b5816d21c6168ca0181e92216062c0f2cf4503ca0ff421c418b8052062c3ec920c83d308ec30f81ea83170f3c90789a701fa45941fa916682db016401680832202015c7d585c10d3e45ac019952f10221f740e180b52216025c7169009089a508202bc5c10d3e45acb0190e30146442c307805703fe3d14b00900911c6208c0b6803b0315079e98681e680af580c87180a32216170434f805720121584404828f03823d140b6d16507fa2762051c61f0145020e01685c100b21a7c73d8e7d03da07d4038806f0cda131a016c059005a020c045cd4d1e8a09243e08fab01fa459c35882908107438c01681e922d2163c0b6910b01064404100808b1f5608ae0e195132b21022e216842f0116459a041c02d04563d148b6808303be085c8aa82331f56070c3eb9225121e40246bd8740846701940e5842d007a446416a8db702f2529a115c64710221f7443b81c3053e08aa0b6d0e303d2020c0b6802c845745942178faa82db438c8b48d0502da3eac04a803312e202d20f4d0e3010600b493280588317480cb384083805a45b402c824b047e190c7d5910b181218440e187d90fae480c912822b121e49a48049163100a45a42c79591042e47548aa40378416455415f82b3010640d2016d16d22d6182402c802d22d216cc33c89ad11a2235491288a7241e00dc0c58f4503d24404119910b24d2243c4b786652012026c21d80612a6e3eaa119cb9f047616b42d781df22de4594105833d22aa0afc81a41e9808239ec73e861d00ca442c48790091126567c04695db02ae14142e6418b806e45b44d688d90fba235490788cb11a2492402c8e7b1cfa0a7c8b2818b220208344ba88c32ba2459c9349009084208ec1eb91628317016430e92092216091c7d5809b005202d201bd16d135a23643ee88d52406234491290e30c8e3d1401b910b121e40240e1818b1f55070e019920c83170184a9b96971d1900de4d688d52406438c3238f45119623449248679039a062c8808201071254bc23295d103820f3c7d5803720124594053903500c20e6c95794848317438c3238f4500b215cc05188f91f55028e11e9434805b45ac8b68059005a580c2d18fab01463d145cf910b013656d4880896f104e1f7405a8031006a40d48b282c52b020ff49b5809081470164b018fab22da00a40c585a30c12187411d91012452077c90481c30b76012c1049165206a45541ca859305820acc8b78083a28e0cf4363886e805b45ac8b6805921c600b47a280831f5600cc051818ba216026c05a87d7244a243c0059009100a49a2051d0e300b245b48b5802d1e8a020c7d580332b6a20fc804809701e602d48b387d90806480c048952f2aea05e445e90348107438c2ca86091cf639f4041910b014644042dd818b2012243c2ad88292aea1f2c98693110c5a459c33b81e788062164af680910e7a250a0c5c59500c23a3442c83cf07fa459c8b2931100761ef41d340a3900a12148049167121e47e498840839cf639f411e80a7031500b6871859522da00b47d58d3f00b207fcacc88092492574402ed00900af2fec8b1402d8b2a45b402e910b005a4404934805703fe16ec92581e8805b00b42ca880504c9017602c823d00ba44040ff81de80bb029c02c823d03be08cc6ac821522aa0b8c170866880b3449c02e91670106079c02c4083a1c6449c0419169042601748b380a300b1020e02c881f00ba459c89380590106079e3e08c2a810701748b38059224e438c04191690426028e07f8fab085e022e49891648107438c02e9167224e359402e9167224e45b402c8083100a44040fd80ff1f5610bc6829165221612ac1e78d8480bb016402e8083085a3eac2149165006a449c045916d03ca45a4051910b013602d43ec8819106244041b193772011028e041808b22da01642168fab04c6449a045c05900ba16a40418041085a3eac2149165006a449c0458d512215022e04d8b750169017602c842d1f5610a48b280350106449c69888110fba34d202cd12700ba459c615805d22ce45ac17c91690b12449c34380590106022c4189101040e16dc07c82d72012442c120945881170174893808300b2022c051806100820234b4b80e480bb45ac17c91690b12449c34380590106) (ReplayFast.packedGroup 6 0x17545604971aa2a234e08e88508e6b25c4a2188b1113a19844698734935720843014971963625c4647498b8bc60dde7a483771e4925d6ab2914a92e313ac2f093df1afd255e3c183b6922754fc89548eb8dc617848a2941b227909362968433049a10c22d6c5ad11d63b6410f9044848b244c122895706be0dec1bc9355187e0af45264957848a538c48942458332244c3b291af26460dec1c38351048a55124aac279050a30324a1d02b040e40c249dc78b05820962489c91303762e4a49acb3514a2524c59d44538852114a499c4e70939244e48983791725244e19088dd065e244c57a8b49168e2c14ae98e4a92270cbc5c98383070e244c46e81471266303c5e4933b1ccd24ce13c912a926330444848c54922723744898327149629d413c8b93070e0e0c895491391ba0c0c489832d065e3a14493cacb159230e455f4913836e0e0c5258a7512262a1a491d3c315a1244e0f1827901a643cc3a08fee91f3054499b934e91d716b410982111dd5230e03d88c286830d041c3838322790d061a090c291cb29fc5e648e3ab822b4246ec1071725232e60b8cf518b61c6ca2a48c389da50fa453c4ed028e4ccc95c48a58a8622b431a93711849225e53f8bdc90f3499c1db4871a4ce2dca437d4b514c921861428b8e909f0dfc5a94847a4ce2a2a41fc2a306be0c8491b92ef242227e2011ca41151a178401148398dce514a40ec285103920c603f89b4866701fc19947cf81ae1f3a413d22b2a8e0b2240ec27f15d920662338ca2902f073c9e248158e725022158c79f2b65003e5338183001e005c7438d250ada0ac44d447df8c0614145f6400f830a1414046800f00823a1a3ecc67922651f5e0e785710392160c38482c8801b01ec142800c8f9f119c33189328afb2a6c61294eb16310eae2be83aa86170c4418545898b1234ba1a6c59506991ef60e689548efb133450c46e5a6d21b9238bc39b1071067600f819c80434a4c01041298f2e04a2349c15f131518f60ff8814867f0a142f0872f067e1a4a1a0c38520f90cfe36d862727d504ee282813a84bb002464841efa656314a0a6c56f03261d6429a84e1233654ac38b88ad115e1b848f8884f25524a9c31e8341067e1df40a681ef04b91d8648689c312250dce1b9874d90c651fc8f892c90a1e143494a472b862e4e5a38bc5350e2d1bd637a946c88c311843e74717a8f254e2379c4890a6e221236cd1f11c962f7a358c21d0406417209dc32302ae04ec04381868d3328ac76043eb87d61742337c2011e2119b627780d51ea119a6a4992f51475197e07880ff203119361de846309e6051c06a94931476515c3959588888f1c3c223463180ce46ca30ec469108d184e4d591f30bcd15662ac8ace8c1703cc7fe4601927e1a5c4f6411b825a046a2f4caa30f462a922f3c469251d173e2ef8b428617057c46e830b186116f6448849e8b77051c922807b0c6a12bc9f845ad9dbe41f410c903c8b5341dc7bd80fb1dcd142e771850b1ef115ce4ab80928ac300ac5c1455b98e649e4641455980562b3227cc28724b513560a38bb689a3520c54940bb883602ec09244c78e3651f49a7448581f203fc757446581fa3d921f8c8dd131d0fae53f886318ad0f667688ec704023b121ebc07b00fe2ac21e8c4d913c10e9e0778f8886c70d8c7b780fd20290d8e07b80ef1f650d861e78600867b090c90442f98c2a11349d442e98cbe22d216cc2e705d10b5e0df81aa85ab080c1039152817302e414fd2af294d0a462d1806f9ab2171cad2807100dd0a3e34e85c11801099603191cc84c752042e24241a9121e1a037c06f098d08d657780d7165508ce90c89ac83f31d848f48d6e83d70acc36c41e983d209e486941e991ca2c920f2c5a311ed070606f96c5047105b62e48674821f010468640a39e9a0bf2045c9ed098a558a041c155128629c202cc0e500b2184a034cd5f0121017607a80fb1ed1016603480e480af4894962403780ca00f40fc402d8b2a564c147402980b200a4045802d00b200a434c8e7b1cfa438c01b8b8500ae3d144189101040245a42ce84d11a3a39041e7840508060ff439e916722ca137402e803b0b360e9c88588790fbe020c0e18faa810700f4a404057a1c6185434c807503fe0b6467e91010b8220143374037a1c600a40168059006e3d1402b916700ba442c0418fab0066070c3ec9203232207042c7916522d20ff468e408384961a64148405d80520164acb8d051751015e014802d00b239ec73e8429085a45947d580572216070ca8981c080af185434c823f11d608d43b2866d0c9900de02c803722ce03dc02e403780ea438c0148429085a45947d5859b006e442c0e195132b3100de014842d1f560164acb89e7201100a6016805922d600a48b48589006e3eac02b810f01063d14418910104164554051916708721a142d78b9f057e355488540a3805a01640418f451062440402b8041021e45ac0149169006e3eac352816d01464024885809704ce002c41387dd241a00d4681893a821f015c02c802d22d600a48b480370b12020c7a28831008244042db810f22ce10e434285af173e442c307855b0c5a402446a8061119602340e2c3cf0bd1043e41891010d4a05b480480a32216183c2ad40a384760a42041c059005a45ac0149169006e3eac66a802922d20164016916b006e)))) (q (q (ReplayFast.packedGroup 6 0x22d406a8475157515f60dd8b9300460d041b58005061a423a230c0c31abd0dde230857d06ee3154011836d11ba15146138b4112ad15f623083770afa1d5c5e480d3016e2a1c4e78807124247fc1db80d3139e201c49095871f8a31022bec46106ee008c1b6857d076e167e2a28b408afb14d42ad950311ba2efa2adc4710eae1bc4974446188c2156c1bb8a3314624b3c56589311691156e2ad846106ee50c42be8c0512122cf22bec7570e36052c2be91a315e915f627380d88ab711840618d5f269e247c9468e4b14e911865738377016e50c42ad88dd08c102de01181b702d2357ca478645243a2d0405b8155003600922adc36d0a8a596c25fc18d268d03b601180ec88c311840c98a9c88c305445628bc71b122af42388fc5159d117e01180050725110eb25869901ea03ec7b8437786ee117c230844283df07bc644446188be0ddc471853511ba118427688a488c335dc54d44438afa314a1ebc0c308c255e21bbc3770e1e117c2ad83d70046110a1ebc3770e1e117c565815129cd0de6011837886ef0ddc25f83d718a6117c2becac9029633cc3ab871b2346303a1ebc4bf0e1e117c1eb855b98aa2a1c3ab814728150f5e01184bf08be167c1eb814b0ab615f22cfc927061a292a1ebc3d7182115f63ca8801070b024c1c281b28ab7156c08e96c487af0f5c725455b861e1c4ca4e9501111112fe25f927d08be23342a188ad11ca49f45738846897f4c7c22f88cd0e1e302c22f941512451186321939888bf357c09b8169036e008c22f82470dc9117e0db8df72bfa0daa221c79529910f7e3e3823887af1e5440043ab80464eaa0f1ca75158e078c543438783261f520f1c30d03c6395441d8c5112350e160698bd8870711bc430437b902a252a1bccb5507150d061b5838a865f082c82743278bc611820cdc64b01864bc4b2d81ab09424faa011c0230186192c0cd8387070624ea0cdc0230c96030c4fb965b03560e140cd42459906138429988a483374fac162825882d302f409a958c80470cbc0cd802302d20c0c5a78245169206ec91f95d50f52535449a4245a7864c7c585832714a1066e1978169048a066c6488303068216ec5684341864e4cac62d419b864205a41a0832d03350d0619082450046309c9e184a9191505a60b480230c860a2c061825906f20e1c160916322ea1dcc8bc4189828e399c8d481ae82d3008c14580c310a2190c15f825881b34cec92b4023865e008a054cacb0f062a72011c32101b2008c1968169076e2a2c0a380a918a606ecaad837b070a41dc1428b088153316c54583b7060614d423880a9161105a606c8023065a09140a8816903124cac1818c8d26e2520c3f98c7d24a62d7c6394189a6562a6a0b4c245065a03640b4815100460c0c0c48cf319224c54987811d10024cc4929859e8313091419680d902d2054401183030312064c9878801266226f45a39257095e46d46074189892632242ea811d120e156a0b4cad115362b345648189261d0366011832d048a0c0c06c83b702d206ec4ca845d06820c0ca28870f10421cdc60d434189ea29f49b6891b10420f7c5404169848a03641db816918aa309c23889e5179d05a6122832d01b20edc0b4814700460d044de8b051bd2178414286608683308457d853508e244820b4c303151a2a1c2758d7f116222cc520889d11d2178414291d90e5a1dcc1d540d981b206ec0b4802281b30f5c06c814b004609141a08b45289e321a1a0c143048a030c6f488510c06550425f956106810f5e0118377801205a60a1885081b3008c19681431bd221447368379070600245638a4b17760a14790402380460cb406c824506062a2c6268c2508be2c2206cc023065a091418180d916962b34646845f19d10366122802301b24cac58c40d9848a0cb4011830301b20ddc22181bb1e02054406188512cb6208408e818d0a5a0f5c45a847502d2320c66b82850c2505a627381690fe647c422f956918f9110e0dd8821149e0a1473683d70c06262c55843779592339c5a3845f1911008e1bb83b701b20cb40118443023a18345858c552d020a142be46618c060d02306c3b70606445c6248b03050a17842bec341037626aa221c44318aa06ec4284443876e21440dd838707062c142be8c4880470edc1818a8d150a1834011885111fe04745e0437781b20cb4221830303260ddc27980c3097e4bfc42844bf870e0de41c1930f1f5e244c400933101f610521bbc1510e260c0c3068f0110a204741bb848909ca54545658a51159e030c410965b0bc22acc296807f08de12fc45a847515790dde5608abf14920a142f088211cda180c9e783768c1b06ec1c38383157e2b1c5258acb0afb0a1447544438e260914181857d0c1a1984a4e811d10a206eca2e84428cc32c6c3d38c8e8c1b2c4c3d38c808afb09141818a9d152a2a5ca8a81bb11a503661968245060603642be45d5953621cc648457da4fa14f44668543115a22c48f893310afa4c3c5458c4d0e6a2c2206cc32d048a0c0c29e88cd0baa0edc4b8860d16162a3462780d9171118360c987590a6a510c45788b1113a183454288c31605183695485350dc6008c33091171c8e20e437991d90ef239743868711024218344a6883292e329f457d8c1f0e6b051c5c445d58e261cd42ea800912e117560c985d52a5633aa4b8c9bd12e2) (q (ReplayFast.packedGroup 6 0x4b2453f8d7314d5044e387810500460ac4652811302b62f6c6998c0682b7034c53f91a5115a466c64041138e1e13ac08284710f0635fc45688b1116629fc44e88e915d60cfc95f4105804655141af81990a7e1d944f840ed981e38dc3d094d514f21a4c5fb40b7a8a229da054c0230562034c1df91a518f6321c7408e370f4231c43498a9880e7008c15887a129aa0fbc22f401b800a008c00d95df0f420e3c4ef836a803701cc00d8c5317264cac64440738036008c00282b100e60edc3c18b93184901ce00d800526562e4c0cd82448037001400d87a113ed006e002801b00e6030c325819b17263a440d5878925e23124610811d0db60e84272936d2536127a039c023000a0ac400d83b708e213ac2a388ad25921e0c1bf8d73177e4d94534401b800a008c158801b27862e4c506401b800a4f0c0118b930e263ab4158801b06d603b43d381e30bc20c340b491590c0615e4a09829e80d3579c28d87d0800b008c03481bb254a165c0da80a901862084b2d81ab031a14b408e8efb1e0201cc0a18005116a11d405b8ad119a6068467140b783122acc53d87b9159d02a60548069037601cc00281b5254a008c77d8f0101862084b2d8851012214b40a188b508ea03a403d8a1f1d860c5c13740a980d206d477d80230376165c9528073000a3c0406188212cb62144301852d023a050c45a847501d202a453c8ab1159a0c9c55d40a98ce212942f093291bae2ad2039c0690376008c1c9838b036a14fc7808efb0b2e006c756853901862084b2d88512bba14a4296852f2386050c7a6969d077222d4978854908ea02b407482f3049e0ae404880731409023e3f0873080d302a405b8a311466044c67981b51822034c0ad92cf19162b2c0c989cf011e333460e806919e1023ea628cf1100e2484401882d2af64ba41388c8b0eaa088c1af808e817b02f4b0c40b782f601a40bd815b286202dc05481130eae051c1c2880712421e4432793850e2a1c6425a84b9095e200c3f2880126624fa43ff92a906f22f644cf899b181a30140c9857316ba194429b8839110a5a5c45f8bf3073201f423780c7013a04121bcc64f0eae051c06993d723fe197466d8a251452105cb4b8cc900fa4d2408e80df0796117408483e107ce25544924069836a53143d2828b01863f140748069088505ee05b81470152044c607817b19121d640c993d7273633747e28cee82f702a40898c0f145e28b405b8147036a008c1af81990eae468c38592ef0546469c11795d8816f05ec0548379016e2a5c53a80d303261d5c9cd91a5158e12f47e293d7156d0e1e0f0814505f90de60ad817b8152044c2308ac8815302a41b680c3118a0eac0d58ead031a14b408e84ed028e33e47378e5327ee247c0b291f10f2201d403d88ad0c9e00142a38a3708ba47d2054c113070e06d41bc815b036a008c1b6854502f62d040548ace86f32b440db8ca506f249f41af950319210e1e25f838702b6008c1b680b70b3e14d41c6415b836a008c1af856302b512fe1b6887b07571514b2d417b8e42030c2a2965b035605ec436438daa062a642ad8a6a82b706d40ac802306be06641c692c325de006c0ad91a717190e1e29a8113070e23741d592b8870f14d40898386875722b4a818896870f030c46e8d5f1441044e3948113036e0e1c25f8acb28a2322cb628143075510fe18b94771ccd0e1e21f80c32d0e12fca1d843f01865a1c25f8113036e0e1a21fc4bf022606dc39483ab28760e1e53a8387152d0eae0da815900460d7c0cc92ef0546469c118822f069e217c3b383ab051610fcb4e878c875706d41af819905460d3c3b392ef045e08c48d381590186008c3d5801b07561e3411f823b29120b241d792b086ef1b8c29b91bd25520dda25fc00902250ddeb3684990ef204741d0862723d9044e1bb80c3172606ac08984bf0a1233c4668846d19e230544f28c8e897f596c2968b9301865b1c6788c15191e5784b4d87e719d5044e06181ab097e044c284c28b0c86096497881432455044e1bb84610e520de406181ab023a596c0c68b9300461eac1c9845f0a121f5408945098a6a1424a818a988a130c5c43944bf8e52596c29680c306ee008c23096c70f56117c0d5811d0e521eacaf0956f094b2b8456043ef8bc24eca1bbcb930cee008c39483770f56117c1a0956f01510dde061867700461ca43d5845f2bc255bc06181ab023a2e4c9948341157e1e0c54a4341818637820dac3ef00460ddc2cb81b5076e4a940dd8341104230ec03e846f0a122f321f7c02306ee06d49528341137e2a2c0b481372b0a05542dd434186ee06d40dd92a50046165c1db882117260dac07685e10c0642920dac1b500460ddc2cb92a507de052c1a0871b182e232c28d91a287df06d41bb92a50682118456843418afa0dda0dac377036a4a940dd8341097e0fbc0a5934f268e246c995818d266231cc25281a487df4a940dd9369023a1d5c38d814b269e579c48d83ef17ed12fe1bb81b50376175425f81a48bab13cc187953286830ddc95281bb1d020d043ab826f1cc10d060da830f09e654cc0118377036a06ec7408341061e008c2cb81bb26d219c408e9515028623ec84b4341834a06ac0ca8e87048e0d022ddd2d9138a470a0dac3770376596c296818d018606ac41092a508c215f40a8934f123e4a347808143036a) (ReplayFast.packedGroup 6 0x29841968137257e02e47b0852f13a6188ca9381df17322ecc237833e86bf357caeb4225844a2dbc1a7d3710fe60d3c04784e724ae077a1a7d3710fe650c45da9429082908960af810305be051c0cc82a306be4c14190834b15be217c91b834f070e18846558bb5116e116c1cc870f1746524c06a8b991f7a28f411243878266057c08182df06522dbc3ab83178e360c5a081ca6106da040c099838716fe0e345da92f92bde1b6c9df961c871b0db40818133070e0e345bf438794c225ec4bf94510c6a4cac5da886316de2b641c38bb2871b298437f836d275e46bc3cb8bb3071a0c1c5b781bf2c4a5512081c2df14c2077c97b8bb5076a2dbc0df8102876b4bdc5da83110eae051ca83937106361fcc102943102d6139c047405f8eae139c24483072a0e131c8cb93471cc2017c2df811f0242064440d8c6087670d5426a43aba37a1b6c4994399aa8629821c7c15105be077c18289648347068c1518323265e34641634105a83a1fcc25b410394c20ca416f838f06aa2dfc0828b992b76040a082c3290eda50c40478399064a1c843a986db0ba2140c3ab8a61028e4f5c8ce8ba314260412081c19900fa174453f80d30fc235b4081439985be2ecc3d8887e871f0fac16f4329a8620db41128a6106522dfc1c78bb3174a17421c7c7a5298a1a4c5cc4329a8620db4112832914c2023c273835f29d20e3c09987a50a6e2ecc2e891ff12320e4e8de883e871b49bc2e8438783be4774188837485bb13b44be814b060e0ecc16e93dd06ea05ac1ad8857133109ce069865723fe247448f882d251a09cc1c3919c8717561c1c2d1a109750de623384ed19b249021a0c341011d0dae0dc965486830c34193c2df037647dc0a18b86862f579c2e8430d84fa4e7c51c8920811f0c345d58327011e06e452f8317175e4bdc0ef4317861a2eac1a08bad062e4f5423e8ba086830c345d5808f0372297c0a3827d142e2d6a047c08f061a2eac193827d005606945d78199239e2df427c8bac862f0c345d58317172e0d043fb8bae86830c9c1868bab04fa00ac0dc864d14bd0c5e1868bab04fa55fc9a08a5f0f4603545d795d3139d023e193830d1756047409b8a5f062e2e5c0478ba1290603545d689cf268220043d19331096e2eba047c317172e023c0d1830d175609f43b683c308f258e420b893f13da180430a83b4862f04dc52f8147023a4d2418b87f2811f04dc52f8b5b064e0c345d5827d00562ebc8e78bad11ce0dfc047432785be0c345d592a5175e1c3c0dd88e704fa1d5c9da8bad08262e8423a93c114be579c5ad430d861a2db45738a5f2656525c5be430d8682041c1938133061a2ebc1a095450dfe0d46b1291ae864f0d4452f84ed064e510a1a8c341061a2ebc283832b054604dc997963d058e1c046924341861a2ebc390834106560d4463f836b0dfe04ca1b5cd7716f90d465be83511aee04ca1a8c30d175e1e5c3c18bac86832df43af830d175e297c4de8e6f0c6a04cc48f88ad0f22193c1a08797175a18142dc9697172d0d0652f84ed0c6a22b42a3845d0c9e0c345d7897912ee1bfc2648325260250bc99c884d0f161814262842705d10c36985830d13fa0b7a193c8ad062f29fc5ad430dad9a2e84275870f15c604cc9e18b6d061a00245be835f0eca06646d28ada861b1c3c9b6891f260e5b343c191a52cba2e845d680c5172e105ca24419b84ea066c0da42d98a2235c202dc05b16c10ac606185dc80e301c416c429f88d2118c64c428b839a5362122cf5b03fe44220f7cdd31d3a086469441e383c644bc89c867b2275078e0f186850cfe44fa0f1c7d9226106d66ee86830d12461a0cdc6810d16460a0c4c18901e203e47d241899ffe03fc7b3417b947e44147858d1e82d3106421a415ba0e6087c77141138a6a1d5c3b08778820b14dc3ff8807237a24844b3849881db27ccabc40b781a6346a00dd1e31e71001600d892b0009008e29385210b8a1d8a00dc01b0376008a039c2eb0591008e03980ed181e01cc076801b036e2b240a38005004629fc8ce887d100e24840828113191233bc922875f05161e7c3209335095e12e49eb87910a56337432786bd0d8211ec05b8cca820b00145648147233a200c416876506be066499a835113d633ba039c01b036e0014011810529d201cc3cf8d9715064cd2039c70f02d2034c53f91a511fa2a5c643807316290416004801a816f174c22e93248047041405b80ed08c2006c002802306d61da41db81bb179207bc543870f00d102de076801b000a008c082836b0ed206ec05b835914190416002801b03321d94b628b711d160af4b5640ed80360db42a240b7a6562f62054c50d264d01ce279872a8037001400d879b13ed006e01180050562006c0828073015203b405b8cef1c6e1e84a6a8acd0d26333a05bc0d304fe195c05b411393ea322205bc0052cb6044c0c682232d2102a60548c8d2a0614cc0cd8ce8815311c43c18897115a212c0cd8c8280e7001400d810500460ac4387834100e602a45ed924514ed02a60398005003602dc38781052cb606340544073800a006c05b83410e1e04140ad807302d329d49228bd882b700143879233123a20b413882230227030c32581ab1d2257a412b40b7800a006c08280230562044c0ad8169016e2f6a0b4c70f01a6469498f8a9882b713ac3c18d7f115a))) (q (ReplayFast.packedGroup 6 0x152063c11d114e052448189db0935016e010800f0a66540c270926700262d944b596b90c9e150c4568b37018a0e74081875719f204cc52b85071a0e0cac08e89030db61d2402ac84f1701004e010800f09c214cc2a188ad24ce5ae432781030332004c3ab813326d2551408e89030db646bc99187972c4a1d5459b80c5076e282c3358b6a802701540819369001e14cc270801305be499c2a188b12662047409b8a550f76160202ac0550db6003c27085330a8622b4964878f0e160084b5c864f166e0314063834300b60c9431940c78026008402a86db064a0a8c16481990206348c29581a7018e359c50a40c7801e13842998543115a2cdc06296b90c9e016e262845b1ac1015600784e10a66150c0cc88af237a040c960885c807318242c9839509c24a1c06d88a100aa037446f86650cf619e41f388328043003c27085330a8622bc8de810300421b6c42e811d26d2003c27085330a8622bc8de80210db612641ca885d007222c444e88ad166e4b248f895032d7225a45c1870f28961cbc28d875d0eb616342d980c7019a28240d74021801e1384299801305be150c45692c92a06040c29e802117061584a2581330eaa1e143c4863f0f650086007853309c2499c010805b14aa4c7c438405b80260b7c081805b005604ac099405b8206016c095c3512a89016e009800f09c214cc2a1802114ca0a8c45692c9249a1c5438c89871306499ca8196b9020614f409987af219a4234373829d0ace016a010c00f00260b7c299950302061384095813300560084438412b8026003c27085330a8622b459b80c52d72193c081853d26d21d948d79323026a04acb3c87b30d5a294c00784e10a66150c4568d61166d040e0078533020606ec139800f09c214cc2a18225115a1bfc53f805a844b003c0dd81030a660894139c0092a0600860ab932f064604dc5c18507004229c2112c1330db6003c27085330a8622bc8de84990eae4aa43bc8593072a217401c88ad2d722cdc53f866715c6182406380cd031e1c6438a8961250d06ee0078225020e06ea112cd33001d06ee00784e10a66499c5b241a389c214cc2a188b910d622c499888ad25924c7438d82dd0f25040e00780132915033e00784e10a66150c458933100260b7c3dd81668027124c1b6956d001e138429981030376068c0098b79107e033c8de854114b5068e0dd9309001e14cc11282732a0a068c0dd800f09c214cca74883f257604ca139c1a3263e003a112c1bb0642003c299872124e2089408e89c504e6258c8f042738376003c270853304e6540c95c91bf115e46f441f8b5284e7089408e81bb06422714007896304e50896007950903761c841909271001e14cc56a91e1001e14cc11282738f06295a112c00f2a0646fc5a941bb83764c5c00741bb801e466c4568a7f16a1040e0dd8225001e14cc08184a3115a4b2413991ff269e2d42139c225001e14cc08184a3116623a445791bd115a4b2423584e102660fe49b4811d093a1b6c8d7862705b2395432b868d16e508960dd800f09c214cc08184a3072622ba0ddc103001e14cc25188ad06fe540c5a941a3801e13842998a652572540c457887107262e0a081c103001e14cc9a188ad14fe016c007846d0f4a42ec0d1847716b1068e21d96748207003c081811d0a6604dc531807d114d040e007853326d22e04009d503001f003c13e810305be06ec473822506821b8c29b8013023a1c3ca5483d28027003c08182df0376069429781ab26d212a405f827303461914280832d2cca561400980a484e7003c13e8757044a1c3c08182df037606940c68147271d068e007827d044a0d0437181a302060b7c0dd88e714c6173c52b42258346003c08182df0376239c952822514ca140413992d91c6606345b98b772cca2e9a139c00f02060b7c9528225026e2992112c00f02060b7c952827d044a023c29b87570376239c03e814704e62e0c9b48317023a2dcc424841c84e7003c08182df254a09f43ab81bb0126201c49087910c9e12a473f8bb90ae62e9a112c00f02060c9a0d1c00f02060b7c0dd88e7254a138c27784f1011e0dac5324103834609cc0078103044a299424193c0834709cc081836d001e09f43b687ad1772068c5ce963929062e9a0d1c10304e60db4007827d0eda137c53281a3177109ce00787f704fa1d5c11282932782298c744925b14ae174441b80d30606398452a8721054609ca149c225001e1fdc14981b914c6520c23a8a5c8527003c3fb836d1d12174414980d31f7611d407442258ba21eec41b41a380fa11bc49785d082070c34007c1a316fe003c9958b6e801f068c5bf8b57001e0b7c0d18b7f1b8a4aa4081832b0a0e055c09b943114e2023c01086db0dfe599c0994021859e350c50a400f83462dfc00781b714c251449958bb506522dba007c02116de003c1a78a608043003c194800f14c2068c5bf94511769003e09b832d1d3e003c099833f0f3626da007c76d065a357c09b81a316fe003c5b78ca51be64dfc0478bb50df2141429b86e30ba22e64a2284470f72189c5d191ad1765003e05f8137034625ec4bf82d10042529c0aa800e804304dc74f8507004216c46b141a3844a2984afe822514c24d9415781a3071e2dba19fc33f16fe4d941128a60867f2ed4387835f017e25ec4bf936d1236247444e88e9248a) (q (ReplayFast.packedGroup 6 0x33655c8005154614e44108aaf01aa033427f92ad159e1d5c73084610912077c1db8a990a521c841aa80591f7d0336566808f0cda0eda047c0c3011e03341b687ad159a1ecc0758a992c820474aa2854d0106124cac583e703ae10e453b86db074229fc2de40ebac5e035455c80db81860f9c49f408f811e03360028aa2811f2b3404785591b7236ec92180cd26da2a62047cacd06da1c3c04184932b1606fc0478acf019a4a8c327808b15720a2453b40cd923e4a342238477157259dc54c408f8eae4e7c48c80c306ed020e041808f019e001477d8acf158213d40668acd0f5a4e7cab184a7123a247c55c8aaf11164a3406a8a890a3206c2066c08f019e3beca188ac0811f020c0478ac119d614d4a8194971901023e0478ca526d61b6c4ce93f9019a1d5c29a8761282a1dec659835504ae3232066c00919e9023e5679431282a2b32041c00f1582020ca3380ce8107003c2618143242e2a6406d8aae80472f2ca1887b2801f00140078023019e1514007808326ca3192041c023019e003ca8185330c6a32a445694a52cba3262011c00f25164f0428081b9196659543878ca9019a11fc2728ca3193203541de80eb02a20982007c00f1eb2593477d818d076e46648f8886328220bba007c00f0f66008c0e7808e804703b400787b30a0e0a5c04781370dfe0cc416784b703ba137c61683170e9e008c3c487c101060cb2011c6d72702008a18bc71d0e3e0d0c18b878889bf1bfc09b8331059e141c0ab963d142a008c1bd87890a521f040d440ed826e003c3d98331033206a437f91af0f820b3a007c13701da003a05ec0bd001d0a2e145800e87970f2c00744c9ad8e003a126c24d001d0f5e1eb800e897f544400743b5876a003a1cec39d001d114e229800e817702ec00741c18382003a180c301001d12ee59c800e87330e6400743938726003a1c7c38f001d12de501800e896b1c1400744a5922e003a092c125001d128ea91800e81830304007449fa34e003a244d65b001d11f64fb800e88f74e9c007447796e2003a233d4db001d11865c9800e88bf17ec007445bad5e003a223d5cd001d10fe428800e88773c040074427aaf2003a20ad1eb001d0c5e18b800e882718e400742498492003a0edc1db001d091e123800e8497092c00742438486003a11dc23b001d08fe11f800e847b08f400742318462003a12cc259001d1046324800e83bb0774007424f849e003a117c22f001d0fe6745800e87cf192c007431bac6a493a0b5c1cf039204dc19882c680bf051c3ab84e7060e4dc4a83831b00be1fcc0b542619df60eda067c005195e0f9c56380cf06222d12067ccaf07ce2b1c0678c87028e586c8bf40cf87ce2b1c0078caf04c2033c677961b25f109861f38ac7028e32bc5128a2919e21d5c1fc83b7060e3984a83831b29920984998892d19de50c467284e700be05ae102816a87f333c43ab87b103320f9c563800f195e289c1518c0d234e06fcb0a95e701a63ab4181870b1f8e480405143e7801e04dc1f78c8707f20f9c00787b301d90fe66578cf117d6496a1f7c13705635b1400740bf8562003a05cc0bf01710fae1c3874e87cf04dc37f96ae80af492402b43d38c3e0c321e8c7570ebe322a05ec6290179008e3148022851718a414543cb8c5228021dac62910690e76314855483f318a40fc40b98c5202e21cdc6291081028e31480a2873318a43de43938c5226321c7c62911b50e36314877c825318a409443878c524cb21bfc62927c9029631480a486d718a42fa435f8c524c0a1a8c62929650ab631482ac869f18a47a643438c521d8a1a0c62925e50cfe31492ae865b18a490d43298c52470a193c62908210c8631491c6862f18a431b430d8c521612012c62900490676314819c85bf0f3c2ff42dd8b9a0bf216cc24724110a4e1e8840e84fb19040074273aa16003a12bc8dd001d09564f9800e84a35774007422584a2003a0efcead001d075eaa5800e8377219c9988863259247c49fb938d277906de314878b114613fca0f40c38186003a0d7c0050f5d0616321800e82933f1400741339c1a003a095c757119d040e12a800e819f1bfcaa540cd83725992047c331026e1bfc1654005800a003a02dc257001d015627586d12cdd00e638085b1059d004e07a81011ab9003e009808f001e14f4a18805505be00e40df800926d63d8436d81332566041c6c340398026023c0a1800f2bc23a0c0c6866702661c1c01c40558026023c0a1800f00aa016c27b80cd00124da40678a5714b6036e31a8864819f003c98f80cd8026023c02d84f700aa50c40078a65173a2b9cb2e8b73115a075c31a8b8280b7003c009808f00aa50c402d8009118a299202dc00f0026023c56e81330a6a540c73986db00aa050ca18936910de2e0c95c88b1113a4cc421f81de80ab050c27d8d9d065a357c0db86452a760e6c0c28c9f1d0500e69e887ea80430e444f494fe8027003c27085332d72540c327854324ce22b459b80c5073a00840098b6512d6015456c8055001e13842998543115a4b2402d878f0e2a1c6425c92e5031e0644a81801312da25a49338b6500422cdc06288b127d222bc95491bd2d72193c08181331be6295c066928116f6036c373849900721de2066c00f09c214cc2a188ad2592016c8dc8121019d015600784e10a66150c45695030026) (ReplayFast.packedGroup 6 0x13043a785270a52088c1a9848b1c9e387c7318e571c7e377c19c820716262c6c3718b1885a70e341698e231a8a378c68a838b1ce90e366a08e1f1bbe344472f838b8136081449c42d3800a0b4c1c68d3c85a7149c294822306a60ce4169836f185e0e2a169cb0d183230bc169821b19fd0e3670d80fb1a150e2e57d8c19062204dc53e4389800a29121c2c28516510dfe1bf8281050a32a21bfcb21050e2cfa087c37f08fe12040e485290a4a123c26584cd099e130400280c3086e0f9c1c98427026e0afc16282b9071210343a7810f07090e2626684cf0b8e17c41c2c2fd0f6a05b4732437f8a4a10c43e0843286f304dc2d2404b84ca0222023c04b008e06aa1bbc1ab034e00fc194436d81720ca40d34045807a01140c1436b8d6e1aa412c43498cc60de2199c32b02510c6e53f88ad2ab2143c286831a84df0dd4431965f10d104a6283879702521d442b5857b04dd0c2e9b8886328210c060a3837526fa218c433851b25924cc49ac878e846b054411a4023a8ce008a17bc81707d506de3cc81b685e711bc41842f188c60cca172c45d06d90b3e07b82ce85b700141b442c3839a0d2215ac0050601078e269838c838f1c84233405f89ce078c18388f9072e071c02f429381c2198c1c5426f86fe0d0c3c34235846a14542899326846b1c6c3e494c883c74d1c28a84c683c32c64188883717b90496092824e83ab29fc5fb41bb85020c440dd416d87e226e40b6898e838b1c8c4d4416d86162a92092c6af00b502ee33183850f25014e24193c100a613f427a84830176152c0a480c3024a06141eb8419087201343e983b90d7615a433a4131961e2cd41aa8b1c8177030c4ae812480a712a43fb84830cee14e49a680c3029204940c280bb07ae1494295852d083210e402981c905720b1415f8143026204fc91581d503c203a40e2891504ca05b425d823b06a60d9c17b81e31f46182c8ab41d58186120c0c2843900a60f5c0a1922b039202ec09f8131057e0b1409284190a5a14ac2928149269a12a43fb86770a7203a40e2891500ca018c1e981e328da1c5a0e2c1c90d6a0dac081946d04720da4417405389060f5c0618185087201340928419017605249a684a90fee270433b825900b61ad435181cd01d208e415a8293038a0e8c19a81d5004a28d4168805304de08d47c88f0901de3f7a137cf871df203bc7e74235887a09bc80241c580b6073412c8275046a0b0c1e982db08ee16dc100858f0c8e204c17288a903890b961008377178a0f747ff42db9d963adc0798f36858701340f1814302620a8c51a88268527149429c95e505260bcc1a7885f05e20f3211ac23505863b147eb8fd107ba0b92161c2c31d6603cc68f42c381ee0e9a11acefd1fa603dc87441d5866e03a402d81cd04b209d4026811d0a4a14e418183a3066a0b0c0128a3505a2050c02980710772161c11a81d505b609be5e28ebf01e63d3a0eac0e9071210f40ea85e5043209bc1ec41d581d20754407885b06b61194069826f29e22bca232cfe70ee63f9221ec20126c10e2607483891d8a0f747e8438981a62d8c3f88eff0ee63c0a11ac0e9046a0b6c1bb83d9043208347e4437786ee2c72172cfc91faa3b1410689a485b73f8c768901d0c7a3f4a11ac235177a05ec6e68375087a218c554941d19790ad60618125083202ec0c2805b04b208e40a4848305b603a49a686b507ae10e4026852509521fdc4e086770a72024472c806504ca0f3c1d7846507120ad419a82e510bd0e261c482c888cb1b349d2438980b608e41a282ad03c611941c484779f4e4574079900087130f4c1c495311ca111967c290df01e63f321e9cf8f1fba03cc87d41e3931e26e41f881e2877b3e0485c80ff2105078e18585e8831306247c98fed01e6446a0ebc1d703c63d8c07f8fba83c703e49bc4117934641ec7e180f51dd1009e0838027022e0b3c76441bb83760dd2083c10703c504fe09f813100490e8e0ac833486ef2ccc97c8a46853b3b6c76f81fb1db10a6e1f38438845b48943e1829b053a001c2b2822c822f0db408b802686db045c24243498b820f4a18bc0610c610bee2f387e123e2221c1d142ef8dae1daa167c0f901e63ad2083c0f7020d078eb2b810108c9075e83d8f7d01e23f0a0cdcbd503365a5c0dac1451031066e0679697028b11c42348ca0820f045cb2b80ef1f2d03ae0f1819b0d0e06d2066c3a1011f4a7c4154083828a020c07580cd000a2a8c2618ac1011e0edc9b888fd037e1e6456684e51e4e1b6c0eb408f810603ac066808f299a041c0674145810611dc0754083953203ac9958635076e22b4041808f2336513406740eb959e05140758a98828b2b3c0a283b702a21c6c3ab96b0828b001406681bf011e0c9415181590186001414b8acf010614dc39081990eae24f427f81a9023a04fc53b8a7f11220a2413083530642149c29582dd028a4f5c8d18ab9095e126c1d08b0684c31c84192826105460d2437a838f07310a262d887010591098615182fb01db4bbc117834e81d7001455191d324b5033600280cd0a76105c075966508ea130426284ff139a36f48d98acd15320314b1740eb819a033c0758acf0a6a540c2308a9881d7105c29d80eb01062b041db848b265636f454c40eb8a665ae48cd95030c9e22b454c8b3703321d94062866a819b2ae406696cd019d))))) (q (q (q (ReplayFast.packedGroup 6 0x49d438c87150c1201de4b988b910d622b43338b37032201dc577895301ba4a1a03bc311141e501c4c880768197071c0ea94972862032c2548cc703462aca254c71b12fa54342708aaa8197071c0ea9497187a2f0c5408973117221ac50780ca83ab0d44a3481d486a31ca40ea81c7282a0d44251c31b17f10d46002800903321d94aa283510db658448d7435180124da408e931f0332240c95f84c3155502ee07080ba83ab071cb6680d106a2075445643518332281c8cd83511989071e00281c718de128c64b41c7895212dc665932b038e30da25bd36d123e4a34b4d8bf28953001464b84a915590a6600281be838f001464b8137038e0a644298355199a12ce37f845a8953051c9228635095e1fcc50e8b2e89470fbc5568bf3106e0c44597449d80a61eb2068c00501a212a465e40d1894632e40dc8aa9093a31ac0cc80d1000a324c2518cb903722aa40dd8b2a8953128c65c81b91552324cb0b8bee8947128c63584a91aee32fa254c005094631ac6998b8b196e11740a183d70045128e5f78005292e2aa4649874d141e2caa24ec0051926024c3ff88072552248424e8cb900a632ec9958c59186a50c4a268cb7197e14dc1aa8a110765127604991f1115a466ca188cb68923178c2379698891f0c1c13743738a9a3d121b4c03d0082096219ac0050669039e2c787cd118e2324912880b01ce000496d431d800a2bac57c835515d90ade0cc8320829b02bc08140cd8db6033208ac3550299044e0898b0b056e04cc18e8afb022a255c582431d86d20adc0898b0b28d20edc19b8ae9000a2bf41438115160a46fc1b982b70e52044c1ad940506390da60028afd056e044c5859469076e0454582836915d112163a6837486d30a1c32b8375128221a42868556856f0454582811316162c2427582b7076e0da42428afb277e1b6c1d2935c890b044c5858b09022a2c144858d090a6611b4581944715fd0da60028b09022a2c140898b0b15fa26e409b8f6116060024299936912162bea15bc005022a2c1457e8b0909d635fc45c93b1050e11c415b8303137204dc00481ab1a96060a15bc005022a2c1458482b715f904560898b0b00a60edc08a8b09279611d4a418b00822b001457e8053076e0a1c0dc92f91481044e0028113160a06e45208afd090a0edc143848f09fe14e44a7948307662c0457d80c3056224fc23a841703321044209838706be10c41e4811509ba0da449b448f800a044c58281b914822bf424283b7050e4be458444858226014c582411395d2044c5208973115a47c49ab411387de044a241c137084d044e29a950315f5032e002819915fa032c13d8ae88197001457e8973117221ac2f9875728622c0c270944311724ec44589331115e46f445692c9237249d424180cb15fe4d24068c11d084d032e062864f09c22b8c38a87190e1614d44a689510ea62b9436d8b01093a126408980d10196196c08f81212849120ea188b0309c22b8c38a87190e1614d44a684b315fe1d4c36d849d0932044c09086090b2620ca0a9c431245a4962096c153025a061a15ac0050186122423e83e703564bc415a93991cd61eca23bcc11037229ea233c14724a511960e481cd017d118eab18475082e13d445a444b80123092224d127172a3eaa21ec41b2c1510c620b9432884b093c2168224859b073c16643f183565aac213434386861eba1f5c0c302050f760dc8082852b001414a43d9879e551a17acc73263e2a42154c15504ca061a0dac1b51e1a0aa417a8ef68553086415443d387b6444a1e6c68921090e9e1d3918b231219f489e43a7a06e450433c868722850e8e2ba856d06860fe21cbc55319da0dd2155c2ab06190e3629d844a869300cc11942d38eae1d7c63440d781ae0d220dacf0d042e0b4a0a2c1b5028a033a0a8c4eb02a24c84a0840a9930a143c054438b8b423af21c2c367243d0df625183e729110dbe30b876a815b093c0568258837306e41b6c137087d0cf60e481cd044902e605c836d026a06aa182c32306f10bf63bf876a85b33f1c0798f82841b43b486b820d1e090b4e10582211de90a0e4458448845b030c21b419b8286109a087c52904ca0ca2058c305045a1db4087804f0392123c26684cf0982001416c837d085e10a419e81850726000c16983fd05060b1415c874f01620e2c17e838c816314a424880650b960094058959f02ea598c3da8e7b1d2638ec732836f03350b4e087837d067a000c0e4848f072610a421782d90a52132c260840f1312171c21384cd099e0ae417e82d286fb030c0878005045a1db42d78525099a13041be8435099211fc14182c50e9e1ed41d1838500510b6608780050a4a0b641cb43a3891e122c3848eaa870b1dcc752422d845a0b14141422d845a0c1629482bf084d08b611682b9050714a4213422d860a061429383f9000a08b4141838503d10c16087852707f200141168525099a1304061837d086a13243a783f708fe1ed469380fb1ab508b608783050a52149c00283f90746387c7118e1b1c6a090c11643a38a4e0fe429484cd09822604123823b1ce239241be800306a61d3c212833919210c1600286270a4a0c14123839789920a52182c0050a4e1e240878525099a130471d80c306fa10d4264874f08fe1ed2116c00306a60ce46348b1b06b60c141168854871b04dc0b6438b899a) (q (ReplayFast.packedGroup 6 0x14c1eb80c3086a25740c7c0051b15060e19e842f04a1058e7fd80f3226d053e24580b1245504c600281bf034d04ae205802a825305ac2b881c90b061c24166411f8a5a030c264852d018608b421a922b0d72114a070c00502b206940d483b5037e0c8c4e940dd8a561e1a063c2930a36031a068c8210055031e07082930f3a0efc28b880309720a0a03bc3e7284101a6002849c80bb105ca1b802a808b1f8c1c1402f8bb208aa015c045038e00bc015948301b60342017c069005e017402281c700a6048403b814e80bb01140e3805d00a631c2017c02b005e01140e392ad00a6333a022c00501ba19dc0158023008a466c08f4045800a0374015867700462b0c06e804509da017401789c9139631b4299919b1ca639bc67c96b925ce22b4457891f0f1e1944329818d031e064459b91bd0e2a031c0d240dd81ba14f4022805d02c50376002802b01ba017463880231a66330a06ec13300550116034853d008a00ac06e8129156204cc041412981ba14f402e802b005e003c15a80050f2e05ac199964281bb001433b805d005603745488d3300462aaa06ec0690cee14f4022805d005e037408f8d330a66138463992671be6306a08fc05d030503760028023005501760178460805700bc230800501ba01743d6802f023e06e4015806919a631d45599621029d00ae034802b0262428202ec0dd023e04a427f8539005e5994068805d2906048202ec06901a21d5c017814703be1224061818d0a5206ac9fb938f19820474400870b095e1954998805918e205941aa805d076504a663a811f01ba06e45598cd10126201c490957b17f1047e03481c7008a047c0988129286204aa094c069008a047c09880dd038e0d54638943118da466c45692c9025104c60348cd306aa31ca08fc00501ba1ec401790a081bb047ca18806900a6071c08f80dd04ea067c636853309c223c40028069023e067c5e98053038e31b42708c75005e04c44e3897d141e306c6f98a90833f014c0e3812b00d2014c0e3811f01ba09d42b7411f800a00bc0348053008a1ebc669884318e50376002802f00d203746f9833106ca488206ec06900a6071c06e9431005e047ca7b819f1522123c60d832520e60c44587419f80a634cc0e3411f80d231b44ff89fb198e0c7c555402f805e0376034827b05022bba05ec0fb1f5101de13d8bf4805f001406e819f0e42047c03b8069005e066414b8325054605640ea84ff0512264c537849f04c2348c190852705ba02f4b20811d03762bba076c0ed2585075608f802f038e01dc0348a6f090a0c44577419f833e01a40179373178506de188807b0601067e08f8077005e29ba03bc1b900ed00be08f80dd00d2067c0db812100ee00bc04141b7823e066406e81b729060344a18849f08ea105c06188b4836f067c08f8077038e195c06e94312d722aaa0cfc11f033203740cf81c700a653340db827103aa0d6461e42718546034c4e78803100e20b4490827125d2088c3aa835283ab051c50b41b780d2051cb0683111661067e06e8069023e14f401791bf0e9a283c5984129a3fe2f4a08fc0dd286201a408f81b9038e1214094812b0cce0634241412b98ea34cc6634129860606e40e380dd02d604a4007812b03071e0c636412b81ba05ac1818129001e06e40e38d332d72195c5e9411f8256060c6388a91033e047c0e3419f81ba01a46388a9126e6306c0a3944d18ea285c5e94183832601a492d875f01ba18d443183750606067c0e3816719a24e6c5fc41678dfe205c0db412b800a014c0df411fa37e2f4a06ec11f01ba04ac0b18053199e5144638416382be01a40e3804505ea26f46998cd308be3312095c0690242071c0228ab118e6064c6998667198a3d84669412180a60f7206ec11f00d2037409081b915220a1ca41925b01a2036c559412180d2071c022878318e50376034962301ba047e034811f037204840298ccf0106585c5fa4121800a066408f849f0cee520c06180d108c6036c3d6411f800a01dc0df40dd98e6064c3af939b17ed01a606e806904ae071a06ec00500d2071c62e87832a06326429a8533193a325431f85451bcd01a60028069193a06e454f80531932051c50b8be0819704ac0494069800a032c23a81b9153e014c64c93cb19361c3c0348be0819700140298c9929060342047c3e7086901dea4b81c6808b001439480450cee1ecc0e38009215a023c9b28366808b011403b80ca808b023c0078351038e00141d293c3001213ac14b81371bc24afc2948195032e03744e2804503063a7c31f802527d61b6c9ae831304ca01941c2811281bb0c0c19184850502044a065c4a3038d023e002808f0e52071c0df82f506a21ecca0a931f1566020c61f954508e210b485d408fa6da247c98381c72cde466c0478ab308be2aaa047c00526da053c0e38d0912360c54998810102c6047406182d680ef50540e3402f83aa071ca1880cb2d9200bc5598aab09c2466c57188ad097a47c48ce8a6e805f00bc6638147233622b48f8919d17f100be4b988b910d600bc5f88a0f165900be4b988b1266222bc8de88ad25921d5c29a84ed064a0a8c04786db0dce1b84165811d15c646e493a849b02ca059c38c8395005e0c4457786670cba063c03b408f92e622bc95488ad25921d5c29a84ed1206023c3bc811f02420e542c98ae32372) (ReplayFast.packedGroup 6 0x2ec0dc8083012600e40408cad19be031c60940818102003c5a64081807202ec0dc808300ef0a040db4039870a02ec0dc8083028e003c1ca8093019e00ac01c87f903a900e60dc808309ce03641db802b028e01ec3ab8537092613fc390832501c201dc25c887d0fc21fcc48680812692047401c810508c61dd431387790db6125c1f28a14820b00ac06a829f278e5232067c00f072a02ec0dc80930106051c1c2807b09ce129c17a80d9076e1c8419280770fe6059408e80cf08c6031c13840cf81be12148db96972b56193c06581a503320a8c4a480a28127024c0078395017606e404181bf019e0694488943103a9033e04980cf037d0386af38270812702ec0dc808301262cfc1bf81b6812702ec0dc8083001e033ca188e1d1cee0bd41d086db28ca148422e809310024fa4253802b00fa13c41f084b92489033e05d800f2862050cb4382f5063102ee07080cf020a13b4a2188ad01760514a0e81d4828b0384067810509da510c45c886b017650545a58a0f1825041604180e10176033c29a94152a06525c64640e18176003c0678cf50636305205dc0cf2862003c05d8ceb0a6a540c12b8c808177033c29984e110f202ec082872101760a5c00782dd052642b40708298820b033c8cd88b1266222b48f884e12d92020c0a39357143a2bda05dd431019e003c1ca81bf09c2510c456807794fe09c2007c00f010604140a288ad00ee02ec29781e90f32090606183e70482129c21395470f1507a604180bb0eca04140d28093100e24843aa944b03a902ee0828083028a22b403b81e903aa1c3c13880db0176118a0f4c79927590516041814723e207a203bc0cf232611740a280c300ed07a68ce8270820b0414007808308fa095c067879903d20edc1879615125a304a0f4c10508fa095c06787990332127c3b29679001e020c0a382a302b2067c1c78399060658540f4917d18250e6637b82a3096a0e62082c00f010614ac1e58105023a116a1e5c00f010611f41e587990046149c646452b801e020c23e83cb0f321b6c29080232bde149e6748c4316951486af78c8c8797003c23e82cd05321bfc1e5447d88fa0f9c3c5447d8a4214f4007829908f9148606780230186129c1f382550482127c958424582ea0cb2106c20d048a08643374519aca61acc2d64479825a009209dc9e308f22812063c663018d045623f802a81c304dc283963d00ea50c40b580cf022a00ac09d810f01c104560f4846d2cba22e49d8810901a63054603811517b5145e7d78875201d145628a8ebb01e63b3228ac0f701fa3daa284d00b1f5a03bc7a341f3857207ca187c3b701060c1c18781d489373b7c4d080fd1eed102e205849a88f30b6c151829285ab11e4015420b8a12082c16a91248a233b4c2a68ece86e70dcc7a140f5a07a3b6407a8fb88a0b030c1f844bd8a0a00aa155c341070e0aaa073d07b216e42cc83580e720850efe19983890ae60efa251d0b5216e19f483d43cda1760f3486341f383320d4a039c1f305c601ca240d0751dca087c84f440da73226bc0d44329881a00aa05ec481005502c614384bc815b02b4058912301fa3e52058c101017902b678f8f4301fe3ae2048cee51dba2da47758ef11dda183c34384c6802b06ac288803f026e567c056832926b6075c28981ab12ba0ca40568015026e1444048935b03ae100428b803f04a2096408180b103ba14542518387035d128e11884a28a2f512416e401583560afc1278517002a096430c95450471145e28881ab007e345c04445158096148c09845138d5a0b72056c1ab015a069c29782c507f102b60d3852f0a4614a4aa280ac8653069c29481990a7214bc05680478a2206e402384fd0121011e2a881a704a2011c194806103560afc0cc81b9012211e4251c2932442128c7e04511834e066414985a88a1f1a6c0f242d585aa43fa105c21d041643c2284d153222a081c87c44f9852e14c227bc6770529126e1ed802a8797030c74883f88597511c01542b781860f9c12c42a9826e0ac421380df1d0e14a40ed82a9004909860ac82a304c20ada153c325102e105450a80c309ee0e843e9849b0be204741e582a7059513de061874b087250f421986f507260d3c29285c489cb1d5c29b8d7d0ef20474486842723e24b240c686de89c7510404944df849210e2269c2dd00510f0e1e1802a899f13f401544cda4f600aa264d1b700550ab6118822f0559131e2c8877311ae18aa261c14901d1130649f80e8868706141f382f484cf0a5c393400b84ce002a002c00506850b4e00282d2897b001440e437f800a0dfa25dc0052b3505b6002816c896f001498c44a9800a52b2011c00500450516002814485af001416b429f800a0a7a251c005177907a600281e8893b0014539448f800a2732113c005044d0a5e00282968917001467d4485800a27ba241c0051645118e0028ca2885b00145f143dd800a2a821dfc005163d0ece0028c5e874b00143da4395800a32d21c2c00516490d9e0028b2686cb00145944359800a2a9a1a8c00518cd0cce0028b0c8643001460c431f800a2a3a18ac00518c50bd600287ac85bb00143d842cd800a1eca149c00506cd0a260028bd0850700145f34271800a2fa2116c00514d907560028cb2838f001465841bf800a32a20ddc00518d106960028c64833f00146914191830a))) (q (ReplayFast.packedGroup 6 0x14f414c82b482b34c7c004414b82b2052c0b581e1001105aea0a80c68297047c0a581598eae0d4438780092bce0a220a8c1150999052e0a596230011052e0048147142e2f7209cc009028e55a40d683b3018a0f0c8d94121882e0c62004c121001206e4063411f80a6003a01cc6b505290026090811f0072002205cc2450171033609c81a8801305440b58159026e0024042808700cf037c0124009819a068c0a8813700120234020803d00860c141f84009819a052c0d181510012466c45692c904ba05fc191813702ae019403382ff0e164e12033c067052e030c1d4826505da07120a5c15100ea052c9bf8de1097a02ccb2e846d11724ec4085828104f62baa0d1c15103464fe20d9c26507da13720d1c0cd04ba13ec09c91df02a205ac06181a9065a043c042870b09d22b8a066c0cd034605440a581371ec2002494984bd162611b414083131895068e7b08c8282d70c8c9f341518a7a052c010844b06d9047e29e8121029600840a8811f184a05aca0a8c2682d714f40a58021023e30947b08c1f233622e4089886b2ca1047e08f816b019b04dc1f3845b019a14120b5c16b2cf5065614a801482d7047c7b080098012320a08fc16b023e3214a0a8c8282d704dc8cd88ad23e259ec12e9415084e06349278bdc82a3048401cc53d0071052e09b8545087d048609080c702962a7422f81511251052e0a58a9b0e1e048492880c682970484063814b001e04cc54e853502922a4c3e78a6a82a3052c0078133153609f445688b1259222744d8831f0242052c00781331536031c275963326b90486090814b8296054454e414b82d6052c063846b2a9a22b496491ff14d505ae061814b09a211d423794210c4e1a3c535414b89a2105c29d86770786098494c84550c9e03140b5814b099e153c54e927505ea246448f9431237a4a3454a933f036614dc53e84b101860a9c36d968482d7098420b83c308aa031c0b5805f032a09c45eb8432832b09841e192990c9e0754b5c8a9482d7031c13083c32532193c54d82cd088e2a74a9487e882a3030c1f3814b02a2520c14c8a93034e06ac97882b504c24fac02686fd0df60ba20a8c0c307ce052c06382fd28422a543998a928297036c268413ba8622c4a08fc4fb2c7d02a60c2800e80ab020c26e4039818e04dc0b585070186008c213843f2c12055c390963d0dea14a42da810f0e4a010c1c983f0804300e401080c700aa04cc0078471015101560638021286232148cd86d91159008601080c7023e13ec56e8054823f008409b80c7023e320ca95818d084d047e01080c70012054495f818d2a562c4a02acc9102a22c6a01cc021018e0b4409b80c3084e0634011803909f64c4c08f86db060601546018281163100e606386dd2a56320a011c137084e06540618297286205ac283833105523a1c26d871d0e3e076c0ee8a7107260cb428282e9010900860638021004600e4a0a8a9a8073008401180c728624b3454a40238042031c4b98039117201ec435888f15d500860108a9d018e13b41c8850d0a86068c4f48c8528623242010c0c70042003c137847100461c6c54a830909c214cc54d94bd0dfe1d541fc40218266031c0108a9b2616504452140218266031c183814b120e0b2c0d180c709da0084641411f818e4f9c09c84fb05a206a40c681951d0e554419681551bb202141e0965c818f0c5458a80c706163082063cb15062a031c54b831105020dc41e8807b072e0dd425793e0818f047c63c80c717b1047e0a4829506e20c5458a828102920b7429d811f0a0e055c19587211c7604ea1b8c11f062a2c5403b8a97026e12ca08fc315162a0a046448313023e2a5c2798371162a0c54644831306fd047e08f8c8b162a0c54140939f124221ac9e6437f991648d45ec43718e1e0dc41ba86db10c64b24a2587550f121e1413e82cc823f1ca41f380c31ec204dc6198427023e0b3214fc081053d0d161439372864b0f0c22c426f801e0a1c18384ed04dd0c6e1e1802a86330f0c22a42ad868a0ab2087c523021d047e0c2811e81db476c07642fd87ce1032034c069035d095636782fc84830954120408d879e0232187c3cf090d0ba61e783b885470f3c301402b881e00aa14fc407005509c6204802a84c311cc015425787ea00aa0f4c3f7005507561d6802a837f0ec401541b78bf200aa0d2c5ef005505961d7802a828b17c4015410587e600aa070c405005503661fe802a819f100c01540bb880200aa049c3fb00550216042802a810f021c0154083878e00aa040c3c50055017e281802a807325cc276814b060e1efa007c039017606e4041809309ce14e400780810a6e017c1db80cf09fa129c23f82f50186036436d968509ca224431391f114fe24fc45d89ce81b30c940a384e70926285440b8415054e17c42fb88911132098431a876f143a2c5a067c093017600e404080cf0372020c273805f076e0c94070872109fe00ac03e81470a72036422e892f020a1b6c50a85d3291a2ffa082c4ff0372020c03e8537028e1074271811d056210fc63d854d0cd103661928537028e139c24980d90a5a109c08e8165083a1fd436d91bd054d0366061849301b210d2070c49308ea105c061893f01b322d431384150db61392067c0810126124c05d81b90106003c17a80cf08ea105c045864f1982030c0c682e8819f) (q (ReplayFast.packedGroup 6 0x31a053c0310026029c08b89d7146e03ec76f82431dda04ec1478eef0cfa003c3598ef282773ac476f80ff1dd103ee0538031022e275c09d904f01f63dd209dc209040a41cc05380130062045c4eb8a3709360a3c840845d1eee41d4121907f0c1242143a286b30546095c83c89bb0eda1dcc1d282c12269045e14e8113822607fc102903c822700c4a8b904e814f00c400981130222029c070813b022e414a09dc013014e0384089813b022f060412940a78226004c053811702761d140a3903d02ae0a8c06c9079007605662cd8b6682af004c81e86770d4e1a6c83f90810c12004c2f5855d007640b483c817904a603620a3c013022e044c053813b0e8a0e040fd9043028e003c353869b04b20da407c8fb900c2023408296892389051e341868920923904823413b82224eec81f4117822600c40e940a7822600c40e98113022200c482980130e8a029c1c0905a814f004c08981110062414c3a2904f014e1a9c720800f0d064182053c0130226044401890530e8a40ec6c98d91209e073412c836920be029c344800f0d3641843048117066a0d3c2e2927f13aa416208bc1790aba40aa088c0310222413c107903a8223080c0fe903c821b00c42bb410b8062004c3a1857681b706dc3a283cd001d01c6020807102e6018ca0b4071852e01042d185c506c21cf4198803784ca505a018c0132b6a004c2e388930026045c01880d70d66554a018c013006e00c406d81171b32366c9f18290806f004c2e38037207a01c483982152bd63b7a07ac03d02ae0222038c0371b32366c00985c7100a3564af581f5022e01c428c83fe81b7201400940d7850a003a048c48b1b7500de01b8013100a171caf580f50422083c77140378062004c690880501ea08447734031ab6a004e06b8031006e16b40489521132e004a048c20703f6411201bc0d7021600dc0488243008a0b8c0634091806e042c06b809104da172ca7c95ab008a275caf58a36812300dc08580d7012200544eb89970089024601b810b0062035c240809102062b5c51b409193ae0b04048821f217a4304845813320d900de06b80310216044416080db006e0afc4a1810d040e414482f86870266044c82641338672183c263410da17a4174845801513ae41b412d8339021a2302088c2c101b600dc3e082bf1286090c08882071efe41b4845809b04b60ce40fb4111a0a24134363811106720a843e1885505020d5a085c2b301ad036e8318207218100de82a8207213d00c606b907d006e413c100903d0582420c089906701b61f047bb82bf0566026c81690712a5a00c46a9883d0fba02d206dc201207a044c83382c12106162c83a907f0c1e1dcc15990712a5a1b1c263835b0bc223d201bcd991b36035c06d810b05c6011408985ad00ca1b2401b8d05002900de12c80370165044e4eb80148217036c83a80d72bb607b43a085ad146e42043e089d7058241fc136952d2106182426340db81ae0b8415995db0b59035e08580d720fa41cc11080db1dbd035e06b8c448217042c3589093040e414a085d07d065e41ca06dcc4501b6035e06b80eb8f82005206dcc4500820194044808d097a3664aed815704cd035e62280db043a056c020820720a601946cf8da10112023425e80d701b6087410390532bd6056a06dcc452126086c1018eeb20ba01940fa80410b9602cc0328dad1b5e022404680bb01af17340ab95da816703ac05940c785b60112059c6bf001d0116455802186960022009d0a52082084c83b400d828a0a7a004c0090166031c27680db008a01f402f802100f6044c006814701ae003c09981b7163614d4a2180130c7622bc09d8a1502c20eaa06bc009008a01ec05980c701ae4652059c0db0012011403e807b00a6003c0a3948316220b549e5810b1635011602280b301b6014c00780090042044ca268b1b028e042e50b8aea8167011400480db018e13b4059800f02662c6ca2180d7915a47c49ab8aea816700341438009018e11c48ca88b92762042c05988b1266213b40af82990356051c5694045801a0a04004831106010036004833300f600340638053001e0a140a38045022a11d417d83b2808b002400680c701860ccc029800f050a036c29c807b00420c84390815f0c3a0ecc20b8433008a136426583c307920e2c129846f0bc63d3a022c0c301b600340638053001e0ccc142800900f618741d9841708660e8449f84ff02be27b48d980c501ae13c402282f281af030c20b8433037e567c40f802a801b14f400484ed066601ec0af80d704a611b4b2e88b1117222cc9f493b111d2003414482f104f20ecc0a4800f052a0564791400d818a0034261800e82b319dc14285e309220c3c44d869081af0a24199800902b20034007814901ae0eca0acc0c5099212ea0a5c0bd030a1afa010c00900422b9c063402180a6003c004814b018e008427686eb0511052e007800901b60d14a4183b302b20b541e193cb02950566004834501b6520c1d993710fe613c4233823506060eec0b3814b85a6398406291b2827306142af40db81b6056406340db829605ac0dd835100a6003c00480db07661274222864d08d252c409c888b0a362474a3a416b829605640d180c700a6003c0b5948301b631f20d1c159018e00240299623001d05ae029800f00121edc64841598012052c0af81591922) (ReplayFast.packedGroup 6 0x36c4e8415f9e723cec78e8687001e3c7406184c302be3ada0b5c16b018609620b5cf1d0162003c0b3c6ad1e8105863f68f4082af062c0a3c0c31e3a3adc0ab8f3b020605840a38f3682c3170434e8c0102bf03c4765415782be055c765415f9e3a03c475b41598f023d020abc69505f23c7475b80ff1e6d051e344800f0d363d020a0c6b31e8104ee7658f15121e3cf2092c02122c5045e11780088227288c7d7402192ea0082088c14305d1043637f82cc8217444486c8f1921de07fc2554105839e07348ed800912ea458a07dcf9f01fa3ca207cc4cf09ea0ba207ad015202219e480940f3897a13ec17440e7817a0a5206dc6a1089a0c3a06bc4d902e200aa053c23d048e02fa048c089005501560aa8054811b04f49ba8d9d0576114a03bc28704fe10b201cc0c3006b1174007846f08d211c401a80f901e600e433d867f00ee0a547cd4077864a0a547cc8d391a76167403781bd085a2ff457881b900ee58ea01cc0f301f20a547ce4035806a3dbc07f82951ff100d600786830cf619fc01a9023203600e47fb4035801e19fc341846f0122023414a8ff51ad235ac2ce806f1fb63d9406c8ff1006a05647e582431fd2184404d826919ed024622e8295020d02360468295059d023617282951d9101a61b1807d00d20d5455e865908ed01a61ee86590459015e28a850880930a4c28b4045810200aa01ec337097d00c61d386bd001d00b600980c31f060b640ef80fd2bf63bca009d0bb005a41ec0098294805b004c01e803125ba00b416e4031807a004c17a802d8062410c01690af0b3600ec84e876d06b900f613b80138062024401e8013044a09cc02290bb0d2e039c3948068808b00c4048803d008a089201ec0db217600b405380310cee36a46d586af01ae1a8c01e90b70092019488c81f103ea023425e80f50b9901268598031208600b4857803b012241ac82d93ff00ae202496d402d80620244016804901d70894217824e809300e485d40458d560112016c045216600b40078049012200c485d80bf01a20b72070c08304ca00aa024c0312086163c2f180c3012200c4821906b04563df2016c091006200b409290ba805b02440188677216641ac024824b216a183c01680e1011a01840328fc320b64ffc44640e18cee00c412590b5005a42cc8218da91b56024c07080eb27fe085c0f8872705ce4242075c031208642ec35190b70b122324405964881c300c482190b30b1e0244835806100ca3f0c82d93ff1b6900b6048906b0c1e00c482190b31dd2086401640db8d6a42ea018c045048e024484e81ab057200c4aa28008814f42cc774840b215d0246048823f0089024605380db012213dc12c40db84760112053c091014e075c11d8091014e075c11f90bb01af42d40078f7d208600cc35190b7019f18242f540c78b2a1dcc653825e814f003c0488f7d014e41ecacb90b50476410c06390b70c1242ec35a9595015648049ff40c78d4642ea053c2750089024611e804480e3014c241404581860052018d06b06724222009c031002601c402282050202416a022c0130226011415f809080e3004c0898045057e01c4048c09126d20022048c0a7008a004c08982b32a5901c600981130062081403880eb20bd01c601880130226011415f902b014e413482a862702060b04159842b20c6414482c85910ee6125c19c86c70dda48f46a94045802600c402282050436414a022c0130062413c10490728027029c0098045001e035c04880c7044a040c2d18071019e57b442c810b050a018c6cc837b2109033e07d80710026029c06382250b4601140078031019e23dc06d80e10e7e421207dc071018e00c482f907f04064252070c01301ae011405380c7044a168c00780cf0b820b7c06c88f70e5201c401880db20ea413c8339073210641e430785910ee61bbc317902d11a20ae43e1952d0fb641c206dc68920b6080c8484071814e031c11280d7008a003c00980710e8a143caf680cf894608dc8408689218901c605380c7044a035c022800f002601c40f295ed028101c606380d700261d1c03880cf01b501c600980a7018e089406b8db900e1031e022800f050a031a048c0310026024441240c7818e1f0408880d7007a004c2ce80451b36366483981e720f603ec07090850e8a098c2fe40fb808a11bc00740c78026167406b8045014e093c0208297018e366407d82a304a60b7c046850700c6171207dc0a720ce3ddc04d8031209e3664009824f052e0104128859d01c2041406c80cf20f2075c030808901f625bc8408e410b8218543948341061a0e1c1de86c509ba0a940b7902c81f700d40539067013647f206bcedf018f035c022c0a7006219dc06380451dba045c7728edf1db604ec10187c11dc63bb416082b31de204cc7704045818e029c00980fb0d4e0cf411283690b460a5c086814702ae094c0d28005035e1e2416282bb096e01120adc33d000a18941ce86cd074606ba0abc69b0d4e06dc3a187390bda505c6808264828f004c05386a7052e08942d18369067a1a6c0a381b70e861ce42f68d0104ca02320a3c10d014e004c3538225035e04dc3f59365057601161498044821b004c2a880e10a02094a07dc03103a6061433b80a7214241bc863810d05820acc86681332119031e05380130d521acc1128ef3019e094c08682b30646)))) (q (q (ReplayFast.packedGroup 6 0x4f403980c3019a0cb4087806100ca008401183a5052a030c1498112804704f40618de126d60aec4ce8f61001206141eb88450062008c2da8b4906aa01c2011cde11ec2089c22440218e16030c09e80df26d60aec36d899d1ec2002401180250ba6178c007818507ae0084105803184761ae414981248043378415d8f610042040c33982270061008611d86b905260082012c025001e0e94151828522d2453c89e83390476444a012c0c3030a0f5c422845d004a0f8c25683e8804b220c9f493b1116259740e389dd19b9008e27785e50e5e241444082f307d2003c22e83d6800b06e40618025000a16bc02780f300160a5c0a781c9026e58f4196802302aa020c3ef802b04c203a401940258b5e013c07981c9004900162d7804f01e60724002802585d204f4039803b025a019a002c025030a002c05e80050d460272002c0bd000a009402781850b5e03cc022824704761ad421a86250836024a022c0bd000a0094027818500160a5c2d7814f0392052c0d281b7008a4e644eb80a502b649aa022c297029e48540a68530800b009402781850b5e0724297819b05d202f42af8247008a052c0d281b7000901160278185017a157c12389d70b5e03cc00581c90d36186c02a804504aa0e8c1ce4025809e06142d781c9013214bc0cd82e9017a157c12380250d8607e402a4025809e16bc0e486c1085602f4081844305d202ac01d808d025e009202ac52f009e06142d780f300160a5c0a781c90c360bbcad0876b02364dac36982e9017a01541da855e81330614005809901361b0404ec3eb13ae56a4013409b809e06142d780f3052e053c0e4842b017a040c17491e700e600ec23c4099830a002c12388450091024e0e4802b008a135c041830d004a024c096404981d20122049c2c103d5002e1f7800a810311bc2f1912e8017024c040800b052e053c061819915b614c421080e9004d024e005823b012307cc15840818016094c0f48081048e092411d939906a60ae4158408184a607a4027808900c204840a7829701260364070808100160a5c0a78199014219c40594081830a1afc2e4826b07d501ce16082bf262500ee02785af01e605549b5813d0582061a019c04f0b5e053c0798c4680370e1c17a400b8066002c0618138801700cc2d781c9064e002c04087650a5e0a5c027814f00360344267815105ea078c0a280e109ba035c048401b8186006a019c00b0856045400dd545055e0a6200bc2950885002e297804f0b5e001e0cd82e88003036c14a80db0002091c75b82491e7608ec78a80071e7e3cc43b9809b0b2219dc099919f1e56236415c87dd06763b52000c0db1dee05040058f1500023cec12586ab1d6e3ce4019815911e500060058f1501b6050433b8f31000e3cfc77b85990ee6183c8cf80c711a223541a68001244a480c9c58f53066e3ccc00b8f07036a09a434f8f3c802f0b2417580730aea55ca005c1410cee3cc40038f3f1dee166406d823f047a3cec75b87730066031c0ec85650c12203c79e84950d3e1a8c00d86e8800f026419b800b1e2a036c11d8ef700763b5400b88130f9620443ee880f0fde08f475b803302be3cec06780b5000e025c0938ecb092656a479e89ad058e3d040b38f388133002c78a80db04763bdc00b88110fba08f475b8033016a025c798815f1e76005c407885b00163c5406d823b1dee00ec76a835b0eee1dc440987cb10221f743f7823d1d6e00cc2ca86db04ea343c05a8007013a02640938123113e147427388950fca042424c845d26220e8409581571e7900ee00b88110fba20243e1800b1e2a036c11d8ef7047a3adc01981cd019e344c688803b0b5612841ec82bd1e5602d404a8007012e3b2c04f833704620a8436287090516017c1c38145008a251413080e4813f002c78a80db047a3adc11d8ef70066005c40887dd007602d404b8ecb012a033c25088130f96057c04f8f3a8077047400b88130f96204443b87dd101e216c40487c300163c5406d823b1dee08f475b803302be3cec06786db1e62343c79a89a711c202d42498095000e027404c80971d960af4795803b066e027ead482391e7a56744d68f410e7e3ce201dc2a106b61b2c3bb94f521e9005e0058f1501b608ec77b823d1d6e00cc0af8f3b0b2a0762005c15f1e76033c111860f028e3bdc02d85950076002c411882924061f2c45e8ed5094210ac79b862d26221a1479e8f411e721cfcace8160801703240a3815f1e76088c0b580c5013e002c09d938b1e0e3ccc146833705d6005c15e8e8682d73b2c06d816b1e6503260af8f3b028e3bdc1118f3101b63cac19c822900124e2c1a580c91d9605ae4a38ee28077051c77b8f350076057c79d860f0bd619dc0a041678e7e47920a3c2bb02be3cec79880db048e3adc307814682bf036c0a086af1e81056606d8ef704963adc40887dd0385033e0ac80db1e623cec067824704763adc78a860f0576051e1628f2b24263b52067c0bf1e763d0477b80db047a3adc01981410cee1a8c0678f3c82830a5406dcf1d01b6051c79e815f1e6e059c79d867d0282003a0b3cf1d01b6057c79b86a90162003a0afc15f1e39036e06d8f1d1e6e057e07f80c31d6d04ae79b8f391e6a0f5409540db9e723c740b5815f02ce003c12186811e2a1f0479e8f411d6e142c21480f10136153479a8ecb0b1a) (q (ReplayFast.packedGroup 6 0x122402080bb007e043c00d904a80830014130803301d23b647dc80ef1ee50096011829900160092019c02300160a64978954503be56fc0e88425000a039a014c005017a002c23d810d06f90096978954503be56fa008c0230032004404481c9039a016c23281cb039e001400580250a2600a4085820d006600242eb833909564532019c023006500962328251004a1f14254873f102d009600281c9039a072c0118261017a002c08580290afe4ea4012800900670a6423040258396073c2eb833921ee3cbc7d0895f22a1008e0058d9d00461194012402380460014018800b026a076c0284023800a00c425e800b017a008c04181550652002c14b813714e214141d484112cf900c668b8085010e4f9c05c400580f600140ca4025826e04a2002c07b00160c3c20b843707ce00c42698025018a144c0028627001e117402085d300660a14477838280830f9c26980c5001e5aa4019c13707ce109c158818d001206c48f888ad2cba0192018c025001601ec1878417086e0f9c0028d9d082610440ba817d02e205fc030812907520e34196838700820de2012c00b00f60c3c20b843707ce144c002800f00620414012817501be0ac4adf800500f6003c187800b082e10dc1f38513006204140128175075205fc29d812500664d2c13285c90daa0e4a019c031001601ec1878417086e0f9c2898005001e04140128175065a0a5406040258016105c21b8443049208fc019841f004a01ac19f8051065901ae40f934a806300141578292800b094c005807b061e105c21b8627053201e40028031146d001603d8079053212240ef800b061e105c21b844d002a092411f80e300d6001203cc00b00f60c3c20b843707ce144a012c02500f217642f1822b1f620f6c760407b8016061428281370016061414c92f080f344441e98f1880930ab40514005800a012203ac18500a901ce00084de80e31494219406d8e8e1d142a740678e8a0d0a02ac055087101965a483550905017e1c385c30bf9003602f800c80ab000412c404b809a044201bc04b0372003c005846f006e031492c963b00ca01f402a82951e45015602581b904a500de007804b08de030c0dc853d0016000402a806d006e5194045824105d203a4021804d20063b3cb20806680db00640e5801f0022073407194171fd63db47e890151fc2257c76740558b4e168426080f4806f003c025846f0a72002c034804f006e152c21d80f8809f496494c8417099601b41e480e3061a02ac0cb843d033a1b5c02a804f001101a6061841302d100de06180e90016003c025846f200606e429e8001006e010c0268ecf0382590405f806780d2002201bc0e9001e11bc8018d75037214e429e82e905fa006c01b8ecf00d25a1c004404b818606e429c800f001600040df84cf01a205440b2805d01d200e414a80eb03060adc12c81070c32006c0258ff3202a144434080d92021012e00580e900c6041c032804b1e45019606a807680c738bc6ba80f11a9d01561af8292809f45248b0833922190086061802080933ebc8bb8f4b2206439c4af910e808f19dc16e400b800210a4215800b052a096201dc1770531002e00580bc80673f6478280ef1f1500c62528ef301de3f1a010c0cd0261002e019802108ba000406184290842114c0a4836b0d4a1ae401d80050186069c0d489470016030c0d4811d034e000402d83a100620094023834707be0254027807900aa01fc0244055a04e408c1198f70809f3b047828f5d06923d7a024c299016e034c06688ed15e5011e0f7950f1b0500ee00080c3029219dc01d8045834e063c0d4403b80b606640cb80490472094c68b917522b6439c7d791730c0e2562019c001052a114a018cd5b1a4e03bc6c040259f6e407c0778f5a804300c40008452801705d4129400583320a4a000c04f0b5e008407c8001057e01cc174800505820544029845b05e9001601085af009e03e4000807305d2054408a82bf052e053c0e4873b0e8a0384061832c800300840128001018604541f3808f27325714a504001804200942d7804f01f200140058009029e0004019803b06ca014c0078009077e032c1e1844080770724027800b0012001401080250186053c2d780f9000200cc0a8811500a6003c142807b05ea00ec9cc855f086a109c20c82c505720e1c3a79427028a0c3201dc0c30b5e013c01080f9000a002c0048297029e0724121824908260e1c01d8f13004e02b419c89451e360ae4196403b809e053c0448063036500ce029800f06b21d640c9939b045900060618151022a014c0078009006600ec00081930ebe4e6c53d4001852e072403d831100020224acf82650312092421a8419003500ee029800f050e0024528819309aa1d7c9cd831c806700241aa8053073e003a012c02100a616bc02782e9004a50c415140258b5e013c17480250e061c1c0108053001e0014005800904a611bc0188033007601fc03e8a510712030c023828706aa43aa01dc053001e02c4792403380a6003c23782530bc6177c5278b4f06ce030c023807d06aa0dca018c053052900962d7804f05d239dc010c0050186008412482d7004a4e6409840258b5e013c0a182e901cd008600280c305320052002c04f0392001401080850047030c09b832c804306e400280750b5e013c079800b03920e841748f61133a) (ReplayFast.packedGroup 5 0x105c21980010012015c0058451099e00aa005c0c30012001423791711f5a443401790e480130054004800501860112004c0a900120014033800b00da02140a8400b8012019c27b80c30012002c00680d91a2e094a006c0050232009c010400b8186001400484332c1e00ec4ae4009801213dc0064009801a00240058029000a153c262815108de115c0dc80c300aa167404385c12532004408c4029801600240068005018609440108027023201841bb839b02ea0a62013c28704fe11c41414021800a44dc23780fb001f00c414c802c8017002400280c31202058c002865e801300842ce800d002e0014061806904a2006c004824f00020934a1e80710e9610ccb07848915b6147c007800b00b2009a004c0c3004200340028009086600a440f803680530034012c017008d002601f8008801f152c3a195ca8017005c005813e801b0024006800e80430014024400d800a009400680c300b600fc21a400f800a030c007400980120056002807e801b0014b018072801300242e0800500d248ea004c00908de001402e80e90071002606184f700ea012c0048041004616740028251049e00343a58029006601341618145006e0084174400d80ea012c0048023000a0104128805f00c62b6c083811d08261674037842301060194006801504a63c8a037c02309f1017e00280e9082e2b6c227895a8097001412180010e960222004c4f7000a0024219851f00e201d42ce80b1010a01bc868800521b612ac8964009808201d42ce8017009607543eb84f7049e045c02684130b3a005c00280b11dae021402f911b0b8e0754004837902d901d6002804589ee015200bc3e7000a01d40539399002e047c0224017800a01d405383e728420a6c00b95af006d005e00283e700ea029c21a94a10dfe005c06e4075800a0f9c024c0c300a900160618004801719dc005400980920022007c075001d017e33b805e806f19dc01b401b8cee006a044c091001100d633b8034807319dc01c40878cee55da042c6770545020e155800880ff0644007407d81da002203dc67702a501e619b836e80df19dc03740778cee123a035c6770ff50196157800880a70ac40044051833e0022020d641001100fe19b80ae80670c9c00440298ece0022012c6ab001d008e0cc8008803319dc17a40178cee0b32001ce6900060ce4721400b8032006c1324005800a04540dc82530015005613f828700ee0684116401180c21ff4a0b400b800a11d407480050016014c00b400b800a1534002805303290016005800500224bc412480148023008c14c400580460a64012805b08261044014803300460b5c0088005017a))) (q (q (ReplayFast.packedGroup 3 0x3e42a8800b001a00f44a38002801b001406184170866010c18b81210372505a001c0050186105c2198007008624fc20880f90aa20c5c0058db7091a153c07180df032e104c20895b10012005c035801900f20bdc05082bd0005002e00280c3082e10cc49f8411000e010c07c85510a9e0c5c0008413002e002c22881b90046038c00e801f022e006c12780510032251c5d8807d02b9002e002807a800f003400580050186105c219893f0822014c011804d000d002e00b8005002201dc061841708660004006846f0012172c0bd8431127e00f4246894700150046061880d127d00360048005099e0c6a005c0050186) (ReplayFast.packedGroup 2 0x3a2000c0170002011c0014007801200140404003800a000c27b80b1226d000e23780030002030c002800e8007030c001800700163b0407f84f701f5002e00380050006030c08080fd01ee00b407d8f71128e3eba003c0c3000a000c27b811880070094000d5af0186001420b893f0866104400080070086)) (q (ReplayFast.packedGroup 1 0x3fcc0098097020e3c8c0009259001244bc00580070bb600c44e88299006e44b2005c0d32b6d000e27b80050162000471880c300aa104c2088251009e) (ReplayFast.packedGroup 0 0x5406180050002000c237803500ba03a2001c0050162030c27b8f970006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41802 : (runProg 6 (evenMask 217) (s41802,get4 s41802 0) p41802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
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
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h31 h63 h64 h78 h79 h84 h87 h90 h94 h102 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41802 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,Z7132,(R u1 Z4 1)⟩,⟨Z993,Z4600,Z993,Z993⟩,⟨Z1881,(R Z5569 u87 87),Z1881,Z1881⟩,⟨(R Z2678 u84 84),(R Z6418 u31 31),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z161,Z3656,(R Z7340 u16 16),Z161⟩,⟨(R u8 Z1218 8),Z4993,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u102 Z2087 102),Z5739,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2847,(R Z6608 u31 31),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z372 8),Z3860,(R (R Z7538 u64 64) u94 94),(R u8 Z372 8)⟩,⟨Z1412,(R Z5356 u84 84),Z1412,Z1412⟩,⟨(R u107 Z2275 107),Z5976,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2987 90),Z6790,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z611,(R Z4354 u22 22),(R Z7836 u64 64),Z611⟩,⟨Z1661,(R Z5460 u22 22),Z1661,Z1661⟩,⟨(R u113 Z2518 113),(R Z6166 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3195,(R Z6930 u16 16),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,Z7167,(R u65 Z30 65)⟩,⟨Z1009,Z4686,Z1009,Z1009⟩,⟨(R u102 Z1970 102),Z5658,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2725 113),Z6456,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3724,(R (R (R Z7369 u16 16) u64 64) u94 94),(R u1 Z213 1)⟩,⟨(R Z1279 u26 26),Z5014,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2201,Z5769,Z2201,Z2201⟩,⟨Z2874,Z6694,Z2874,Z2874⟩⟩,⟨⟨Z474,Z3886,(R (R Z7652 u31 31) u94 94),Z474⟩,⟨(R u90 Z1440 90),(R Z5376 u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2320 109),Z6012,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3035 107),(R Z6821 u31 31),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4404 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1731,(R Z5488 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z6256 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3306,(R Z6991 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R (R Z7299 u16 16) u31 31),(R u65 Z64 65)⟩,⟨Z1127,(R Z4940 u84 84),Z1127,Z1127⟩,⟨(R Z2017 u47 47),Z5688,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2775,Z6496,Z2775,Z2775⟩⟩,⟨⟨(R u102 Z292 102),Z3771,(R Z7390 u16 16),(R u102 Z292 102)⟩,⟨(R u90 Z1348 90),Z5043,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2226 107),Z5802,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2890,(R Z6730 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z503 78),Z4112,(R Z7684 u64 64),(R u78 Z503 78)⟩,⟨(R Z1490 u31 31),(R Z5405 u84 84),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6062,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3091,(R Z6847 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4506,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,(R Z5522 u87 87),Z1807,Z1807⟩,⟨(R u113 Z2602 113),Z6300,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3323,(R (R Z7060 u16 16) u31 31),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7317 u16 16),(R u65 Z115 65)⟩,⟨Z1154,(R Z4961 u22 22),Z1154,Z1154⟩,⟨Z2055,Z5711,Z2055,Z2055⟩,⟨(R u63 Z2805 63),Z6560,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3823,Z7448,(R u15 Z320 15)⟩,⟨Z1388,(R (R Z5322 u22 22) u84 84),Z1388,Z1388⟩,⟨(R u43 Z2243 43),Z5848,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2952,(R Z6768 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z579,(R (R Z4313 u22 22) u87 87),(R (R Z7770 u31 31) u94 94),Z579⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z5428 u22 22) u87 87),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u49 Z2495 49),Z6112,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3137 109),(R Z6883 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z936,Z4544,Z936,Z936⟩,⟨Z1859,(R Z5542 u87 87),Z1859,Z1859⟩,⟨Z2646,Z6364,Z2646,Z2646⟩,⟨Z3392,Z7089,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R (R Z7144 u64 64) u94 94),(R u1 Z18 1)⟩,⟨Z997,Z4612,Z997,Z997⟩,⟨Z1885,(R Z5574 u87 87),Z1885,Z1885⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3683,(R Z7347 u16 16),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1223 u22 22),Z4998,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5744,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2856,(R Z6624 u31 31),Z2856,Z2856⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3866,(R Z7560 u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨Z1420,(R Z5360 u84 84),Z1420,Z1420⟩,⟨Z2294,Z5984,Z2294,Z2294⟩,⟨Z2993,(R Z6797 u94 94),Z2993,Z2993⟩⟩,⟨⟨Z616,(R Z4360 u22 22),(R Z7845 u64 64),Z616⟩,⟨Z1671,(R Z5466 u22 22),Z1671,Z1671⟩,⟨(R u49 Z2523 49),(R Z6204 u31 31),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3209 u94 94) u110 110),Z6940,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R Z7172 u64 64),(R u1 Z36 1)⟩,⟨(R Z1064 u22 22),Z4695,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u102 Z1981 102),Z5663,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2745,(R Z6464 u31 31),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z227 65),Z3738,(R (R Z7374 u16 16) u31 31),(R u65 Z227 65)⟩,⟨(R u90 Z1286 90),Z5022,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2205,Z5775,Z2205,Z2205⟩,⟨Z2878,(R Z6708 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4074,(R Z7661 u31 31),(R (R Z485 u14 14) u26 26)⟩,⟨Z1446,(R Z5380 u84 84),Z1446,Z1446⟩,⟨(R u109 Z2324 109),(R Z6028 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3052,(R Z6828 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4474,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1755,(R Z5492 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z6270 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3310,(R Z7003 u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R Z7304 u16 16),(R u65 Z68 65)⟩,⟨Z1134,(R Z4946 u84 84),Z1134,Z1134⟩,⟨(R Z2022 u47 47),Z5693,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u102 Z2779 102),Z6518,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u8 Z303 8),Z3794,(R Z7395 u16 16),(R u8 Z303 8)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5048,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2230 107),Z5807,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2908 49),Z6736,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4254 u22 22) u84 84),(R Z7706 u31 31),(R u43 Z521 43)⟩,⟨Z1507,(R Z5410 u84 84),Z1507,Z1507⟩,⟨Z2478,(R Z6070 u31 31),Z2478,Z2478⟩,⟨Z3099,(R Z6858 u31 31),Z3099,Z3099⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4517,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),(R Z5527 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R Z6316 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3327,Z7068,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R (R Z7324 u16 16) u31 31),(R u65 Z125 65)⟩,⟨Z1161,(R Z4967 u87 87),Z1161,Z1161⟩,⟨(R u8 Z2059 8),Z5715,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2819,(R (R Z6570 u31 31) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3829,Z7474,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1395,(R (R Z5328 u84 84) u87 87),Z1395,Z1395⟩,⟨(R u43 Z2247 43),Z5857,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2968 u26 26),(R Z6773 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z589,(R Z4325 u22 22),(R (R Z7790 u64 64) u94 94),Z589⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z5445 u22 22),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u113 Z2506 113),Z6122,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3151 109),(R Z6892 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z959,Z4566,Z959,Z959⟩,⟨Z1863,(R Z5547 u87 87),Z1863,Z1863⟩,⟨Z2651,Z6380,Z2651,Z2651⟩,⟨Z3412,Z7095,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7158,(R u65 Z22 65)⟩,⟨Z1001,Z4656,Z1001,Z1001⟩,⟨Z1889,(R Z5579 u87 87),Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z6438,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3707,(R Z7356 u16 16),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z5003,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5750,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),Z6664,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R Z7617 u64 64),(R u1 Z414 1)⟩,⟨Z1430,(R Z5366 u84 84),Z1430,Z1430⟩,⟨(R u45 Z2306 45),Z5990,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3007 43),(R Z6805 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R Z4385 u87 87),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R Z1675 u94 94),(R Z5470 u22 22),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2527 49),(R Z6238 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),(R Z6950 u94 94),(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R Z7183 u16 16),(R u1 Z40 1)⟩,⟨Z1077,Z4702,Z1077,Z1077⟩,⟨(R (R u102 Z1990 102) u110 110),Z5669,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R (R Z2760 u22 22) u38 38),Z6472,(R (R Z2760 u22 22) u38 38),(R (R Z2760 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3760,(R (R Z7382 u16 16) u64 64),Z244⟩,⟨Z1306,Z5026,Z1306,Z1306⟩,⟨(R u43 Z2214 43),Z5780,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2882,(R Z6715 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4084,Z7674,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1455 90),(R Z5386 u84 84),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6044,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3074 u64 64),(R Z6839 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z4487,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u102 Z1770 102),(R Z5497 u22 22),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2575,(R Z6280 u16 16),Z2575,Z2575⟩,⟨(R Z3314 u127 127),(R Z7021 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3591,(R Z7309 u16 16),Z87⟩,⟨(R Z1143 u94 94),(R Z4950 u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2041,Z5698,Z2041,Z2041⟩,⟨(R u63 Z2789 63),(R Z6536 u94 94),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u8 Z307 8),Z3810,Z7405,(R u8 Z307 8)⟩,⟨Z1360,Z5054,Z1360,Z1360⟩,⟨(R u107 Z2235 107),Z5812,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2928 113),Z6743,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R Z4267 u84 84),(R Z7731 u64 64),(R u43 (R u15 Z531 15) 43)⟩,⟨(R Z1516 u94 94),(R (R Z5419 u22 22) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R Z2483 u110 110),Z6080,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3103,Z6870,Z3103,Z3103⟩⟩,⟨⟨Z883,Z4526,Z883,Z883⟩,⟨Z1840,(R Z5532 u87 87),Z1840,Z1840⟩,⟨Z2626,Z6340,Z2626,Z2626⟩,⟨Z3339,Z7076,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R Z7332 u16 16),(R u65 Z130 65)⟩,⟨(R Z1172 u31 31),(R Z4972 u87 87),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u8 Z2069 8),Z5721,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6586 u94 94),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z356 8),Z3842,(R Z7503 u94 94),(R u8 Z356 8)⟩,⟨Z1401,(R (R Z5333 u84 84) u87 87),Z1401,Z1401⟩,⟨(R u43 Z2251 43),Z5864,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2973,(R Z6777 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z596,(R Z4330 u22 22),(R Z7803 u31 31),Z596⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R Z5450 u22 22),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6136 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3167,(R Z6900 u64 64),Z3167,Z3167⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4576,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1870,(R Z5553 u87 87),Z1870,Z1870⟩,⟨Z2662,Z6396,Z2662,Z2662⟩,⟨Z3418,Z7111,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R Z7162 u64 64),(R u65 Z26 65)⟩,⟨Z1005,Z4676,Z1005,Z1005⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5653,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2714 113),(R Z6448 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3715,(R (R Z7361 u16 16) u64 64),(R u1 Z199 1)⟩,⟨Z1254,Z5008,Z1254,Z1254⟩,⟨Z2176,Z5757,Z2176,Z2176⟩,⟨Z2870,Z6676,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7645,(R u65 Z446 65)⟩,⟨(R Z1434 u26 26),(R Z5370 u84 84),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2310 45),(R Z6000 u31 31),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z6817 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4400 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5476 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6246 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3302,Z6977,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R Z7286 u64 64),(R u1 Z44 1)⟩,⟨(R Z1094 u87 87),Z4722,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R u102 Z1995 102) u110 110),Z5676,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u102 Z2770 102),Z6484,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z3764,(R Z7386 u16 16),(R u102 (R u78 Z282 78) 102)⟩,⟨(R u90 Z1341 90),Z5038,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2222 43),Z5797,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2886,(R Z6722 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z498 78),Z4100,Z7678,(R u78 Z498 78)⟩,⟨Z1471,(R Z5399 u84 84),Z1471,Z1471⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6054,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3083,Z6843,Z3083,Z3083⟩⟩,⟨⟨(R u78 Z816 78),Z4496,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1781,(R Z5503 u22 22),Z1781,Z1781⟩,⟨(R u49 Z2587 49),(R (R Z6290 u16 16) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3318,(R Z7053 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3601,(R Z7313 u16 16),(R u1 Z100 1)⟩,⟨(R Z1147 u94 94),(R Z4956 u22 22),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2047,Z5703,Z2047,Z2047⟩,⟨Z2797,Z6552,Z2797,Z2797⟩⟩,⟨⟨(R u15 Z314 15),Z3816,(R Z7422 u64 64),(R u15 Z314 15)⟩,⟨(R Z1383 u31 31),(R (R Z5317 u22 22) u84 84),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2239 107),Z5841,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,(R Z6764 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z554 107),(R Z4304 u84 84),(R Z7743 u31 31),(R u107 Z554 107)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5424 u22 22) u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u49 Z2490 49),Z6096,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3115 45),Z6875,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4536,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1851,(R Z5537 u87 87),Z1851,Z1851⟩,⟨Z2640,Z6354,Z2640,Z2640⟩,⟨Z3375,(R Z7081 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3641,(R Z7336 u16 16),(R u8 Z154 8)⟩,⟨(R u8 Z1207 8),(R Z4976 u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2080,Z5733,Z2080,Z2080⟩,⟨Z2841,(R (R Z6597 u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z363 8),Z3848,(R Z7522 u94 94),(R u8 Z363 8)⟩,⟨Z1408,(R (R Z5338 u84 84) u87 87),Z1408,Z1408⟩,⟨(R u107 Z2271 107),Z5960,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2982 90),(R Z6784 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z605,(R Z4348 u22 22),(R (R Z7817 u31 31) u64 64),Z605⟩,⟨Z1657,(R Z5455 u22 22),Z1657,Z1657⟩,⟨(R u113 Z2514 113),Z6152,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3179 u64 64),(R Z6922 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),Z4596,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1877,(R Z5557 u87 87),Z1877,Z1877⟩,⟨Z2671,Z6406,Z2671,Z2671⟩,⟨Z3437,Z7115,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R Z7139 u94 94),(R u1 Z8 1)⟩,⟨Z994,Z4604,Z994,Z994⟩,⟨Z1882,(R Z5570 u87 87),Z1882,Z1882⟩,⟨(R Z2679 u84 84),(R Z6420 u31 31),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z165,Z3660,(R Z7341 u16 16),Z165⟩,⟨Z1219,Z4995,Z1219,Z1219⟩,⟨(R u102 Z2089 102),Z5740,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2850,(R Z6612 u31 31),Z2850,Z2850⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3861,(R (R Z7545 u31 31) u64 64),(R (R u8 Z374 8) u16 16)⟩,⟨Z1413,(R Z5357 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2276 107),Z5978,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2988 90),Z6791,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z612,(R Z4357 u22 22),Z7837,Z612⟩,⟨Z1668,(R Z5461 u22 22),Z1668,Z1668⟩,⟨(R u113 Z2519 113),(R Z6168 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3205 u110 110),(R (R Z6931 u16 16) u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R Z7169 u64 64),(R u65 Z32 65)⟩,⟨Z1042,Z4688,Z1042,Z1042⟩,⟨(R u102 Z1975 102),Z5659,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2726 113),(R Z6458 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R (R Z7371 u16 16) u31 31),(R u65 Z221 65)⟩,⟨(R u90 Z1281 90),Z5017,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2202 u110 110),Z5770,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2875,Z6696,Z2875,Z2875⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4060 u84 84),(R Z7654 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),(R Z5377 u84 84),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2321 109),Z6016,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3041 107),Z6823,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4408 u87 87),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1746,(R Z5489 u22 22),Z1746,Z1746⟩,⟨(R u113 Z2552 113),(R (R Z6260 u16 16) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3307,(R Z6993 u31 31),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R Z7301 u16 16),(R u65 Z65 65)⟩,⟨Z1128,(R Z4941 u84 84),Z1128,Z1128⟩,⟨(R Z2018 u47 47),Z5689,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u102 Z2776 102),(R Z6502 u31 31),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3773,(R (R Z7391 u16 16) u64 64),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u90 Z1349 90),Z5044,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2227 107),Z5803,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2892,(R Z6732 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4113,(R Z7686 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1492 u31 31),(R Z5406 u84 84),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6064,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3095,(R Z6850 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4508,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5523 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),Z6304,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3324,(R Z7062 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R Z7318 u16 16),(R u65 Z116 65)⟩,⟨Z1155,(R Z4962 u22 22),Z1155,Z1155⟩,⟨(R u8 Z2056 8),Z5712,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u63 Z2807 63),Z6562,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3825,(R (R Z7460 u64 64) u94 94),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1391,(R (R Z5323 u22 22) u84 84),Z1391,Z1391⟩,⟨(R u43 Z2244 43),Z5850,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2958,(R Z6769 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R Z586 u16 16),(R Z4321 u22 22),(R (R (R Z7775 u31 31) u64 64) u94 94),(R Z586 u16 16)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5429 u22 22) u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2496 49),Z6116,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3139 109),(R Z6885 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z941,Z4548,Z941,Z941⟩,⟨Z1860,(R Z5544 u87 87),Z1860,Z1860⟩,⟨Z2647,(R Z6366 u94 94),Z2647,Z2647⟩,⟨Z3394,Z7090,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R Z7146 u31 31),(R u65 Z19 65)⟩,⟨Z998,Z4614,Z998,Z998⟩,⟨Z1886,(R Z5575 u87 87),Z1886,Z1886⟩,⟨(R u49 Z2686 49),Z6430,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3684,(R Z7348 u16 16),(R Z189 u72 72)⟩,⟨Z1242,Z4999,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5745,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2859,(R (R Z6626 u31 31) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3868,(R (R Z7604 u64 64) u94 94),(R (R u8 Z379 8) u16 16)⟩,⟨Z1421,(R Z5361 u84 84),Z1421,Z1421⟩,⟨(R u45 Z2299 45),Z5986,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,Z6800,Z2999,Z2999⟩⟩,⟨⟨Z617,(R Z4362 u22 22),(R Z7847 u64 64),Z617⟩,⟨(R Z1672 u94 94),(R Z5467 u22 22),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2524 49),Z6220,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z6945 u64 64),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R Z7174 u16 16),(R u1 Z37 1)⟩,⟨(R Z1065 u22 22),Z4696,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u102 Z1982 102),Z5665,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2756 u22 22),Z6466,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R (R Z7375 u16 16) u31 31),(R u65 Z232 65)⟩,⟨(R u90 Z1287 90),Z5023,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2206 u110 110),Z5776,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2879,(R Z6710 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z486 78),Z4076,(R (R Z7666 u31 31) u64 64),(R u78 Z486 78)⟩,⟨Z1449,(R Z5383 u84 84),Z1449,Z1449⟩,⟨(R u109 Z2325 109),Z6032,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3061,Z6829,Z3061,Z3061⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4476,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R Z1756 u38 38),(R Z5494 u22 22),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2556 113),(R Z6272 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3311 u127 127),(R (R Z7008 u64 64) u94 94),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3583,(R (R Z7306 u16 16) u64 64),(R u65 Z69 65)⟩,⟨Z1137,(R Z4947 u84 84),Z1137,Z1137⟩,⟨Z2029,Z5694,Z2029,Z2029⟩,⟨(R u102 Z2780 102),Z6524,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u8 Z304 8),Z3795,(R (R Z7396 u16 16) u64 64),(R u8 Z304 8)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5049,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2232 107),Z5808,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2911 49),Z6738,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4256 u22 22) u84 84),(R (R Z7711 u31 31) u64 64),(R u43 Z522 43)⟩,⟨(R Z1513 u94 94),(R Z5412 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2480,(R Z6072 u31 31),Z2480,Z2480⟩,⟨Z3100,(R (R Z6862 u31 31) u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4519,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),(R Z5528 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z6320 u31 31),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3328,Z7070,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R Z7326 u16 16),(R u65 Z126 65)⟩,⟨Z1164,(R Z4968 u87 87),Z1164,Z1164⟩,⟨Z2066,Z5718,Z2066,Z2066⟩,⟨(R Z2834 u127 127),(R (R Z6572 u31 31) u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3830,Z7480,(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1397,(R (R Z5329 u84 84) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2248 43),Z5858,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2970 u26 26),(R Z6774 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4326 u22 22),(R (R Z7793 u64 64) u94 94),(R Z590 u16 16)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z5447 u22 22),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u113 Z2507 113),Z6124,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3153 u127 127),(R Z6893 u31 31),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z960,Z4568,Z960,Z960⟩,⟨Z1866,(R Z5548 u87 87),Z1866,Z1866⟩,⟨Z2652,Z6384,Z2652,Z2652⟩,⟨Z3413,Z7101,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z7159,(R u65 Z23 65)⟩,⟨Z1002,Z4660,Z1002,Z1002⟩,⟨Z1890,(R Z5581 u87 87),Z1890,Z1890⟩,⟨(R u49 Z2700 49),Z6440,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3708,(R Z7357 u16 16),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5005,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2155,Z5754,Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R Z6670 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z3878,(R Z7626 u64 64),(R u1 Z420 1)⟩,⟨Z1431,(R Z5367 u84 84),Z1431,Z1431⟩,⟨(R u45 Z2307 45),Z5992,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3009 43),Z6806,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R Z4386 u87 87),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R Z1677 u94 94),(R Z5471 u22 22),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2528 49),(R Z6240 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),Z6972,(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,Z7232,(R u1 Z41 1)⟩,⟨(R Z1089 u87 87),Z4704,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R (R u102 Z1991 102) u110 110),Z5670,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2762,Z6476,Z2762,Z2762⟩⟩,⟨⟨Z247,Z3761,(R Z7383 u16 16),Z247⟩,⟨(R u90 Z1335 90),Z5027,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2216 43),Z5783,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2883,Z6716,Z2883,Z2883⟩⟩,⟨⟨(R u78 Z492 78),Z4088,Z7675,(R u78 Z492 78)⟩,⟨Z1458,(R Z5387 u84 84),Z1458,Z1458⟩,⟨(R u45 Z2330 45),Z6048,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3075 u64 64),(R Z6840 u31 31),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z4488,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1772,(R Z5499 u22 22),Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R Z6284 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3315 u127 127),Z7024,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R Z7310 u16 16),Z88⟩,⟨Z1144,(R (R Z4952 u22 22) u87 87),Z1144,Z1144⟩,⟨Z2043,Z5699,Z2043,Z2043⟩,⟨(R u63 Z2792 63),(R Z6540 u31 31),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3811,Z7406,(R u15 (R u8 Z308 8) 15)⟩,⟨Z1362,(R (R (R Z5313 u22 22) u84 84) u87 87),Z1362,Z1362⟩,⟨(R u107 Z2236 107),Z5814,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2930 113),(R Z6747 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4277 u84 84),(R Z7736 u94 94),(R u107 Z542 107)⟩,⟨(R Z1517 u94 94),(R (R Z5420 u22 22) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2484 u110 110),Z6084,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3104,Z6871,Z3104,Z3104⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4528,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1847,(R Z5533 u87 87),Z1847,Z1847⟩,⟨Z2628,(R Z6348 u64 64),Z2628,Z2628⟩,⟨Z3341,Z7077,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z139,Z3635,(R Z7333 u16 16),Z139⟩,⟨(R Z1173 u31 31),(R Z4973 u87 87),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u102 Z2076 102),Z5722,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6588 u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z357 8),Z3843,(R Z7504 u31 31),(R u8 Z357 8)⟩,⟨Z1403,(R (R Z5334 u84 84) u87 87),Z1403,Z1403⟩,⟨(R u43 Z2252 43),Z5866,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2975,(R (R Z6778 u16 16) u64 64),Z2975,Z2975⟩⟩,⟨⟨Z599,(R Z4332 u22 22),(R (R Z7811 u31 31) u64 64),Z599⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z5451 u22 22),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6140 u31 31),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3176,(R Z6917 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4580,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1873,(R Z5554 u87 87),Z1873,Z1873⟩,⟨Z2665,(R Z6400 u64 64),Z2665,Z2665⟩,⟨Z3432,Z7112,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,Z7163,(R u65 Z27 65)⟩,⟨Z1006,Z4680,Z1006,Z1006⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5654,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2718 113),Z6450,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R (R (R Z7362 u16 16) u31 31) u94 94),(R u1 Z200 1)⟩,⟨(R Z1275 u26 26),Z5009,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2177,Z5758,Z2177,Z2177⟩,⟨Z2871,Z6680,Z2871,Z2871⟩⟩,⟨⟨Z455,Z3883,Z7646,Z455⟩,⟨(R Z1435 u26 26),(R Z5371 u84 84),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2311 45),Z6005,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6818,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4401 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5477 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6248 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3303,Z6978,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R Z7293 u16 16),(R u1 Z45 1)⟩,⟨Z1122,Z4724,Z1122,Z1122⟩,⟨Z1996,Z5677,Z1996,Z1996⟩,⟨Z2771,(R Z6490 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u102 Z283 102),Z3765,(R (R Z7387 u16 16) u64 64),(R u102 Z283 102)⟩,⟨(R u90 Z1342 90),Z5039,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2223 43),Z5798,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2887,(R Z6723 u31 31),Z2887,Z2887⟩⟩,⟨⟨(R u90 Z499 90),Z4104,Z7679,(R u90 Z499 90)⟩,⟨Z1474,(R Z5401 u84 84),Z1474,Z1474⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6056,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3085,Z6844,Z3085,Z3085⟩⟩,⟨⟨(R u78 Z819 78),Z4498,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1784,(R Z5504 u22 22),Z1784,Z1784⟩,⟨(R u49 Z2588 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3319,(R Z7056 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3602,(R Z7314 u16 16),(R u1 Z101 1)⟩,⟨Z1149,(R Z4957 u22 22),Z1149,Z1149⟩,⟨Z2048,Z5705,Z2048,Z2048⟩,⟨(R u63 Z2801 63),Z6554,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3817,Z7428,(R u15 Z315 15)⟩,⟨Z1384,(R (R Z5318 u22 22) u84 84),Z1384,Z1384⟩,⟨(R u107 Z2240 107),Z5843,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R Z6765 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z558 107),(R Z4305 u84 84),(R (R Z7747 u31 31) u64 64),(R u107 Z558 107)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z5425 u22 22) u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2491 49),(R Z6098 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z6877 u64 64),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u90 Z926 90),Z4537,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1853,(R Z5538 u87 87),Z1853,Z1853⟩,⟨Z2641,Z6356,Z2641,Z2641⟩,⟨Z3376,Z7083,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3651,(R Z7337 u16 16),(R u8 Z158 8)⟩,⟨(R u8 Z1209 8),(R Z4977 u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2081,Z5734,Z2081,Z2081⟩,⟨Z2843,(R (R Z6598 u64 64) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z365 8),Z3854,Z7525,(R u8 Z365 8)⟩,⟨Z1409,(R Z5352 u84 84),Z1409,Z1409⟩,⟨(R u107 Z2272 107),(R Z5968 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2983,Z6787,Z2983,Z2983⟩⟩,⟨⟨Z606,(R Z4350 u22 22),(R Z7826 u64 64),Z606⟩,⟨Z1658,(R Z5457 u22 22),Z1658,Z1658⟩,⟨(R u113 Z2515 113),Z6156,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3181 u64 64),(R (R Z6924 u16 16) u31 31),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z990,Z4597,Z990,Z990⟩,⟨Z1878,(R Z5566 u87 87),Z1878,Z1878⟩,⟨Z2675,Z6410,Z2675,Z2675⟩,⟨Z3439,(R Z7117 u64 64),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R Z7140 u94 94),(R u1 Z9 1)⟩,⟨Z995,Z4608,Z995,Z995⟩,⟨Z1883,(R Z5572 u87 87),Z1883,Z1883⟩,⟨(R Z2680 u84 84),Z6422,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z176,Z3665,(R (R Z7342 u16 16) u64 64),Z176⟩,⟨(R u8 Z1220 8),Z4996,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2092,Z5741,Z2092,Z2092⟩,⟨Z2852,(R Z6616 u31 31),Z2852,Z2852⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3862,Z7552,(R (R u8 Z375 8) u16 16)⟩,⟨Z1418,(R Z5358 u84 84),Z1418,Z1418⟩,⟨(R u107 Z2277 107),Z5980,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2990 90),(R Z6792 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z614,(R Z4358 u22 22),(R Z7839 u64 64),Z614⟩,⟨Z1669,(R Z5462 u22 22),Z1669,Z1669⟩,⟨(R u113 Z2521 113),Z6182,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3207 u94 94) u110 110),Z6936,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,Z7170,(R u65 Z34 65)⟩,⟨Z1056,Z4693,Z1056,Z1056⟩,⟨(R u102 Z1976 102),Z5660,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2731,(R Z6460 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z225 65),Z3735,(R (R Z7372 u16 16) u31 31),(R u65 Z225 65)⟩,⟨(R u90 Z1283 90),Z5018,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2203 u110 110),Z5771,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2876,(R Z6698 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R Z483 u26 26),(R Z4064 u22 22),(R Z7655 u94 94),(R Z483 u26 26)⟩,⟨(R u90 Z1443 90),(R Z5378 u84 84),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2322 109),Z6020,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3045 107),Z6824,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4412 u87 87),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1751,(R Z5490 u22 22),Z1751,Z1751⟩,⟨(R u113 Z2553 113),(R (R Z6262 u16 16) u31 31),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3308,Z6995,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R Z7302 u16 16),(R u65 Z66 65)⟩,⟨Z1131,(R Z4942 u84 84),Z1131,Z1131⟩,⟨(R Z2020 u47 47),Z5690,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u102 Z2777 102),(R Z6504 u31 31),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z300,Z3774,(R Z7392 u16 16),Z300⟩,⟨(R u90 Z1353 90),Z5045,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2228 107),Z5804,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2893,Z6733,Z2893,Z2893⟩⟩,⟨⟨Z512,Z4115,(R Z7687 u64 64),Z512⟩,⟨Z1503,(R Z5408 u84 84),Z1503,Z1503⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6066 u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3096,(R (R Z6855 u64 64) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4514,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5525 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),Z6308,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3325,(R Z7065 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R (R Z7319 u16 16) u64 64),(R u65 Z117 65)⟩,⟨Z1158,(R Z4963 u22 22),Z1158,Z1158⟩,⟨Z2057,Z5713,Z2057,Z2057⟩,⟨Z2810,(R Z6566 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3826,(R Z7462 u31 31),(R (R Z348 u72 72) u79 79)⟩,⟨Z1393,(R (R Z5324 u22 22) u84 84),Z1393,Z1393⟩,⟨(R u43 Z2245 43),Z5853,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2960,(R (R Z6770 u16 16) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R Z587 u16 16),(R Z4322 u22 22),(R (R Z7781 u64 64) u94 94),(R Z587 u16 16)⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z5443 u22 22),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u49 Z2499 49),Z6118,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3141 109),Z6889,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z957,Z4556,Z957,Z957⟩,⟨Z1861,(R Z5545 u87 87),Z1861,Z1861⟩,⟨Z2648,(R Z6368 u94 94),Z2648,Z2648⟩,⟨Z3395,Z7091,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z7149 u31 31),(R u65 Z20 65)⟩,⟨Z999,Z4616,Z999,Z999⟩,⟨Z1887,(R Z5577 u87 87),Z1887,Z1887⟩,⟨(R u49 Z2687 49),Z6432,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3686,(R (R Z7352 u16 16) u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),Z5000,(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5747,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2861 u64 64),(R (R Z6628 u31 31) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z406,Z3873,(R Z7606 u31 31),Z406⟩,⟨Z1422,(R Z5363 u84 84),Z1422,Z1422⟩,⟨(R u45 Z2300 45),Z5988,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3002 43),Z6801,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z618,(R Z4377 u87 87),(R Z7848 u64 64),Z618⟩,⟨(R Z1673 u94 94),(R Z5468 u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2525 49),(R Z6232 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),Z6947,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R Z7176 u16 16),(R u1 Z38 1)⟩,⟨(R Z1067 u22 22),Z4698,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u102 Z1985 102),Z5666,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R (R Z2757 u22 22) u38 38),Z6468,(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3758,(R (R (R Z7376 u16 16) u31 31) u64 64),(R u65 Z237 65)⟩,⟨Z1292,Z5024,Z1292,Z1292⟩,⟨(R u43 Z2212 43),Z5777,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2880,(R Z6712 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u90 Z488 90),Z4078,Z7667,(R u90 Z488 90)⟩,⟨(R u90 Z1451 90),(R Z5384 u84 84),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2326 109),Z6036,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,Z6833,Z3067,Z3067⟩⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z4480,(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨(R u102 Z1768 102),(R Z5495 u22 22),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2557 113),(R Z6274 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3312 u127 127),(R Z7010 u31 31),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R Z7307 u16 16),(R u65 Z70 65)⟩,⟨Z1140,(R Z4948 u84 84),Z1140,Z1140⟩,⟨Z2032,Z5695,Z2032,Z2032⟩,⟨Z2782,(R Z6532 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3799,(R (R Z7397 u16 16) u64 64),(R u15 (R u8 Z305 8) 15)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5051,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2233 107),Z5809,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2921 113),(R Z6740 u31 31),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R Z4265 u84 84),(R Z7717 u64 64),(R u43 (R u15 Z525 15) 43)⟩,⟨(R Z1514 u94 94),(R Z5413 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2481,Z6076,Z2481,Z2481⟩,⟨Z3101,Z6863,Z3101,Z3101⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4520,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R Z5529 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z6332,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3331,Z7072,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R Z7327 u16 16),(R u65 Z127 65)⟩,⟨Z1167,(R Z4969 u87 87),Z1167,Z1167⟩,⟨(R u8 Z2067 8),Z5719,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6580 u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3831,(R Z7482 u64 64),(R (R Z352 u79 79) u87 87)⟩,⟨Z1398,(R (R Z5330 u84 84) u87 87),Z1398,Z1398⟩,⟨(R u43 Z2249 43),Z5860,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2971 u26 26),(R Z6775 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4327 u22 22),(R (R Z7795 u64 64) u94 94),(R Z591 u16 16)⟩,⟨Z1625,(R Z5448 u22 22),Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z6128,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,Z6895,Z3158,Z3158⟩⟩,⟨⟨Z962,Z4572,Z962,Z962⟩,⟨Z1867,(R Z5549 u87 87),Z1867,Z1867⟩,⟨Z2659,Z6388,Z2659,Z2659⟩,⟨Z3415,Z7108,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7160,(R u65 Z24 65)⟩,⟨Z1003,Z4664,Z1003,Z1003⟩,⟨(R Z1913 u38 38),(R Z5582 u87 87),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u113 Z2708 113),Z6442,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z3710,(R Z7358 u16 16),Z194⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z5006,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2174,Z5755,Z2174,Z2174⟩,⟨Z2867,(R Z6672 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R Z7643 u94 94),(R u65 Z434 65)⟩,⟨Z1432,(R Z5368 u84 84),Z1432,Z1432⟩,⟨(R u45 Z2308 45),(R Z5994 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z6808,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4388 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5474 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6242 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u63 (R (R Z3237 u31 31) u47 47) 63),(R Z6973 u94 94),(R u63 (R (R Z3237 u31 31) u47 47) 63),(R u63 (R (R Z3237 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R (R Z7264 u64 64) u94 94),(R u1 Z42 1)⟩,⟨(R Z1090 u87 87),Z4712,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R u102 Z1993 102) u110 110),Z5673,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u102 Z2763 102),Z6478,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z3762,(R Z7384 u16 16),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u90 Z1336 90),Z5036,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2217 43),Z5784,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2884,Z6719,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z496 78),Z4096,Z7676,(R u78 Z496 78)⟩,⟨(R Z1464 u84 84),(R Z5388 u84 84),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u45 Z2332 45),Z6050,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3077 u64 64),Z6841,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z4490,(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u102 Z1774 102),(R Z5500 u22 22),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2578 49),(R Z6288 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3316,(R Z7026 u64 64),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R (R Z7311 u16 16) u94 94),(R u1 Z89 1)⟩,⟨(R Z1145 u94 94),(R Z4954 u22 22),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2044,Z5700,Z2044,Z2044⟩,⟨(R u63 Z2795 63),Z6548,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3813,Z7408,(R u15 (R u8 Z309 8) 15)⟩,⟨Z1368,(R (R Z5315 u22 22) u84 84),Z1368,Z1368⟩,⟨(R u107 Z2237 107),Z5839,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2934 113),Z6754,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4288 u84 84),(R (R Z7740 u64 64) u94 94),(R u107 Z547 107)⟩,⟨Z1523,(R (R Z5421 u22 22) u87 87),Z1523,Z1523⟩,⟨(R Z2485 u110 110),Z6088,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3105,Z6872,Z3105,Z3105⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4532,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1849,(R Z5535 u87 87),Z1849,Z1849⟩,⟨Z2633,Z6350,Z2633,Z2633⟩,⟨Z3357,Z7078,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R (R Z7334 u16 16) u94 94),Z141⟩,⟨Z1201,(R Z4974 u87 87),Z1201,Z1201⟩,⟨(R u102 Z2077 102),Z5723,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6590 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z359 8),Z3845,Z7506,(R u8 Z359 8)⟩,⟨Z1404,(R (R Z5335 u84 84) u87 87),Z1404,Z1404⟩,⟨(R u107 Z2269 107),Z5869,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2976 90),Z6779,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z602,(R Z4336 u22 22),(R (R Z7814 u31 31) u64 64),Z602⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z5452 u22 22),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2512 113),Z6146,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3177,(R Z6918 u16 16),Z3177,Z3177⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4582,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1875,(R Z5555 u87 87),Z1875,Z1875⟩,⟨Z2666,Z6402,Z2666,Z2666⟩,⟨Z3433,Z7113,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,Z7164,(R u65 Z28 65)⟩,⟨Z1007,Z4682,Z1007,Z1007⟩,⟨(R u109 Z1930 109),Z5656,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z6452,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3719,(R (R Z7364 u16 16) u94 94),(R u1 Z201 1)⟩,⟨(R Z1276 u26 26),Z5010,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2178,Z5759,Z2178,Z2178⟩,⟨Z2872,(R Z6688 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z459,Z3884,Z7648,Z459⟩,⟨(R Z1437 u26 26),(R Z5373 u84 84),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6006,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u107 Z3028 107),Z6819,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4402 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5478 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6252 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3304,Z6979,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,(R Z7295 u16 16),(R u65 Z62 65)⟩,⟨Z1124,(R (R Z4937 u22 22) u84 84),Z1124,Z1124⟩,⟨Z2006,Z5678,Z2006,Z2006⟩,⟨(R u102 Z2772 102),(R Z6492 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u78 Z290 78),Z3767,(R Z7388 u16 16),(R u78 Z290 78)⟩,⟨(R u90 Z1343 90),Z5040,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2224 43),Z5799,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2888,Z6725,Z2888,Z2888⟩⟩,⟨⟨(R u90 Z501 90),Z4106,(R Z7681 u64 64),(R u90 Z501 90)⟩,⟨Z1475,(R Z5403 u84 84),Z1475,Z1475⟩,⟨Z2435,Z6058,Z2435,Z2435⟩,⟨Z3087,Z6845,Z3087,Z3087⟩⟩,⟨⟨Z822,Z4500,Z822,Z822⟩,⟨(R u43 Z1789 43),(R Z5506 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2590 49),Z6296,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3320,(R Z7058 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3603,(R Z7315 u16 16),(R u1 Z102 1)⟩,⟨Z1151,(R Z4959 u22 22),Z1151,Z1151⟩,⟨Z2049,Z5708,Z2049,Z2049⟩,⟨(R u63 Z2802 63),Z6556,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3818,(R Z7443 u64 64),(R u15 Z317 15)⟩,⟨(R Z1385 u31 31),(R (R Z5320 u22 22) u84 84),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2241 107),Z5844,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2947,(R Z6766 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R Z559 u79 79),(R Z4307 u84 84),Z7754,(R Z559 u79 79)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5426 u22 22) u87 87),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2492 49),(R Z6100 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z6880 u64 64),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u90 Z927 90),Z4539,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1856,(R Z5539 u87 87),Z1856,Z1856⟩,⟨Z2642,Z6360,Z2642,Z2642⟩,⟨Z3378,Z7085,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3652,(R Z7338 u16 16),(R u8 Z159 8)⟩,⟨Z1210,Z4991,Z1210,Z1210⟩,⟨Z2083,Z5735,Z2083,Z2083⟩,⟨Z2844,(R (R Z6600 u64 64) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z366 8),Z3858,Z7526,(R u8 Z366 8)⟩,⟨Z1410,(R Z5353 u84 84),Z1410,Z1410⟩,⟨(R u107 Z2273 107),Z5972,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2984,Z6788,Z2984,Z2984⟩⟩,⟨⟨Z608,(R Z4351 u22 22),Z7833,Z608⟩,⟨Z1659,(R Z5458 u22 22),Z1659,Z1659⟩,⟨(R u113 Z2516 113),Z6160,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3182 u64 64),(R Z6926 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z991,Z4598,Z991,Z991⟩,⟨Z1879,(R Z5567 u87 87),Z1879,Z1879⟩,⟨(R Z2676 u84 84),Z6412,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3460,(R Z7129 u31 31),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R Z7142 u94 94),(R u1 Z12 1)⟩,⟨Z996,Z4610,Z996,Z996⟩,⟨Z1884,(R Z5573 u87 87),Z1884,Z1884⟩,⟨Z2681,Z6426,Z2681,Z2681⟩⟩,⟨⟨Z182,Z3680,(R (R Z7345 u16 16) u31 31),Z182⟩,⟨(R u8 Z1221 8),Z4997,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2100 u72 72),Z5743,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2853,(R Z6620 u31 31),Z2853,Z2853⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3863,Z7558,(R (R u8 Z377 8) u16 16)⟩,⟨Z1419,(R Z5359 u84 84),Z1419,Z1419⟩,⟨(R u107 Z2278 107),Z5982,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2991 90),Z6796,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z615,(R Z4359 u22 22),Z7843,Z615⟩,⟨Z1670,(R Z5464 u22 22),Z1670,Z1670⟩,⟨Z2522,Z6188,Z2522,Z2522⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z6937 u94 94),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R Z7171 u64 64),Z35⟩,⟨(R Z1063 u22 22),Z4694,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u102 Z1979 102),Z5661,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2734,(R Z6462 u31 31),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z3737,(R (R Z7373 u16 16) u31 31),(R u65 Z226 65)⟩,⟨(R u90 Z1284 90),Z5019,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2204 u110 110),Z5772,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2877,(R Z6700 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4068 u87 87),(R (R Z7659 u64 64) u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1445,(R Z5379 u84 84),Z1445,Z1445⟩,⟨(R u109 Z2323 109),(R Z6026 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3047 u127 127),Z6825,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4416 u87 87),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R Z1754 u38 38),(R Z5491 u22 22),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2554 113),(R (R Z6264 u16 16) u31 31),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3309,Z6996,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,(R Z7303 u16 16),(R u65 Z67 65)⟩,⟨Z1133,(R Z4943 u84 84),Z1133,Z1133⟩,⟨(R Z2021 u47 47),Z5691,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2778,Z6516,Z2778,Z2778⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3793,(R (R Z7394 u16 16) u64 64),(R u15 (R u8 Z302 8) 15)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5047,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2229 107),Z5805,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),Z6734,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4116,(R (R Z7704 u64 64) u94 94),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1506,(R Z5409 u84 84),Z1506,Z1506⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6068 u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3098,(R Z6857 u31 31),Z3098,Z3098⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4516,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),(R Z5526 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z6312,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3326,(R (R Z7067 u16 16) u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R Z7320 u16 16),(R u65 Z118 65)⟩,⟨Z1160,(R Z4964 u22 22),Z1160,Z1160⟩,⟨(R u8 Z2058 8),Z5714,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2816,(R Z6568 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3828,(R (R Z7467 u31 31) u64 64),(R (R Z349 u72 72) u87 87)⟩,⟨Z1394,(R (R Z5325 u22 22) u84 84),Z1394,Z1394⟩,⟨(R u43 Z2246 43),Z5854,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2963,(R (R Z6771 u16 16) u31 31),Z2963,Z2963⟩⟩,⟨⟨(R Z588 u16 16),(R Z4324 u22 22),(R (R Z7786 u64 64) u94 94),(R Z588 u16 16)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z5444 u22 22),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u49 Z2505 49),Z6120,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3150 109),Z6891,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z958,Z4564,Z958,Z958⟩,⟨Z1862,(R Z5546 u87 87),Z1862,Z1862⟩,⟨Z2650,(R Z6372 u31 31),Z2650,Z2650⟩,⟨Z3399,Z7093,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R (R Z7151 u31 31) u64 64),(R u65 Z21 65)⟩,⟨Z1000,Z4652,Z1000,Z1000⟩,⟨Z1888,(R Z5578 u87 87),Z1888,Z1888⟩,⟨(R u49 Z2688 49),Z6434,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3688,(R (R Z7354 u16 16) u31 31),(R Z191 u84 84)⟩,⟨(R (R Z1249 u84 84) u87 87),Z5002,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5748,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),Z6640,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u1 Z411 1),Z3874,(R (R Z7611 u31 31) u64 64),(R u1 Z411 1)⟩,⟨Z1423,(R Z5364 u84 84),Z1423,Z1423⟩,⟨(R u45 Z2301 45),Z5989,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6803,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R Z4380 u87 87),(R Z7850 u64 64),(R u45 (R u15 Z631 15) 45)⟩,⟨(R Z1674 u94 94),(R Z5469 u22 22),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2526 49),(R Z6236 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),Z6949,(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R (R Z7180 u16 16) u31 31),(R u1 Z39 1)⟩,⟨Z1076,Z4700,Z1076,Z1076⟩,⟨(R u102 Z1988 102),Z5668,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R (R Z2759 u22 22) u38 38),Z6470,(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R Z7377 u16 16),(R u65 Z239 65)⟩,⟨Z1293,Z5025,Z1293,Z1293⟩,⟨(R u43 Z2213 43),Z5779,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2881,Z6713,Z2881,Z2881⟩⟩,⟨⟨Z489,Z4080,Z7673,Z489⟩,⟨(R u90 Z1452 90),(R Z5385 u84 84),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2327 109),(R Z6040 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3073 u64 64),(R Z6838 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z4485,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u102 Z1769 102),(R Z5496 u22 22),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2558 113),(R Z6276 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3313 u127 127),(R (R Z7015 u31 31) u64 64),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R Z7308 u16 16),(R u65 Z71 65)⟩,⟨(R Z1142 u94 94),(R Z4949 u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2035,Z5696,Z2035,Z2035⟩,⟨Z2787,(R Z6534 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z306 8),Z3800,Z7401,(R u8 Z306 8)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5052,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2234 107),Z5811,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2924 113),Z6742,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R Z4266 u84 84),(R Z7726 u64 64),(R u43 (R u15 Z530 15) 43)⟩,⟨(R Z1515 u94 94),(R Z5415 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2482 u110 110),Z6078,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3102,Z6869,Z3102,Z3102⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4525,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R Z5530 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6336,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3337,(R Z7073 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R (R Z7331 u16 16) u64 64),(R u65 Z128 65)⟩,⟨(R Z1169 u31 31),(R Z4970 u87 87),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u8 Z2068 8),Z5720,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2836 u87 87),(R Z6584 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u8 Z354 8),Z3832,(R Z7500 u64 64),(R u8 Z354 8)⟩,⟨Z1399,(R (R Z5331 u84 84) u87 87),Z1399,Z1399⟩,⟨(R u43 Z2250 43),Z5863,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2972 u26 26),(R Z6776 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z593,(R Z4328 u22 22),(R (R Z7796 u64 64) u94 94),Z593⟩,⟨Z1636,(R Z5449 u22 22),Z1636,Z1636⟩,⟨(R u113 Z2509 113),Z6132,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3165,Z6898,Z3165,Z3165⟩⟩,⟨⟨Z982,Z4574,Z982,Z982⟩,⟨Z1869,(R Z5552 u87 87),Z1869,Z1869⟩,⟨Z2660,Z6392,Z2660,Z2660⟩,⟨Z3417,(R Z7110 u31 31),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7161,(R u65 Z25 65)⟩,⟨Z1004,Z4668,Z1004,Z1004⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5584 u87 87),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2712 113),(R Z6446 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3713,(R Z7359 u16 16),(R u1 Z195 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5007,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2175,Z5756,Z2175,Z2175⟩,⟨Z2868,Z6674,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R Z7644 u31 31),(R u65 Z440 65)⟩,⟨Z1433,(R Z5369 u84 84),Z1433,Z1433⟩,⟨(R u45 Z2309 45),(R Z5996 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3015 43),Z6812,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4396 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5475 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6244 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3301,Z6976,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3555,(R (R Z7271 u31 31) u64 64),(R u1 Z43 1)⟩,⟨(R Z1091 u87 87),Z4716,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R u102 Z1994 102) u110 110),Z5675,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2769,Z6480,Z2769,Z2769⟩⟩,⟨⟨(R u78 Z281 78),Z3763,(R Z7385 u16 16),(R u78 Z281 78)⟩,⟨(R u90 Z1337 90),Z5037,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2218 43),Z5796,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2885,Z6721,Z2885,Z2885⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4098,(R Z7677 u64 64),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1466,(R Z5397 u84 84),Z1466,Z1466⟩,⟨(R u45 Z2335 45),Z6052,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3078 u64 64),Z6842,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z815 78),Z4492,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u102 Z1775 102),(R Z5501 u22 22),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2579 49),(R (R Z6289 u16 16) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3317,(R Z7030 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3599,(R (R Z7312 u16 16) u31 31),(R u1 Z91 1)⟩,⟨(R Z1146 u94 94),(R Z4955 u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2046,Z5702,Z2046,Z2046⟩,⟨(R u63 Z2796 63),Z6550,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u8 Z310 8),Z3814,(R Z7410 u64 64),(R u8 Z310 8)⟩,⟨Z1374,(R (R Z5316 u22 22) u84 84),Z1374,Z1374⟩,⟨(R u107 Z2238 107),Z5840,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),Z6758,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4300 u84 84),(R Z7742 u31 31),(R u107 Z548 107)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5422 u22 22) u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨Z2486,Z6092,Z2486,Z2486⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z6873 u64 64),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R Z906 u22 22),Z4533,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1850,(R Z5536 u87 87),Z1850,Z1850⟩,⟨Z2639,Z6352,Z2639,Z2639⟩,⟨Z3372,Z7079,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z149,Z3639,(R (R Z7335 u16 16) u31 31),Z149⟩,⟨Z1206,(R Z4975 u87 87),Z1206,Z1206⟩,⟨(R u102 Z2078 102),Z5732,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2840,(R Z6592 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z360 8),Z3847,(R Z7521 u64 64),(R u8 Z360 8)⟩,⟨Z1407,(R (R Z5336 u84 84) u87 87),Z1407,Z1407⟩,⟨(R u107 Z2270 107),Z5956,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2979 90),Z6783,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z603,(R Z4346 u22 22),(R (R Z7816 u31 31) u64 64),Z603⟩,⟨Z1656,(R Z5454 u22 22),Z1656,Z1656⟩,⟨(R u113 Z2513 113),Z6148,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3178,(R Z6920 u16 16),Z3178,Z3178⟩⟩,⟨⟨(R Z986 u84 84),Z4584,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1876,(R Z5556 u87 87),Z1876,Z1876⟩,⟨Z2668,Z6404,Z2668,Z2668⟩,⟨Z3434,Z7114,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3517,(R Z7166 u64 64),(R u65 Z29 65)⟩,⟨Z1008,Z4684,Z1008,Z1008⟩,⟨(R u109 Z1931 109),Z5657,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z6454,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3721,(R (R Z7365 u16 16) u94 94),(R u1 Z206 1)⟩,⟨(R Z1278 u26 26),Z5012,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2179,Z5768,Z2179,Z2179⟩,⟨Z2873,Z6692,Z2873,Z2873⟩⟩,⟨⟨Z463,Z3885,(R Z7651 u64 64),Z463⟩,⟨(R Z1439 u26 26),(R Z5375 u84 84),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2319 109),Z6008,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3033 107),(R Z6820 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4403 u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5479 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6254 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3305,(R Z6981 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,(R Z7297 u16 16),(R u65 Z63 65)⟩,⟨Z1125,(R (R Z4938 u84 84) u87 87),Z1125,Z1125⟩,⟨Z2008,Z5687,Z2008,Z2008⟩,⟨(R u102 Z2774 102),Z6494,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3769,(R Z7389 u16 16),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u90 Z1347 90),Z5042,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R (R u43 Z2225 43) u47 47),Z5800,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2889,Z6726,Z2889,Z2889⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4108,Z7682,(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1489 u31 31),(R Z5404 u84 84),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6060,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3089,Z6846,Z3089,Z3089⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z4504,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨(R u43 Z1792 43),(R Z5521 u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2591 49),Z6298,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3322,(R (R Z7059 u16 16) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3604,(R Z7316 u16 16),(R u1 Z104 1)⟩,⟨Z1152,(R Z4960 u22 22),Z1152,Z1152⟩,⟨Z2054,Z5710,Z2054,Z2054⟩,⟨(R u63 Z2804 63),Z6558,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3820,Z7447,(R u15 Z318 15)⟩,⟨Z1387,(R (R Z5321 u22 22) u84 84),Z1387,Z1387⟩,⟨Z2242,Z5847,Z2242,Z2242⟩,⟨Z2949,(R Z6767 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z565,(R Z4308 u84 84),(R Z7762 u64 64),Z565⟩,⟨Z1599,(R (R Z5427 u22 22) u87 87),Z1599,Z1599⟩,⟨(R u49 Z2494 49),(R Z6108 u16 16),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z6882 u64 64),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z932 u84 84),Z4540,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1858,(R Z5540 u87 87),Z1858,Z1858⟩,⟨Z2645,Z6362,Z2645,Z2645⟩,⟨Z3380,(R Z7086 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3654,(R Z7339 u16 16),(R u8 Z160 8)⟩,⟨(R u8 Z1211 8),Z4992,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u102 Z2086 102),Z5736,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2846,(R Z6604 u31 31),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z369 8),Z3859,(R Z7534 u94 94),(R u8 Z369 8)⟩,⟨Z1411,(R Z5354 u84 84),Z1411,Z1411⟩,⟨(R u107 Z2274 107),Z5974,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2985 90),Z6789,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z609,(R Z4352 u22 22),Z7834,Z609⟩,⟨Z1660,(R Z5459 u22 22),Z1660,Z1660⟩,⟨(R u113 Z2517 113),Z6164,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3185,(R Z6927 u16 16),Z3185,Z3185⟩⟩,⟨⟨Z992,Z4599,Z992,Z992⟩,⟨Z1880,(R Z5568 u87 87),Z1880,Z1880⟩,⟨(R Z2677 u84 84),(R Z6414 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3462,Z7131,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41802 ok41802)
