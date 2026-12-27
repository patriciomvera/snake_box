import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s36616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 12751994942) (lf 57349)) (node (lf 2751782949) (lf 138551552344128) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 139646432968744) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1098994319501459506) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3457359) (lf 8707664936990316838954) (lf 13490004101)) (node (lf 319503) (lf 954842291477217296) (lf 319503) (lf 319503)) (node (lf 114912858267791) (lf 8855392017465150701620) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630956) (lf 81372987424776) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 114908697059469) (lf 13086752803) (lf 130857453863016) (lf 114908697059469)) (node (lf 134702322573461) (lf 123151745089564) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 950337595827666952) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7986896947) (lf 6789167508031340363788) (lf 7986896947) (lf 7986896947))) (node (node (lf 972878685320429704) (lf 1008913529518686238) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 33538661785629) (lf 810734798640676894) (lf 33538661785629) (lf 33538661785629)) (node (lf 6241820701) (lf 1062965520469164052) (lf 6241820701) (lf 6241820701)) (node (lf 1121531563521802424) (lf 93468420816916) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1597587) (lf 3522847) (lf 8781397866791225835556) (lf 1597587)) (node (lf 7046766601) (lf 1144027568137027662) (lf 7046766601) (lf 7046766601)) (node (lf 128106595131529) (lf 1144037459110920232) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 950367286131720252) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3490145) (lf 6936804531906789441586) (lf 1155085)) (node (lf 4362444841) (lf 9297969740255699828752) (lf 4362444841) (lf 4362444841)) (node (lf 53331750363153) (lf 1117002666804314176) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980484325) (lf 90169080578056) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 954870333050617872) (lf 10403094675) (lf 10403094675)) (node (lf 3825623079) (lf 109955995140124) (lf 3825623079) (lf 3825623079)) (node (lf 1777753) (lf 1062965519663857672) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 127552744914956) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10478164998020038606860) (lf 13086752808) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 7600959365160463040542) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 130856850292846) (lf 1843297) (lf 1843297)) (node (lf 2089211) (lf 127553281785876) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 7674674287159932289060) (lf 10000375941)) (node (lf 59927477723179) (lf 1135039060579942512) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772278987) (lf 1008900880973955116) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487591464) (lf 1044951125180874820) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1171471) (lf 3342701) (lf 8560136028093227171896) (lf 1171471)) (node (lf 1482805) (lf 9298086833846011674640) (lf 1482805) (lf 1482805)) (node (lf 16175079633) (lf 1135030259721961536) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735783) (lf 103363220307976) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408773) (lf 10939269148) (lf 14295408773) (lf 14295408773)) (node (lf 35737953542185) (lf 1008919572671741980) (lf 35737953542185) (lf 35737953542185)) (node (lf 2040025) (lf 1044951121422778380) (lf 2040025) (lf 2040025)) (node (lf 9298276040563618513108) (lf 97866064740366) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15100813471) (lf 900827139401121836) (lf 15100813471) (lf 15100813471)) (node (lf 1630403) (lf 9150593953745941037086) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 950367284521107492) (lf 942187) (lf 942187)) (node (lf 1139548161054703836) (lf 828753601639153702) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 134151425392676) (lf 11208351879)) (node (lf 130304812884139) (lf 1008885487810871312) (lf 130304812884139) (lf 130304812884139)) (node (lf 15906611341) (lf 900818886352961588) (lf 15906611341) (lf 15906611341)) (node (lf 7449976939) (lf 15839518828) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394321764490) (lf 3539321) (lf 127555966140476) (lf 927828394321764490)) (node (lf 64325255864341) (lf 9372080975723843518480) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 9298167936022699835476) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211025) (lf 9002677717688710758412) (lf 7584211025) (lf 7584211025))) (node (node (lf 12416458903) (lf 139648916504604) (lf 12416458903) (lf 12416458903)) (node (lf 12819259547) (lf 1135043453861691420) (lf 12819259547) (lf 12819259547)) (node (lf 1810587) (lf 950363984509779982) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 10738630676) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414891845003001860) (lf 1144021519816441908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1135001672419213352) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1044951123167608870) (lf 1990851) (lf 1990851)) (node (lf 1148553160883421374) (lf 11409817642) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1062977066146562152) (lf 1138821)) (node (lf 3825541159) (lf 954873085252239432) (lf 3825541159) (lf 3825541159)) (node (lf 99135164195684672269221896) (lf 954876376337989672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 950363987328352312) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3490133) (lf 8707691958588081111082) (lf 1006739467)) (node (lf 909327) (lf 1134986279256391696) (lf 909327) (lf 909327)) (node (lf 8781650092566125297862) (lf 9298167918430513791028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 801728703729385480) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88520417976457) (lf 878288798419763216) (lf 134156391448686) (lf 88520417976457)) (node (lf 101716973625493) (lf 139646432772124) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023641) (lf 950349690455752712) (lf 2023641) (lf 2023641)) (node (lf 16443662515) (lf 93467883945996) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595987) (lf 1116999920575774750) (lf 2080595987) (lf 2080595987)) (node (lf 11658630518499183001628) (lf 8855247890182446678046) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 16980386013) (lf 14966489108) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 7674647256766074994708) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 6936741473815424745508) (lf 2483101701)) (node (lf 15772000427) (lf 1117009266760155220) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 1135043453861691432) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 1062972120223285308) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 3228003) (lf 9002839868166017318962) (lf 9887652990688889487364)) (node (lf 7583834157) (lf 954842291477413904) (lf 7583834157) (lf 7583834157)) (node (lf 15101206735) (lf 1008919572671742016) (lf 15101206735) (lf 15101206735)) (node (lf 9298240007368016167084) (lf 8781397851398063046664) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1220629) (lf 1080971122617221136) (lf 1220629) (lf 1220629)) (node (lf 11437260579666500304918) (lf 131948912050204) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 6510288969) (lf 14161084424) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 720657313769357326) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960965571011592206) (lf 123156241842216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1040447) (lf 9298059819944828796958) (lf 1040447) (lf 1040447)) (node (lf 1585320401457348688) (lf 1728672) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 68727329366077) (lf 134150351650836) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221666949) (lf 3326259) (lf 101166076067876) (lf 13221666949)) (node (lf 7315234853) (lf 1135043458626453624) (lf 7315234853) (lf 7315234853)) (node (lf 15906463941) (lf 1144008871808335916) (lf 15906463941) (lf 15906463941)) (node (lf 136904835915977) (lf 1044951125986181200) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43432789794823) (lf 3391859) (lf 8560226100085774745656) (lf 43432789794823)) (node (lf 64325255864371) (lf 9150539902853831098384) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085524113) (lf 1144046255204073536) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773452495) (lf 8781695088973470040072) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 113262784528412) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 1144027563506122780) (lf 16711622837) (lf 16711622837)) (node (lf 761883) (lf 1098994316951322636) (lf 761883) (lf 761883)) (node (lf 9298262528114529304756) (lf 8560226076996030562318) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 303139) (lf 1008900885470511148) (lf 303139) (lf 303139)) (node (lf 46734143692805) (lf 9372026940224896368670) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 1062965521542905892) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 936839992696242214) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 8560118003799113007142) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1143993478645252112) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472298791052) (lf 1080962874132135988) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040960235) (lf 16376291444) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3391869) (lf 129755123646526) (lf 9346855575561)) (node (lf 64324987297813) (lf 900806791724777500) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 9372026969911710318676) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992464) (lf 765699906978791436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563942549) (lf 878296495940796446) (lf 14563942549) (lf 14563942549)) (node (lf 855787295240175770) (lf 86865713889310) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728715) (lf 14161133582) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466033208) (lf 6789140490831622602772) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 810742502000967812) (lf 113260637044800) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6912860231) (lf 1008905279020367912) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 1098994318696153126) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 11946688562) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1071986464424575084) (lf 1138823)) (node (lf 57727112241161) (lf 1144024267454660680) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1008922871206674472) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 1044951124375568440) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3424599) (lf 103365502009386) (lf 11476770955)) (node (lf 368657) (lf 8855211853688846254096) (lf 368657) (lf 368657)) (node (lf 1712209) (lf 9372026952319524274228) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 1044923083607834632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 720655664502898824) (lf 810727101253836816) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702859460773) (lf 1008900880973791260) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728663) (lf 1004396184519131144) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 7674674273965792755724) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 94560953106467) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 900806791725056030) (lf 16980091061) (lf 16980091061)) (node (lf 794719) (lf 122606956314666) (lf 794719) (lf 794719)) (node (lf 8523833459) (lf 7674674278363839266836) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 93469494558756) (lf 4630618117)) (node (lf 3020251173) (lf 1117015863829921888) (lf 3020251173) (lf 3020251173)) (node (lf 8560262142083443769480) (lf 7379508371979579588652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500755017) (lf 14161510460) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95117487743115) (lf 3228009) (lf 104465550524466) (lf 95117487743115)) (node (lf 7583637521) (lf 1134986279256588304) (lf 7583637521) (lf 7583637521)) (node (lf 132505178595529) (lf 1144027563506122816) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211023) (lf 9002812823478508863496) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190509573) (lf 1144021517400522768) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544570589206) (lf 927851479636181020) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 14564368585) (lf 122606285062156) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028021) (lf 738678309348737038) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664369572064459407374) (lf 138551552344104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17047216286) (lf 9298086841542593069086) (lf 17047216286) (lf 17047216286)) (node (lf 8302034753247350751392) (lf 1004396186398179364) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088513050138345532) (lf 828752502127525924) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 8707718976887310499876) (lf 1006706695)) (node (lf 33538124849165) (lf 1144052856904466556) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906513093) (lf 8855392013067104190508) (lf 15906513093) (lf 15906513093)) (node (lf 136905372803273) (lf 1062977069569114216) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 87420906365063) (lf 3277173) (lf 130854232637496) (lf 87420906365063)) (node (lf 29140480991253) (lf 9150593946049359642640) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 8265096218100487585864) (lf 696403) (lf 696403)) (node (lf 1144046262788374734) (lf 134149546344456) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1237139) (lf 123158389325852) (lf 1237139) (lf 1237139)) (node (lf 12819341467) (lf 1135023662652096540) (lf 12819341467) (lf 12819341467)) (node (lf 1007691) (lf 122606285078542) (lf 1007691) (lf 1007691)) (node (lf 991351) (lf 134149948997646) (lf 991351) (lf 991351))) (node (node (lf 1351843) (lf 1144021519279570988) (lf 1351843) (lf 1351843)) (node (lf 14295834821) (lf 810742494416699432) (lf 14295834821) (lf 14295834821)) (node (lf 1876131) (lf 1098994318561935396) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902398014) (lf 11141382182) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9740061023700435124228) (lf 3260741) (lf 107763280150566) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 8264852992934283558928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 8265042163909842763828) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 6124949611188743929864) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435957263) (lf 3539325) (lf 134153572876356) (lf 5435957263)) (node (lf 101716973740197) (lf 1116979577059786780) (lf 101716973740197) (lf 101716973740197)) (node (lf 9002984002601856041108) (lf 9298240000213807661152) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 6272631652368769122316) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416458889) (lf 107212987432990) (lf 12416458889) (lf 12416458889)) (node (lf 1126003272882405530) (lf 1080950779504033822) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1663131) (lf 1004392886789505044) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 8707601874500905631764) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412526040113556504708) (lf 116561319460928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503843527) (lf 1144013269854748712) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 1071979318270083114) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 1044936279357980728) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 6789149506826970382372) (lf 1204363)) (node (lf 57728185999397) (lf 1008919579315667022) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311039013061) (lf 1144030862041055272) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 14161477688) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3318163) (lf 9003074050948594499626) (lf 13624270987)) (node (lf 925737) (lf 7822230214356251344912) (lf 925737) (lf 925737)) (node (lf 62128917192783) (lf 927851479636181056) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 6125057697579801018376) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 936836693155217544) (lf 89619861864464) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9002857885867424759956) (lf 98960341893148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2023623) (lf 950367282642059272) (lf 2023623) (lf 2023623)) (node (lf 66528305913909) (lf 8707709956493916209164) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 33537050976269) (lf 98966985670696) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 1080950779504230430) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 116011228725310) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 9002857866071852417044) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 8707664933691781955620) (lf 9463472261)) (node (lf 33538124898341) (lf 1144037461594194016) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214667) (lf 9371756731943835041836) (lf 5302214667) (lf 5302214667)) (node (lf 66527500509225) (lf 1071979319612260414) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731940485) (lf 3195245) (lf 9003074055346641010738) (lf 9731940485)) (node (lf 11289920812058490978322) (lf 9371846788543219826704) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132505178595473) (lf 1135023662652096576) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523735143) (lf 101164197019656) (lf 8523735143) (lf 8523735143))) (node (node (lf 12147925139) (lf 4496621596) (lf 12147925139) (lf 12147925139)) (node (lf 8120639541) (lf 1117002666804314140) (lf 8120639541) (lf 8120639541)) (node (lf 16711950553) (lf 1004393985764278284) (lf 16711950553) (lf 16711950553)) (node (lf 139104664461525) (lf 10738581518) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140627843104910) (lf 94562295316515) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047702584) (lf 9150539910550412492830) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 950362886474530852) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 1062939682751217700) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10134560903) (lf 3277117) (lf 127554355527716) (lf 10134560903)) (node (lf 103915460059301) (lf 79169132396560) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906513037) (lf 9150593961442522431532) (lf 15906513037) (lf 15906513037)) (node (lf 1117020816129425608) (lf 15571083368) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113810124955783) (lf 3424633) (lf 8560172059089269456956) (lf 113810124955783)) (node (lf 33538930286613) (lf 9298239956233342550032) (lf 33538930286613) (lf 33538930286613)) (node (lf 1990867) (lf 9298276019115222040654) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 78074720927756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 136352529055772) (lf 10671546503) (lf 10671546503)) (node (lf 16845873331) (lf 1144037459110920220) (lf 16845873331) (lf 16845873331)) (node (lf 1827037) (lf 1004396184921784334) (lf 1827037) (lf 1827037)) (node (lf 16712130791) (lf 801728704534691860) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351717) (lf 927840484519862324) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 954857684640038952) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 950357389050527782) (lf 1892515) (lf 1892515)) (node (lf 140204310388927) (lf 882798996190953514) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9731907719) (lf 3457353) (lf 129753513033766) (lf 9731907719)) (node (lf 516139) (lf 9371657637358869921808) (lf 516139) (lf 516139)) (node (lf 100949364644900102929432590) (lf 8265069185507607035956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 720654014831771656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957257) (lf 3441023) (lf 8781713142954398154832) (lf 5435957257)) (node (lf 103915996995733) (lf 4295295004) (lf 103915996995733) (lf 103915996995733)) (node (lf 778263) (lf 9372081019704308629600) (lf 778263) (lf 778263)) (node (lf 132507124990160) (lf 9002749775282748817420) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 828750302433935496) (lf 927848736225869854) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738221977629) (lf 6641602572536254922782) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321749) (lf 950362885400789012) (lf 6510321749) (lf 6510321749)) (node (lf 136905641107641) (lf 6567806583544469602324) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15436406946) (lf 131954482479168) (lf 15436406946) (lf 15436406946)) (node (lf 44535120453701) (lf 123151745286184) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 950362887414054962) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 1062952876890751036) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 13154648132) (lf 90117)) (node (lf 31338833174565) (lf 139648916504640) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 1008916274136809512) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 14161428530) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490069641) (lf 3539279) (lf 9002812842170206535722) (lf 13490069641)) (node (lf 909351) (lf 1008885487810969616) (lf 909351) (lf 909351)) (node (lf 131405666967695) (lf 9371900851529957670964) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429734148749317144620) (lf 738678308946083848) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 88520417992841) (lf 139651063988259) (lf 134155988795496) (lf 88520417992841)) (node (lf 103916265447589) (lf 131948911853596) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777875) (lf 1004380791356112904) (lf 1777875) (lf 1777875)) (node (lf 111830139851395719213236274) (lf 6936741460621285212172) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 972878685320413320) (lf 1080953531370700830) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 68723570810925) (lf 7379508364282998194206) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369885) (lf 1071972719723921428) (lf 8389369885) (lf 8389369885)) (node (lf 9187586568371679461560) (lf 6789203541226405904404) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 91270471270436) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1008922875703066708) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 1117024657037197352) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 1044938474622967868) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944059559947) (lf 3514795) (lf 7231952437086679138354) (lf 15944059559947)) (node (lf 3020234769) (lf 9371756716550672252944) (lf 3020234769) (lf 3020234769)) (node (lf 62127843385361) (lf 1135017065582231616) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127590573) (lf 6272640657369000624136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 1008895936393117712) (lf 12013707411) (lf 12013707411)) (node (lf 4228325415) (lf 113254932676636) (lf 4228325415) (lf 4228325415)) (node (lf 6510288981) (lf 1071972718918615048) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320661) (lf 129751768203276) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85837127663780156267462668) (lf 109964249595944) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 8265042151815214858270) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 134154579869812) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056435) (lf 9003074038853966594068) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3227955) (lf 8560118002699601379364) (lf 11074117765)) (node (lf 59926403964941) (lf 1144046257687216240) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027415749) (lf 1080958476085624876) (lf 14027415749) (lf 14027415749)) (node (lf 108807751488355205353373736) (lf 1062965523690389572) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2080514063) (lf 3285391) (lf 9002857885863061717048) (lf 2080514063)) (node (lf 33538930286643) (lf 9371873810140984098832) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101206673) (lf 1144037459110920256) (lf 15101206673) (lf 15101206673)) (node (lf 132507192058063) (lf 104462731952136) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295670933) (lf 13086752796) (lf 14295670933) (lf 14295670933)) (node (lf 66524816023605) (lf 1080977167783411740) (lf 66524816023605) (lf 66524816023605)) (node (lf 761939) (lf 1062965519932293132) (lf 761939) (lf 761939)) (node (lf 9298276040563618513076) (lf 7674674275065304383502) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 123705863954577) (lf 927836092177694764) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663171) (lf 9298167906335885885470) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 950373881590972452) (lf 876611) (lf 876611)) (node (lf 1139548161054703804) (lf 846768000148668454) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 8560054953404329705510) (lf 13355835527)) (node (lf 130303739125901) (lf 1080943082922541072) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472298791108) (lf 927840484519837748) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 8255283307) (lf 1099009165123027054) (lf 8255283307) (lf 8255283307))) (node (node (lf 927828394321764486) (lf 3187075) (lf 129754989428796) (lf 927828394321764486)) (node (lf 33538661720085) (lf 86864103194652) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762089264516544363790356) (lf 9371954912317672259668) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194665) (lf 81373255860236) (lf 7584194665) (lf 7584194665))) (node (node (lf 12416376969) (lf 139651063988252) (lf 12416376969) (lf 12416376969)) (node (lf 16845889715) (lf 1144050653250650140) (lf 16845889715) (lf 16845889715)) (node (lf 1827019) (lf 1004407180038225934) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 6125057704176870785044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274414894044026257412) (lf 109962102112320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302198343) (lf 1144008871808172072) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 1044957720237375526) (lf 1990819) (lf 1990819)) (node (lf 9408965512754617893054) (lf 828760198708920370) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 1071984265401319528) (lf 1204357)) (node (lf 2751782921) (lf 1080973874818842696) (lf 2751782921) (lf 2751782921)) (node (lf 99135754491495030974873608) (lf 1080977167783411752) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443547845) (lf 950367285863284792) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3539285) (lf 9002839863767970807850) (lf 2885787659)) (node (lf 7449436199) (lf 1143993478645350416) (lf 7449436199) (lf 7449436199)) (node (lf 8191291231262545068174) (lf 9371954894725486215220) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177963) (lf 828750301493657608) (lf 16175177963) (lf 16175177963))) (node (node (lf 114908697043081) (lf 79167521841168) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025317) (lf 810742494416699420) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777815) (lf 1004392885984198664) (lf 1777815) (lf 1777815)) (node (lf 16577880243) (lf 6789203536828359393292) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080595979) (lf 1134996726899245086) (lf 2080595979) (lf 2080595979)) (node (lf 11658900736126696718380) (lf 9150395795362336374814) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1810645) (lf 122606553661476) (lf 1810645) (lf 1810645)) (node (lf 8523849851) (lf 8707664924895688933396) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 7010528450110397169700) (lf 4630585349)) (node (lf 15771984011) (lf 1144030864524427348) (lf 15771984011) (lf 15771984011)) (node (lf 7969930299079227113608) (lf 1144050653250650152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 1071972722408276028) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997286160605194) (lf 3309923) (lf 101167015591986) (lf 9887652997286160605194)) (node (lf 7583670289) (lf 1008885487811166224) (lf 7583670289) (lf 7583670289)) (node (lf 16174948559) (lf 1080977167783411776) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 91268592222216) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 1116999919636250640) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544570687526) (lf 136347495432220) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 8120967257) (lf 14966390792) (lf 8120967257) (lf 8120967257)) (node (lf 134706483601589) (lf 6936642382528994508814) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399830) (lf 123158389325864) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 9371846796239801221150) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 1826976) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675347548) (lf 747687708834709540) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 8707709969688055742500) (lf 13221798021)) (node (lf 4094009357) (lf 1144050655733727352) (lf 4094009357) (lf 4094009357)) (node (lf 13624713357) (lf 9150485875051465343020) (lf 13624713357) (lf 13624713357)) (node (lf 136905372803301) (lf 1071979320820219984) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301854223) (lf 3424627) (lf 127555697705016) (lf 5301854223)) (node (lf 33538661834789) (lf 9298113855443775946768) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178546321) (lf 1135043453861691456) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017742) (lf 127552476479496) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 188435) (lf 116559171977244) (lf 188435) (lf 188435)) (node (lf 16644513972) (lf 1008922871206674460) (lf 16644513972) (lf 16644513972)) (node (lf 680011) (lf 14161117196) (lf 680011) (lf 680011)) (node (lf 9298276040562678857908) (lf 8781587005880947834894) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 319523) (lf 1008913530458210348) (lf 319523) (lf 319523)) (node (lf 11953940559313576148996) (lf 9298275992726942973982) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925349) (lf 1062972118612672548) (lf 1925349) (lf 1925349)) (node (lf 1139544861982818492) (lf 1044926383753330726) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1122313) (lf 3178821) (lf 101166210285606) (lf 1122313)) (node (lf 130304812884109) (lf 6641539514444890226704) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970471896088716) (lf 1116991671687970868) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846266603) (lf 16376389748) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973581) (lf 3416479) (lf 134153170223166) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 927828389891653660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 9298276022413756923988) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 828750301762093068) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416360585) (lf 810737553727979550) (lf 12416360585) (lf 12416360585)) (node (lf 1126004373065187498) (lf 900806791724859422) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056403) (lf 14966439950) (lf 2056403) (lf 2056403)) (node (lf 113643491687329514818043960) (lf 6936714443421567451156) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1026919682631049378) (lf 113254932701248) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893181639) (lf 1080962874132037672) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 14161330214) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 846777895753318456) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 15839002732) (lf 1204359)) (node (lf 3825541157) (lf 1144024269602144328) (lf 3825541157) (lf 3825541157)) (node (lf 128107132035271) (lf 1080980466318344232) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 1062965522885083192) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3490135) (lf 8707718980185845383210) (lf 13624254603)) (node (lf 925741) (lf 9150359758868735950864) (lf 925741) (lf 925741)) (node (lf 53331750412361) (lf 9298276004821570879540) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726061) (lf 1062937482117349384) (lf 15906726061) (lf 15906726061))) (node (node (lf 7674566190327676371080) (lf 810727102260609040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702859460757) (lf 1080958476085461020) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827015) (lf 950357387037261832) (lf 1827015) (lf 1827015)) (node (lf 68727329415253) (lf 9002839847275296391180) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269907) (lf 94568939094056) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 927828389891932190) (lf 16980091053) (lf 16980091053)) (node (lf 778319) (lf 116010826072120) (lf 778319) (lf 778319)) (node (lf 8523833451) (lf 8707691946493453205524) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 6789203550022498926628) (lf 2483200005)) (node (lf 4094009387) (lf 1117015865977405536) (lf 4094009387) (lf 4094009387)) (node (lf 8560262142083443753096) (lf 7822230229749414133804) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 12617244732) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731940491) (lf 3309929) (lf 9002893911361545863218) (lf 9731940491)) (node (lf 7583834129) (lf 1143993478645547024) (lf 7583834129) (lf 7583834129)) (node (lf 114912858284177) (lf 1008922871206674496) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826438324303) (lf 97865662087176) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801187861) (lf 89620801110044) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 954873077803057180) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 950349690724188172) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205973) (lf 747685508603494414) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 105014166282383) (lf 139651063988264) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592317) (lf 9371873817837565493278) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976714764448) (lf 950357388916310052) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088509751603462204) (lf 846766900637040676) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 104464611000356) (lf 2617319431)) (node (lf 59927477723173) (lf 711647907975233552) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027366541) (lf 9150539918246993887276) (lf 14027366541) (lf 14027366541)) (node (lf 9150666052579048063176) (lf 1071984268823871592) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113809185431687) (lf 3252619) (lf 134152767569976) (lf 113809185431687)) (node (lf 64324987412517) (lf 9298167898639304491024) (lf 64324987412517) (lf 64324987412517)) (node (lf 942163) (lf 9298167929425630068808) (lf 942163) (lf 942163)) (node (lf 1144046262788341966) (lf 720654015100207116) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1302679) (lf 131952334995484) (lf 1302679) (lf 1302679)) (node (lf 16845889725) (lf 1080987063388209180) (lf 16845889725) (lf 16845889725)) (node (lf 614427) (lf 950349690858405902) (lf 614427) (lf 614427)) (node (lf 1040503) (lf 738678309751390228) (lf 1040503) (lf 1040503))) (node (node (lf 1368227) (lf 98966985769012) (lf 1368227) (lf 1368227)) (node (lf 15369576645) (lf 94562295316520) (lf 15369576645) (lf 15369576645)) (node (lf 1925351) (lf 14161313828) (lf 1925351) (lf 1925351)) (node (lf 14093884496544365527102) (lf 801734202898137130) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 114360350015526) (lf 79791760605864921497911300)) (node (lf 1062952877763674252) (lf 8855148803294062952464) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465414) (lf 9150485879449511854132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 6936606350433440595976) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957193) (lf 3359103) (lf 8707908152260916215888) (lf 1140957193)) (node (lf 101716973740181) (lf 1144001175226662940) (lf 101716973740181) (lf 101716973740181)) (node (lf 729159) (lf 9372026976508780085344) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 6789140486433576091660) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14563942537) (lf 900809546275553310) (lf 14563942537) (lf 14563942537)) (node (lf 1126004372394033306) (lf 1116979577059868702) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056347) (lf 950350790772703252) (lf 2056347) (lf 2056347)) (node (lf 136905775554745) (lf 9002749779680795328532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 335911) (lf 123156241842240) (lf 335911) (lf 335911)) (node (lf 13893165191) (lf 109955995140136) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 14161362986) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1098979474886524984) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 7010510435711887654948) (lf 1335435)) (node (lf 57727112224777) (lf 1080977173353726030) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 1080987063388209192) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 14966784056) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3375457) (lf 129753781469226) (lf 11476885643)) (node (lf 532497) (lf 8264952072126085890064) (lf 532497) (lf 532497)) (node (lf 53331750412305) (lf 954873077803057216) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517101) (lf 6789140484234552836104) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111379) (lf 79169334018064) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 900818886352863260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1630359) (lf 950373879711924232) (lf 1630359) (lf 1630359)) (node (lf 68727329300565) (lf 8781496932788888633356) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10478020865789331144716) (lf 4295295011) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 532543) (lf 1116979577060065310) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 122608298491966) (lf 1827023) (lf 1827023)) (node (lf 2072827) (lf 103364025614356) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 9002812838871671652388) (lf 10000343173)) (node (lf 24741897609229) (lf 1144037463741677664) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 900814488306450476) (lf 1695947) (lf 1695947)) (node (lf 108807751488355205487820840) (lf 14161526846) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11611021453) (lf 3244397) (lf 129754318340146) (lf 11611021453)) (node (lf 12148170899) (lf 7822347307946563190800) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 1144030862041055296) (lf 15101206729) (lf 15101206729)) (node (lf 8523735119) (lf 7231970428395444469768) (lf 8523735119) (lf 8523735119))) (node (node (lf 14295408787) (lf 13086556188) (lf 14295408787) (lf 14295408787)) (node (lf 4362543145) (lf 1135017065582231580) (lf 4362543145) (lf 4362543145)) (node (lf 1843417) (lf 950362884863918092) (lf 1843417) (lf 1843417)) (node (lf 139104664461493) (lf 6936714440123032567822) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140627843072142) (lf 94568939257900) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1597507) (lf 9298113863140357341214) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 1004406082002976804) (lf 876645) (lf 876645)) (node (lf 139104664527037) (lf 11007164452) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208302727) (lf 3309885) (lf 9003074047650059616292) (lf 11208302727)) (node (lf 95119232770189) (lf 900799095143366672) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906611397) (lf 9371954890327439704108) (lf 15906611397) (lf 15906611397)) (node (lf 1117024664621465800) (lf 1071986467847127148) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 711647915559436422) (lf 3449251) (lf 107764756545596) (lf 711647915559436422)) (node (lf 64325524332597) (lf 9372026932528314974224) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728659) (lf 9372081009808703979598) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 6051198665889813790732) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659209) (lf 138549404860444) (lf 10134659209) (lf 10134659209)) (node (lf 12684976283) (lf 1117024657037197340) (lf 12684976283) (lf 12684976283)) (node (lf 1810643) (lf 950357387439915022) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 828750302298963988) (lf 17114783987) (lf 17114783987))) (node (node (lf 29140078370853) (lf 927848737702264884) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369674949) (lf 1008900880973791272) (lf 15369674949) (lf 15369674949)) (node (lf 1990891) (lf 950360687585460262) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678942) (lf 1044928582776586282) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13490004103) (lf 3359055) (lf 130853024677926) (lf 13490004103)) (node (lf 352271) (lf 774698303698042896) (lf 352271) (lf 352271)) (node (lf 100949364644899552838074382) (lf 9150512901047276126260) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 78074452492296) (lf 1941613) (lf 1941613))) (node (node (lf 10035389073414974177288) (lf 3473791) (lf 130855843250256) (lf 10035389073414974177288)) (node (lf 134702859460787) (lf 109955994943516) (lf 134702859460787) (lf 134702859460787)) (node (lf 974919) (lf 9372081028500401651824) (lf 974919) (lf 974919)) (node (lf 132507124957392) (lf 90169349013516) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 972865490509791368) (lf 954852741804097566) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723839311925) (lf 774706001621647390) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389402717) (lf 950363984912433172) (lf 8389402717) (lf 8389402717)) (node (lf 136904835801273) (lf 6789167512429386874900) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 126455045701766) (lf 136350381572160) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874311) (lf 131948912050216) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 950363986925699122) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 1098981673909780540) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 1044949473497514064) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 139651063988288) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 1117002666804314152) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 14966734898) (lf 16443613413) (lf 16443613413))) (node (node (lf 900799099506311300) (lf 3391829) (lf 97867943788586) (lf 900799099506311300)) (node (lf 516111) (lf 1080943082922639376) (lf 516111) (lf 516111)) (node (lf 113813078204559) (lf 8855446060660679245876) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590572) (lf 747685508200841224) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114908697059465) (lf 89619861569552) (lf 130857722298476) (lf 114908697059465)) (node (lf 103916265447573) (lf 136347495235612) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827033) (lf 950340894362599432) (lf 1827033) (lf 1827033)) (node (lf 16577896691) (lf 8707628891700623392780) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 1080971123556745246) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 7822230222052832739358) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305045) (lf 1098994317488193556) (lf 15101305045) (lf 15101305045)) (node (lf 1121531562716496056) (lf 6936777493816350752788) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1089541) (lf 3195173) (lf 6567806592340562624548) (lf 1089541)) (node (lf 10994736873683535806474) (lf 1008922877850550356) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035209) (lf 1135039055815114792) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 1044951124644003900) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957921293) (lf 3539297) (lf 7674674294856513683506) (lf 24740957921293)) (node (lf 7583670313) (lf 900799095143661584) (lf 7583670313) (lf 7583670313)) (node (lf 62128917192721) (lf 1144024264971190336) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676909) (lf 6789149491433807593480) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 12013723795) (lf 12013723795)) (node (lf 4228276263) (lf 116553870213148) (lf 4228276263) (lf 4228276263)) (node (lf 5973385289) (lf 1071979315988381704) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320629) (lf 130851279847436) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478164998020038557708) (lf 116559171977256) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 69823350956063) (lf 8855337962174994251806) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 134155385176180) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056427) (lf 129752305074196) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 8707691955289546227748) (lf 13221601413)) (node (lf 4094009381) (lf 1144046259834699888) (lf 4094009381) (lf 4094009381)) (node (lf 15906513099) (lf 1116987273641459756) (lf 15906513099) (lf 15906513099)) (node (lf 136905372803303) (lf 1098994320709419076) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 43432789811215) (lf 3482023) (lf 103366441533496) (lf 43432789811215)) (node (lf 31339638579237) (lf 8265096187314162008080) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 1117024657037197376) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735759) (lf 107761266884616) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136283269) (lf 109962102112284) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279119913) (lf 1117005965339246620) (lf 66524279119913) (lf 66524279119913)) (node (lf 761931) (lf 1071972719187050508) (lf 761931) (lf 761931)) (node (lf 9298276040563618382004) (lf 103363622961166) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15100813457) (lf 954857689941966892) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 9371954882630858309662) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 1044951123033391140) (lf 942147) (lf 942147)) (node (lf 1139548161054572732) (lf 855775199403425830) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 93469628776486) (lf 11208417415)) (node (lf 103915460010125) (lf 1116971880478375952) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280788394124) (lf 954862082686713908) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7315742795) (lf 15973638254) (lf 7315742795) (lf 7315742795))) (node (node (lf 927828394254614662) (lf 3219847) (lf 130854501072956) (lf 927828394254614662)) (node (lf 64325524299813) (lf 774706000279355420) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632852) (lf 9150666041026793046100) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194641) (lf 738678309214519308) (lf 7584194641) (lf 7584194641))) (node (node (lf 10805747849) (lf 89620801191966) (lf 10805747849) (lf 10805747849)) (node (lf 12819194011) (lf 774706000279437342) (lf 12819194011) (lf 12819194011)) (node (lf 2056415) (lf 1071979316391034894) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164312) (lf 6272631656766815633428) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517413499013) (lf 109964249595968) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912811079) (lf 98960341893160) (lf 6912811079) (lf 6912811079)) (node (lf 8929278100447367282850) (lf 1062965521677123622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 936846589766008882) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 1099005863165591656) (lf 1335429)) (node (lf 7046766631) (lf 1117002671837872200) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527523827993837576) (lf 1135020364117164072) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 950373882933149752) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3359063) (lf 101166478721066) (lf 9597722763)) (node (lf 368681) (lf 774698305040252944) (lf 368681) (lf 368681)) (node (lf 8781650092566125297806) (lf 9150666023434607001652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873069) (lf 846764700003172360) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114909770817677) (lf 79169333821456) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702591025301) (lf 94562295316508) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728711) (lf 950350789967396872) (lf 1728711) (lf 1728711)) (node (lf 16846315699) (lf 9002812825677532119052) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 1135014319085289502) (lf 10671579283) (lf 10671579283)) (node (lf 11658900734476825231388) (lf 9297969747952281223198) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 16980353237) (lf 116009618112550) (lf 16980353237) (lf 16980353237)) (node (lf 8389615731) (lf 9002812830075578630164) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 8707628904894762926116) (lf 1409392645)) (node (lf 1053936882281627786) (lf 1144030866671910996) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560226109437932765320) (lf 1144052852273938472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 1098994320172548156) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652997285959254020) (lf 3342691) (lf 9002857882564526833714) (lf 9887652997285959254020)) (node (lf 4362412049) (lf 1080943082922835984) (lf 4362412049) (lf 4362412049)) (node (lf 14027448465) (lf 1117005965339246656) (lf 14027448465) (lf 14027448465)) (node (lf 69826572574799) (lf 8560054936911655288840) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46731190509587) (lf 1135014318145765392) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544570687510) (lf 138546787123228) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 8120901705) (lf 1004380791624548364) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028069) (lf 7010429358823966933006) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960982613777399822) (lf 136350381572136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 8265069173412979130398) (lf 8523341855) (lf 8523341855)) (node (lf 123709622460577) (lf 950350791846445092) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088513050675347516) (lf 765702107344224292) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 9002857874867945439268) (lf 7231862348606289805445)) (node (lf 7315365933) (lf 1144050657881211000) (lf 7315365933) (lf 7315365933)) (node (lf 15906463885) (lf 9150512896649229615148) (lf 15906463885) (lf 15906463885)) (node (lf 132506789388489) (lf 1098994321514725456) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365067) (lf 3178869) (lf 9003074058645175894072) (lf 87420906365067)) (node (lf 33538661834773) (lf 9371900831738748370960) (lf 33538661834773) (lf 33538661834773)) (node (lf 132506252353681) (lf 1144050653250650176) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788374758) (lf 129751499767816) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 253975) (lf 116561319460892) (lf 253975) (lf 253975)) (node (lf 12819341491) (lf 1080980466318344220) (lf 12819341491) (lf 12819341491)) (node (lf 1007699) (lf 14966423564) (lf 1007699) (lf 1007699)) (node (lf 2023543) (lf 127552879132686) (lf 2023543) (lf 2023543))) (node (node (lf 352291) (lf 1116999921515298860) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 9372062969021915398174) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1071972720797663268) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 1062940782262845478) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40134925950981) (lf 3195205) (lf 103365233573926) (lf 40134925950981)) (node (lf 846771849111306380) (lf 711647910256951312) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472298741900) (lf 1135006070465888308) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726091) (lf 5239505895649074839560) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 3441021) (lf 127556503011396) (lf 44531361898509)) (node (lf 93091568025198314593222676) (lf 1008893184392282140) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117540287063797563540) (lf 9372062998708729348180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 1062937482385784844) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14563844233) (lf 878300893987373086) (lf 14563844233) (lf 14563844233)) (node (lf 1126004373065187482) (lf 954849988058611742) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1728667) (lf 116009215361044) (lf 1728667) (lf 1728667)) (node (lf 13872496543862660726840) (lf 7010501419716539875348) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1026915284114751620) (lf 113262784528448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 1116991671687872552) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 14966636582) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 855785095008075832) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 15973220462) (lf 1335431)) (node (lf 2751766537) (lf 954876381639639118) (lf 2751766537) (lf 2751766537)) (node (lf 114912455614601) (lf 1117009263874179112) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 1071972722139840568) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403045515) (lf 3539287) (lf 104465013653546) (lf 10403045515)) (node (lf 532521) (lf 810727102059282448) (lf 532521) (lf 532521)) (node (lf 62127843434569) (lf 9372062981116543303732) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091621) (lf 1098966279136378888) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 936828446616682632) (lf 878300893047848976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322458773) (lf 1116987273641295900) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023647) (lf 950360685572194312) (lf 2023647) (lf 2023647)) (node (lf 68727597867093) (lf 101164465455116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269899) (lf 94562496643112) (lf 1269899) (lf 1269899)) (node (lf 139100905971885) (lf 954849988058808350) (lf 139100905971885) (lf 139100905971885)) (node (lf 1040479) (lf 122607895838776) (lf 1040479) (lf 1040479)) (node (lf 17114833147) (lf 9002839851673342902292) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 6936777502612443775012) (lf 4630683653)) (node (lf 3020251149) (lf 1135030262339436640) (lf 3020251149) (lf 3020251149)) (node (lf 1663051) (lf 8264952087519248678956) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 14966816828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11610988683) (lf 3342697) (lf 107764085456946) (lf 11610988683)) (node (lf 11216124835160998084624) (lf 7822320286348798918672) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 132506252353743) (lf 1080980466318344256) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735147) (lf 8560117987306438590472) (lf 8523735147) (lf 8523735147))) (node (node (lf 10182836931262867980292) (lf 107212987154460) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362543157) (lf 1008916274136809500) (lf 4362543157) (lf 4362543157)) (node (lf 1777877) (lf 1004392886252634124) (lf 1777877) (lf 1777877)) (node (lf 136905641205941) (lf 801728704132038670) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8191075032088930599054) (lf 810742501865848876) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592313) (lf 8265096195010743402526) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976714698912) (lf 828752496960143396) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067245805) (lf 936838893184614436) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4764852231) (lf 3178813) (lf 114360215797796) (lf 4764852231)) (node (lf 59926403915789) (lf 79167521783824) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611409) (lf 9371900847131911159852) (lf 15906611409) (lf 15906611409)) (node (lf 1117024664621465828) (lf 1099005866588143720) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 113810124972175) (lf 3375481) (lf 104466221613116) (lf 113810124972175)) (node (lf 64324987412501) (lf 9371954874934276915216) (lf 64324987412501) (lf 64324987412501)) (node (lf 1745107) (lf 9298167932724164952142) (lf 1745107) (lf 1745107)) (node (lf 1144045712696983758) (lf 6789041407241773760524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237127) (lf 131954482479132) (lf 1237127) (lf 1237127)) (node (lf 12685041835) (lf 1117015860944044060) (lf 12685041835) (lf 12685041835)) (node (lf 1007643) (lf 950350790370050062) (lf 1007643) (lf 1007643)) (node (lf 16712130803) (lf 747685509006147604) (lf 16712130803) (lf 16712130803))) (node (node (lf 1400995) (lf 107214463828020) (lf 1400995) (lf 1400995)) (node (lf 13490495621) (lf 900814488306286632) (lf 13490495621) (lf 13490495621)) (node (lf 1990887) (lf 14966620196) (lf 1990887) (lf 1990887)) (node (lf 14093884494345342271550) (lf 828755800662409258) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9740205152083120300038) (lf 3342661) (lf 8781695105466144456742) (lf 9740205152083120300038)) (node (lf 1062952877763625100) (lf 9150296708473952649232) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 9298059832039456702516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 8559919828922833928200) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3383707) (lf 8781695128555888640080) (lf 44531361882121)) (node (lf 134702591025331) (lf 94560953106460) (lf 134702591025331) (lf 134702591025331)) (node (lf 974937) (lf 9298276029010826690656) (lf 974937) (lf 974937)) (node (lf 132507124990184) (lf 6936714439023520940044) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14564139169) (lf 900827138461597726) (lf 14564139169) (lf 14564139169)) (node (lf 1548349) (lf 1134993975837786142) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 950357387842568212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641238745) (lf 90169885884436) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 843815) (lf 123158389325888) (lf 843815) (lf 843815)) (node (lf 8486430125394151096454) (lf 113254932676648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 14966669354) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 12349341752) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597579) (lf 3473695) (lf 7674593222366639472676) (lf 1597579)) (node (lf 3825541129) (lf 1117005970372755534) (lf 3825541129) (lf 3825541129)) (node (lf 114912455598217) (lf 1117015860944044072) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 855787288863948860) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3408225) (lf 130853293113386) (lf 13624500363)) (node (lf 925761) (lf 8855247882485865283600) (lf 925761) (lf 925761)) (node (lf 62127843434513) (lf 1008916274136809536) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091565) (lf 8560027915313891016712) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3422724115) (lf 107212047908880) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 1008905279020367900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023575) (lf 1044951121154342920) (lf 2023575) (lf 2023575)) (node (lf 68727329169461) (lf 103363488743436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164980977407000588) (lf 10939269160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 1134993975837982750) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 116011631378500) (lf 2089183) (lf 2089183)) (node (lf 17114816755) (lf 104463537258516) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074084997) (lf 3260721) (lf 97867541135396) (lf 11074084997)) (node (lf 59926403964965) (lf 1117024662070427760) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925323) (lf 927836086473326636) (lf 1925323) (lf 1925323)) (node (lf 108807456308923179341512744) (lf 14966833214) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11610988677) (lf 3260781) (lf 130853829984306) (lf 11610988677)) (node (lf 16308936883) (lf 8855364976076177129488) (lf 16308936883) (lf 16308936883)) (node (lf 16174948553) (lf 1080987063388209216) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735787) (lf 7674692286165279014920) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136283283) (lf 94568939094044) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705081) (lf 1144024264971190300) (lf 8120705081) (lf 8120705081)) (node (lf 16711885001) (lf 1004406080392364044) (lf 16711885001) (lf 16711885001)) (node (lf 139104664330421) (lf 90169483231246) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140077751713934) (lf 107213926957100) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 9371900839435329765406) (lf 565315) (lf 565315)) (node (lf 942181) (lf 950363985986175012) (lf 942181) (lf 942181)) (node (lf 139104664395965) (lf 765703206855852070) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 129753378816036) (lf 13355786375)) (node (lf 130303739125925) (lf 927820693310242832) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832672909) (lf 9150666019036560490540) (lf 14832672909) (lf 14832672909)) (node (lf 1117024664621449416) (lf 1099008065611399276) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7600770206283894702214) (lf 3473785) (lf 8560226102284798001212) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 9298275985030361579536) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 6567707499954620760076) (lf 7584211053) (lf 7584211053))) (node (node (lf 12416376981) (lf 138546787147804) (lf 12416376981) (lf 12416376981)) (node (lf 16845873323) (lf 1135039055815114780) (lf 16845873323) (lf 16845873323)) (node (lf 1810635) (lf 950360685974847502) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 1044923084413141012) (lf 17114783975) (lf 17114783975))) (node (node (lf 88253503491431971867082756) (lf 1116991674574110772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295801989) (lf 1080958476085461032) (lf 14295801989) (lf 14295801989)) (node (lf 1925315) (lf 950362886608748582) (lf 1925315) (lf 1925315)) (node (lf 1148555360443547838) (lf 1062942981286101034) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9731907717) (lf 3408207) (lf 134151559610406) (lf 9731907717)) (node (lf 909355) (lf 810727101253877776) (lf 909355) (lf 909355)) (node (lf 131405666967755) (lf 9298086853637220974644) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930661) (lf 6789068426640514777096) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 79724190736521) (lf 3506559) (lf 8781713156148537688168) (lf 79724190736521)) (node (lf 99517816152213) (lf 113254932480028) (lf 99517816152213) (lf 99517816152213)) (node (lf 581655) (lf 9372081032898448162936) (lf 581655) (lf 581655)) (node (lf 132506990739664) (lf 8560036924712169029644) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 972878685320429716) (lf 954870333990141982) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738221912093) (lf 9150359766565317345310) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321693) (lf 950367283447365652) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933528) (lf 8707628896098669903892) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 126455045701766) (lf 136352529055808) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535120453641) (lf 136347495432232) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 1044951123972915250) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 12617777212) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 1106053) (lf 3227925) (lf 13959954512) (lf 1106053)) (node (lf 57727112241189) (lf 954873083104755784) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 1135017065582231592) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 950362887816708152) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3424597) (lf 6936804527508742930474) (lf 1138699)) (node (lf 909375) (lf 1116971880478474256) (lf 909375) (lf 909375)) (node (lf 131405532684431) (lf 9150593965840568942644) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314358828) (lf 765699906710355976) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 114909770817679) (lf 107212047613968) (lf 134156257230956) (lf 114909770817679)) (node (lf 134702859493557) (lf 138546786926620) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777863) (lf 122606285029384) (lf 1777863) (lf 1777863)) (node (lf 16846332147) (lf 9002776796880513089548) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080612379) (lf 1116982328389730334) (lf 2080612379) (lf 2080612379)) (node (lf 68723570745373) (lf 8264952079822667284510) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843421) (lf 14161182740) (lf 1843421) (lf 1843421)) (node (lf 1121530463204868280) (lf 7231925398996240449556) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 872488965) (lf 3227941) (lf 6789167521225479897124) (lf 872488965)) (node (lf 11611234443) (lf 1080980471888609364) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 1144046255204073512) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 1062965523153518652) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3162467) (lf 8707691962986127622194) (lf 80999653353768227677749252)) (node (lf 4362444817) (lf 927820693310537744) (lf 4362444817) (lf 4362444817)) (node (lf 14027448521) (lf 954876376337989696) (lf 14027448521) (lf 14027448521)) (node (lf 16980484269) (lf 8560036922513145774088) (lf 16980484269) (lf 16980484269))) (node (node (lf 7748434236364146507923) (lf 1080953530431176720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228276247) (lf 123151745286172) (lf 4228276247) (lf 4228276247)) (node (lf 8120901717) (lf 1098994316682887176) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 134149814779916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302559) (lf 116561319460904) (lf 1302559) (lf 1302559)) (node (lf 516127) (lf 9150485867354883948574) (lf 516127) (lf 516127)) (node (lf 1585320401457348696) (lf 1310803) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072701) (lf 130851816718356) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 9002839860469435924516) (lf 11074183301)) (node (lf 3020201997) (lf 1135043456478969976) (lf 3020201997) (lf 3020201997)) (node (lf 14027415693) (lf 1135001672419377196) (lf 14027415693) (lf 14027415693)) (node (lf 132506789404873) (lf 14161576004) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5301739535) (lf 3506545) (lf 104465953177656) (lf 5301739535)) (node (lf 31339638579221) (lf 8855391997673941401616) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353737) (lf 1135039055815114816) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485263) (lf 114358336749576) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954862087049461892) (lf 109964249595932) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023593) (lf 1135020364117164060) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 1071979316256817164) (lf 1007709) (lf 1007709)) (node (lf 9150688575524852891828) (lf 8781505941087655018510) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 123156108132496) (lf 954870334929666092) (lf 123156108132496) (lf 123156108132496)) (node (lf 55531042054213) (lf 9298239963929923944478) (lf 55531042054213) (lf 55531042054213)) (node (lf 106994141370981130044981282) (lf 1044957720103157796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548160517701820) (lf 882796797167697958) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 97867675353126) (lf 13356032135)) (node (lf 130304812884133) (lf 1134986279256293392) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963874826322060) (lf 1008905279020466228) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7315742763) (lf 15973736558) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3375485) (lf 134153036005436) (lf 1187857)) (node (lf 64325524299797) (lf 86865713807388) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206549) (lf 9298239993616737894484) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584161873) (lf 747685508469276684) (lf 7584161873) (lf 7584161873))) (node (node (lf 12416458901) (lf 107212987236382) (lf 12416458901) (lf 12416458901)) (node (lf 16845889707) (lf 810734797835272222) (lf 16845889707) (lf 16845889707)) (node (lf 1826971) (lf 1098994317085540366) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164280) (lf 6567779561946705330196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125906229502117) (lf 113254932676643) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528711) (lf 954862082686615592) (lf 4899528711) (lf 4899528711)) (node (lf 1876069) (lf 1071972720931880998) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 1044932980823097394) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 15570567272) (lf 1597573)) (node (lf 57728185999399) (lf 1135017070347386952) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877768) (lf 1144027563506122792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 1044936275599712312) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403029131) (lf 3408215) (lf 8707709972986590625834) (lf 10403029131)) (node (lf 532525) (lf 7600833256674315042832) (lf 532525) (lf 532525)) (node (lf 8781650092016033906830) (lf 9298239976024551850036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484331) (lf 936836692550746120) (lf 16980484331) (lf 16980484331))) (node (node (lf 114909770817673) (lf 107212047712272) (lf 114909770817673) (lf 114909770817673)) (node (lf 103915996881045) (lf 954857684640038940) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023635) (lf 1004393985495842824) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 97865930522636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 1144021518340046878) (lf 10671579275) (lf 10671579275)) (node (lf 12685058221) (lf 9371756724247253647390) (lf 12685058221) (lf 12685058221)) (node (lf 2072797) (lf 122606687879206) (lf 2072797) (lf 2072797)) (node (lf 8389615723) (lf 97866467393556) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 9002776810074652622884) (lf 2483134469)) (node (lf 1417261) (lf 1080987068958376032) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 810742495222071340) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 12617146428) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997286160605188) (lf 3211625) (lf 103366038880306) (lf 9887652997286160605188)) (node (lf 7583834153) (lf 1116971880478670864) (lf 7583834153) (lf 7583834153)) (node (lf 123709085573321) (lf 1135020364117164096) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523751535) (lf 93467615510536) (lf 8523751535) (lf 8523751535))) (node (node (lf 29139004465157) (lf 1144003925214478352) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512781245633052694) (lf 139646432968732) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 15101272277) (lf 116009215295500) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028053) (lf 81373390077966) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551960982613777367054) (lf 138546787147816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 8855364983772758523934) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764496) (lf 1004393987374891044) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14020088513050675216444) (lf 801730904363253796) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1105927) (lf 3359031) (lf 103365099356196) (lf 1105927)) (node (lf 7315234829) (lf 1144052854756982908) (lf 7315234829) (lf 7315234829)) (node (lf 14832771269) (lf 8265096202707324796972) (lf 14832771269) (lf 14832771269)) (node (lf 136904835899593) (lf 14161674320) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113809185431691) (lf 3195253) (lf 129754720993336) (lf 113809185431691)) (node (lf 64325524299827) (lf 8855446040869469945872) (lf 64325524299827) (lf 64325524299827)) (node (lf 8855446076609906933904) (lf 1144052852273938496) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1080995317913796814) (lf 130851011411976) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 188423) (lf 123156241842204) (lf 188423) (lf 188423)) (node (lf 12819341483) (lf 1117009263874179100) (lf 12819341483) (lf 12819341483)) (node (lf 679963) (lf 950340894765252622) (lf 679963) (lf 679963)) (node (lf 8523817079) (lf 130851414065166) (lf 8523817079) (lf 8523817079))) (node (node (lf 417827) (lf 1144008874291871788) (lf 417827) (lf 417827)) (node (lf 11953940565910645915652) (lf 9372080983420424912926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876163) (lf 1071979317867429924) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529118) (lf 1098969579281874982) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 104464745218086) (lf 40134926016521)) (node (lf 1062952877763674276) (lf 7822131135164449013776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1695823) (lf 1144013269854847028) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 720652915320127496) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973577) (lf 3506557) (lf 129755526299716) (lf 1140973577)) (node (lf 103916265447603) (lf 1080950779503951900) (lf 103916265447603) (lf 103916265447603)) (node (lf 9003002018649834406036) (lf 9372081013107238862932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 10738565132) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14564139157) (lf 89620801388574) (lf 14564139157) (lf 14564139157)) (node (lf 1126004373065121946) (lf 1008893184392364062) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 2056395) (lf 950349691261059092) (lf 2056395) (lf 2056395)) (node (lf 13872496542763149099064) (lf 7674584206371291693076) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1026919682161262724) (lf 116559171977280) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512007) (lf 1135006070465789992) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 1004406082405629994) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 936849888300892216) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 16375873652) (lf 1597575)) (node (lf 7046766629) (lf 954876383787122766) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147913) (lf 1135023662652096552) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 1098994319904112696) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3359067) (lf 127554758180906) (lf 11476787339)) (node (lf 335889) (lf 7600869285471334072336) (lf 335889) (lf 335889)) (node (lf 44535523123217) (lf 9372080995515052818484) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175177957) (lf 10738532360) (lf 16175177957) (lf 16175177957))) (node (node (lf 936836693155233928) (lf 79169132453904) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 6936804533563976614036) (lf 1144008871808172060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826967) (lf 950362884595482632) (lf 1826967) (lf 1826967)) (node (lf 68727597867061) (lf 7674692288364302270476) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 33537051025429) (lf 107213926793256) (lf 33537051025429) (lf 33537051025429)) (node (lf 138551150149804) (lf 1008893184392560670) (lf 138551150149804) (lf 138551150149804)) (node (lf 778271) (lf 122608164274236) (lf 778271) (lf 778271)) (node (lf 16980599027) (lf 101165002326036) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 7674647265562168016932) (lf 4630814725)) (node (lf 7315234859) (lf 1135030264486920288) (lf 7315234859) (lf 7315234859)) (node (lf 7181295691) (lf 8855247897879028072492) (lf 7181295691) (lf 7181295691)) (node (lf 62129453998121) (lf 1062965523287736382) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95117487743109) (lf 3178861) (lf 127555295051826) (lf 95117487743109)) (node (lf 1466419) (lf 8855337954478412857360) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 1117009263874179136) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826438291535) (lf 9002839845076273135624) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182981059645083369476) (lf 10939072540) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825639465) (lf 1080973869248479260) (lf 3825639465) (lf 3825639465)) (node (lf 15101272265) (lf 950350790235832332) (lf 15101272265) (lf 15101272265)) (node (lf 136905641074869) (lf 936836692953399310) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8191210140627843104918) (lf 878300894926897196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362575929) (lf 8855392005370522796062) (lf 4362575929) (lf 4362575929)) (node (lf 1013431976446263456) (lf 950360687451242532) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105067245757) (lf 1044925284241702948) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 9597689991) (lf 3244349) (lf 8781695104366632828964) (lf 9597689991)) (node (lf 59927477723149) (lf 774698303697944592) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832771213) (lf 8855446056262632734764) (lf 14832771213) (lf 14832771213)) (node (lf 1080992019110461640) (lf 15570985064) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113810124955787) (lf 3408249) (lf 7674728343549600366652) (lf 113810124955787)) (node (lf 33538930286629) (lf 9150666003643397701648) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728707) (lf 9371954909019137376334) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 7674485122781442850828) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 136350381572124) (lf 10671546515) (lf 10671546515)) (node (lf 12685041819) (lf 1135030259721961500) (lf 12685041819) (lf 12685041819)) (node (lf 104576584825608356753915930) (lf 1004393985898496014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114800375) (lf 765699907515662356) (lf 17114800375) (lf 17114800375))) (node (node (lf 1466531) (lf 927840484519739427) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 927836086473162792) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 1004396186532397094) (lf 1892547) (lf 1892547)) (node (lf 115457101795695841518534718) (lf 846770199171924010) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9740205152083120300036) (lf 3424585) (lf 127554489745446) (lf 9740205152083120300036)) (node (lf 352295) (lf 9297870661063897497616) (lf 352295) (lf 352295)) (node (lf 100949364644900102929465358) (lf 7822347327737772490804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 76974940848136) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435957261) (lf 3408255) (lf 127557308317776) (lf 5435957261)) (node (lf 103915996995749) (lf 98959536488476) (lf 103915996995749) (lf 103915996995749)) (node (lf 729111) (lf 9372063005305799114848) (lf 729111) (lf 729111)) (node (lf 1085498367919587536) (lf 8707601870102859120652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14564139145) (lf 927831144039825438) (lf 14564139145) (lf 14564139145)) (node (lf 35738221977645) (lf 1144001175226744862) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810525) (lf 950360686377500692) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 91269397528596) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11208507526) (lf 131952334995520) (lf 11208507526) (lf 11208507526)) (node (lf 1646665) (lf 116553870213160) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 950360688390766642) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1044938478381236284) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335443) (lf 3490079) (lf 8560036937906308562980) (lf 1335443)) (node (lf 7046897705) (lf 1135020368882270286) (lf 7046897705) (lf 7046897705)) (node (lf 128107668906181) (lf 1135030259721961512) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 950363987596787772) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 134151828045866) (lf 7453250302387237781643)) (node (lf 925713) (lf 9150395787665754980368) (lf 925713) (lf 925713)) (node (lf 62128917192777) (lf 1080973869248479296) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177901) (lf 8781388844198808289288) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422740499) (lf 954852740864573456) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 1080962874132037660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002143725928598) (lf 1044957718224109576) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676543674628493180980) (lf 104463000387596) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10478164998020038606868) (lf 4496818216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 1144001175226941470) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 129757338665068) (lf 1826975) (lf 1826975)) (node (lf 17114816747) (lf 107762072190996) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221568645) (lf 3326257) (lf 6936804524210208047140) (lf 13221568645)) (node (lf 33538124898317) (lf 1135039058432458864) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663115) (lf 954857684640202796) (lf 1663115) (lf 1663115)) (node (lf 108807751456828358694338600) (lf 950373883738456132) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 774698310208405636) (lf 3309933) (lf 134152364916786) (lf 774698310208405636)) (node (lf 1089970077883973778) (lf 9150512881256066826256) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14027399313) (lf 1117015860944044096) (lf 14027399313) (lf 14027399313)) (node (lf 132507192090831) (lf 8560136001704948105224) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12147925125) (lf 98966985670684) (lf 12147925125) (lf 12147925125)) (node (lf 8120639529) (lf 954876376337989660) (lf 8120639529) (lf 8120639529)) (node (lf 1777865) (lf 950373879980359692) (lf 1777865) (lf 1777865)) (node (lf 134705544077493) (lf 6936777490517815869454) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10805829777) (lf 900814494413422636) (lf 10805829777) (lf 10805829777)) (node (lf 1614019) (lf 8855446048566051340318) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1004407181514620964) (lf 876647) (lf 876647)) (node (lf 139104127525053) (lf 801732003874881574) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 130852890460196) (lf 10134610055)) (node (lf 103915460059277) (lf 954842291477118992) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906414733) (lf 9372062976718496792620) (lf 15906414733) (lf 15906414733)) (node (lf 1925227) (lf 15839420524) (lf 1925227) (lf 1925227))) (node (node (lf 927820697673220230) (lf 3506553) (lf 114361826410556) (lf 927820697673220230)) (node (lf 64325255864357) (lf 9372062961325334003728) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 9150593983432754987092) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 6789068428839538032652) (lf 7584211049) (lf 7584211049))) (node (node (lf 10805764233) (lf 138551552344092) (lf 10805764233) (lf 10805764233)) (node (lf 12819259563) (lf 1144046255204073500) (lf 12819259563) (lf 12819259563)) (node (lf 2056413) (lf 950362884998135822) (lf 2056413) (lf 2056413)) (node (lf 1144050661371822310) (lf 1098966279941685268) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 88255274378863047984037892) (lf 1135006073083625524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 1116987273641295912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 950363986120392742) (lf 1925283) (lf 1925283)) (node (lf 1148555359906676926) (lf 1098971778305130538) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 110510650499205) (lf 3440975) (lf 6789203553321033809962) (lf 110510650499205)) (node (lf 516135) (lf 79169132494864) (lf 516135) (lf 516135)) (node (lf 131405666967751) (lf 8265096207105371308084) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 9002677715489687502856) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 88520417992845) (lf 3539327) (lf 129757942218856) (lf 88520417992845)) (node (lf 134702322573477) (lf 116553870016540) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 1004379691844468744) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 91268860657676) (lf 7852679219) (lf 7852679219))) (node (node (lf 972878684649324680) (lf 1008895937332641822) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 68723839311901) (lf 9371720695450234617886) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369941) (lf 1044951121959649300) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 9002776801278559600660) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 126455045701766) (lf 138549404860480) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874309) (lf 138546787123240) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1062965522482430002) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 936853186835775550) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p36616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bd4900c133240146d69158bd9242e1c448da522f913644428dacbd3236a486a916c5950ea60eac3e8522b8e5e2f8439b8bd10e222bd42c1838524362f4a8e1d1c317b21cbc39b8396a4530f445ea52278a6616142d952258fa2488e47988f510be0ee2910c6af0fa5487e1d28597243b15ec8e291fd11d213d4475889d0b4d486e3a9839f23f948663a991fca42f15fc2bc8be117b648562cc91eca4270ccc1dc5211875e46da907c3eb0861483689387aea41723ac474520991da221c27252078b0e16ca902c7af2407449c88851f797a21cc45f0488791b6221a8e1d1c317c62bd41ba8bd323ea2d942cf8bd323862f8c57a8375073e47da8fac3a523e948062c091ff89a247fa8fbd1f516ca160426887110ea647f45f0873117a247dc0998bdb23ff148c272912b222147f62ca878b238a1f448fdc8e923f323ac47b51f78a7207048e951f58b2a16042688711030e47d45f0873117a204cc0cf880f102223ac46d8819110e06ac27b84e4a3eb16543c591c511d223ac40c88f723e706ac27f87d0a3872bd42c083750b3a1d5c3d08bd323e62f6c29c87dd075e2d948dd813317a20c1c3928735238547ce5e987a10eae167457a85810b22148c3ee83af16ca1a8c8f8c81711ea226c2d351ef910a23ac40c51ed8a72474a8f5c4e5110e236c408819ea3d3186c3ed51e78f5e169c893d12711d147963ab859d0c8a17943cf86bd0fb5478e26a87330ce617928f0c18715e9477e2aa87aea3bb1c443d751db8e421cb42f251d99146207a8ebd129033d4756475880ea3a716242d94fed97a60dd48e586a306660cf419a881717be2f4447a8fed23a604a40a191bb0b022f628e9c54102fa474628e87809fdb239c1ba87110e6e1cc45ec8be10b023fb48e28be2a39f1da48e6c8a11146237a8e5c39d0d46471e1dc881711ea217a7f6c85f0f4216745e991c7236e2d948e48bdf073a0cf47f651c98b3a1d5c3ee51c78f4216745e98399075e0ee419e8bdf0a821c9439a87572387470c3c251c58f161eba8e1cbd31326265c1d887db0c36179435e91c1853a2f728dfc54107222f842c1835106ea264c4cb817d030204a409f813923762d942cf81b500ae008c06691bd853629ea8ddc1870d46067c8dcc81711ea20328dbc153222d451e2cc9146a36b0dfc57a51b38eae1cdc8d8c5330f01077e01b81dea35f162c1e884ec8c5702448a546298c5618a428f51ad8cea1b32033c1d30c56019a8c0c1d303f20d2c3ac9180a357146c21551a99082208a8d3c60b09d21d2a8d2c5fd0ca9215e1c48857104d11b6313867508d9468e3058742a3431884460519f80be147a2d6c5070a1216b242cc8c310b1467630d86cca33716142775199812e08b21e7c3bd079d21ce44c8872a32f11342308574a32b0fb421851938f760e5a22ec45d0ae9462e36c918a914f1b64453519187de008a8c7c3bd09be0f328c6c1992311462e3308680a313022407580a6a30f14c428f51858bfe195a8c1c04909d2051a0fec6eb0cad019e03381fca30318ac28f477f8efe14243c348b191a622c28bfc1950326008a8bec58f0f8945ee2ed86cc8fcb1f94002516380c2458a8bcc19306d945de30486a890af234c42b51758dbe18ea8b9c8d31175233e46788e5115d45c61de85f709be0f3a8b7c45b089215d2420c8e3108122de2b78468914f198430986810f97171c45b88e3114d1f0e3e1855f0f9545b630d865691a30ef41e7871f10e2230c46847ed823a21c43f68809026d45ae0e8804304ca07a2460c06103f51fce3f988c0a2d3022c8a48224a2cf0744025860f03dd1a162f883bd00620f3c38e86848cdb0f0403184870c4a0fd2335c66b0cda15d28b2c0070012458e0fd85d30459233642088e311994586337822c908b1fb442247fb905e1fea405c3bf0096183c1ef47f18fe2202a417c8e3105d11b60fd80110459119e236855d08cd457e29f8430a2bb02b48adc8bf1003226440051598ffa455e469886ea2ab0744025860f03d9454e45d915191a6209a8a7c5f50066078a454c7fb10d602b409983ce8fd31fa445485c6a29b025c8a5c67504594526341882f11c622da8a3c5850a5e16c28a2c8f5102d450e3008652a283181c3e040e38a02206c46d889081c3038400880e2a27f30946118715182544f604c8574a277189c33486d491bb236446d88628b5b16642d687db0ade122243cc8dd118a21e289cc5990a6e13242d8465d802e001c30583de8cb719742e4865a9d3b08341008e9ca26f166429c85b2883f1664254843b0915104620f84110a3d44d633a86cea2671e943d185e4a26344640de8433831e008a0ffc3ed07de07fa216c4330a0e10b2339c6730ce215d2897c53f02fd44b629f8180a2572274321c8eb1109190632185b90c8144a6407912791d62272891c5370b3212bc891855d0b5d13e627f84f90fa144962cd83eb0876129c245512387d61664257848aa2431e843ef511f8b3212ec2c385aea23b1e6c3e446d38876118a368c6d30ba61b4288dc7d106d7207c45188fc830719dc2ba41798306142c0bc436986d615cc1b4511982ae06340de46a18bfe194a347c68f0d421792351c597030e4452348c6910d46179288bc191036d44561ce910ea2270d2c0be51118b22148c2bc85a6a21f05340d54093811e024c2ba510d82460afa885c1c903bd) (ReplayFast.packedGroup 6 0x2d942cb86a3102e23d446a889b240e2f6c2cc91cb06ea0dfc5f0879b0b12071453d82b317ba1f142d78711098e1da42968bd497c70e6c1dc49939326264657a899116ca4a3c5f185212527061c946c59725194a462cb81f517be1a8c40b88f51136481c5f1528fa51e2f5c5ed4bd18b2e0eac5e8528f95ea061c2cb81f517be14ac946c57d0b4e226c47a881725170e9c88752898e2e1da2942c43b0911481e295857d0b4d2f5e2cc920693232bd45eb899117c714ec5ed49958fa249042d3499183ea2f7c4c8899517a64a145f152878b3e46da5ebcaf517ae2f8e5f191bd82a647da5ebc1f517be1d444c8899517a60e7c9428bdb02a62f5c8de5285867a0e7c2ca87510a5615f42d3889b114223d4451884f11e6219446f92170faa0ee43b4876d0f221e4c30983790bd649e62e388ad10ba2124141811f86560cc408f82b8a3ef167c1d79116a273050c2774bd98a5a18cc3b64bd783ea2f7c2ca859f032206d406080d517ae1aec3ea88f311f623d446288e7110244e42bb85850b122f645f08715246944e62d89139092247dc5ea52218b2a0eb491045a38a52127c2d1527189b215d291bc093004548a63c5922ca383192c8a685e4a33716543a9927ea29b1a243cc87c09fdb180c0f54bd18f1648dc88749978a5212842d248218b1a13ba40fc85f10ca23d44518817114245340d5468f89aa466a275c86910410d862c384c30b6107d60fa91c109d62f6c29c87810eaa1dfc30e8fed15ea2f4c1b08be303822d94351881f24f2228c8e588fd066a48b45e8878b0d1e2f82275caf50afa2f4c0fa91c10efe0d845f1859509d62f843c5837f242e23cc47a889b24b2169c5ee852924e113ae0fa91c10a821e042878af50afa2f4c1b08be30b2a265c5b286a3102e23d444d91110b4e2f64294858d245213aa4cbcfed132706fc8df468f8722264c4cb868f0f8546fe53d829b17a53fb657a8bd3250a2f841bf8ffd072e2f4c9428be106fe3ff46d591c103ea15047f6878116ca14748df9116a50b2f4c8e08ff5066a2f441c89283876e3ff2940c0830cad49fe1d487d0a4fb0b9481e527591b62142934c7590eaa179291bc36b2459471e8e381aaa38347045b28af524ea2f4a8e0d1c124d248da93dc78b06fe488a93cc37506fe2f842c4879b0f8949a657a8bd306c22f8c1cf8bd323820ccc0fa854102ce0d245e883790772219445188a1222249a293bc85f10ca23d44518817114206ac2a485a6a3832bd45e991c116ca49d6199834917a2495e1bc91caa38315048e05223873e488c90b51c18b3e2f4c19981f513262bd48e0877d0a3a1d343ac911703f2495c1b08be306f20e642ca8ffd07723f441a7885f1fc223d414588f30fa9470657a8bd30b3e46dc1a48bd106f207d44c98ffd202e47041a6864b1fd207ac1698fbaa4e71b1424452718ca22f52913d227102d49be24186cea4db1e7c3ce85e4a4d713643ce870e86c30d845e95269a4ca2f62933c59d0f420ebc3f1526589aa162c277526389aa13ba930c3d109d5497e256843b08c949662bd85911136239c2d486e50f61495605081a0a4a71354275517d91462282839c3e30a52124c2c9857b0b4e41cc44d828111ea21ec23c4361932e264c0fa87570a821df43c08af524aa2d948be925917b2494c26a81870b2e16743d087db0d56186c88a881d118a220414e8bdd0ca21af4362864b17aa17945eb870f07c6032c23d836124bb10d42c58574a2fb0dd41bf8be10f4245f292cd25924b716048dd52598266495e1a48bd0a4ab46f4908c59d037e4842929c4d50b3a1f743f0855f0f3e1e7430d84eb0c0217928fbc3e308f147962c487c4a387192c8f241fd8c3617f40fe51b58b2e030c0d7514d89ee169a0fad1b517c61e848a691b517c61d5c2ce91c313261f6c92a8bd915ea47dc0fa85cd0e4a1c240f58bd1026642bc8278f9b058a059c86251f797a60dfc1bc91f683eb15048a691b517c61d5c8e18761132626444cb9253249a1b042f385ff0c1618343c290e121b6413c0b881df03f23b04412906d080623940fa88af0c7d49568da8be31326265c3918733249a494e5ee829d17a5494626085aea49f1c9439a85e4a3db1d5c2ce87210e5a1e5492751eb89a247aa8a6cbd3238646d45f1914d17b616748f68be115ea47861bf8ffca29b47848a68b6507422f4a8a6d1e1073245328f0d1e116ca46d45f183af229b46d45f187570b3a470c4c987a103220dbc3f1914d037147865e991c323c22f6439b872f17a22f841bd8ffca3c34784925524f8fb6493635e86c10bc9492e2c89111113623d440b910ea45715040be520586f648128f9c59523e5489e47a889aa3e7169c44d88f5102e23cc8f9521d8b2a48728fac599244d063e0c780cd036946d69158bd9236a2d945e9924b17a21cc45f08af506fe47d2925cbd324960de457a524ba36a2d945e9922b17b247d457a5249a2220ee4923c8a111462192922c53d0ca21e128fcd1f91109490e2cc8539240d490644d923f91ea23ca91ec6510df948ee3c59111113623d4479922ca36b46d45e952398f3648c62c7869b0f8d46d68da9231246f07045ed523586fe4712918d22b17b21c44888889b11ea23cc9188bd10e622f84919c78b242f16543a9839f0fa146d62cf922b17b21c4490b91b517c21cc48f68bd117b647fc0998af4a463)) (q (ReplayFast.packedGroup 6 0x13bc290853b0a7e310461d8639265913be9a3933709de271e0e289c715194d26216842b0bfe187c32a49c7938e07d2277c1f5268e310c99b84ef0b3a0d8498b5347a66e272e2c389caa68b160c1c291eaa66f4cdc620532da65a4d0e2c885a6a66f07d44db8c45067e4cda9a0cb7b267f061c9455337988e14ac2c185910b4e228445188df266e30fc3a887690e221c5c617933d8286499299dc4cb010605ec99cc51b08614cde29585910b061c542d388a11146237c995c33f14f71d443b444ef988a31243a789b7188e16542c181f509de148429d85350a7e310461f8c3b0e2a18e453d876489df31249958c4109de4cac6208599136e311c6228c490b0607d46218635266e30fc2c285b3038a4c5a99bc74f0f16165426885270e2a1d9446a88d711ea23ac479888511d21f3c27087ab0d5a0f1433d8c3d08764cc62c384a908c513be62281f5067e26dc6238599266230fc2c284ef0a5a30ec26385b103824cda277c58509aa1d3c4db8c470f16165495c8c2f028613bc388876911aa23d447987d107324ccc99bcb7b266b061c5e853338b3207048db52b98e9e1e2c2c183850e2e4ae43d753318e9e1e2c2ca858309a2149c38a876911aa235c47a88eb112e221447484e509c21ebc3d58197078a19ec2ab84350b0e1304231532f91ae1d92996c8a11146237c97f532b98923114295874f136e311c994c3a913293fb60e88feca64f1cc43c053258252498a3ccc12902f91e5e3cc87970bc94c8e46d8876a60f4c1c3bf481590d22052990c3750f894c7e0a981bf010605ea57ac58915e94c76183831302f94c463b688d5260b23d42ca88f30fa14bee2cc91d2a5930d1c1dc484391a6210a962d1cd0ed94a9e98b8c42a3e747cc27b84f52235495e39883490efd1cf629a873ca4a302e401144e389a2138a53dca7b11b144e629d85891397166492848519036236c42892c0936f26dc29d85890b3216bc2d981c5139607d497584c1136d31561f1840e986314ec88f49cb83ea26dc29d85890b32474c2d781c5151a13044e3c2b11885271609488218a6620824dbd2c526224bec0fa8541136e27244e59257186a0e44398834925920abc62b49b7a5f64c7429181f5258a4c442949257263e15044e289b7138e0d2489c931b18a926de98f85410dae26dc61891390eae31524e2d2fb263a148c0fa92c5262213dc27a852924ae4c7c2be8541030e165c1d292a711ea20344e289c722720abc62849c783ea0abc61b49c5a63e15043cd8c310a1e4c1461989c7138a0e441a492c8986315043c0877d06921944618531f8e621cbc619531da58a47c498852e38f0a187c28f51eb826647aa8f8c57d030e47c24dbc79b136a26dc61b8c390b3a1d5c8e487db25c64c4e989877ca6371d5c3c051f18b2e47c488a52578682495a989c6eb069a1f0a988d2c518824bec0c3879b0a824c4c47a881726214c66041931785622a3298ac133033d4c4e2be880d1136444461f84d50e5e4c12988c5972602443c624839923914c3e24f849918764c368928c3ca6170b54167819e8fdf001444c87eea613226c47a88170d451cf639e9138a29707548a54b6589aa16345b252fba57e4bea983c6eb0f854c162c687c509de0dd4981c129033d4c062cb83ab221d4bee97d8c40a5ff1d4419f876ca5fb0d2c0bc52fb988a4b1497ac57d030e165c97a92f991364bde47a88172517165c94552f58a56169a939c3eb24e54bce21592f18a3605ea444c8a311113aa632d900e9d3f3b2474f82071d514bbe47a887aa5db1e6c1c887310f894bae15782ad15214ba601c80bea2c307548b052e787524b02972c589252b16640e09294a5c71d5c8f692e18efa49ac8e152df8aaa151c0cf482189aa208296ec4f709ea0cc296dc4d10a4e04cc38c858109c9498626a9260a5b313548d752ab8c7214b403783e3092e103a923c591240e491c95551d18a16474296bc58f25ab1a6c3e052d38eb219143be52d18b1e1f02967c58f0ae94b1695f92c4a59b0d2439892c98f864b243c048218e5e208289cc4d50b1a44e2456c1530b3e06fc0da818102fa033445652cb89ee13d496052c5a58a2dea964c6950d1249a2962c1f503224b14963c29715194b160a981f503e6167c4dd81bf036a03440fb8fd0a587163c3e348ad827246fa08fc5c7023e22b442e8848a58307cc19852bf852a07d28e3c597238d4af626a9138a5771d3c3c583a324494ae63b492a3a54623a288dc59522354ade8f38768a44b165491252b58f160e1438b8bdea5671c443e152b1887615d2957c13b00454ab639385e4a39f14ac8888719239d4aae1a192a986f20ee24cac5910af61e2c4ca52a7902e23cc0d585550fa14a9609985810e3247aa951c8eb11ad4a8640988a311dd446e88d81aaa53f14d40be529d8abe15841b6529b89a21c5427252998b324a5294bc48301c14a5629d85b2a52314d4932528f810644b28f3c64311ad46fe03e807900452f863a791fc97bf1644295857b23cd213e47a884e97bb48fc46a488d91ea22342804bdb8eb61d742f24bd590aa0e325e9c55524592d9629a84ee94f7236c53d4af58b32131c29b85ae94f7227c2d3486790d2219a462c8fb1103231444049938d36131423449918e7a16343e241f5a37e26440fa8af517a64a440df8b6483eb07d45ef8bd3067a264457a87511326) (q (ReplayFast.packedGroup 6 0x164c23c44738b2611ca23bc59308ed07860e481e083bb07240ee484d90d22132447c8a3111d204e45188128fcf234c3f3480791a6201a3fac8d30fe921b6472886c904b2394412489791ca22e2381c8db0e05224646d8890912b236c46c489391d6224a2abc8f50aad217642e88b490eb217443a47f791321fda404c8c310111f9647187e48e07232c381489391921c0a2e3c8ab0b8d155e44b85568a032254280489191221402447c8930a011fae4478500800b1fac00247e78fce00122d1c5910b4545ce0a681ab8b2e06aa2d2c5910b49049617a8709024a0afa8b8c5310b164982890c153036d1f562ca87d4a22b165c88a487b8b3a21ea1b0c59906c1447e29f931ea23316748e95117806a45c2887c1d5233123060e988c08c57075431541ff83a607fa886c62722693bae2ce912083e307440f841ef83a207ba1efc3bf07bd1c3e26c870e824f136c09341eb83a207aa0f6c1d103d907a60e881e88b6b16642da45b38b3216ca2d8c5990b6116be2cc85ae83f7074c0fd41f983a607e20fbc1d303ed13b626a84ec89e31354278448b8b36122a2dbc5990b6d0fd61e083f4845b0754116448d8b361232244c59b0911123e2cd848e8fc716743f147db8b3a1f6a3efc59d0fbd0afe0eb82be9893075c88641bb8b3e06ea0dac59f0369311e2cf9116836f167c0db41b98b3e06e23eec59d0fb91f862ce87e08b4f14dc2d34c438f2a4722620c75b24d530fe0e991a09877167c88c4c2f82a205ea5bdc7810efe4b4c3aa91c0951b14f43288782837b167c0de49c787da147a4dec1a90aa611d24ddc3eb096610c24dcc43b08d123ce328877c91d3063c01148c797ba1da2442c4bf085521ee3ae91e890ef1ce4393924c89df1a245ed40fb83ea26dc27780fb10ee221443d48a18b360fac28f487b8a66135443d8c2f0e6e050c3c0877f09e21474210912e90f721ec6234885936e311c2778349185e0e141cb887701f614cc26a8ffd02ce46ba43bcc3b10ee13bc07d8533110a30bc39b933c910b26dc62381f510f70b041c28397066e431243bc87702c226dc62384ef069230bc1c2839701f614cc43d8b7b030e2f44624859d230121ee0b881f5037e2a340378ec090ef26dc62384ef069230bc1c2886f872e3ff2413c1f31f85205e0be8181027646fa0c7c59f031d065e20b851e81f713bc0cb80fb0a7a447a407c3c50cf6119a374c71d104d169e2cc8587097616c207dc197188216444db8c4709de30fc29185830a7a169c44d88f5102e03ec0fa86e9025204cc6178349101e310c4378b7b038e061c041912f02920e9c0d5486f8252054c98c817e901f13bc29e817d02f205240a9808316f62a340c381a9018a030498646e9988631042918c470b0616442d388a11146231c44e88eb110a203c44d88f511e6205c26884e50e221c74617887706921d5c3c1862f0dd22dec4dc91bc8dd31e842ce85910b06061c0a6910f033e06a41cc87a901821f8c98786e881f731044db8c4709de30fc07d8196900b1a0c3c3d17310dd03ee3c38133185e0d2409486510a46160c2c8853d0b4e22944348805113a23ac474888509a226ec4de87850efe4d2c28e85150a321d343888c49247605fc4ca84e10f162dec0358083010201ec1cc83c50f5e2a3489884290332030424880fa8f0f194429185830b2214f42d3889d11d6221426884e50e221c7461783490f0d065e2778541187e065c4e589c710f530f638e934490f730fc5eb8196904f13442c183852411065e4db8c4709de30ec62088271886160c2929343113623d4479881703ea065c43b8eeb13724d02374c6ab0dd121de6238c410b2231243c5927f266d065e4db8c4709de30ec62088271886160c2929343113a23ac4748885101e226c47a887b102e127c0fa859109a2139427083c510ee16743ab87a11dd6065c3d787b30aaa154433d81a10142119c4dc8b7b038e05340d584ad073230f43f183e30d5611ca0cbcc4303ea065c4dc928b16f53fce30186569dd746f49a04877988e160c61d85251882310c9a1889d11d6221426884e5026630bc1a4812911d231243c587af033221dc7f989b9837e4c5a43bcc3b1886127c0bc90071dde042c9534827936e311c2778c3b188214942c1882718921d5c9a34827988207d44db8c3b0a4a311c2c185910b4e227c46d8877113623d4479878b104e26e47f985910b3e06fc54684a100de087c8db49b98f16164491d875316f61f442cf89b8904f26dc623878b188213bc61d85250b0616442d3889f11b621dc44d88f511e6209c388871d185e0d247758ff30b2230ec0fa859f037e2a34250806f236e18bc3c1927f8e9a49fa8dbc525081e0f8427d83e30f9e30f435584ab25093bae1a4878b0b22365491d875316f61f444dcc399236d209e4db8c470f1631040fa84ef0a4a160c2c885a7113a23ac4748885113623d444b86d709a226e44dd87af09ca13843d58385032e06640948131078e30bc2ab86650d0622ec469882703c63bac96381bf1fe748ec5bd4eeb86923fcc77581791f621cd401c81eca4131ebc0999208a30338c40fa918103e641b29a5c75706921e043c2872523854d1e2ce85910f421f6c3ee86c5075e30f45bd84930196061c0a685a5244e06a299bc7110e3a1e041a48c2ea65b18d497f4c45819a034401144ef988a26dc623858303ea) (ReplayFast.packedGroup 6 0x147aa4bc61f0c3a147aa3fc57909c951562ff9454a4fb51fca4b927d215d525e16782d3209d51fe830947f21cd52563a99305a60a1692a49c60904d207c29d0c5792741524673087a91cd5231e3c588c70fa1523e3b4948da39a1692a45c0c51da552263858c48a90f00241165485896a16d2a41c26322c152062a48547223551fe16590bea8fb08a42f2547b8a4e1c542bf93a0909722244254ed39da603cc73c5479894a16a2a3bc57d28eb14ac9fa5473873a05342c883b8a8e31f743ef875b09de4934a37c73b0f8551b634d86d2a8d71b143a55431829a50c2a34d1d503414c16982889aa8cf1e54918512ba2564b6aa32d227287d518e2c7869b08c551868a29418a8bf1c543b4545d8a7a1944214545ba832476447e83ab0ea649aa8f7c1ab23de1392a2cd20b0f5d515e04b80229173025c45c54558bfa1f0aa29c78b0dd1514625f842ca2ef19bc8bb544f8a72272aa26d39308f1512e048822ca8934dec44d544789561232a22c3c30ae9510e8be9110a36b0eb48da5441818e11e2a1fc5790b4950f63628488a877451444d88caa873489c888543786d61f52994c753265150d630d926ca3371e2c8cd54338c3617fc2f25431874e46d2a17d26d0fb519de33b809d045950b6429927523b22f4e47c8bd2a857010c0f854298e9e1da2a13c605284b19a42f254238b8e21cc1e554218f420db2a0fd15907954eb606293ad08ed47ae3c591eaa83b03140d4541b90ea20b2364c6c90d8e1792a08c7db0fba1aac1cc941108f150660c39300a7531ab43c5923f27521f4c06083990375505e0c381aaa82b0fd428f4bd78a762f5aa09c4e123ce1d929f2c895264622443b6840f02920ccc9f25411910613ac0d6540f8e3a04cc1c28f98a81b1d94a05c88f11bd50260a692290ea6224447c53afa75e06a2a03c58925d9501606181aca80717fc35094018baa1d0a9ffc14d03514ff629d89caa7f710fc23553f989d623829fbd3dd27eb44a49a153f391be4fc68be9342a7df1c1c3a153ed82aa02129f5c08d017d4fa644a8768a7cf146421853e580d606029f1c3eb09114f863cb87c0a7bf0ce453d5319a3aa482c98c52078b1649942768711078a481a9eec187033d4f6e8be85a889df1a5427753d98eaa1c3a9ebc5090a3a05ea9eac69b27a7131437e53d18a3a05f29e7c57108d14f3630583dea797034c011534da69a13929e4c3df0c0e11a29e3c63925fd4e6e2c7869b27354f169ce87c8a7871c449e0c69b0b1e4efe3cd83910f911b4e25586d2961b1d5c3c240fb81f62c329dec79527771d5c3ed53b98a0e146c0bf53b78ea64cda9dac14903514ece28e8180a763054c0c053af89fa11d29d6c55303514eae21583c509c54ea691f92ef0f161ab43e784fb08f14e9e26085b48b6714bc2d953a58a6e131c2db5389878a1c4492952d98a62163434d84bd25b20f449c4487790ee1bca9d1c61b0d9d4e8695b84e4a73f11cc46287ce88134c8c204539d8ade11aa9cdc79b0f814e661d793978f421f729cac7dd0fb60e6435581af08ee4e4e440881ca7231e6c2ba538f89fe1da29c6c03f0072119a9c5c5890b5d4e262318467087e4e1e02080bea70b10f42f25381a5de48fc9c05383a5b61c6495b538188e64dfe2a887cea6fb15543e8537ba28a48fc5e9cbd326014de622086bf09114dde33085e90c7a4dd63418897912e22ba9b9c78b26e31d3c3e747eb89a210c421683e1078a1fac32184e0a6df17543a0536d812e452a4dec81b10fe26f29b5c74f0fa14da635d87d4a64b1c449925367a5a61e5c3e25365887e11929b1c74f13294d861f18474a6bf10f42ba535da3b206ba9adc5390b5d4d660c881bca6af15e438a9111225613829aac7b90ae94d4e2be9343030e4d4644d914503514d3e34d86fca69b190c44e9342a69715e438c92e6a68f11e446287d2a68b138c3219341913a169298bd3170fc54cee3a793378f161f4298fc19103694c6696f87aea62f1aac23c530fa3ce13823a5c43b09111d163a585cd0e894c3629c85b6a5d7154c23a52e78b4a44ac27252c782ae049a953c62703f54a1633986cea4ff1e543ef52778fde171a939d1d911fa49ae35787d4a40f481c3b252618b0a14bc2d752358a624b62904c04b0c1e07c2903c4fb080d481636287950fb547fe43b87daa3d71abc3e751e9a34202a28f1c43b0915474e35783a90fa947062228574a36f161c2d751af8f1648828d0c7e70ff946664158801015d462e1f584288b6716142d95181807600fc276405d80ba147a8b4c3db24a545961f5842aa2c719441e8842ca29f1c8c8f148a9877a22a24dec5931379205e29a8816a26317cc8b44e9d8a824d2a4cbc58123d523d62bd92048b23164493b481f8b22207a468c5f711a11fb616487ec91d7167c89848e58a7e4cea471c75325cd236e2bc91fe91b312c493948d385424baa465c591132d077e2fd81de9193160c91a48c38b22481a45cc1d522c522d62f4918a915717cc1e7446d83aa11b2451c20b1d3922660ea916490d307248a741ad8b2e06b22d5c5910b550ae60e782b8844b073411243cb877a0f2a1e6c3bd0799078e0e481e288eb164c23a44e589a21392270c4d109c116a62c885a88fa316543e841b18b2e06c20d4c597035106be2cb81ae8fa716543e947cf8b2a1f3a3ebc5950fad11ee2c9847a88f3)))) (q (q (ReplayFast.packedGroup 6 0x557c1b749a78afa14a4a7448399a22343c0f281d1071e15942cc859f0ab2141412e82270f9234b417e82bb06be498c69881c71a72039c01188391356259c4d8923b134d34e62cc85170b3e14140e3807902fd34c66cb83b31b3534b62b385650b3a167c67f4d11871e159c2b2859d0b3e3442687c38f0ace15942ce859f1a1e344617f8cfe9a1f2be46878d109a4b1e2c8f94d118b322fe42ac850524c62fdc291857d0b3e2da42ce94e91801343e2ce859f071e159c2b282fd19ff0ec41b648398b3a145c2828a8b136646fc0bf482580b64a9a131c38f04c6166c2cf882501ce03bcaab4825845e098c16095530052077441288390b3616742cf8cff0da21b5c15a8d03076238f2683c4050c79340e2ce859f07460e845bb4cff9b1e399a131cd8f1a62166c2cf826304de09b4681808d19fe0394688806104ee343a681c59b0b3a340c89d8d071ab209dc6ab4d0784f63642681cdf104f6359267fc59b0b3e5572131cd8f1a06098c6a38cff0b3616742cf913b1a720a0469680972a89340e6c78d3104ea02446818d252ac23594142955f1c71340e048859b0b3e36846b18d0f0502340c07080ff1a0d358e6d095611bda0a0413f955f1ac555862cd859f2a8b015c0724dd78b3616743684d8faac2375c1418289050e16742cf8d8f0762358a6c7c59b0b3e038407f95451b1d375e6eb9560aac7184c31e4dd78b36167c13e82830512375c6ac8061011a0392ab0cd3104da0a0c1448d392a8a34b2aafc59d0b3e0ec2aaec0fd01c1556e02d8022aab30ea41d38b76aaaf03846b555558b36167437586d0aaa734c46ea55518d2617926d0c59b0b3a19d46d0554f8b36167433a861b0da955360c3857d033934c66988d4caa970bc40bf4d319a6216642cf80bb038d50fe291943eaa931d4c29189949b43189c36a4d918502375a6a8c7a9160d34c6698825b1b2209f46d0827b04ee3544a818d8eaa8f00bc0ee55458b36167c04b806101c90cae2a0878486530cac27f8328aa8700a488555418bea54fc8a9d1530d0549be33486270dda49baa9fc02f2215026e31383bf03aa452c3cb809b013a4b3a2dcc5b90b7e1a0aa9ec8750ff154ee29d90a5838a0d8281bc6bb0fa53e461f1849308e93e2638482be9edf3dbc7c8904105a242927b7cf6f1f120b7481b4f6f858a0b1c7b755399ec23eec16e8ff4aa6f14cc2c6872f24a51b0e36183f1091154d62c5843b09561a5c1ed8462aa671084300803f07bd54c62fe86050ef954be29484930b49025609080950045229e2f488a6a70314a41f184930d7616ac9c0889aaa5b0184a76476b8ea218e43b5552b91f623f4440917d08e613cc2d255298a6a01f40a0817aa02314a424f9304a0174044371900aaa4f0974a835525801a006c05f55238c0e182c3e15521842e3a6610682211d31547ea8f904f048e3c72a8fc24504963bea814c60d06161d1a128c4df182908fe11f82511e0608f477a4251848640a211fcf19209608ec8474239847208fc128902c84733c1411c8ef6aa3b1bac8d2551b807a546630481eca5cf148c97354658a465192962c33f2589545e25485aeaa2b18340f542ed8e320bb2814c255205151a602181e8a68351a440c51418b1a1ce48a09252a25344a40d0484da3aa4d02176d2db0266222c42682eca0b740bc11b905aaa270b4c7d455119df6093c82e550f858a3eeaa46d48d0ed94b162958635258a4d0aa86c3372a1707cc7e052f78afa061c81cd3dd25ee2032812d025046e08c481c50818032051a812d08104924092a84c093008a02fa7c1cf832a1240ec1708f66aa130b7c16e8f8c9f0742a47c182e920654a9629392a4aa0f18240f555058082051aa81c62711810696a53910a8337066c2a481a4aa0318743af54ff8a564d0aa7ec58d0d2a1ce43e054fb88ee53e62a285a4a9ef036406b8022a9eb1c448b854f38ea22e2aa78c047009613b2a77c5d70bba1b3aa76c1fb0eba189c3f154eb87321aac7755481829a1d4429583ab290253a6a24934288671f1c21987c4a69f12f49a7432f8396073c19754e7870e0682a72c1d703aa0da2a71c5850a5e13b42299260a9c32074440881b0b2e03141f188910a9611d2a6fc55108e5537638494db8c0a1d0a348c6910f8d50de1d59437283153668ec9418a3ff04a491a51018c5207ea022c041008a13b20dcc6332201055e0ab81b888671e5427791fe837331140ab81bb0372056421954938086524aa6bc08d01bd53560c394d3a5f24442a1cc14d030e0eaca1c81aaa9a306440dc54cfa28a4cfaa66c3f301a6122a815c2492055532e2ed8746a9931d4c4ca4157831a055c0db48db8e3a236a9a6c5792699531e44f9342a98b0b3c19654c3a8360f2aa60c4cb02314b1e0c692c6a97f4be49a154bd8b1e52c2a5dc63d00e652e63fb88b2a707149c9c154b78d3a1f1aa5ad3e9103552ce35687d4a9631a9c3e354ab8b0e52aaa05d40b0ed94ade38a92b6a74f161c9d354af8a6e13242db54ad8d3a1f0aa55c4c30b694ade95b84e0a953032ca26d44d0361212e3a2901685d7139442582eaa94f45443fe54a58e2e1c5463f54a38d3a09d2a4fd49f0462091c1228f02a93f527c778824b205152861188249048a423aa4fc23504663bd2783c231048e3c1aa4ec047293718340f854998a8e4d0a211c7d524821692209c4230826) (q (ReplayFast.packedGroup 6 0x149c2968cd0ab931c4497355c78c864a6a0f8c60903e14f2e06793caab8b089c1b755c3a2ce10b2ae0c60d03dd56fe25c848cab7b4514a184bd390362f4aaddd091048a40c2adcc7950f8d56de2cd83eb230d56d60ea826e8d1b1a342f2552b8d7654aaad9c0c5282156c63c59304ab5f1c5438b8c80a997172ca6555ad8c5e10c2ad5c555035956a61bd83b9238e21842aa95a7a41656961bd87170f5d568e46982a703e9568615782a903e9567e1d291c70aaa4892aced145247e06b42aa936aab37566c38b871518c9566e63687191971566672886df1cb5565e1e084d70a3d565605880b7004530be29a813b185d4c3e293930ea1330aec093505ba0b609241189098824f054409353d18a124f42ac9c15500d15646a8381eb0c1a1f02978c50725e101de02b8039010901d64a5894d0045000603a800100ed1d9e3b384f50edd4c3e987876eab1f055403d817aab1b1d6c15f55418a9a4daa9eec4b70b62141c285848b0ae206d29a5c2552a811dae19f876aa58b1d449624d398a564d2a47ac71d11e9303e6078d38a3a71d4c8e952e78af24b9a9abc52326ad1c0e2be93dc89a7134c381489389a6224aabcc59d2af11ece30587b2aa3b186ca8e55178b0e545a46cc5392635077e2ce88d8839307240ef48ab806222aa386c70b0bb61754367870d0fc54d162918579268937be2978deea93b0c54a4e535b8b124d6a4c8c3911321562e15e8c40ab130cf48e555878a4e55f2ac2c6ad29be1f4a9fbc13327ed560e3c583a523e556063ae875b24da49343ef518789aa461aabfc49307c611caabecc3d0aaa1ba2967c1910b3e1e6c967557b837e054c0c0818f237d4fde2bc852327ed55e626b83c10a821d5c28f4ec9877e0f042eb85cf0a623b22abbc7310f8555d69478656aae71314232557191ee482c3d55331877e0f0c998556f8a5e16149295569878617741e085d7096e55a2810c3bf0786161c261846289930efc1e085d70b9e14dc2648ec98caa10a274fcec91d3e084410d9020aadb12fcaab556b877e17842e7853509da494c0a18742a1eb056c28f50f3a1e61b7487a55698d9a12227cacf831f2a0b147b950758d9a123a82bc5730f8d3b267649075040a415aab3c4cb2aad228ea9088a3203e085475355658fa2558627f81aaaabf1314a31425383b208fc129823886cb0d942ba508984620924844518b8b02462aaaec4ab28c70efc1e19462aaaf0efc1e080830a7e10aaaa9c4b907860f04a1e54838d3a0e543e1545d877e0f04a2e54658af244a4a1f5449898a02fa92dc53309d947bea3281aaa31704cc0c391ee9cb30de472c511982a6147a72cc13324b538a6398854106924c6a6fac4b1231537be2c284ec8f6713a41ef46718c3619c42f247ad8f5a151c3d94dcb8a7644626ddc57d29d136c60c38d249acb16a491381ac9ab315ec69ad4490b5134b627588ff26d1159671c8d0a8ab330041d58b6884c7098c01980fb0ab234d42b28dbb046609346d88d2b1b951596131803301f6156469a8245046238a46958dee8ab334b413180330ab207b4023803d1cb115662b285590c12183430187c51aca35645ff4ded97fa2fdc38a8bfe8ac7158c2ac8425084211926b5c00700120392626cc4d0d76317a688c2fd06d92ec666686bb1959159e06180c7176100ce2b380331a2135360eb81d506e134ae04894828acf35342cc859f0ace0d3c6d58df5038e03fc13d8d6a8acf37b4019c5671a56098c0fa80331baa091471a41e1851e07d2019c1e106060c146ea80331b1138a671482491b7554660219518aa9f172c0f651a98a4653a289dc603008607b26a6cd4d2abe37b26a6c56704c637546a68d2b2351159eaaf85670aca0c0c89d4d3d8dfe0ae269ad54f1a7a091469a554f848e092c6dd5545842e46a612381f483c30b04181830505de0c1c6ea8d891c0a39ac37f811d0bf20ae48d481e09a3f347c0f1518d8c0638f272cc5170a0a05fa71ec03d03d937b671e83b51c35371e2fc81e3023a1bfc68fc82310820ae2685cd0b1a3e08546e34d0b842e342a6cbc02d2319364621280849ab3386c10f8e589a6334c40f14d119a2238d2695cdab1baa05c410a8d2a84c70e3c6ac82631a5b0bc46964d6385fa0dc2131cd9704c535661318d631b2237b41008d589bdb098c6f68d9183f207dc310805b1b22371c685c2211a15364610b82151b21529e66786bb195d524631381f8a2770bc41b64e4b857a1c3a71cc62103f137c603081f69bc719843414dcf807602126d7c05b03f5366e02d81f69b2f386c10e821f041234ac72c8d8f1bd93646695805b03f6188472c4d8f80b618840fd4d65a92238d26b1cd6504de553c6d08d629acb166c2ce95552276358e6b18daf042e378a6b1c20d0402371a607c59b0b3a303a6accdaf0506373a6abc82b0fee01c269cc59b0b3a309c35d8c0a981f1ac46074d0381d220e6028807084c7355c69c8839071e098c050826d06be340c71e4d579aae20e41c78263014209b26abc59f16d2167460083ad1a72355c1af8d9a9aaf20e41c782630142343c13a869f0b362fd42ce8c010d76167c5b480cb0b322fe45fd86d1093235940838e4a9a8f14a464d4d39871e34b2607c6af181d34c6a5380a69a230edc70d4d0f8b32167c0e34839871e159c2b2859d0b3e20e41788cfe90730e3c2b385651072) (ReplayFast.packedGroup 6 0x32a29dac8e5276a56fa472c0052a761d8426285132b7e59c429681432cea2fe4b3b88e50ea25a0ab3ac52d2cb9569e99188950a5a1d9c3b2833309f6569ab38c1872cea3272adfc761098a144c2c5956b09aa54ec002966d128214ac2bd8751164259c458c871706724f7ca4788d5092648fc591967d0b3610ec36287a10aea56fc3a581950326018c28d9529004559c63a8852b2ce22be4af9c8d5067e5a02289d2350282050c28954518d3e09d2289d17128a2144c2ff95f2aca7166c21d95350d8644cc2ba962da99a45fa289c5350b16135491a83d1010658b409d842b0a261dbc049843f2ca55a1e1d681aca61f4bc40bc842b06664c3ab42d2ff2d072354b40c84f258159fe594863515f159f69148b2ea7ff03049ff52b78ea24adcb3dc33f15f159a66178022a58305341d392c091cb4f1c97f8c9d0c5e23929dac0050a5658a444d889f228a22540c38761069659ec041928f276a59a2b3dd6732cf331849e38be4acef0cfc5fc4851829a0e9c428928aaceb14ac97c9628a76b03049da56738e2e4f7ab38c14315f24bfc9e3862f11ca2c82b37c88309d606a2b36c005164d478e25691e2accf028405d9666acd7132c21856698996045ab33c1a12ccb0e1c07d56638ec2196c80796618c6618e45fd565f8a565976b14965ba99e226ab2bc751029a2232a3dc5d30d514bceb2b88dea56f14fc2bd852b28f64adca478129078a12449795639868a58e2b2ccbdb0a3d47e699d91f92b9d595e8be963cacab0f74232404d87060132b29c4bf07a211928cfc063233d594631a8b06a8bf149ca2f53c78a5a4f1ab26c4c502315916a4c936aa133064c84c5617871e07d29e4d3c908c9212e14d829d15b10016b2280052c9a14ec4258033034e585c6d485b7096a18a4b27c0e11fa20a0479c564d853a592e14a8c24ac93130c8a35645ac8a0014afe5645ac8e0014b22554f8086024412d954f0459233e38f88cf0c79591e98488c2ac8b0a5458356198166044aad0c1492c310016b0980048e5713142334005ab5e568442582c1000a2d2c42595a12b5e14d426a8033160218a40f98fd08e1f1cac387480f901e1eb2b21c43b095a11a2b12c5ef03c5568e29d9616ab43212c16096252c260012197c587098216c2002c7150afe149c26885970ea20cf41ce814d2c0a4adca3d88d5077a00d48a2884f111a44540d7832f0009234e46995a32b422a12987c3c5261d589629d85b32c26169c2c3953b166616c452f84910952589459f45bd857216f40f156418e2a58128c0c0e11e71013633f87ac808b0f648c0804529e20132b1fc295160506260c486c5096a15742af84890a321f6ab1ec52b2c51573e2bf95ceac7709c48b38466ac7318e43b3545187a2020ca2856378a1a15d29a4c4430ae9218e8b883d1010612fc9a4484b90c6212c58ec29517dd212e431884b163a56be29595f72c51212e431884b274e58dc14e95aeac6f451c2619635853a58ce14d8a9c90971d842d9884aac2b12a42d85413a2ce09c246ed17f0ae91026204889e90c756a45eb834310c6237429694132c2958be1678cd38ea2053466948dd8686237429594138ea20e740a6960f059e334e196885322fa4764b1748dd8e22334c8b8941290c756a45eb834310c614b446e83792c622d5a46ec52d073a581446e83b890c756a45eb834310c60de45ab852b2c63581446a88df228a45f4b17d1150a924d0a431c3a10772217c4319145112a4e3c0d780c1019658bc2958590ac5f334c8928cd4ac571d142b7855f27de0f6cb15562d8ade157c8b883d127de58ae3028462ac5315ec9a156278af6523e295948eac4b03142968751073a0534a7081aeab530e841bd871706860ee44318895271e56a42a491c6a71f13dc9c7562388fe147a8d1c4ed2346498ab10d2a10341587e26586fcac3b3a5cb0dc2151f75101e319852d112a101c27d8bd8ac2b58545ab55f791364514427833d2bed58661d081aaac2f13342db561586f2562258ecb1d2c270dfcac454b58d461d4419e94b4abef1d441ce814d2bed58461a5928eac1f14ac19e9472ac1b0cfc5f9560b867e2feab04c339152952960aa83eea827504ca528c88a7d30ccc9f4560781820442ad3c40d00d605e2a42d0b11f3a0b4482954138582529438c8ce0a713149ca095191a26615d2347c52f0d1d1dbe1e091908b5b1aac2444407912a4c8c3b79389080d062ead388d683131b1425a94850b5a16ba02ac231209d001602a8189031600144048134ac0b1d4419e8768ac070cf40a691c6ac030a741478c56abff0a5414e8c1aabfb0a5460f55fb8e2a1ebaafcc3b106dd57de0d7828106611ce639c9262a96f1e54a5b55bf8d8a56faafac5d12be7178c3a155f18232120c08855ef80865702a00c5c9280156d60e895b4abdb173c2eb8654abd7175c2f0875f2b2d194e2e785d70ca557a6a4b8652a0eb175c1e085dd078641d2af3c5d10bb21952af2c08d2bc7015c06d54c181065302af0cdd51b120b4470255df8c6a403aaeec6ed0fb5576e18495d9808e07baaebd42d07560cb2aeac65b1fe118a60fb81f900ca18a28c3d23f23a50fbe1f791869ccf091482e4c0f981e399aae9c1d103aa09b2ae8c63321ed0bce09182f3057d573e293929aab9b18240f750ff8f5243faae5c0c508e955c63c5957126751416282857499a3))) (q (ReplayFast.packedGroup 6 0x2254ad6411387f21cf406783f70b1e069c262869b0fd6044c2338469087610fc072865d277d1fae1fc87510d36033c296858f01421fac2be885326864efc094889f0e224fa40bc47eb8a020fe439e8b250af205343a8869b019e163c2cb8af90c721fac95b4863891632a2429c57d27ea55323f5c711277d033e0679099097e218c3b08876819f426425f853f0106214c431953b0a02165c06791ab197a32cc0a685270b021fac0948bf90a4e13443a886351d511fae280953b01061d440bc8bf906661faa8d5c0cf030e426404184bf10a61d84295857d2686226c44e914523aa46ac094954d01424ffc08951ab810614fcb3a84bf2ada563c0bd92f1029210c421581a92bce0f5406096190045033e84c80830a7e0fe425f88532a7614042cb966d16522c9c2bc814d019e04a43a8852709a22ca457c967f1d530cfc996940b11ae0f8432193aa819f149c4a0953b164e020c29f9675097e55b4ac792f115f210ac99683d511be008c8be80cf287e12645914da789323262429c8630ec2131484c885310ef14fc041834b25fa4a3c28d815108560f540a34853a13214fc04183f9098a1a6c431953b0a02165c42988771b4e330c65983ab029a149c7548bf89b4f1d4429f808307f2163c295857d26864efc44f8711112a1da43b283330c5e4ce494748778f2a2394a338da7062605e2431c7610a6a21dc4319099aa76140464e852b25262c8243bc53507f21cf43b084c510ee020c1e8842b0a36584243bc76107f2140443b953b193a3294295968290ef239426294630d3614d439e858f069621dc04183d123564a3a43bc9e3213221da91bc51102aa48da1f8c3f10a3d44ae8959110ad1f0dac0d8568da92e1952b45cdbb18dd5a2638893dead0736ec590568198824932b3eccd1237d4ece28493b2ab5b4f1c57c4ea9867e238c4278ea911aa0f84ad692fea51b14ac94656778ea20cfc960567582a204e40bd56718d5a2c8a429c3f90a0259b429384d10b2e2c84041853f099605343a88af9067e4b04427885311aa223c3b683e12b5959b639e8b24accf32cc5fb857d258959961ca80faacc71e54a7e9580acaf0fdcb315581ab021f72b22c4931955581e7dd82011fa156fe3889604a76b48949da83b8aa83048c9f9c047028d4c0e02487b2a567127c2d54ea98e9e214c93a888f11f255025eac8d52b7e237a58dc84117a922f642c88bc8a030cf49599303030e0a5458d852d07f2165c9f996070ea23aa43198c27183605341ce86a30b1214ec2d8911b09d612dc2a6850107c6302a754cb1b07ee1d849598ea8ac0f4fcc58d92b326060a541fc8dcb18361d4435193f917b14ace1fc9303163614b4ac486a306ea0df440d89b7112a1a749599604a7e7591c98153118e9e4c443b6854727e54c463a79310ab8f163c05d86a72c85515602381e8a1331e5443d86590d2a17fc3e04c038f2a300c807839110f6515432c4b1baa762c6a102ce971f7608147e84cd18272426258dcb1b0ec233441fc879b072248c4aff40cf819e4492ad0c52b2b8d2c6e58d93031186226c8a2889d23aa061c04195a10252553405083a12c0e06b2ad0c1870a7e56840bd5303867a3fd41fc93032c5f1d841a555f3829a577e1ce81aea6071e6c1c89231052a0a7458140458a7e05040224cd1867a300e1a58ff496370fe458d8c03166931c69819262980705343a8839d067a56243518379103631c444a92750e7a0cc4668876d041a300aae3c85f10ca56fe91f917d2c8951ae3a791ce96370fe458d929b2c8e503614e8b3696374ae4b238b1aa76b21848ea92dea713489c461530f8e221a3a95cc3430a560e74a39962f2c614a6e1c892389b4f4b5c183923091cb1e5496b47eb8c6a5a12289c7512be64f1a1fcd53b000a0fe466092f516590fe600285970a26134438a85272a7623946d38cbd029a1d441fc84ad097e32a464e83e30c6650321fcd53b0a4e1c542bf84d10fd6327431987652712235444683f9200d1fae29387150afe020c29f87eaa4531b4480a4da791ca369c0c385130a4e1c542bf800522224d5c44e83c523aa190c905966725363bbc0cc87ad0cf6119c25f93b491cb369ca9d85130a4e134400284c5261e4ae44728751245223549e38bf8a45305342cb923f111a48a41f083e328d6330aa60c1991ddd239626281870e2a15fc4729110a61f131428985270e2a15fc2cb80830a7e05343a887eb8fd618bc3b2930f11ae04a4ae352b99b4e54ec00296709b4f54ecb368513000a369c59087150afe165c0a68751256e18e457c52b78a4e13443b2938911aa237c446917d07f216926d3d53b2cda001428980830e2a4ada472d357113a0f148ea920b2cce119c33d869f2cca1eb2289c0050b2e54ec2898cb3164a14ac2bd81872c52226c44e889f228a475444a966711ca32d46d392b91936127c80384ad194e0f8cb2b52b9aa7632cc29584bf010614fc80381130932030465381a91376052427f862f251e0ccc3b648e5800a54ec2898b25030e32cc2bd852b2c5222748ea9667113e2254a608c9b278e2fda289c0050ec2239428992b9000a598a9dad66325731d8432d8c9f2bbe2fca289c4bf0a252396a9d80050ec2165c26285132b7e160cb38852d11ca4ed46338717070a0ce495c814d0ea24f7c66188d511ae482c3d7854d111a0f841f1946ba8d6) (q (ReplayFast.packedGroup 6 0x149c9d054098b2a5022898c1cd2261453e8a79170a8b315ec465473b8a521284062873aa75f1cbc8b8528985fe46d63848748a35b0eb48da46d3875a1abc9d7460b88761e6c6a6860a8cbb189c8d6460b8d3612ac94486d30f92182c32e543d829a446a8dad14528b246d22d5c0c5093650f42d585490a8a13cc0d693932b95516606195aa8fd70314b3784768fc7031424d943d0b520e6444d87e3228a4bbc35587ea8e770f8c39d5447893646aa27cc1ad035e155427c54458a5251caa1ec49b0b5246ac44d53ff8d3e12f423446498c920fb421453e9866a51ca9edd1c707721554a2c8860a75f226c9d6d145247e1f4c3ea85552ac1496691f92588b230e9442f88650b2248fc8be949909f14eae3c5837b066a488a8dad23f228a0eb427c91b49deb093c77a404d8e3a0132076c0ed0b514de644d85a8a44f50c491385a8a6bb19243c253398c0a1d2297ec78b0f614be60658f909daf03cc76b5037875a40da975c4db09b20afa95cc0cb2bbd40de3c59037257223f427b917d2c514ae681b88fd01964d726d3c0cb17e921de6d38877193d369e24f8da6a2371d4c88d52b78cfe1ec2958c53324c941069ed88fc8e37148c82047138e261c6c2e352898f4a1afc8c85271802e00741e080db0915479e325877ea3574bbc8a280c5035e06b427e92eaa323166c21d84ab2c6e1d2a5eac52b17a944a6326912887f74ae414e83faa253191c2f2512782aa05fa63bcc7709323202864c43f013d426626b944495831b1456050418e2251fa7b7caa509363262707ce0f154a129464f4ea98c4a1b3a74dc4a109262a9a707c4a1093e2ab2669c57b2389224e4499276919f2ac439e8aa88c2b01ec897448d887612322a1c6a70f910fee2959631067a0e7466986ff029a56bc3a885972bee4d0c88885ab0a92150c88a881b112a49d4448876d06620fec2f58615041a233a6dad1270f6121c6404887098ab0d0c9444c0380d605fa560c43b288d140626a859b087612ac3618500915f166c958488fa5de45142aa8551275d0f761ee84ec8da7166c21d84ab0d861b4c34b868b07f9218e0658ac08fd71fac431486d90da22ba431c49b2759214e06293ad0fd713f423c47b38876129c9f1473b903a4514440889b29f211d232ec59b0d860ff2289d5bd11351406a9a9190881b12ac21d86c30b360fac9bc83fd0d2e0f4c36943fd8bca44cc93843f98a9216921edc0c5275d0bb640e91451102226ca7d41df887612aca1e41138876077a067c76107f21404a9d858f019e0fdc08983fd00d60f6c4fa89f318ce2fe431c834505da10340ad816b164e144c40b843f10f25752206d53b17f20d1431c8b27081a144e659871925b6479c3b3440daa762fe431c858f0a6a49942768711078a10341f18ca9087621e4b2b42edaa762fe41a2863913e627d403580bb0166042c07e8b2701f646fc1c081db05da32cc29a813b24ca13b438883c5089610341f083e310c50f6e1fe81130ec20f6c03e806b019e14b41fb83f90b1e54ec28088530e76196cb30888f093e144c32e912b2ccd1cee1fe811310a60f6c03e80cf07ee0fe42c78501098a1a6c43c84670ade1ceca99916707be182c3e4839301f61ecc31c8bf722562be23d9c52d0f661fac7db82552011214e1ed8113019e14b428083f9014202ec07d873b0fd62be431c87b28fd7061c2be838122524d0a3d9c597164a15e438c814d0ea24ada39dc52d07ee1d8458c8be52d160cfc31c8c028cbb197457c451398ca44443f5889f095a4c8c62a8c6287b70ff408980cf0a5a0fdc1fc858f0a021d842cb834b10a6144c094815b07b6196cb3087b3029a1cea289c50107f2163c067852d02260ff43b0834b10a614d403e859702fa4994276814902a21c44ae08f89077e0f146da96610a261cea6dac4c510f210ec21f8db490a7383c094815b10a5383e03e80bb03d203f408580b30a6a05f493284ed0a3605447c483bf0896122c6dad1bf13a627a44c9c4931edd0f6e1fb8761098a1a6c43c946308ce10ec21f881707b617644e9899d13d2196431c834509264322429c0a10166214c4a18941102d21e62c789928a27569c2be94c68813124c204952e881b14b43b3887908190ff6280953b07fa144a447c88f1651237e0c3857d25f21692447cc69225632d243bc49f2c891ece3b0834b0a5a0fdc2be93431fe2227444f91d5112a1c0cb3c82db27bd1cee3b0834b2cc20fdc32d852d2b5a2ca458c87510672237c24f90c91c1e223c25683e3164519765928719287e4734b1c43fd8a02033cb2b83f9098a1a6c08980cf07ee163c2808761069605e409483fd08ce11a402487b30ade4b521fec761069614b42cb80a1017602e44298b192b5a2be407d81e903b60d1446a814d0ea23a6c8208db507fa2232089c0cf0a5a54ec280811317f21d4431c833f2d09044e089806b07f2033c29683f70a021d8439d865d0cb659842be9343113e22549918877093e401462a84ad0ed74f1c5fa473b80fa1cf41fb858f098a1a6c3b5846707be1cec9df476b898a518c34d852d0b1e02cc754857d2686227c44a8cd1277e46fc388876b13393aa62629463128259f2089c5012a76044c289c0cf0a262fe2089c0cf0a5a044c949865c90ef4f1c5fd47eb87ee40149e4849f092610ec655465d87f21cf40678501164a2ca42bc85a3113e) (ReplayFast.packedGroup 6 0x428616782d6a06b428416482df2069428681f82d321414f8e011917f2b891a5634a946e8d7f1afc9f153f187c6125c062944ca7b30de419a91caa62b132c32895c311454b3603c808302c6505295bc5812629214e24e8852a553163c35393bea53315043ab81530b3e070494c855b0abe158428f93bb0cda06d2902c1c10b6d2b361bc857d23752b2637791c28cab179432a91330e4a0af49ec417582ea058428f4ac78e2e434a562c33f10a12aee2c396149553160c1c392b69533089c0114005800a2aa2537c3372581297e1f194a889df38ec314906e800b00142778acd073e297c55d8ac714de226c452923f10ce485c3c48a8115320e449184ab58a824b32540c335255129be55d8ac7000a5b4c2778acd073e297c5378ac52686230c27b852915922ad4328925715320cd41bc83b910be213c4718a8095770abc5404921a30e226a48fc3af188513beb68800514de5b4c5628921123e2aec3ab84ef159214ac9a1889f114a225443396050e221f0c1ba8be2957700143ca8a6f2da62b1490287dd15760e649f88ac90a564d0c44d9145035e5b0a9f8c0051242247c472537d8d3a55da537d6d3158a15f452f400594de00129b1c52b26c52b2e27a93f094df4df4565400595960014566878b24460cec5404005ada2001453796c715925b4c5628a5f1186229443396cd159511ee27d847a800b5b4c0d396d71592071c00256d7ada6069cb6286c501c22aecb6ac0cb038e3ce2b69d3fd2da30a74563432f8a76070419756cf838246f2b66cac906fe2f8e19e8be2ad974d7c2f256c98ea60e7c9da56c78eae4e62b62c7572b4d470e8e1879d27755b0e9cc8a6ead830d2491556bfacce226a9bec37f14bd164642f8591103e48fc27a937cad7b1abc9d656bba1c6413cb5cc23d21215ade2c496b58d3a5ace3cd83930f8d5ac634b85e4881314a41f18408ad5f17f43bf56ad816a02f40115423877a508ab55c7570fc1347e2dd85c11a3d5aa630083dea15b10041e545b78a7616da2dec83122a2210c2de504d811640ee33382249f331a7c233406580ce07ec032851e9f1b07cc7994f85830e21427b9c4212d493dae98f83b090d308f443442e380220024042425784ba4632120c2411ea608047aa424184823ecc0cc8ee4848309040cc82011dcd09061008fc2847f095c11f824105ca0b2c7c6425784ae0b8c82682d520690b8e16682e72075095e7b38f6b059e3dca120c23f1f0a0b4c7cc423f85d20b8c16890ac847308fc11c825704823bc2b53c6dd1bc504de01a81368db71b6c6f154af838652ba0d7c0cb029a06baa17c6c517b650bab52c6010cb15a8e0e29298ad4314fc3b7802300f610aa08bc0d50972045a194c28306514f7625b93dcabaf05540df80d103694d96041853f0b160f4491a84bf008a10ac09d876f01664d929f6c17d27da05e2438c7532bad04de09b8871079d234626f86ff11a15a7eb4f82dd05a242aab4fcf97058a3e3ab4ec11d02695a6e7b082d11fd15a66b4c969b1eea0b3481e569b85c60b2c7c75699a09e3e6c16890aead2f3b0420190daad2b0c0462456938bfe1dc43a156918026006406f5351830e4d442d4568b830e492ab42c75110a15236295948c8acb1594314484d8a5615f44268702ad0714ac9a94d65830e3592b3fd1dd0d1d59f63d088af0876143c23484830fc1078614a81e0acf30ebc0c893971dd614749b681bcaceb17b420180012a7a0f2ab37d5cd04e607a2aecc52b0c66168c8e68764812b06040be805700760252a96c03d29fb180c0f7433189fa0cc29aac4db09aa051a87bc7631cd11efe3df9354831b1b8436f90f6822f054c0c781b5022e06348df52ad8b1a53f495687c0a9f30c54aec54ed893653e295ed2db0266222c40a819aa097002406f4ef5a0963bd2861c1910f42499c9b6836e9a230c3c6884159a9da54b40ac81bca15314d495e42d7a18640ec85682d72151430eb37904d058a430ab37c2c30596411ab36d2eb1c05599e977923f08ed4c3e094930eacc314d42c591a2a3cf1d643aa85e523b6479ab2bc6c52779591600881faac7315043c056378e92496c3a15631805a0664053561986165702a9fc2172a7d410e821820d20313da67b482d5208d412e1248245048e3c6277ad04b049a3bd2825cef70496412a8f2c79523c958463a98330aaef0e54abb43dba5de45141ed55f78b1a1e543e055e79f52434c16e9060abbf1354aef48a1914256dcaefc4d90e9157561d1926aab9707040a9931e88ef11e423b84fb26fd4f7606a93dd038615742b0848b0a3606d2aded5bd0fa223e447e889123b2153c0d855bd8aaa153407181b0ab5b1f54462847aab5706bc0d684fd09fe154c2aa847b118a1f5a1fcc89b07f1569e3d087da915317cc454558f88060f2aac1c25d03e1558602f806302de147a820d04123a555360738e0f193a128c65e530d899a4c32a84c349115b22b40c6957aa21f19bc88754fb8afa4d0a27cc3a509f123968f688e489f348fc8a284f88de712f4328869b0de50fe60d781ad09ee0fe2429d2ef228a214a176c81d05da22042798478a9f315ec2d454e1893616ae8d5889b0b55531e00a801b01b545a6399853322d14f760e193dc80ef03f403b53e58a5a4f92903c52d240d51fe26a9508915300c44544da18af6560a04dcda1013551ce24b94e0a743))))) (q (q (q (ReplayFast.packedGroup 6 0xb241698f68aeaf53bc9de5463892650fa129c5290926237a11cc25304710b9616b946305ca40d2a31c2d705b640d27f1c2dd1fc5285e51089510b06160450b4a09877e2824a9b8a0e944315ec510521b866a471a8fec71d2435289ea278a44944315f42bc89ec943f054cabc4a1d877e289ca9b8a40898f131ca2e4a1b8996517250cc3bf145a54dc5284a17877e28dca9b8a2493db0efc0078021003a005c03a953712bd276e3cd909892f31304a31494993da252414e8a1a929325249fe8a1892935d5c50e854113da25242be83c309ae5dfc4bc859f02a655e4acb8a210e9a0e7c4ed8a170a4653249678a1e93b727b41cf83bf2a6e287c1bf91fd27561c4482389daaeff5d5c50e89ed12920efc0c393d9073a276c9258a172ef71cdc823575793da2524461889f112a14ac1df977b143e59cc4ed8751067a5814a2f9756aef727b44a488c3113645143cd858f21325deabbec53509d942662cf819121315dee3518978a69b14ac9a657798b0a55aababca170e22411e29a97569f2b3e0c7ca82c705a2411abbbc5990a72565abbac5250e3a265a6d8c3ad1b6101fe03f8118a0af158482b57738d6232c234cc58d24a51a3634c868c861f011c18781e89fa717ac2018fd2aee314e43be52898c1a4a22af1c1b32bc55dbe0758e6ea09758643be4f01828e001c82542e380ae0b8c06f4ef39de608c4780576d8622570294fc143253d490692094fea6cf4d9cbb5c3bf2a6d5da6b1484f5266d4d9e2999366aecf1a7c37c5765a15e0c84862470d8e1a0afabb1c1f320f55d862c788aeaebf1264356943ea887510c47e4c5f8ea61d4462f57118f365c42baec72f0f894bee29d92faa9bf10c421683d50edd4dc61f184950d5a537c9b8544186d65bba8a3c3e1288113362669146aeb7050c91a575987362a02babc14309e14e8638c875106724e8295fd2bf01f548beb8e922eaeab07045eb575385124eb2ba8c1432e1158460a6942d2c215d3e29c951688ef1ab423b80c52b555d363a987d4ae9714e41b0530d83864c32ba4d4731122153ca0e5695a9e2526a9a0d341222951b6930956f0c02106c2608656a373061c38191b90355060e0c18372a88f163ca364fab8956119a272c57f09c91cee384969484333f2c10c8faa87f3031439d944707f15d1e3ac86450f095d161889514ae87366c7e055c989425722ba0c58d0a661cbc5bd4feb86f23faa33cc6bd0cf11f7e28e87952cf206441d7921126b25b9c3ef837307221b14b48958cae7f085c83444e58a4a1392b9ec3a7035d5aae25f8468a86b1d5cb5594350fb9470e3ab91c306555cee2ce94910c5215ac9dd572d838a4c32280c58b0a014d9ea9b872f0b1a548c9b34f858ea63e12b95c18718795ca62609260ab1f061c9f854b98a5a51ca219c58d0f2a10ca8c7c72324993f7e2fe86eb0d511906028840300e652e43204fd986a20d4c8cb4fd7845e44ea11ec23704793f5629a92529fa700d48c74fad845e45523f6c58b215108f63f6823d1f5a19ec117972b2e5209340218fd703d20c3c18181789eaf00acac747ed847a3eb41268fd7045e00f4b968fdf22aa07a47ec82f7061e0c0c7e98f571faa00d426f87ed222d34f608e8d3c847b08f47f05739845e5452b9bc4df20055cd628c877cae671df43aa82beae63176c3a44ee9ae623ba41188ee4ae63091c11a8facae5f3bbc11a8fe0ae5b0c44a4d572b849e08d47ee57299dda08dc77457278da25c963589014ae47071406751dd8f124772b90d15509e15c7e0e085b2ae3b0e949d6447789d623fc40e8881018a1ab423b5221adde0dac91043cd8bf60f34a0dd41b03915c6e03080deae33071c0a99358ad7f0f8c24b847890fb21f443f864324ea4b7427253478d764d1aa1fd6bf287d11ee2a8847aae2f10d47c852e18eae4b82b8ac75326fd151629584930a8a3e449778881113623ec2d2854726d51516295874f0aa2151498257138e9e4dfa463c5270e2a1d3c463557f8dba1b8c729537faa5e1aec44d92ef247e4dfcabf57118b1a1354397953722de1f029a6c71526995c3e1cc970d8eae4e5ab85c55503415c2639b92b0ae0f161c2548464ae0b125c9b057038b1a15d26d0c1871b414f8629d85890b5e1cbca9b96db2c721dfc3ac860108a24f82b80c1492dff4514a0b56fd838a4852b7dc19102a606fc0db56f98a820d240bf56f782a606fc98f56f58e9a58e2b59c58f0d4e5acab79c0c72ccd54262a09508ade307142db5621ac424712b77c0c32d0d5bb639b90a8a9cf0294a73540587425012b75c37927ed4f162c786a727895ba629e8430ad1b180cb4654f98c1a53e2ac7c5ed2b1d5b9e0c887a1075e0dbab72c74f0fa95b8e28c850706921e12b70c49321f55b7e2c583d108c55b762bf871517c15b6e2d981670d1d5b66a4f826d01f55b5eabc8a04ada70e1466956d1867a488a8efd1df03415b360eb81d506e55b0e0a981b4ac2b0a6c56b55c591a603ecae28bfb055629faae2c2a3054a2ab2ae1c9d5067227f204cc09901bd55de8ac80ac80bb055402e54a98e3a30a2698d609155d095612a85f51a6151ee2e4947aa8df566c6658cb70e3a31aa754c51f0ce63aa291bc151246d13fe1d281870f160dfc91284ff238d513630e949708220f7c299865aa23746e495b50ffa1fe440a819c14d030e446a172c2e52065) (ReplayFast.packedGroup 6 0x15f4923948f12da0a3c388948312d116964a484c713022324484814b0a5615ec2d2889f112a25c4b39896d0ea20efc19e960528be1c4449249098936124c484956712e926161bf8bde92cf1aec9b948c99292131c4c089850932052c4c288c90ea224d42be948d067a25c2492d04712f9232631a8966898f131c4c6897912e20a744c244c782961d843d39779098d20761d196dc898f25f40a587150f4e17843b085cf0e8200742eb801701ca07ec7a8828120f90eee38a874f254623220a5c3bb098e20740a5944f130a54ec4b882b31211240681097911e95131e40e814b129224044c48a050eae5c34ad389252eee0e6435584c702925cb44a189e52b1e24724c4c14b0b0e20740a585390b5e130c4a48901123a031400b83bb003a03740a5881d289e1f344a485dd0bae27e436586ad1e9d24ae2cc83c309ae16249c84477893a11da492c81d0bba175c3ab890f8d9e569a389c57f0e2524064a480cb103a052c2ee85d71202243c3ab95a7289e1b3a487c0170bae00741dd80e51292177436a83b11256258a480c949019600741dd801701ca0e740a6814b103a17742eb81870d4613ac47f890124660a5448786d507623d1c3588a26921f20740a589490bba175c3ab95a70d561b3cb9684c7121e4fc44d14901903a052c1dd85dd0bae240449287572b4e1b3cb9689b1052e24b2492c01d002e03944a485dd0bae1b541d8892b14a1240600b85d7003a0eec072814b103a25241df800f0bba0084a9b858925da051c48086d5076224ac7968a1902662782480c14b103a513cbab414b82961ade35b89f48e270dec8fe43bb82961c4c1dd89010536249248ad2cf146d24060e0924310390eee389890103820eea480c14b13e91c4e0a5881d0e261acc4fa4713829620740df974b0d6f0a544d546b38b0e070c89b45abacce4de22c9c0c12ded134e06096668813020c89743c991fa45f4a7643bb82a6007400b83ba829720740a58017131200741e480dd12121684b6a8948879326241e184d7259e24b41df8a1f126224743a9839f2756265448a85232ef600120a5c81d0b4226240a581c707910fa62d496f311350f2600b8989003a052c06e89490bae031c0fd8f33079207cc4b343c99292126c1d385aa829726244a4801d002e054c0a583bb81be4c7a0a5c59f0a82054cacb874d143e0f0c26b92cf0936168450b85a9113648fc0a58a511402053e1cf93688297287c24d85a1142e16a444e920b02a615040a589632dae0dfc0a78a2d0a4655f44f0834902a65b5c50f82a713a20e3c4d9833b21890c9e291837f093616a444e920b0c86226c97784e125ce1ebc3d680350aaa15443c7878d0be651940758f9108ea0fa4a11414f877e162c92991dd2131052e50f849b0b42285c2d4889d2416226c91f859f0a82054cacb874d077e1e2c3e887cf07321ab4b8c89cd018227040a59217128627c42c59253141e050c38896d313a9052e24d852309a21e2c2d08a170b52226c91f87cf0d6e1acc3e892ef113e15042c983bb242e250c48089e52afa0f8c7c889d5111a10e41a483270296053c1e49345081204a460143c9878e0f243f792770e26134a4e6ca45242e27e24e0c4bd28b9263e0659686931327042d08949142e26244c78f8312c60eac3a989ed0f164c1429489cc93db168450b91a913d9263e4c489c1131e28245288a190b1e4bb4b5989e113a20e049fb4a09830e0eac6dd924b0a5255b4504498f9312168450b89c1129240dc7ca814d01964d424c4c9c1131225244c789710ea6168450b839f2ada25d41f18529092654bc4ca889b131a4bbc91f955f2b0a2612507c58b24b527062eb85dd0f424eec36784c52abe0efc7cc8a1b1312005c355970d073207ec2d08a17129255e40a48a3d1382283a51ec1e1140127064e09073128d2706a0b9145113654bc4f2828f1381283e8398974931325240df96c7131228143a985a1142e4dfcab689e49313168450b898912c61d4c9bf89cdaada251a4c4c3c309ae4b3c4c4956d250e0e644e68a0d852a26ca4e6c37f29921e2c91185290676268a4c4c5a1142e287cab68a512e2a283a40ec81d141a26240df881d12920efc4e68f99147a53bcb924f4b877e0f0c261858708c927365068989103a25244e694ab1465273600e85dd045a273400b85d703f60f0c26b92cf0b9e08f48038f4b0d51401e7ee82771f993d2e2629793200d283640e953b14662524ab68a0d092614a446f895892571aec1d48f46903b2524bca881d131228cc4ac857d1256126c062814d26a120764959795131225240628017003a03742ee85d713fa25640c39405103a2204bbf8a3d0d9e12743588f4b2d7e12ec5065795803a005cbca8a3301be572abcac1530322007400b9795149a0ebc0de579593fa054c2cf83c309ae1f34af5839f0a4253249678a48af27126c249892b2ace2832af6c53f077e0f04af68428af2302ec354578f945a1c54528578d8e2a4422bc5c1bf02a64a3a951d2a328bd3d260628f48af1303147a85787a12208dc8714f99898a02ec7cc556b8b1655aabc2c5350b1a13b2bc1c4bd0d3e5b7ab24c1c32c915e066f7949d2add4cbe3d7920b265d5dfe1df800f078600742c389cb1862130429793c908c61a7c05f41bd81be06f27cac4930932284c50d8a449f07124c24c8947143625527b4cf951f06)) (q (ReplayFast.packedGroup 6 0x1704190822510621f9c02792a72211379e0e68847108a20cc11285c304ee1fbc02792a71bd5197e32f85ba9093189c2f2465f864235cca81827b1a9d16fe4178841044a09ec2e08277057204746a795031ae516ee13e823501160b046c18e2b023a16ec6e69115104620bc42082250b820ae22ddc2350116136426b81d10622398c69e8849108a2174419903b044a396c32f85bb0b7e09dc30482670bca379c3108e5301f6087c3b1829d0c754456017821303b944266ee8de9062236b2861c51102fd42b6288850302fd4286050855b078a15a4235509984ee376a83ac7fb015141a613e8d82a08f15b42b58d62a08720bc81d48b390e622fc45985b90c7940de3b18b14a06b1434281842f08a610c2810c4d509b64fca80fc3f7101540662fe86f10cad402e30d84d909ae17f4a1250078cd21b3a7f1c05101de01ca7c1c04126a93c663dd8f828a0b140c2824ef784663c62778cef1048e093c11a902c9de33bc477b82311e093bc611b82491de13f7e123824f1b913e560c3878b24413e0e30295de9ea341f488182111da11f6600b801d01b5121628c87d909110b962cd850d090a15d216bc2e5206a0b5a172d0a105c93d3e94b85ae86cf14eca8b436586ce0d9207ac02701ea01ca567c29b053a2b3a7a6c3ff13113bce7798247046a409a7a5c1912841218e06188629e931b249de4929925227e414f891c92530a7414d8928952312f425f8a909e8f023408084832e3522d62f48613116a225c31e4591874a164212ac02f04a93cce1d790c29e5b00acb3a48d185aa2342772c57d26a1182e2c7860a9dc314ac9884989806e2622681c0271a053b7e04b95e28cf31e7c33c43f9892e0fe21e6c0370799239651688e49dbb17cc8564eb7848e54fa50cc24314310f3e2fd83ce9d6b09748bb4eb18eae5dc269ec2d51a793a9e3348fde8d7f03f4af2444188821afa752c7052d25282e1e18a0a9cff41d40104d65aad20082601c03d2c312f6613495189483162c8b44a3daaa60082517d331004128b6aae8020944f0a6c14880fa8c1755743054871829a21c250cc6672261284e05d9450941749c40104a098a524aca1e7c037079d23163e788c52d7d27b63ac8621065527867fa82091fa127460c394e6939b054ca948156936705348dc49b180724faa4d5c0390122042c05f49a3ae8a5c824c6c5ed11561b8c3c38686931317eca6181c8930b17d488549818492093c772497985a20b5483043dd8b160f724bac97512f2087c10e8ea692f325d4752822120d125d6104820b041a3ad24b6c96d04020824821496d92da084cb9f496da032087c80f49698b965cc24a6d5131ee9252675b8e7f058e3ac2496cedf1dc20b2476e492b8bea550a484d00b0dba1b7c80449038a7e02040bd490185a23f8a329cb9d172a1c545cd43618afa35920d7d1f70a3a499a064c089019247a20a5c1c52b45039629186e881bb051c0118155102d0086010814d1292052c01081af06c2052c01080e5035e03744fa9613146d03764a4814b004203940d781a70ec2178400e85cf002e5de43a0972301ba194c50089f1123a1c54bc44653ae46194cb09892c8ca75c8cb09977f05662902263c5dd0b9e24020d7c9430296008407284c712a225243a8839d067a194c40d81ae8ca7257c3b0889528be5de44a644c781ca00840a589432b5e257a072c4c712f20392264c53b2715039600e8021034e005c26380e51292557c0d396d4898f052c01084c7120625a449581850ec21d4488a833d10362254329895505662f6448384c9128d194e0a580211206194c2638969053a24ac0c2911510362254484958914160dd429695bf23c925a614e8a2e8ca7194c2638a2f12061624b518929124b0a9c48ad6b3257d24266188a2e8ca717742eb86cb1206131c010814b129224243568a3b122a30c401081a702961d844a4801d002e194c50986330986037449880c51e9924564a4814b0042131c48185dd0bae1b2c48486ad14761d84af686531426125431997230042069c4a4801d002e03747a489309213242451d8c310ec2194c0dc8a1292131d3c1d294b311fa476406595aa9207131c010814b129227d449581850ea20534481953b1239240ea0e8c3129722792263c0210296131c4fc964712a9131e010814b0a56252424c83fb11be250a1b0c0cb2d0506f628583608043131c2cf814b0ec2054c0de80210a7657aa010c021098e0f0c26b8915004225444fa814b037a28ec3c5837f2da106f60de84c690ff21fc47c93708f330ccc3cc43278d76599a010c4c7037a00840a5859f0ec2054c29a95ea80eb16344ed402182960c9c01085e10ec2173c4ed8741037a240c4f88a010e2a01d2481c14b0e9e2524481896912bd240e0a5857787464d8a193c02121321e240a589db037a2814528978f130a258a03ac9490bba175c48140218aee06f40a587611292003c2ee85e1004200742eb85cf002e16943a08327124a25b44af890900e925b63a789699186226c91f814e924b25240a581bd0aee169419385e10ec2173c3a085dd0bae27c450089098e2a240e36a86bb22110c9e2f087610b9e1d045028903145a2944bc78963202e0c9c0df893091935c64a6841bd875e064400e801702a648440de45a58786135c96744c79292131c4c088c91212052c3a885a5131a25c449a833d0736) (q (ReplayFast.packedGroup 6 0x136426b83190b8635fc6c2820d0fde4db412e81e71b021f2437187a9184a49346b681b319fd170e181830b05e2170c2e2c2811ad1170e0ea8675076a0b042b5855b26da09743e48e690332170c6fe8dff041a35422e1c199005a34f442387f12d390c661258251292207346f9830b05e20b046f48d731bb2066418c936d04ba379469e87a916350c660cc824b005a37a46ec8d551a7a46244008846862f094418182f10ada15ac1b64251839a37cc00882511c0e09649b6846d1aba0a046ed42518022094470481cd1be6092c1d980fb03aa19d426c84d703ce1794313827f1bb509460e68df303aa19d41da80111c2235dc26c84d709b60d3c703819904a209740f381e51c26179437186271bb6083458182811aba025c01180571a2a03cc52a8d93020e1bf2128c34f0cea075426c84d726da35741af82810632376c3068848802307346f9867504a208bc125936d062e08b41a780111abe4a9c1408ddc862f07346f98251045e4db42e18316876b136426b861b0c061792191c46d1bb90c5e2368dea84a309440e68df3062e09641aa846d039a37cc1a780fb076a377c1908dfa862f524412881cd1be619d40ea84d909ae0c5c2f281e70c060c8c0fa431784a207346f981d50582135c26d861b06460c5c6ee8d731bc218fc1db8199005a216c42c8801107a46246aa809726da09740f28de500461b8c02b82b501e6343218bc251039a37cc18b936d04fe0a041908d6106be356a18bc1cd1be6075416084d709b607941138023062e015c2e247e7856a20ec3fa80708b8b140c19990c2862f1fbc41985c510b6200413f831706be1f9a419c2811abd1fbe1408d4e8fcf0c841408d5a8b8709fc1408d608647082410f8de0862f387c6bd8d971ac1094619981cd1be607540508251045e170c18f82750b82189c1998317039a37cc160835f0fce44546d683231b791f9e41488590c7e09fc70f85c51af518fe6ee8d730b8b0edc0cc83888b870e3c128c333039a37cc33a81d526da09441aa831b08da07641998d8d048e354c1408dac84a307346f9867503aa0c7c23681d91b1a088e123824b1b71076626c84d72865073605082230fce18fc0ec81cd04da09443778e0d1ba509463f381d9039a0284111826d04a208d42e18b12839b1f9c3f7862703b207340eb82230142136426b85c5106536364b681f48b7b0e3c07d41d9839a0bdc12881d90c7e1f9c13d82790b7a0d346e18dbd1c6e084c333934a8b7b09e413d827703b20ccc3f38ddf1aaa16f46c64dc3a4de0d346b04251839a094413c834d1c7509461288d869a3709cc95f425183b21f9c11a82c104a2374c88a882b1002370c13b827b1a35370e11a808b053e58c2128c0a103b218fc0e681d70fce088c26c84d709aa0bfc41981e704e619a480585e50c4e09440cc88691caa37841048aff09be114472048698a060ccc2878783043e43dc58242518a060ccc287878309aa38b44348e251c421d8c10f825090d3135440584510836389c3718e24906708d495f41d9839a076470c82f11ba507660e687e7046a022c160802f106607646e188691aee0bd471f8d850bf2078c41588011c06029a434c02f03ae08d404582c11c320bd4706900b1c7e02a43fe915110d2078c2fc8e5c9c7f0ac40fa4e0daa8a395a6f3d62503c617e472a4dc39b8607320ecc1d9039a088c050826d1b870bbc70c4833839a370c13c88329b87370c0ec863f0fce088c050826d1bce08d45898e038fce170e13b827b1a3606642e14de78dda397a6e1c02f046a022c16085f503c6410c4114d1b9bba540c6af483385de380a31fc1cd058220cc17b82ef0c7e374c70c8235222a208c4178e5f046a4132422c02f005a35ba31fc1cd10660bbc17d82f703ae1f9c11a808b01420b042b484d909ae13542ad86692016361c0168de71c92370c7068e4d108a085cb128763105620b4400887310ba393c0798d1b222e38fc303803f0bca4f2430883f70c7d393e01680a89bcf075c8058235011603dc6f38dc51c22347c88a4e03869a38226f3c84504f2379c75b834d1b79379e07b82350116347e4158801015121162f785eb1ba120ce4198d86908717a434148338ab602842b484691c9e07343f38833033238c2419c08b005a03dc11a80a70ffa45440eb900b01420b0428785031066210cb128dd305e20bfc70c8785206e39a2421c1d72016395a419c1d70cd2088c26c84d704da079c2f286270fdf09dc6f541cd839a380a3f3c27d1cc90736111856d0ad60adc0e6837506e117160f3942504e5170e6b9827d04f6360ca818d4e8b83136426b94268b7b144428185bd020605fa2dec1b30ab6140c7a781c68b7708346e241cd8b7607342de85c121320c0c13b8ddc8b8309dc6d645bf908634f22dec5bb046a022c16081d9005e16f408e85bf1aed07362dd823501160b040e685c11aee36dc016811d0b7917060e6823501160b042df802d023a16f413d8d532a0609f46e645bd9a3e16f411245bf846a022c1608d791ade0c1c0178d850bf2078c41185bf20d107362dd81cd1aee0c0c6bc41cd846a022c0e6802d023a17044238845106608942e18de70fdd170608e802d046a022c0e682c1057217142e0822510621f9c6f3c04f03ed197e68a83031a2d16ee11a808b039a0b042dd85bf1046445432f802d023a379c69e82b90b8a) (ReplayFast.packedGroup 6 0x360430985e92d4e225c8ba43198dc6566218bce271c563894abf86610c2617a49ba863a86071434287822f04960c0c8aa8d791c56389430483231c4200b436f81ed0c5a00f445c8d171abe03cc32041cf8446072c00881cd1be6143428781cf045e0c6418141cf8446072c0288011039a37cc0fa825d039e389c6c095990332095637a8b02839f07346f9805103ea09742ad8223039600442b5957f04aa0ccc178830b0f920c5c1da8e631caa38b470086130bd206645818939160e1bdc24881cf0e02589c2608b00839f073c33087e911765a9a1dac76109aa1bd489f43179b0635fc6bc8d751b0a073c37f87a9135e229a12ac05103ea079c0e68df304ba1d8411181cb09b2135418b874104aa35fc6c287631aed09563b084d509b21d0412a819915fe2c1c38a85c510d2385a18bc55b0ad6088c0e68df300a207d412e87c68607092c1278e2684ab389470387631c59088e0e58011039a37cc188830304460c5c1da82551ca10ed612c850d0a1e0c6218bc2230a06072c188850f06061e0c0e68df304b2014400884d50a1a455460a83170633182419181ed113218b218bcd811cba137c72142559cba1d8c70942238a06072c188850f06061e0c0e68df304b2014400880a10ad213542ad867b049e088c1e2880b08d20fdc25e84bb083a55fc5488c5118ba315c0798d231a3a4d5c45a42238cf602842b4855b08d5072e05085690ab6170c0e68df3014215a42ad825d03961bc48aa84648397072c0e68df31d6a0e4471841cb839a37cc12e8051049607d2028c011039a37cc286850f00a20ed410581cb04460c8c12e862d231a34a2111c3b50402374a0e5c3b504160804050856909aa156c0e58255063234220e5c3b5041200440e582831c29072e1de837504460ed410681cb00220bc418585c71afe394c6fe8e550332186437f83168b8f02842ad85690b850ef61da820d041608240e58011039a37cc050865f0c2235e47038e271c563894178830b0cc218642dd8df91c5a388437f85f109be0ef42e388731155184612c8303231a3842111c3b50412092c12782231fbe389c1818e1284470a8c125822f076a082c1008209039a37cc26a8611108a35bc12a8db71a12088c17783071b663744a9985fd0cde02842b484d50ab6370446884df0f4e0014ab986a88c23546c32f43b580a237aa128c2891aa5014602881f90c42366c0f1c1e3042e085468e41e39a1208846e2405184a236bc1da81cd1be6094419180511a2e09648aa90a11a3101461da8611039a37cc128832303c60874110805104b20c0c8aa90a11c15014601680a11c4e38b47038e2505e230fc2dd8df91abe38840e7811d011201441de84df0fca21ac455461186220c2c68b821d1c0d0ed60e68df304a2078c00883b503aa59143088d2311820a24680461189ae136c01e955a8b8b39443d48e54876b0c8c10e8221076a0664125802d01420bfc1858df71c22073c08e8c3f0b7635742e28e0a876b0664125802d01420ed470b8e5505e230fc2dd8e011ace39140e7811d0b8b02240289189077a46821dac55b0ad60dd43e480f3033202842b483b50b8711ac2ddc56909aa156c405841b08d10ed67298e510dba1ea45ae8a67098a1bda191c1d509b2135c33786090bc909460f18011039a37cc26a86110c42094410e82211c22394c178830b060637f472a8e25039e1bfc1258199062e09748aa8b0f09be390218bce251caa15ac2ad87c91ca21b7433087a90be21a044ae87ca84a318840f18011039a37cc2b5855b04a2348c68e821f0cbe34541ba824b03320bc41858d131a4e073c37f831704ba34843e487a912ba229a18bc4d522aa2c3c26f8d1884a307346f985c9007a07b426b84db03aa016c54c41e3802207346f981d50582135c26d8d8303c60c5c3108d7f0442341401e805b0046025c12843178022360c6d78d05044235fc61f82518512353a0f1c4d5108a35bc1238217042a35fc6828c3f2a66353c6be808901d617ec68f81e28023361c0e68df3002209449b6838f1c610946008819904a1095610085ba84a3094442281cd1be64db411795031bd60b046e9820103ba215c0ee882b10020a6c057401184a200441ba824b0332171418b82551aa6355410a86271b5e340212ac251108a07346f980a10582022407591890ffa4544191827508da36b412a8de48647075480583230b82189c6d682171bc10c8e1608de7292236b218bc5c504960dd41288845039a37cc33a81d501420b0426c84d7062e46243fe87ff22a22164aa38dad0c4e11b42f282750c0a0e2418e83b306be36f218bc3750cea075416084d909ae354c6aa81dd0c4e11b441485e504ea21643028389063a0ecc1af8d6080231714008838f29223772008c251108a00440e68df3062e0c8c16083b505de0c1c2368de91bb236b41238dc6876b11b46ed431784a2211400881cd1be638640ea80a10ad213542ad83170402082c1068dc51a12402c18cd53308d50c5e160883305de0c1c1408d531ab6359c12381dd1046210469e4251802207346f9867503aa0ed412882f106160c0ca4883171bf238b46bc8e251bba0834419802d03aa19d41da8e2509ae135426d809726da07940118d3d009e015c423865f10e61fdc0798fd300e6407c7104317862e15b42ad825106060c2c17881cd1be6075433a83b50ad6)))) (q (q (ReplayFast.packedGroup 6 0xe1465c4c338f3639c41c98ea107263bb46328c3305523202776c3931cea4f6477b4ea19d423bb46328ef9851e30ca776cc430d36163c73a8eed075a43a4ac8824920a53a8675089b69def0a4c65a4eed851e32ea750c1a70762239414789ee9ce348e47388c431d423b5e9ec8eb5853a3202750ccb528b632ea73cccb51c9632ea63bcc83190231dc8204e718f36163c0d383b12b725acc7384e75a7b203ea738c9b72b223996a8f8e639a56015272ecdb119cd396e0c3857d075a47cc3c5945b19cd39565b68db1182d191634d88790dfa4b5c21e86449b6315f46d840b381664942729cbbb0d4632e2728d4e70aaa2aa2727d18711cd39361ba92389c9712948204e49a4d215742af86c3249e392c2f24e45814a066a721c49b2a5539060528381034138fe1d696bc9c7723549ef454b8a9a152a71bc083137538b61c88ab49c431e2c710454b8a964e7a710c3ad01964d1a66dc6af0d62336a4dac53b0382054c0bd42e58b0e22ba04cc0630a1a15d41728098879f506c1e7431d83a2075c18e8e21136938aea498115007a59ba712c04329f938860eb81d1047d387e06a96f69c2f084c4b6475f8e0a1d7a709c17725992c3e58790ab207a0b7c85f4d739ae63b6a1dece1320490b6610981f485870b6416183bc85b342bc16c8f8e9c2b405c1748f60961f2c3c82482d321a5384e6be82c71ab5384677982c5059235fa706d0131dde3f8450c90029c17014c30b94ba9c133eec10b900e9c0f1e6c1b84dc78786371a701c7972461377e6ef909104963c22700ce391bfb37f4837827920c937f613b827f2129084e7008dfd1b1e084c100906a9c03412410e82091d42363c8114dff9bfa412410e8ea09bfb08541098eb880ab56ec11980549bf70f041e18489004137e6b5d94a1046609348164df7857645e26f4c6750da9141e28397349bcf521c0f64981930237626f2cde5207e08c48434de5846609148134de38df2186c37e4dc78782371c0104de19bc208341058e749bc339c41108efc9bbf08d41198f1c9bbb37746ef82351ded377e6ee908f04963c126eec24d049e08dc7814d7b9fc209ec79c4d5b9ab608c46bd4d679ace416a6edc4d52e0537660fa8fd12c0e08347f6900e9ba3092484d4dcd9b1a40c26e3c4b909153716006801f028d370e2a0974723b6479cb1c4dc182da4d5487a4db78026001c0a346998a6a1a626d6c23d1b5a36ce11e8fdc9b5b08c47dc498193023ee41238eec8d33163490496950d31365e6cb8f7b21160b5483f4d979b2e3dfc16390829b2f0b841648f789b270b8478a4d8d846208dc82e4d858462091c7844d838cd21bac8ce4d7da11235f26c0c27920a535fe77c8235205d35f68138237208935ee6ad82371ee11f96b4f87e51ee935e6a3a81a09aef00248404d759df608d481846458c8a476a6b9c2351ec935a617482311ef53586af38d611acf0b7c1708f749ac33e5c17490489abf357c82882312125357e11b902a9abb1834a154d5b9efa09247b24d55814a4af210cc0f901de3b5a107d5110492091c79142078b924dba101c20304323f02101c2071fe2080c7db4207840e083c7d84d538a46237a289c5132c7935460a68ee49a9f15cc2b094b09a4f53e4a96877e9a4717548bd4d218f36150e2c785429a3f3ed47f782c51fc918560aa86149a3b1e8443d4d19897e1a9c2334d17adf204249154d1587524d8a689c58b27f534363d09580937714fc4dd47d78912122c35580c12d1e1f5a684d6911e0134161cf94949a0305fc0bc8153038d315e3d08372963748fc8be976884773c3c81e823b21092c3e16282c920c106561168677032a15d2585c1210722051a565c9b716151ce62c6873889f71d3427d93169533207c1dc48f38a7a1d5c4794a918b064c624d7c1c102a65b024aec54106924c9a49cc3af1e9523a602b8483020a2262468c2ff2b8122d636c8de2915717cc01883ca914f1b649bb4899812e037a44bc8971d8e03bc79b489781e203e473c486b8bde086c88548698b1e11a242dc23d1dda3f7411d8fb890b3162c45748578a66147a424c53d08551cfe39f9262908b09f47f0483da0a60b1485843cd88060f32419d3eb000e535a411c80d09ee5bfa3ffd47328391fc67a287ef850241b23f4c69f017611a23f2d049058e40f20eed4f903b907367e181cd1fed1f2e2918c3c8ec7575c47446418c820b5a1dad46f07691c060638f90891f0f040108a3d0fb21b14247465f8a561c5c97993de8c83059c11f463facde5b62316d1450c33226ca7d46118a321f822e3c00b010917162be88ca8b871d5c29c88d90bfe1e121dec2c71f350ed63a290e6876746fc0bd43238c4a0fd218cc7330d1d0c5e29a91a286070fdc1e6425580c24402128d50320d9088e2c187890abe4754905819f264a1eba0eed1670c1a58da0e7c04729f907363178211040e1df47468c031f65072e1dc922515962192028c0f3015d00461118011058201440e58845039a073c2b5850f0fb607744158801105221647188d87033246246b48389076636a471d81b30761088e02881cd2c2d073e0e58dd2839b091c0e581cd1be63f7c11780111b9a443c12841cb839e088c0e58051002207346f9830303ea097418b83191afe39440cc957f04a90c6600880510396088c0e781cd1be60c0c0fa825d062e0c6412a81991b06) (q (ReplayFast.packedGroup 6 0x12bc2ad85610a3e104c0da84152dc634244da4f719fca0a747e98f70953b29cc72c8a9c9ee35b1c7b84fd39fa63f9414e96c7205540b693693baa05738a4291884b2c52226c8a286a3204f0a6c539501f8d9203827f7ca711cb22a6a7f6c33b066a2fa27f2cacf1fa70a747e995fe9ee3148c2c08f7118860e647efd343113622948a288670d462a045c44f718a463de47b84fdd873649227e9d2110a4616049a1889b228a1a8c5b8c29516e1223e14a8c1a819303244474fc18ada06d27dcc33b183d3ed65b78b7516ce236e09988da9f670c4c18288d88bb7176c3674f9781aa478a7bec39d24953de629191f09eeb14e48524f71978e55f45c44f4f86f20dfc5c64f4b86f20dfc644467997b608a433c4f37872251c2782d7231ce13c0677b8c5198a232d277bcef71e013c0e06396be9e030a7465b4ef7853a3bda034c0d100d13bf60c38c15875a305277cc3af11913bde72d8ef72eaa2e5277bd33f103649d4b3b8bf69ddb4fe499f41bd838606f48fb4eb5881a337a72dc40d196530265da8c0919c1395629488de9c930fb436a4d218ea62142672d23f233532069b1828726e531de3bf87550e91314e06283e3092e5042623c583070a1c5c9974c178c361e1260ad44124d5302699a8ce297cf239c55448c58d5a23125dec58315524a84a734bbb894a489a5dcc0d500412ede24d85a8970b0794a514b6d8e225762515c57d28f128a62af856f08c9281e262869f1f3254cc37e440d881a2c9414a8afe8c9f50ecb77440d8c9e10324bec68b2d6116b621d84ab0b59209e3888a6e881b10344be8827140e28ac51496b30b1e1e6c1c887c50e222db429588c316f74734b024b6d99ca0aa46294a078afa32d465b92c517ed25f6206882712fa281c413897d14520a6c002829524222db2514c39b16f639c40a9819119a206fcaeb818f2dee03540108a291186226c14a923f1832305c4b38c08945328a46768ceb004646fc994813f0a4205ea5bdcbbd17764d8c5dc4a078b1e1a6c9df87110722519c5038e710f360e440c88d4d02a628b466884c5037e575c0c78023237e02e408c4a07977a2ee41cd8bd50a5658124bec8270afa2e5465b852b12fa32e49948cbb242239524bec7510a5606444f889ef0b1e0e4434d94670c164efc65d8ca70e220ea435d937f0faa108c64d88f9093614fc44a800528520ccc4564827904e25f45038ef71ce215f40df96fb2dee0e6406a86d118ee40549238ced0d5e33924becb95196a32dc4be8eed197529be1c98d2092fb14ac8e988f9112a4cb45fb4827904e25f4537482792fa209a503c39b140d25f64be8e70940f2e149238bb892fb0d2c72d8191037e575cb7d81f707322f9c923950d1829209e5ca882719765acc3efc7df2731209e65b87510a5606443cd858f0afa0ea49a1889b247e1f5435586bb2322329a206c827081a25f45038a2b9ce2484450ac29d176d25f64f789f1172a32d4a848eb492f75be439d8782881b1034b63897b12fa3a72206c40d140f39c46688349134a06440a995d72f1606fc0c796f72d82035409f8021004628ac50a8a070ea64e024d2c29516d910361a485410afa27bc4f88b951d3a0644a848cbb000a0ea43a989a519724edc4ca88fd0a5245f464d85a9097a194424d8ca7081a11046fa83d31c9126962c7873116f5209e4d28827188e320472d8ef7a42239c272dc57d170a39745b64c818afa320414d8005037e5bdc6f880d51fa231dc72d81f318313bb69088eb5853e001273ac82f1151311e65a829917ed209e4d28c47104e39c614d80049cbb0e6c19a8a8103e6217c432884f22fa4b749a14e5b874615f41bc83350772217c432884f247e45f49a1976909ee238c60b4827934a311c2a088272d8e1d5c5c28b6d272e5cec674837903e60e5c8364827934a311c64081bf2dee5bec1cc8df119d20e5c72d8cef18320dfc4134e5b9df20de419a8fc30772217c432923f22fa5da40f98c1699d31a7c6744c81977a2e149d58bba988f15f45ca8c6519725b1c6408cbb0f160ea49db88f724161ec433d8c471cab001414b8bf6988f054c73881bf01f6311c674cea11f3202ec1a79412934b2694b59828f136d2f9e5c28be7037e0ceca854c338f364b5c3bb93d4934b5acc73880fa8c8b1314322464f8c9e269435191451136230c14a8c1494df319465c865f196d269697a8cb68c9f29bc619864f134a320e14e8c51852a304a4ddcce7055e305a4d2c3490a825b1436286c10d7a4c6c010924f052a2692327c57d13de27c474e933f196a451444d85a90b46129424c8c9b000a329c04189bb0f66186c32786c70ca930ce5378c5107220e3c0f08c3298a329bc72a8c8318a2396c14e8ce89cb71cc46904e55a47230cc14a8e5498a30a741478c509cab069c72a8c1899d339746744c83830e32d465d83ad0d5e4eb444d94fb09ee13d493981aa986732ec6d88cb894df30cc5378e7506ea0e5c34f8c8318ca472c19d8be69907061c2be8eed2d8a1aac362970d0732207c5408187194e45cc06582ed0922124c91e8c9a94df320c5378eb518c929beb8793d9030e45cc40d914524ea226ca7d84f514de2fda641ce5b1dda320a73ace7518ca0a545f34eed830e4f6465d8bd1197139d66198c81034e16847fe81c71d4239d41478e709d433e648b38a129ce30a345fb4c8186f2) (ReplayFast.packedGroup 6 0x1aeca314adb8ca237d254bc37f14871e2c66d447b87461aec23d814e946b073451a8a43152e2b6cb7e940720d22944b194a97946a290c0e68adb280e0acc54b4e2b86ea52f433c4a97adfa2a5c9ad4adb946a4b94521cadb2bfe073414e8a430a461604a748b7095b7073414e8a4314a20a545f58a35039a0a7452195ff2222226c91f92170f120a540c883911a9a2ee414d8a84948b0a24b8e4a43948632447158cf2948733cc5218f791791290e5218a452a122b6a23dc47b0fa52ee6b7b8bb92a1141fe14a8b6ea0e71d4ca1b506f852a3082834cbc91cb2324254bd06914a229ac3a994370d5a12a454b50699546396453c4a3b95aa28e451d957b178941863a986ad286d41762c7925ea0b71a54233846907a64e1282bd11b2ddd414629280e28e9712a43a54a35853a28d4821c29b1f65410633c8e45257d345e0998d16a05724848884fef95c20ab461647139ee21c4c54d4fb5853a2b6e14d8ada99e30cec5ba4cdb8676488a644c781230a1e120d5c3a509ee13d40d5836b2ba9038e3a98595283205340714a35aa7628d2528c133146f0de48204a35839a3ed41bf837906ea294451a91111136451491f8a370d46474c7f74a37adee06fc06a86d1146e40541a48cdb191d28de9418ff4946b32246788a35146e1d4c35794372a122f0a528cc9719f2293c5289111113645143519509179d3ed67da81332056410619a96c8a057410c46d8cfb853a33ea7dacfb5208240aa822d22f2222226c14484f8a08316041d89041208a0e9486a838f23525802822c1871efa410e14e8cf2a083061c82083a524962f4464450419efa322a815cfb5205540fe14e8b88a0570a747f7cbbf17923dc45e34fb5adf65bdc0df8df101aa1b447fe8fd1202a0d3c1458fe09ee30e7caa44f37871e4afa775c393295938ae88888a510ce5d626fcc29b153d345e38e8a9098f30a74611c29518450e561ca94bc98530a5461441cd98f254ec0e68a92957f29d456b818901c22afc0658f4491b30cec8e546958d4a554233cc37d257d15766fc83950f2a123ca5b869d0d2a157446c924d0cf2569a63cc1cd18f2160468b85232686226c8a286a3052a2dca6fcc7292b1537668e5833b18392df63518b7c92e725cc6a9cf7124fd345e0e68c7d852a307263cc1cd15974844549c29b052a2a1a4cbc29b051e2a4a4c9c29d2c29262e06583e3092a50424bfc38f21a9240e9cc8903063925de25489b892e71e8479b49038eba44d220ac38f2dcd0c761d78eea85b30ebc0c88372839b1054a2781cc8483061c62941cd882a073426e8d171b8a178c2e882d90a8216041208777063a1d2246cd0571a990c7634d81d50dfa0c741c9902e863b07540e8800d003626dca248ef084831e849dd87570efa1bac96887a127761d5c3be86eb11e6178c0ea81d10ba21b044c5818704820fe4138837501424d02120c1d503a20e5c6fc831c839b105468b970d07320b6419985410eae25cc3be87110f424eec362802123da25dc4c9939929221b042ce897f0b82577412095c12a2a300c133825d1ad638ac0e38897039a0dfc46c42418042228c0b8816b02c6017428f83f5120645fc34f8397232e09024c9cacb132e49245f4497f92ee061c20a8d170f424eec36280210a821d5c16c89730efa47b438893992e1a0e6437e84911aa6265c4bf95ef2b82545430695db180635ac67481c702f605248f78c7929163fba4bfc4151a2e1e849dd82d90d8a00842a0875712e61df48f689770dfa12446a981870e224e64b86949107324f4c0e3897f13260d3c13880a118fa51941568fee93271df43888275039a02844c94d539aa63d2a63ec99315970de41bf8bee9327061c4cb946517d125fe1cb8dd9130218ac6fc4977882a345c3ab93990f424eec36280210a820b644b9877d23da0a547da4457888e115c2ba49738f424eecb8686c50042192c3bb86eb25c20d341af83f903d625ae6fc92be87f309bc712827285b3345c3d093bb0d821af4362970d07321d5c2ce84dd2c720cac388864b0dd625ac16c81d103aa178c815874906ea0e4c4cb8acb13320cec6be42d9834e137419586eb0c96491401083991b8640fc16c837906fe3d2c67488d918fa0fe463a496b8f424eec3ab832b0dde491436280210d821af4b86859d273225ac6e18f4f207d25ae0eb81d112fe37144b58973132625da81fc32b0dde1bac32592452c7200842a08dc303b20b6467481c71ffa0d3c81b963b017a54149f6503780260544a0a502f84de57bc13942d9872e07ac81582d90c563bd27f2c1c727d9345e7f281a70eae0d24922832b2c72160426e96c5272e1bac24783991d3a00340e881d52d5240ac1c782d91b5a071c1ba8d16a05709bc6fc82d89a2f061c1a48f990e560b640508df903420c4c40697011a2d3f962a08e290eae0d2419592452e8e58e439a872513171d5cb6293990d561b1435e86ef2e76123c2f2897f131625dc83989729fa70e7419d9248891f0f0c2474f718d8a008254ed20d2c5110567b8829d0536137420a8fd32a762a727e9c4b71f670a545424997830e265a2e1c5cb0b85265e95b8823132d236672c8aa08bb717542ed45c3aa2e1b3a25bc7570a820d243c285c311b20714b7896a3096e157c2b087db10f64a040bc8fb3060244d41b844158a821d5c2ce8153253207049029295295e))) (q (ReplayFast.packedGroup 6 0xa6c56993ab15351ace388926486c71b149dd4045839a1acc1b1804492631cbc9cd4045851601141bf96c71fdd24be031848711311f0e89996ca808b073414580450f8511d625e9162808b1acc619829b0afa5b1c29984d50322167c570892f126229042c5850102a65d446038ac30a3e2a8c1f083351516030423a849109262ae48b8923507a201141f6872302765a84899897d0126344a23ac57d0b52226c23a889c95175b1c0c88931125e1404561815311924c7c1cc83b910ca45f42d4952f09222a2c55c4c33ad8e273a603c75924d244cc9af4475a5de294423a4a8b8ca248d41e8816508591f0e0e6828b0d661f0c7da4a5189aa154c21a8a11844615d21f8c8af0f4a44cc93483f093bf0abc54547c38a6613540c8859f0eae3be41d787a124ce5b343e143d987b213c23e1c153143e147c312c6250cda162c8a746b3ad8e2942145c6b305160734508836313be0de41bf87c31639277e61987c3037e387c94380210732054c0df818f189a301c199833513be205a603c7530afa0ee49da885f10ca04a4427917d223e4d0c29492dd03e6301a626d27b152e4eac1998999102d30ce61987c31e9530ce3e181bf1c3e4a1c7f683990772217c91f875324661f5435d8cd4985f15840c28c7098370e4439b819109aa167c3cd858d2a6e45bc88e4a11881a306c63f8a1119c206fcb7b8c111be2543414e8c3319b9306e2068a1119c24a6c3988cdd25520aa46274a11881a28449d58c7e9423288c5129508930304ec093486f83e6306a3e1c153037e050cb6044ed891600821ebc3d709e10a2e359828a86c7167c0c89710851707341458363145a1a6cb638a510e5e20849d7853314824b5c96987c3025215bc3cb837510f228e450880a10afa14a49fa819a86c75b1c52881bf2ea25bec674867910dd0a2e0e68153037e063c2a0859f242229446d497511482162ca9481ef03225bdcb7d8e1f2bae18a401086d11fa24054145813b185e049c27692b101fa0d341b1835f22de40bc4c0428b80460a2c0ea8fe08c9312fc3244c2b86f20dfc64b4c298cd61aa2528c40d19c51c4e094819a872b3344b7b819101a235341ca42e381a20e520e6c2e3152654ec0e64395838a054c0c793dd004246fc011813f1369073661581cd0e260e5461441cd8e2630ac1ca82e3039a3254b758bcc8e2730ac1ca87132222226c91f82e3039a0de464a837f19260dd40c88a3b23a6182c646471398560e5438983a32492444444d829b247e0b8c5288e1f066a2a7a528c2e314a228ee51d8c7a8e37190c38d92d698570b8c1ca8c87039a294467b4c298a460b8c5288b859b762e2a55ac79b0322353470f802113290e563898ab5170a30ac614879b072930ae1d18c292222226c91f914506fa0dd417181cd16fa317c8e981910faa31743058c4c98530dfc1718c28970b0b8c55a837f19ea1e6c1be839518b12ad655a82e315252ad65c28ab50e26148c171839f1b76492419d8b72970b2ad43899111113a475444d923f05c60e7c90b924925be0ccc19d8129037e054c6688e1f02f2063c01089ad237d2ad61718ab515a30a6c5684ab585c6073455a8cf50e260e7c1c88ffd21aa06fc1d84ab585c61c4c54b8c1c946b2b7c1568c2a932b33440df819102a6063caeb9595170a008a389c2e3039a0a5461542e3946a513c38982e3132a2ad46938cf10e25349e55a8e59156a1a8c0a6881b24ea2fa47f688e299e30e94b454ab5852a2ad2610c08309965ba255aca5116cd265651a944f146a1a241718713156a0dfc4ca9439030e307c3a9833b10a12ad64ca9335208a1a247dc91ca932b1a244ca837f17e126561d18689132a2f0c6789248932b0d2455a8523243a265438896f497e30a545ba4bef8d3e13145098f990dee19444054ab58d122f0c93d833b16dd1c4e1718a35039a1c4c344895d1c9a39644e4c8d917e1257614a8b768d131e6c398834912ba495c1c892ed0c964c1c3e185610d121bc46a68dfb24d11c4ea278713030e27247be8cf893931c4c1bf89c90a464c24b1449c991b23082389cbcf289e1c4c19d8b768e272f141bf8fdc85c7073451a871305c526beb5989b68e270a6c4e48713135e2ad2541c29515052ad6528829514f926be38989ae93931c4c4d789bf852a2a2a4d7c19102a615042cf84dd037e5becb7b8e1f2bae07dc01089af137e1a74b5a8eeb0ab61dcc3bb961f0a3e19b437a49bf936e1e6c91c858f0d360d3cac88dac935f06fc0a985412f1605f49d88dc51a4e01dc0828dc30d121be44c0867504e11c4e92b83490e621e6c0c88391260e1f0c6a686f11bf62ad2171ca3509ba1c4c4d781b582a6070494a8561036a481425a93a5261a342417189b4935f054c0e092950ac206d49d2930d0a820d244d793b100ae373a389c9bf039a272477487131f5629441568bee9f572944550471385361c4a774c9cf05362b8446d8aa2939f0a6c56a49c9937e07344e48ee9139d3de6050869f1f553ba6888889b247e48cc14d8a43852a2a2251dc753029d273e4e7829b15a5273e1bf829b14862a0a4e4c9cf19a20d242a081a71391273e7f7839b06fe492419d829b1515272614d8a3a937f28d4b7d8e1f2dee07344df89c399d207824dfc021018206fc2a084dd069222b4bc593b10ba200340e881d500ee0f7c7748f99138626fc4e789c919b7) (q (ReplayFast.packedGroup 6 0x10fc91a83d1097a04ecb50407583221e841d796cd00ea598a25bc0451525026639f8033008a026427788d908160e8439f8473096e519cb598375130647fc4d944b788e6131439f858b008a102c1d081870afa207c51e859d0a6a135401984b713660ee409483332cc20f7491a85d50bc61d6c4c1869f017626e42349037087e008c8df912688171cfc019804517160e6c02289870afa2a04432917d08164d0a277c5350b3e054c0c881bf2422063c39995eb2bae54a452592ae813300cc0228cf72422192a019c73f0c3202641d187cd0a6a00cc1d8892720e60a0c27749278e7a01145e58a9716e51866493873f0132050c91a8045052a2dcc60286190d45260e147804516fa312c30cd1450a521862493c73f008a33dc04c80451782249c6ec473f808a073475a409981321cfc02287cd0066260c54949ad84f642424c1c5350322054c66881bf031e5bdcaeb95292bd637c40118fd103e626b239fc73f19a201140e68cdf146628c429a814307662b4204cc045039a260c1bf809919da1cf467e409986fe0dd40c88153006611cc02281cd0f420ebc90896e72d9a4d644b9867919d6292411485350286162c04c498399a201140e6839b130633b45268a4b0a6a050c51a83b382a606fc0c783b293070ebc4bf9211008a265a4b2d23518951cfe0e6840c8133135404c873f2cb124c60228c7c924f01145188a3308e60dd41bf843319e9249653a93d9153d23660228bcd27b23252465d25924651cce0a981bf222512de02284b68c97011464393d9178112de1bc837f192511ce0228c7888174d942948ba685431cbc150428b8e5e4b520d5c7570c961c8c14540458356513c02243198a724b4ca3696db0efd0a2e92696c483972ae443040458356072c02281cd08160a741458a1d06320ab415392bf08e628fc3978a6e88e74f8461243198b0a5a8c56c892727c10a2e14e86a309d623fc2c296ed24660a2c9ec8c9085170a7414581290d1e37bc1df8319029a0e740c385850eae1e843ed92612d46124414d86ab0e46249c3648abd14be48d455b440b853a1614b51902681d3128c1f1936108e603a436c840a85170dfc5bb41cb8356072c0e696fd124a00120e5c1ab008a073450a81cb05160dfc6738e5319de13ac3a988ff2ba90a2e4dd88d9266a30620e5ca151dae12dc73841ab839606ac498828a89ff54dc39783bf054314cc969858d229a1a6c3cd92ac8517072c0d58045039a1034561937d136e10341508c10835701140e581cd051613fc39988cb0f362594410857d02521cbc56691bb06fa06ac5378c36835736ec0c381aa92cb10442be882102521cbc2c68acd23760dd41be87c90d4e30e2465c8210252232c4b28a37171125964108129146e1cbc1548a6f16f1232e208872f17920aa45378b7e8e671044410812911961044399839d104204a4397896506f20df45378c3492cb061c8dd85472879232e5c38a3717891046a9b88210e5e14cc26a859d0eae4ef4afb931b0efa057420881fc89ff3024145c73d081a1cf47148cdd176a516c67141cb839601140e6828b119613fa27cc7572d8a13e447948cb92ca232c0e3898305364f645518da11541260eb6294910d8a593a4b2c8cb1e963fb48e548cba0fe10342be8f4f12ca260c7a7857d12ca270c5c68bcf073e28dc540812910ca48d48be88cb1751270e2be89650a82270c9d5839b150221948be88cb29da2eac5d9865107a237d24e1cb8f073e4874a6487110a5245c45c14965ad8a5c3435e86c10732123c4b244ff808a072c14584ff138615f44e4837906fe323c5dd8aa093930a6c9ec88d914f9270e0e58ace930729e453b93ab14d513fe14d829d14e513e6325918e851701140e684f92ea213fc3e6828a89ff10346718a25144513e60e581cd2ea20014159840d19b9072e4c181cb1836270c27f8da109f20de458e44f98afa16446d083a5242613e227fc1871fda13fc6908c1e89f315f42c883a5077213e4406889b0e064d0c094852918420cd463a49c38396306c0228a8b1306270c615906f1392291454c83412ab12a662be818707362a625bbc583237529162be8187103e0ee419a89c88e674f64645464b8a661ccc325877c8397011460d8a8b1306270c52280450395019e03393148fd313143f441cb9e9e2ddc5e18bf10afa313c3c5833503952f0e1d18b778afa2e3c72e8b76948b2e1c5e193ab178913e652284f89843020c32893b91841270e62c89c32e1931763288c2096d70a545f4496596ce0cd41dc885f10ca213c8be93430a522dac47987230e661794965896496d74b2c5b54b67852a2d9a62cc349236530ce36296c4930701145458c1b1866260c14e93d917d70a545f54c4f971e2a5c5b34983853a260c2be839b1fbe14a49b28ba4989b05041ee4c3b90ce2a02619cc1b008a30cc14e93d9190930ce14e8bbe98375d44545c045039a2a2c604c40d15872ed49ec8c7e951707340228a8a95730dfc5484a8b99060a2c51e840d1447288c74e428b881a3022022c1cd05160114b8f8e7093335a4461d4045808a0a2c0e68a8b0f3639c403a858d0e5e306c9908821025228dc1cf8753276a0ccc19d963513325d02545c045051607347388a8b05362ae41cf857d2ea22a8419a8a8110be2194427917d268613dc4718a8895732a5c9d5829b2ea229f2545ce712ea2) (ReplayFast.packedGroup 6 0x277e14d89df136e0e4c022834b0066072c19e897f052a06fc7f58be893bf072c7a58033067a0e8c4ef447ba5de48fc23d933b19aa387c56949df8e9e0ee495d885f15a648fc70f814f19a9273e38887ec937f54a4b3449a9a54a3c024bec58b28fd0e6e147839a879326a42c583c885df0bbc96344b58b163c021cdc39b096a48444be89b585360a747d9497d83221e841d796cd242225f43ef927f12e60e4c362939912722664ac6497da4220a6c413837f148512d61cd89af096a209c1bf8cfa896b25f425a8391136a2ad44db49b5853626fa25ac97d142a227c44a80330a56209c1bc84b5187125f6413837f0e670a54616439b83960e6c0df8e1f2422335c62d87332e4e33ca399ce1f00420644aeb9211037e072c399838f156a478467c47338066072c19e8a390ea2054c0df818f008a322c9c18ce30a6a54a4957873292471b144cc8f8887370e6c0e58ace8737072c1cd837f06f20a6c56a892315360bac5694925839625fa1cdc033067a07844928045073625f24bfc29b150525f6863897f069524960e583af139d222e1418791023d209e50a88a510ce2f8c01944b5904e5812197c0bb2c99072e019832f2e460cbc40f81ca85c712d426441cb8066222c02289251dee149c171832f03960e444be91e50e2252d4019497d92fa277c44541cb91161b5c0e5963492fb0acc445c033067a222c019853b065e061c4e5875110a22a12445c32f05c62494019804512fa0e444458f010a4e1d44351881b055a22543b4871123ca309a4bec1cb2c660cbc17196b70cf228ca470c12913690cbe17185892d460cba1cac79b07220e52445d29b05c50cbe17181e12d6e162414d829d147d0bae1d7897285c70b8c40f953b065e0bac425432f85d60cbc14d8a7685d754ec171837f124a00cc14d881d00090b8e01982e32e4600cc14d82eb05c6061c3a8833d10a22a22171c2eb0536072c17196cf14ee052c14e8bc685c72b845e78a4f05c6325a175c37f05d50b8eb7b8cd105c5221e21a9704898325f423142eb89820baa393c53b02a6070480b8ffd263a1d12260c0330e2a149c47042eb808a249446c41cb924a072c72c8f050065072e0198343124a011417581cb1dee1d449c142eb85d600cc1a189250e9e4e0ca9d80048397072c2c4853b05d64b94b51938b098229ca0e5c1cb05d60de44928033008a1c9c2c092db254a221c2aa88ed2b4a29dc0a58bc68e4f1c9c00241cb8a762494019815303825b3c999839903964b6c61d888a83970b04019804519de444c38b812903962a02175c2b301ce00cc1a183790582249402288d90a4e1604099871925b64a94175888b110e06142aa82b710ce205447695a5208229143cd839306da0e645404a458a761d1452289cb178d291629d81c12b962aec6848f5e947f4a545394a3b8a5e545c0104925853a00cc19e89250a5e272ca9d971f0f3638ac8e5902686df51f41b749cd837e273251bc33d2c1122d62f488b4946b02ec68c43bb877600ca4d1c30f134528ceac4803285b31e8416c486b805221aa4d8c0fd136128c60818ede944b00ac76e45ef8bde3ada511d2470065287629a8c4c888312c42204a15918600ca022c761008927769de86bd0d82595c01091da93a31724a2649c98b2a56f24e1c517246d2636127898c93770e14bba48a78c26229a4dcc58313a1249649285b2932f3b4c077976e860f42a4183929e903f00cc19e881e93271c2418b4987a46a0c4c8b8481f874a207a4c1d1d529cd2496b94892492cb03ac73d4931ac2600ca493c2811e89249649281c51095249614e81c1124a16148548711028600ccb09837f11c214b491a8ba4924b00cc14e9613038224942968ba517121c5c019837f17c621848ff8ab8924b00cc14e961303822e2438b837f11c35814470886717c5243e3ad890e896f101c43f41cda4125e02019c4b7039a011401988d98a76272c78044b7896e039c019852f008a272c4c944b7896e5c7c01944cd85764b1a25bc0330b0a133439e96a3096d1336019804511b21b5c2668a7515ba12dc99a837f15be265c1c78abe91b3011446c829d15ad2366a9d8032903f58441419072899b07142664145828a0f7239fd1d52416067c98787ac8e4f052c78047138a5e4292172c2e507e645fa325c58323aa482c389967e8c331aec78145ab8d3611ce25e84ef2dbd102e96383b2879306fc0a9818f102e14d40a190a907660bd4963409989361aec2d5403381320f24205873f0066192c022839f096e11cc9ec8a37150204a4432917d246a17145d34473808a0e7c5c58b8520e6538429486ab18f61ecc63943c981321f3439f85350b3e01140a995eb0322102c26a803308e61d4c1cf89310afa0f242c6879b0c320cd451b8a810252217c432873924c6213c91f917d0e4e1f542d493430d56124427b8529065a0adc40f82a712ca1a741c98d4d06e208a42f294970ded207e4718a868c3313543e680452bd60f243cd858d0aea10d42be8a9f115e28ec7218c7a879301141e486192756291c2804619808a37e21e4c57d073e01141e48a812756219456e8cd922fa2eda1e4cc93153e31ec1e4923288171864019864b008a102c9ec829517d9186604c87cd0e7e14d401980450b3e054c0c881bf031e1cccaf595d72a5204a409d8023146e277225bc0451249026604c84b689df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54eca2781c10a72161c55d85b109220c62194c03306521c9c90a81c112dd0ca61178033072e11cc5ce878b23ea00cc0e28a6d00662e742c284d50b3208bca278a4106522e62239c585038244da18cc1c102a608bc1cb8473014a00ccae58833063111ce0198ab1154e2ab43c593a917cd0ca633f8bbd030a30a487141b581d206d402643198d7211ca0dac319036a0ca497d44738da23c6a194c033038207145c08b9b14da35545ca4319836a08bc019839728de1d147fd803303822e045cd8b9d2b0e2e520dac1b50b650b965578aa7154a152c55641b5845e00cc0e081c514da02940da803314da44e40ddc2ab173106d60198b9b170216141cb8b9d0b061e2c19487170f5e0e64477881303360684094818505ca0c5c347870706d901360748033036a013466141a3943a11ca026c03306320134b7e8291156501362518319006631bc0c38ccf0b0606ec65d813303462054478804d289e33220ddc585037644da251c033014a1e220ddc033038a2acca2781ba863300cc6669723156614ec4e581bb855633220dac03318de03a401981b51985025604a81ba836b00cc5cf81c100660c640da92151992333c2d98cbb009a1c7409988ef111213942d38ca4863307040198ccd0b660c62172c5351326498a074c2e501d200cc07d84a30aba21fc0198cc300661a8c65e8cb318ce061c95b8e3f1019157643f8821025200cc661818710de4dec40692de89470b940198c6701d2061c65f84a301d20b940198cbf1986319c19c8033030e21bc9bd88710a8e203496f930b025215742969235193921fe0198cc1266a330a172c91505c921be1d5943c904f31acb918a94903f00cc4d48cc48f2700cc0e292a5155d1c9ebb593e088ef061c23b92b685873e24161455da6f638ea23bd37b10190b9617280e884a31d4412842e580660b94636933518dd0df68d6880c85cb1c9c3b6853b05ca0df40199335198e0eac23b9517195d0b960199335140227fc66583ab20e6157435586bb05ca32ba393c0330e4e513c3c480330f2333241588c008edb513c3c8437d875654ec1be472780661db4393479180664cd4a2d8cc68f1354ec559461fa542187a3b6c33919991c9e0c38033199e333418c87170ea24a2c019881910362a4444a81290ed248d42968ca48d731abc35d8caa896f124429784bb095212da35ac43b2dbd12de55284b7154d0dbe899836e86fb00cc1be8aae81d326bc07446a3872648e2251d2a51965103e319852d09461d3c462887f07c64c8c077840e8a971d3c35686a307c6152a351c74f0b2a18cc43f83e327c919e614f8a6c8c971c7430fc58323890b9626a8a1d0a021d2c2b982e481d303a40198cc118ce27cc5cb89f51986160c1d4859f02a64edc47b81912416471438887170e3a32fc659854109aa192c98f858b22e24ac452083f1180e147c3c095610efa187c1fa464b8066330438e8cb309aa1c5c65f85410e2206442cf89f513e6162c9588a4102ce301c3c045ebaa5a3b022aec0330ea2566c18c837f19720944636437f8b062f8218cc0330ea231bc65d825186724e0a074c2510b3200ccbaa8b9d173e2e045cd87530a76160c1d4878b266e23dc47c88fb23aa482c68b932311021ec48e28b950cf61c442c2864b1faa30bc18c80a1078a29445cc953b22e225dc5368b9101d22e4a0dac1c10b6606d2128c761006609440e085b32b361c9a128c033173a2e7c1288b8086fb00cc5588a9515660ca62c18717243109462c18717075248620e5d0e5023f09447a240458e221c548548f008067072c50a93090066047c14e8b7080670dfc3e68045039628544528867113e225444d923f109e00cc295811f07460cf41d883b926c65b94a14837506fa2fc438889b70d3a4efc94e82b7067a0ca21bfc11f12ba17ac022811f06fe0df45f8855d136d0de6a6e87e4808b072c50a889b228a1a8c2f5837d06f2072c50a889f112a00cc295811f008a0cf47a794f316f21da43888eeb207d17ae41381cb8bd6207c0e546138e9e49ac5ee932c839719e42f581870c260df41bc837f023e072c019833d0d6a26dc35c855d039657fa35cd68517d11ad6b428c1e8cf3072c83746139466184c08f81cb178a072c08f867916de0abc94d8bbe8cf3072c08f8b87008a0d2c08f81cb16de07cc019833d0ea216749c18bb509aa14d4314906a8c27072c2f589312bf917ae08f81cb20fd0eee041966a8737137c780411f87360eec019833d032200cc50a889f112a14aca14874f0eda17ac30988a510ce226c91f884f0f9a0e8c147814f2baa0a5414d8c8107725b949b583750d6a1ae414187890f22353433c82c1136e047c70f83c9132a302a08fc90b121a047a33cca891c3e3032309c033067a19e40198a15113e225429594290e9e1db42f5889b247e213c70f96fb0732288cb72936b0c261e4c3c886bb13ae276493c46798066285444f88950a5650a43a7876d0bd6226c91f884f05360e8c51196e526d6244448986130f26222a1ddc28f077511ee280800487770eec1cd43c9804203546e38e7e877700cc19e89252dee03040e583a3053600cc1dd89b703ea11ec33c885f25910eee1dd96b306fe072cafe43bb93be0e3c49296f71be2072c14e83bb156a21bc83643bb8066277c49296f70182387c01081cb07460a6c23d885f25920f2460f83bb1821) (ReplayFast.packedGroup 6 0x3d14246881e806f438c8278249006e3c7413a802f00e241b408d90e10dc6085c2f7934b10561984333880121ca42440568087229501c601782490bea01441008985105620b440087f304ee01c208dcd8f00a101c68c496a70f12424201bd0e3209e09242fa80511c5e38cc22990db006e01c487086e3042e26141e78829105a137440487f310ba16e434386830c761e9c2bf86630cca1d8438a95fb21ce239c47787450aae222416095cf023604d2038d04f006e438c12485f500e241b41008985105a1fccb5390e5034b047c04dc8e9124d01c602d891280a30144038809b045e2f646ef866f0c12379a04dc07100a23b0404d90df01f22f6478e8027015e1ff43fa81a521c208842028000834b06944784287a24a1b3a0d2c07100a23b0404d8bd9034a1bac12e936d050d0696872858121ca3b0486f80f904ba443c7a28115091a11c4547409b88a2116486d8f1d005603cc05787fd22ae3d5c870809b20da0a0c87285a711e1026e378845121b607443109019234a0fdc25383cb004217dc46290e7212219bc927952680e3014476090e301363c74013824f01e602bc3fe88031162455c3fa87f30bf242440d290df0dca16e403890e10bd2088468340719e3a093c01380f3015e1ff43fa8e3920da014c10580708bf3093c33388c521c21b8c42141a5849e06948728e311c6a169c87082211eae436c221844f0bf241b413f87f88bf3540c6818f448b4f1bbc30d8713050f3d143f7861b0c0644348928656834b5a9c14188b50be617c483690e121b6439c310804b08365a94ae087372799026e8718051013608bcbc3862b21ca455486d85f31d8244ec87082212d2e3d5c43689108137438c04d90df0dca069458986fd227601420d2cec10136437c07c90e30dca014405d825b14c6424448686f88137438c0288ec108a6436c2f9809b2276438437182212d2e22cc7ab411f84ee424204dc45321b617cc0288ec104b64244333809b21c21b8c4028f568137014412d909101763b0404d90e50dde047c2d38a62823f3b04077811e8137114c86d85f32d4e22ec8ab82831eae41b487086212276096c848827b11150146760904f0052085402885fb1e3a547c0d280f321b602bc22d84490c0e1ff48a885ef2a86551c87085f921ce20e414390e51d4e204c718936d01361fc2143c27d050e424241cc2c10892116c1df85fb209e574c13686a7050e439430d86950e1242bcb4c82c5234e1ddc86242879c6238d414387f986ca43522fdd04f042a00a422c845f21be436c2fd840113120f2c117805510ea1fe47f1893080a33b0482782150052438c12489851056200441c80511e3920e6871904f0bea09247608029042a261441687f32d4e439441c90df0dca03e43418667212218ac05d8a549073438c82785f504923b040148215130a20b43f996a721ca20e44d78f4504f618ac84849afa6da3d1c4ae90909073438c82785f5049200a410a8985105a1fccb5390e5105621cc22990db1eae438430d89af0fee09bc3898f4501de20e24d7c6d70dde1a0c33090e493531ff48a88870902b424440a8ffc932b31247cd49938dde20ca4bbc1071ff9257613b906c9263443c7a24925879600d47cd49138072042c6c849118db2558a486c27b023f09dc08f490b84ae23c6462909091030fdc2f988ab049e2204439890b11f603ac45f90df01163d144789090921700c407b941f015d23ee0189577079523c621288e921c222d487248c584ee41b413d8621111723047a248818062093c4559159015d21fe082808490e3413c0e485ef040243846c7906c9067186c7f941a59e3a009c079904f2a3e08542fd81a5015d1b6e057915b0db5209e14490e4903f11c45a1481594620a1c86a4813839642423fdc29b0f9f0a7c59440a78ff6029a3c9c41d21b51e2687288e91e891db63a9959e8e27120c89a46b1873a0eac66146a383663ff2335c28320d9192eb388b2e8c3f5a5c87045eb8b1256e22d8c29f0b4f0a7452c452f8d5e14ba2c0c27d212115762ae80c301962a9a2aeca6d018e2e4a2a5c20d0402082c87085eb209d14be5af86b11691072e13b827b04fa072a272ca59018a2c8a264c14d243512de59587151649128e2c1962088ef08f47fc44738f16393c554432989ce19aa172c67f0f161ec467288e6839b12b421d962d115d03a61d68d2d131d0136026803301d20a345fc41b585222aaa05fc651269d013602680e9036a02fc1728539045e00cca2790a5039a0ca463482ab15290ca619484770009073690a8033039a1c9c410872f03ae274c1dac167161d0b9605f83b52a76061c89c8f010b0200cc172882706fb02941be81a085cb3c042c4818708e614ec0c380330b4e2aec2d8849105ca0aac40f4473a0ae1e4a1dac713017e0ed489c8033155a00cc5578589146e12dc26443b5814a0ed4117852f0b323c743cd897c876b08bc0e6852f0b321e6c4be820f0f7655bc22884c88653061c9bd886f101a151c72040bf8eda02fa0ddc1232a0902fea9d822f072e00cc1da853b236e08bc1cb81cd143a06ec82780a51e3a116405f90e301225ae218cc61f137106ee0c3803317a22ac20dac04d01d200cc0da8319242a5bf40e08a6d289e06ea18cc32900660c645c08b9d172a1e2ca29864b09ea14944738b91247e1f3c355944f17321ab43d98b928633)) (q (ReplayFast.packedGroup 6 0x20ac3fb828300e63f8c87280f91e8a186c38990de813708041058209209e3b0486286031806576c04d8f9b21ce196c210842721b613c41cd4051a1c61b5c028876102e6438437e86f50c2e17a410682810c763d1442e883f026e23a408f4137841a185c01780331d8204dc0e590910aae4db478e822f01e60ad20b9d0e3005e00cc32886db013607d40b98ec1034a574c13a8273007a54b41408f4500ae025c0428cd1134246fa0d2c077124d05ce328809b0db61b5c14190e50dde437c07c82b5107645448ab892b144a413c86d880b22ce1cdc958830905fa5d9204dc2090a960d248624051a1c6014487086fd0dea08340b981a5079e3c7412781f5013609ca0d2c20d21c6413c12481f5013609ba0b9c0510dfa131436b805121c21bf430b820d026e3b0402990e3005e00cc0b98f1d01e6009c12787e682e7010c1408f450dda4faa09bcec121c617a4827824910d607d4416827510ba18f4229969680a3438c0178033026e0144760847105023d140d290e30db6186c7b990db0ee216040e8802f082e1bbc86f861b1c6a38c40198bf9134229fc24d840103463ff45fa8ded02e61b1487387052a011dc60fa904f04ea26241fb807688e3438c36d81f50df210941408f4508e201dc01e827480a31b6c0fa86d700a60a0c87286ef21be03e415a883b22a224ac827858100a23c74376c25b023d1b6e117824f04923c7489d904e826f438c100820b0412152c8278ec1218a0b0418482f10c06300c7cd90af21ce04742f886db1bc63dcc86d84df026d1b6e71a8e31084a19640bb8163292d065e01e95c081eb1dc43ba819701e91afe09391be8797014c1e546a183d607a42e594868d0f157c45b466b8abe4e72332c561279d198e5fd8033160519864478cbc88bb112c22e44058a7a5ba49078e488803380c918858f0b9a548c2b784c087ff0ffc86c84051d750ffe1ff84011d7d18ae26a88568c4719d49d1417382e6057c28f45b1ac7e2ca2043c5b1010d181e39191b08b4f181c14d829514a9046e2d3811a8203040437e460795f20a5c52c45fb8bf60a5414b8aac8bf72a1414d8bfa8bf30a7c53f45f7a0961e122f7c1d1249e57ba2dcc6230da9169e07c80f31e2d160630d86030cb1122e79d8f3f05a23caa057c30b03b902ae0558003015d120e287856b0fb50f2e01380728393004469d4135af0a40a208dce7301ee3b1a07ac0850a820172044c5f522a624aa043ca6305362ca2038c68322b6022c12180ac80a30fdc8ab87f5115603d486d841b21bd00fe6f88f44806f1e1c1e5402f805e046c01b805101122434848402f806e3994827802f21c2085c03890df010e00da017d04f006e046c33480710c361bac017822f2a3e0154753936d089a11840ea879b0d9e1f14892848b0d420f048ed402f80a2046c09a906d023e046c03890df006e01446958f1d005e03dc05787fd22a200fc7a287ef026b186c6d7403f83aa38c471a8057187e360c83687a10402072486d83bf007e45fc8b7411b806e014408d822f2a36399208dd0e50b0201c4872811b026a1bec01b90df0dc209745894135806e242c028411b80e2437c01b904f0236438410b8087810e3c7422f8f4d21b5046e09a8f4502361fba09ad0e5187e19aa038c03700a201c401e8609026a07b611781ec826b00dc038805108b23c7422890db08aa04d487286ed064243842f685a72122022c47d83f7104a41b41408f45020a120c2679295252d169e0288071006e0226304803d011104d601b80710c12014401e827d2122022612e81ec80e300dc22c8f1d08a2436c028951f135201c4872803708b2547c78e845121b600c40289189015a3d1404588e9212101c601b84592a3e3c7422890db00620144438882b100246240568f450116205201bc05121c604d487086e30112437c37e80371e3a093c07b807121ca209483682811e8a298c0d2c1031ff901c62f488b50db622fc0018801015500de01b80510b4e438c87280891bf604d437e90e10dc6014401b803d03a201c404680fd00ae008c3358057007a38c471a80850a7e0544880408980a202248728825034a41b2044d0e300a200dc09a83cf1e3a16e412790e1116a22fc400866b007a016c23880851e8a039c04480aa8b7301444408792879f114c1e785a7904a41b413b90910aaf096c31543cfa1b64384872866b021600f4871805b010a0fdc1e7822f13565e1a1e7c5e9114e22d410f88bb218a455c0b58924826b00dc0e880510c064634a96813504e60f3c30d83210cea119c1df95331ee6179439197090a6649a4aed8780879f04d401b80512a5a180c01e8e311c6a0f3c37c84672a66108432b865b13a2056cb8443cf80a200dc301803d084a0f3c836892708e3015c43f43cf884a016c3108085098a195a190c425132504d601b8051231a096c8488d8f12b9021e07b802f233217ba01bd04f010e438410b80370dfa438c86f86e5160502461fb8084810f438c01b90df0dca413c12485f500a2021c78e827508ce03dc0179533015e1b6c2c5880321ca11a43f9843f0d06199c8a59090810f438c01b90df0dca01449c6904f023641b414190e505023d1408f936d017619d404881d5040201447188e3500ae24bc35f8087218a058c0bb893b160601dc28f8023225205ac38592c6810f09fc86a835f064242ba038d0e521be) (q (ReplayFast.packedGroup 6 0x5a8c2cc82410eae5c342ae83510632061c1558c532b6603ec27e84f32d660e3c9ca8ca318c210d4b95857509aa326a18cc0c90f42161c94a80c5006614eca8b8c311396028c097829916d109066188587252a14ec4e595170146031406487a1025e00cc2d7849106ea32845cd8187055611f40a68c5301f620343a6875b2d660e3c3ff8ccb0a4a160c46c819f02525982097c033198a2e6464f8cab0eae0902095cb99193e32ac0c383188193031401980a30b0e14ec2d784912a2e5a8c618812f019218ec5538ab312322abc1f18e2115621c9c00284d120a1032606280330a76545c4e5812b19560f6c064873e87b714eca8b89cb018a00cc0958cab19623e54097412b818a00cc2d08375025604bc0628187006614ec4e58c311992327c18cc6192726263a097c0c50066161c29d89cb252a5a8c2d08659173200cc1ba812b8f260132062c0a30a76545c2c385af09225a8c6188787025603145958a5916422c8c27287570f420c62062c12b0f0e028c2c3853b0b5e1244a8b89cb2d4630c43d080c514b6014452e8a650eae05344c580cb025d031629d9517139603141598b42818b04ac3c380a30b0e14ec2d78491139630c415980c50f42109c59b875706330534629812f8aa64e52095c7870b0e14ec2d784912a2e272cb518c3102562c8459184e5165e192c1f18479110613ac1d695aa825714ec4e585872d4626d2051c53b2a2e161c2d7849113965a8c61884710066103c051879d2d661f5a064d6b3055603ea051c471081e061c18c80330b0e14ec2d784912a2e272c94a96a318620dd43e787e7072e08bc051863b154e2a5448d8917156228dc4dd80c90009028e0c3859700661d841ed8caf18c632644f389eb0c2e160cac387170a5a18cc2c0814d0ea23c043b38c4723aa1b6454888d50a9a1e343c781a10cfa04ac097888d01460f941f3927687b711f447380c50f12061c0198ca318c2160c38b83390f5e1eb42a883da8fcf1f3c23880330fb70e3c3ebc29301f51f3e238840f0066161c29d85af0922545c4e596a318621e760288c9f195619e60628788881f11c4019853b1396161c94a8b992d4619e218cc4710b420dd402684710b4230c42c396a3252a14ec4e59517081e061c0198319154e2acc3a780e886330c6423880330f270aac2de431988e216841ba804d0a76545c4e584710b0e5a8c02885a118624a542078391006633241ba8cc7008a0c642de440f80660dd4536863d17262e645cf840f009a1e2c15596650e091e261f1852d0b2e05343a89749137911c623885870a765a8c52c89cb0f9d11f68d594eb10a511c623e85872d461e24b5984708f13161cb51853b1396410a23ec7890ec2161c29d89cb252a5a8c22d847d16b91e261c785872d4614ec4e588d28f0f14ec4e58587252a5a8c32c829f15dd1dc65b0803319951cfe5a38033195d1c4eb258cc68e0b2fc45ce4473806611ca325c64b16511bb61d883728dbb0c448c687828db70f843eb46d98b061cfa358d32d14fd19764d28b948cb329b40198a528c7b2e440198ae88c772a940198a5a8c2f0ce463140458ec2011206fc0df132d180635c9772880f2abc002871915290f6e24e83db11aa4e3c300876681931c5c0c385830c6612543b3840711aa235c40888ed152206843d7812f02560322300c6d90fd5160640c88d70ece4e3c3198b911932061ca0e4557a6da5342239c38f08e603ea23ec03316b62c7cad48aee87ab0f54424447180660aa41598a5688b700cc15782b314a9062e3c5874f031631521ffc0f101ee39b2142c967154d0a0e2bf95fa83fb00cc59e8b3916762074599402f9f361cec85740019d8200041ff8ec1005e00cc14281fd20da540c872828321c2088436f8bfa85070a140fe8c3f20d907f61428ec1005e00cc1058bfb14fe07f487086e712ee437a0fec02f00663b04105899d17f22fec4d08285000217f423e90df050612648728bf50cd2186ca8e843b0bca07f493482771b06116c238909088fb00bc019897714fd0a167a288271d823d14077802f00660004493906d050a437c4d6910d1a56045455591251c1d0a160008e31135a1974886847d050a435422a839a8a970fdc32c44ed84ba45521ffc0f301f23c7422c90de85130ffc1444247848e253a238c4d90f3a0e6c3ee442798463312200cf0116990f3e63e8cbe83fb19a430d81fd0d9e121c424439b8b3a0d9215ac6b1172d0a2686e8ebd0806435a139c5330e461df2123c03313e508061e083c309d905ce3378172834b36e41238d3a82e71e6c0ca403f8c0a5aba000c00129224394144803e826b586402594f9026904de117822c80e71bbc039411f87a2450a04dc795297901ce30d8712805300a46ab892a80a3298c0198aac800300bc01990e320da014400090e10dc608345fd4001a0da0144871802f0066026c0008ec100e62fec37286dd21be0c84872407380023b0487186db005e014404d81f5209e09d436d81a507ee10844c490da80030144017809b21c601cc00090df0506439441983f70836436c08f8f1d01e60f2ca9e88aa823f1b6c04d86ed03e9000604d86db00661b9407c8283056a439441d88330fea0fdc0004073a1c61b6c017809b03ea413c137807312560fdc41588730506439430d916d0c02436c51290df0e26249a039c05321c6413c13780291256) (ReplayFast.packedGroup 6 0xfa41c781fd00660a3c14d8a5683fb0e3c1f4808506ea0c14b7d96f71c3e0e641a780210b020c1c019878b0af607f42948d0509262d14b6e8b3e8b0306fc01983490a8254249d881d1127a24dc4d8833b1de50fa62a381430a6a1e2c1ba83e90d662f7a1f4c547010a160418381910af601144fe89fb155e261c2808ca1195a2ec425083e8860f054c0df858b060d1606ba8854785ca103203fc0b700fd14c66c28d748637239c58d88ee80ff132c03f4045814601142428045010a028c18d906f198512d68fd87ac88e7028c207d07f172d0f6e1ed85308637011418d80a32bfe2c9a18dc0a3008a11cc330431390be16448a2923f0a92151cab243118da6444217cc733199d01160228713071e0a4c95f42f78536299a154cb71173105160c783c9237d01160228145055200cc1c782f685531e2c1ba88ca828b0114019808516be01140198085071e0aa458b4045810a0514022417d965e061cba894d3197505160be81452ea20b9465a41458af60dd40a242e58a464ca20bec7db199105661d59032808b02143ed8375084e3324594852b0f1616f438a84b5008905161c782e501f502160a28159010a0be401980a3129e254474e4159828a1d5c042803301460dd40ac854106920be40be96392ea249141898fe5147a3a744a589331fa624da17cc085071e00cc14e82f7851e2c4a0acd6c7028b0214019814502b20e3c58a408582b2028c17b8085197e27cc4fa8e9c810b0bdc05185990a820d243ab96392ea24914189808502fa3f9451e8e9d12de25044f182fb11be1244249840f13d105f6006800f1d3902163ab8349248a15040a98a1f02fa05fc74e81bf002a003404242f781460bdc5fc8cbd071e0a9407d42f785ee0e3c07d8cc7054a2ffa17bc38f01f616643ab83490a820bdc2ce83750b020be43c187110e6e0c4457c83a706350c462a083490f060c44325872712d90c6e0c3831b249632d218dc67f0f5a480c20642f985ee16641c7858101f60d2471c82f90e6e0c4470b861115f10be617b85990eae0e3c2c080fb05f21f84753831b0c220a3457c4611830e0a4ca698cb486370e3c07d854113461d9c1aa83a71abd0be61c780fb06ea0e641a6876705f22ca459286d90c210be61a4854106ea061c17c831b0dba05fc0a49417228a226c888840c8ecf0d242a0814313460c6a2c0c58101f51c9e28886288db3155492542fb8a46351a17cc129028626cc9258b2485ef054c2cc854106921d5c1c783af24ce4d6407d936d05b20be417d82f72df21e0c4d88ea71de119f60eb81d505b1192e1a485410f060c4c18896f91b3625b230bc1d528ae23aa308c5790cfe36d488845bd8af62a72207c43b081d16660a285bc8a63028c1c78b10860b447c182978a82b31d840ac8f3689fb4f1c5ff42ef837e054c29a8143253e0bbc1d94485abfa33020cdc4c52ecd05160a2877102b30a3c3d0819b075e06440ac419b828a028c6608b2d25ea2e720a2c19b028a0a3c595419b833646f424244b782f20cccb13419b83360dd4b1e88a510ce2f8c25b44f3ac7a227c44a852b2c8112de24280a3037e3be406081910f42066cb1e889b25de05142ce8a59096e2c9426a858b130e22bc2ba8b21110e2c8a25bd63d113e2254295871526562be2242c19b2c7a2294433814506ea2f8cb1e889b228a2b9c945855507cf2f7c38887ed096d066e1f391bd03350f9e0a280a3033606fc593833d854e29820cdc14501460dd45938aed067a0e74b0183b90a921554430920b05061ebc4e78b4a82b305642794145845e00cc0cd8145173648445138aae828b00cc0cd89fd13f6028c65f87a1029a0f9c55794d5196e135429a8987028a162c65081cd0a5213f465643e7830e00cc1f389b9084e20348a281a9283a03045608cac881f1b1420784852b4d066e11787a10b3a028c1ba8531033648440c88ef90182166430b86110819185eb1e889d2416190c8ea889b25de160c01995fb0aaa154423e81a10142138425e84ab154a3e445534599845e1e840cd819101464844019859d155602942cc8cb30c2313540a185350b1649942ba82fb0cee0b622ccc0a30b0600cc1ba85270e2a16648ea920b23bd166646b932b17f1066e29885990336184430b46198e221fb4329461780660dd4b1e889f112a131430b89870c7a4f1c5b44617ac7a2274905864323aa160c01986530cba2f7c270855524a9184697a85988337166401983752c7a22748ea965f0cb2029423e819b0aaa04a45ef87112522194a2ccc03301462e5c99f881b24ea59dc5fc44e18a4e1c5440784e08a6308bc29892112b8914c6019853125ea16061498b988a63028c01983750cc22e5c33f933f1032482c3d680450e2a162c65944fd81964d4a279c3af045e59e46fe44e5814a35e21f3c58307cd11f62c1963d1306227223cc33f21950f6629883d888e308f480943d78a620f5a207c6c50c22077a1f3ca2b113a47549058e5087cb318c0638a9487b700cc2de431986760cf4582424184ee3f42097d461101903264b28e76818b3d84b9b9016814703240628033014614eca8b89cb0b0e4a54b518c310f4204bc31d865900a22a9c55781870eae262a097c0c90f42031401980a30a76545c2c389cb252a30c4097824105322fd2120cc310b0e4a5429d89cb2a2e028c06280c90f4204bc01985af0922)))) (q (q (ReplayFast.packedGroup 6 0x32920d1c57d093616a444d92ef113a031c26a81910b3e3e442a984350b1628420cec0690a8e0cf4019819103460674206847b1402140223dc0330322150423d85008aab14a4994447b877e4ca42948adb13c906762be80330a46444444d889d247e475432182e518da04cc30b84e301f60f141d487530fa215547bc819c834701a42a3833d0afa00cc23d81a3013232ba0d1c0330afa130404c878b004215f40198c63070a0ea4994831b0a521ec464c867b0345130604c8ca688f715f4019809901cb318c46d8cae80d3151c19e854102a615f401984ef08f6333c5598c6f037e5bdcb7d8e1f00d2300432580c1073232c465d833703e604cc072871d0aa221f47c88ca501064c5223dc03309de151c19e84c10c8a064470f847a8c8b00cc2918e1f152a514c55844c1806613bc2a3833d0a82054c2cf857d0f0e19140df8aa7000a135426046458f0e15040a9859f0afa00cc20684d500d22a9c260c75326fe2a9403bc645098101a60c895d702a6063c98f928700d254a440b89bf00ee008c0b592c7069a0d7c31f478780661e1c0df8a9511b62ac23c3c033250e1e24558878717fd1e2694385230066514c54a8be50f0f33a4300c28d01f5151e3c3854700660a5c6004547aea200cc2a3829717fd02660638098867b15043c4878d032200cc0a9859f0c0233245028ccf18de28ac25288db113632ec97784d50b16290419d833d0c5611f48a38cb08c031e343c480330f2618046348cc7070a0ea4994831b19a614a43889171193d1806300878c8f2715f40198e4b0f1f32d463488db198d1e3601987890afa1e345588ab3152a2ab43c5838501ca00141d493b70ea623dc808920b154a53d43d7478d806615040a981bf1c3e192c368878d1992300423e97628f1b1b440df80330d7240523c4c7872ea215f401987890a4639e23c4c787006615f49a1889b247e1e4499491d30e251e1e019876f2ea2001455882e515651dbe1a48541079222b234ec69d25850c4e29f8307097a162c1e8917106261194b15978312f9130625e858b07a245c4189872309811d9e199948d0c723002399ce9b1edd1c9e5578ca1199a32b45d884a1018e50fa386d11f028658bcbc54069a23e04ec041956702a606fca948535031e01a209cc083223e14fc0a981bf031e04fc09c80688deb12644f493648dbb00cc1288c6280d3192c03446d9893632aa034c0230ede01a2369c1331a711a66a878fe88cff196c29f968c8c97167c6f88fc10c511926a608f608c8b1d644e346198a121d6c8d142258cce4524112461787023912308c4d510b1181e4cc870c8c0315f472545ab8d3a131405d86870c891666328961e8b231c442c693208b03127c319948c87a728f4022869f01763e6426286fd1bc6574cb5283d3075e34322abd32913fd13be1e4891c89c34ca43b844b7a92238e437a448d870e58f444f8895113a482c295857d0e2a1eac45a8764890b09fc86a41af835e155cb73447d8dae1802189c3c306250c1e516830688e701148c943f1845e289a1f4c04500990eee29f83ba87cf14f432442738eaa09ca1edc73d0d310e5e3aa8606863f011418f4391808a0e5a1c7c0451e310dfe0228f8286fb01148b54263808a098a19ec59b07e10cee2878c0686330114afc4313943a13ba183ca1d0b550c1626d90368423084470542ef807637020c1c7a503050a2e16f8d6884471d649714117837e045a0fac58d051506d67838d7e82fb00cc18c40bd817a185a022c3910089051639e8cb4810b10ec2569643299a02ca022c0a3008a05142424045808a051404282f8808b01141c781e081d30e94189404582fa05141ba838f257e2cb45ce857d030e01141be8ab0808b0514596817d173a061c1d6857d008a06d43b8874f29fe03a444d873f275a567425c86ab018212320dac145165a05f45ce83ad069205140228375136604a461089a7194505f60a2837502fa0e3c95f8b2d0ee215f43a783a903ea06d455841f582fa05143b8874f165a15f41828e1f19464dfc39f41b5814a06d4a7f417d828a0dd41c792bf140227fc59695090ea60ea455880a50afa06d4888817c836b226c44e923f23aa5c2c3e8417daea232e20a2c17d014602140a2906f02fa051404280a3198505f60be878b028a028c1ba81b516aa5b4459341b5828a028c0be8033197e06d465981430a6a028c0198cbf06ea0ea4359837e836b0dd438a83a906fd05f60a2817d08e60f6c14780a3266a2c9a0bec14507b60d242a080a3048e1adc456817d00660cf20bec0a30692150412386b7115a06d204ac153012a44820a2c08503ea0bbc042814503ea07f42bd804506ea0e3c5018a0501f62cbc0c3817d199a58f423e889b113a2acc97791d50c86482c38181a10252028426284e11976135429a858b24ca088c50e89870e2207346528bdf1962154497c417d810a05140fa817d03fb2bcc0198b9e83eb05142bd8375071e07f407d803315ca0e942c883b9067607d20fec28f0f160dd418381fd07ce2caa0fecdb103f90c1e0fe8db124765d4459241fd851e1e2c0a2837503fa2e6c30c8bde83fb5d44172865c828b02140fe814505df00cc1c7828f162d05161c781fd010a05145138ab2828b28145018cd102a60644aeb81bf060a387ca8482ef031e05146528cb1199a32ec01184930ea21c5409f84b683fb) (q (ReplayFast.packedGroup 6 0x11d44fd413581ae01a40ce818f01ae01a43e68153006600dc4ff89f7145604d444d95b7247e1d348f5418f81ae01a40c7819d8322167c3cd8ddb0f9a00cc91a91710c2210f421f96b3293a1b4435c80fb045a417c118909c831f035c03487cd0066068c2ec85df123227dc3668e1f0dea11f425f90fa81af035c2069111113648fc11c85230f9a00cc01b89ff0f161ba44e98045033a539206bc06903221f340a9803301ae075c2ec800d003e07542ef891913de06fc70f911f251e27a436a8147061a1aec02283491c0e27ecbc689fe80d3063c03484d50f9a00cc21d92cf006e278c2aa89fe80d301a40fa8239ad66289a0fac03305f61f342ab8036831f01a42be809900d2039c0198733026a063c11c879b03ea326465685290e7a00cc631857d0b52227c44a8a272d1229ba11cc0330afa01a426080690afa02642be806901ce00cc39985a9113a1f3444d92ef23aa04d40c782390e4e227c44a876b193108e634d858f0f36039c01987330afa48c434496b506ea4b4407d8711014a4b9c0d081330aa60f946308f9118c5063e2d0806901ce133c01987330f9a1b4435c90fa826b15f43e68033006e02644f4406983221f340198069026a387c27789190a02035a09ac57d006604d44f489e31232124ca9796f7113603041934135826a008403487cd0afa00cc06b82a1050a2abc5529713154d04d63e68033034627a44f1891913fe124c1f196fb2dee1e2c1cc80c1268d01a601981351c3e01a209ac7cd0afa00cc43b813513d2278c48c89f72a5e5bdc23e84d3113504d609a8239006621dc2d0818f0f3614d426a802102a6167c1429141154a2ab42678aaf2bd257420c7c135143a08e401081910066208409d818f00d32a940348aac847300cc43b87cd02a615f40d189e913c624644fb89ff2a5e06fc9d4889a826b1f3401980d713d227bc48c89f70b265d7a06bc13501ae0b9470f823885cb00cc0028a95080e480211cc23905070d2cbc54239806608e45578005152a1ccc36942398afa00ccb7b96fb01820e64206833d0dba15141288c6081af04d401b803303221e6c11c8e1f09de001454a828307d6163c2539125115e036406b84db004602041ea42838266387c3cd8191006618ec2c788af00d22ab4a2392d72606361a11cc037026a08e40198aa70d76001454a81330f3615f43a983a905061f54556871b11ed08e611c8021006e06442a0813502a6167c01981bf2dee5bec07e80830c9603041cc840d02520b94baf8523010600dc2be8033097e1aec3a987d511ee190c27183c5146a10b407d8651051a2fea172cbf503e60b946f583b38ca2163c25f86f30ce61012172c299195508e62be8033047200dc09a879b0a82054c0df96f72df6192c0608399081a00cc17282fb0afa336c2c7802118c62fd43a981f3076616acac8902303b603ea1d9c8770d72108a172c02119322fccbaf8c9f0b56180211ccaa72e2a18ea07ec54102a606fcb7b96fb08160ecc0bd834d06be002c07e863e826b00dc01982e5026a387c557852b1c3e0ea40c8804514fe184c11c43318c5e3b8211cc60b155904d601b82e50066008409a8139155e2a9c3a787a7119e0ea435d94430fa904d60108cd1032215f401982fb067a04d43a7813f031e2a9c9bf863a831f054c0df8762826b00cc2be833d0e9e1e6c2c7833126fe163c0108cd10f3606440228153154e06fc0c795d7237e0ecc05983a902f214145fa861319561a6c19793c101f619dc394813504710cc63a7802119a206445528c992dee0ecc1d486bb018214143ea960d17e610d447c81f32b5a49d4198433d995a5c5465042e5806e1e9c019876f123a233c716902b15590a0e29185a12ebe1ab424c80c108460e6446440698afa24842d14037806601a401b8ccf199a0a0c32f8c6e850700dc019828302860cf4019803700d2068c6678ccd2c7a227c44a932305060b9465881430a6a06442508a05240e14043198cc885cb050c01982e5067b48d465242e5999a4aac6004283806600dc6678069199a58f444f88950a5632ec38a932b180100de01b81a3050600cc2be8099195e28040c8829f0a02331a141c037034601a468a81910afa00cc04c8cad05063284bad9171094e58ac30842838a521382098c62f097a537a01bc069034615f4019833d006e1dc43a788c30132226c657923f07521f5435587b2806f0fdc2be878b05ca1d3cb1e889b113a48fc9059373081a4d5c9a68715050604c43d5848d0be600da172c03305ca32da19ec0690afa00cc17d9343113e225419e8771194600cc27e433d8afa00cc17d9343113648fc640803305f613820d1c0690066068c19e8a0508f70a14559433d834601a401984ef050a0cf2189d75b06250a160c88153037e063ca9488172bae008c668834a834701a40a9857d006613bc0d18ccd156632ec03b8191037e063caeb8cb10ea20944637813919a232948df8023092604fc3b38178834700cc14281a31c3e0cf65578d151561068e019840d03461dc4558813904a231b20d1c0332886068a142c03305f60a1470f932915610a162be8033050a1dc46519713195d0a1601981a3288610320d1c1a3050a2aba0d1d6fb033b0e649db40779c3e2aca034c547067a00cc034819d140a333c6378191070a236c65d8501196213540198a050a82054c2cf81a300ee) (ReplayFast.packedGroup 6 0x3b521f7c03500990d061a0834316090f9e59783ad15cd0f961198db287b30b7c80b43d784423a2a1eac4d50b1602e446e43c78e3252a206cc0bb0b1603621e2c58b1fa9068e0d1896c876712cc764436f8eb2305a19ec58f0d4e56d419e430187520c0219ec7970d210c9e29a916729e257047ea41f993da07e218fc4a70d6903bea6387d9203d032606480ef01e63b6218ec7550f010c3663b8784860f39a472384df1b0d0c061d38a7885f71d6429e935c85eb45141d697532d0d01a62a080690efe1e04a9693b285e70dd41f442eb8ea22b12172c4a5291d0b6e61e8823256d04d609a8e8304423eda15ecd9b2c390a867aa820d1eb908e60fc8e390c5217243ac95df0ef908b676180f31e3d085e2e682be842b1c2c179420383f207dc2ea81f580260afa0f2c18710a24cfc27a862c83530e1402641a39b3615920cecc1d006a2c1209fc20d1d0904d610b82151d2104c632f8b06825b1f6473f40fda00a08347e440fba9ca4f8a076c1870afa1e2c66984a30b7a239c47784f7228a45f407681a881cb3ebc1638fb081b30f448b883e7097e1c8c82d40bd8026171a04bc2db298901de0228df680eb1aec2114069a9f2065c0bc404f8c6a11e201bc49f21bd00d601a8191006e013c3d08610809f00cc03480bd006a00dc0c88a051406140201bc04f006a02f403b859f0afa1684019809701ce00dc33e80751df2030406c849b0b52226c97780e501fa0c4c07d40fd806a00dc3d0819109aa167c92e40fb9f22318432f8ca281cb15f404b80d9093616a444d92ef0b42039c01b8ef9018200d405e87a1006619f40c884d500ee167c2c583130aea5c5c65040d9806e00d405e80750066013c03b8cad18c6197c6574037812e039c0c88035017a01dc034859f0066280c66680371962230c3cd8ddb113610d497787010626329204bc021009e00d405e807700d200cc04b807524222ac4557865f1529025e501847a809f00d405e873d006e04d401a873d006e16849088ef9008a5b9c06089390f420644019859f009e0394461889b25de03ec07e812d012e036444c412d89aa2fcc92e970481fb00d407281430a6a03f204bc59f006a1cf401b92110cfa168477c8153075e013c66880452dce025c0108939057a06440a183d907ae008c1f7875d06de289a07ec8c3113e225429586b3265503ee0198bf5006600d439e803701ca230c44f8895242219f405e80770b3e4f1c1898c9881cb0674027c0350e7a00dc2d092111df203043d08191006619f405e80770b3e2abc55388c311364bbc07e8313154900d605e8035009e03943ca81910fbe0ebc908831d1dd60e4c491836c81cb013c03b80690066333465d912b18dd013e01a80bd01ca00d40198069180201a40198077017a013c461889f112a14ac9e1932a81cb19f4175404f999a27ec1754035817a00dc09a8037034600cc03b803528de04fc2d092111df203043d083af009e319432f8cb8809f230c44f8895113a190c44d92ef0a5600dc01992db01ca31b424d84fb28be1d9410f8be4806b00dc05e8135081a168401b92111df20114b7388990b4200dc9088ef900ae013c0fa81530346230c44f889511364bbc44e852b008a5b9c04b8939056e334409f80c10f420ebc03b803303ca13ec0988bff1bda267c4cd9357269a080c3b28035078e04b431880fa8263230c44f9323112a14ac01980370cfa02f40a992ab0406328c97f853f0261080e9a6945f02520ccc897960c83eb068c461889f112a14ac09f8033093610340f2ccaf0e2a4cac5fa41a3827e067603b8033031f0a5c5fe413f806e484403b8033155e0014558852b11861c5444f8895265629fa09ac6c503be146493340fb9f22154421b8439112500de0348033140600da05ec0bd017e1e840c88611017e4e643ae831d01f648441d78191226a181c62b40fb817a02fc3d08191008a5b9c3088902817b01dc0198f01027e331405e912b18d102f605f81350066168403b92111df23c0409f81530afa148c9a1889f112a063c02296e719a203ec05e8a26826b02fc07d8135144d063e6628751198e582ca2f413f853e03ea06cc30105ea185205ec0d9075e06442c786a713b602f4b3e41359206105207ec4d524ba3e4207dc0bf00ee48440198aaf1186227c44a852b0d62014205fc0690066332403b8ccd0afa4b14600407780d200cc03b80fb2d8e281450180370f361a241508c6f197604cc05f92d72b92329207dc19100ee039c0a9859f0b4203f407d95790eae3be433e92670c4a18aa07ec07701ce168401980fb123e3be433e80fd026a1e3a072c03301c904d614f807681fb1d5c93381532af20114668834912725b9c79982bd01fa53dc364813f03ca1cd418f40fd8692150489a88990c36015c4bd40fb80d200cc3c880778a8201a40a98033026a247c5028a03156601dc0df95090c9603f460081f301f6329406b818e81f730046378cb10926063cb5984c501f651540ed901c831f0a646644135ad8e01a40198a030345035e0c8859f0106317428683b280d3064403480d7026a063c073819d0f360c1c96c83931a99067609a80d700d21f34019803703a2074c91a9171028657d423a865102d60594101899c831f04d406b80690066063c9d7830712321c344fd418f826a035c03487cd0066068c4ff89190106447c0a189d3256a))) (q (ReplayFast.packedGroup 6 0x2c16f81f11ec908062f4821083cb3bc477987bb036a0a2c1708d72825f08d476d401f801e51ec35485df0cd240b200dc01b003e429c16a90cc803f006c17082c72171006e7d18f8b05923e4a00ace110475003600f801b001a27fc4e98015128207440eb8035070a25bc0a683a7237204a43f2401f803626741998015128200d40f2896e801b006c10089fb13a600540e8801f001a075c4a0803512de053409789ef028e148c099831b048e280c621839923720ed48c542479282148c01a8dbb12dd04be00d8941002a00d44b7820113f6274c0e881d70e5e1044123812f14050c6e01a896f029a07440e981d710423d647aa8f5313de0b4c19285232315080600d8015086e006c4b7820113fe005429589d303a2075c4a0912b118627bc44e889f23aa2254b44824796ca04a4381837524f9080600d89d30cbe005200dc0150066108c100801b048e56a44994247831600cc0d3831a80370cf400a82010af6006c1ba8423048e00cc19a893312ae05349f493ab096614a44b0871111e6251219ec1d703aa0b64100842300664eac4b0431b83aa075c18d8960831715ec295818a86370b64499420184020efa00dc20108460054a728399006607540eb895b06f60c6c4b082d90f4224cc00d84c886370deca72839903aa074418d42018066080449981d503ae064470381e187260782100c033002a080419e83fb12ad0ed61ba87110c81080600a8423048e00cc3cd894b0402148c9f4433d884607440eb872f10420ed419e431b863615ec97e867b04dd0efe019895a867b07440eb82e59f763fa41699016848f00cc4a982af082908fe019895684030dd41bb869d257d005612380150066108c19e829b1209006e0ea81d7030a0dc200ac20103a2075c4f989d301460efc48c82e5047e190400a80a303aa075c703913913ee0aac6a792be802b25044b781871232274c2f181d1003617440eb801513fe1d0c1c285832e1a0e648b9881923aa067c06d81290186122a1dfc9f313a60cf60e2823e85cb274c0e0823f8b66028c0e8801f001a075c0a382e5047d0b5e4bc894c840308042f181d503a217440eb8423048e028c13783b305ae08fc19e87470ef2130219ec0a329c60eca16bc1670b663712100c20108460ecc12382d7077e1624b51833d2a490efe4a081a913fd0b5e0e881d504de19ec0eb82d70e2200cc19a89611bca4afc19e895b06f612d4919433d801e178c2ec85d106790ece0ea81d12ba6527c95f426f84de25aa172c5e30ba21d2490a87468403028c12341df97d631a20a4c00f03aa515a096d08d046e433a086c3f301a6564a010d50703d2010c1e1401d96d6319a00bc3810099003e007801d0b1a005c0a4803313b625c200bc1a7003a0f2401083bf025a052400b80cf021a417200bc201006627e400e800f0b1a0f2400b83bf08ee1cf47ea87112b861d441d98dcb0d6e15f4172414984020522096c2010292069c10081df02590ece0078a3b038d077e100803313f20f2426b874f001e00742c683bf03be35944f286b71faa15f45b64201945a00720efc00f002e0ecc010401d802e55ac007c00f03be00749d3810d2efd003e0ef800f098e24a20efc3c9004208041e081df0d6e003c23d803312be15dc4b142018d6e005c00785e10b9e1d041e4841f128628044f88035040244ac4ea9017269a01140e3810d21ce0664793441f8792003c35b8021078200cc4af84cf1f2e56bc49a43c9802e256401989fc84031adc007801700661034500871513f9003e00b83c9006627f41e480330402169400786b712e2281446181871136451471f91ad2d0e27e423b80c11b8d0f2610085a5001e005c4b18959126a52044a84201801e28b46b285a50259003e100800f075e354c0a44201801e250c24784d28293255414e8942801f00cc010800f078227c42c78201145e0074254841f0d4e05249f5420180661adc01a94d512e105262da810d821a03fc10040178792005c01084ad02924d6c2634149802e00842568dfb079217742eb82010d9a03041e08f970d6e13844fc894312e255e4aab814913ca127c77244e1879200cc269c29d12a911ee5028943140200d46d889708793513c23d8017147a281423d89f508f6005c51e83c912e2250c6d884d288f7005c50d8033128e00cc00b8a3d12c600cc00b8a3d07921adc2948a2108f5135e5068a0489a728b45004477920e00cc48e43e587ca11da23dd4e912690f0e6ee8d1a803b00841df83c32e0d005e00b80210bba0f042eb84d3003a1b343a586b7006a138200ec3c10a8200842cd84d709a6054c28f874d289e1adc269803508f5005e01083c1003a005c50f848f01b6107c50b84e3006625444838955177624d2271c91d13f227d45dd897089c3285c4b189071c96255223dca2d1382258c483894712be0ea4250852908f5134e010812d0956282a267c943120e0acc4aa44c188b246da259c39d27b5129e2958b7b2c79128e3ca975c874b03a41d283b8891b5a6c7dd447b8af656c223cc78b11e90dae1b595aa81e303c4202443f80661c4c1bd8b1e887b2fcc57c8b6917f22ff424f884c887327cc21bc035128110d64fb803312a5108e4e98033127d10564ce8033126d101e5b4803315c5097e12f944a880b43cc37086e521f903c636f86e721f103ae20280eb01e23c42202cf4301ee) (q (ReplayFast.packedGroup 6 0x35720cac22f032916d6ae392be8b6708bc45c45ab845e571225ac4b5257d0c3e117830e8b4b08bc88745939f324afa2bbc22f2e8915c611787de88e708bc2394565845e38f22b1c22f2411155e9e292be8aab08bca154553845e19da2a8ca13257d151e117949a83e308bc0f84417882e4afa2a2d483257d150e117918c8a7b08bc9b6451b845e541a28cc22f2939145e34992be84cf099c95f426984d24afa135c26b257d099613292be87270e4c95f425b84b64afa130c261257d097612e92be84b3096495f422984524afa05ac0b5257d07ae11781ea83d308bc0f4450b8d3e4afa13ac275257d09c613892be83cf079c95f426d84da4afa282c22f0d510e461178390816302c495f40b7816e4afa113c227257d04ae33080cf0a7613f45948587252a30c4a8b812a8a03150c95f44018d4e4afa1cacb2903be071600b8914820b00cc3fd40cf819e01447ba8660819f01440828661038a198421380cf080214041ca40bb81764afa1cac427019e0e545cc44018cc2109c06781df0a022e645948251080114060198500880359242004501a5ca2bba082c6610e260144213810509fb33240198b5e820b071406784fd0b6e0aa499995cb0732041447091f889fb16cc2004093a70e0dfc6bb858b012510fe33081df165210fc594839d066a4fa41dc84f510be213c9608662829f1d4c019814f1c3e2d0a27dc0332c7d0bbe8aa950728d20bba047c08f2d850c967b68f67064a3d8a27cc6750705003e0078c4487ab003c1ea40d9801e0362205c00f081513de00796ac8273003c09c40fb801e03ea142c00f050902560078094810b003c04244ef801e17ba0e6c00f039913a6007902c89cf003c3e144e3801e13e20d5c00f0355138600786948677003c19d40b3801e02ca26bc00f2d01134e0079268899f003c68644c9801e2732263c00f1e91037600780dc896b003c3464117801e045a254c00f286910ce0078432891f003c8e1448b801e4f2a23dc00f25c111de00789c28893003c564443d801e195221bc00f2559108e007942e883f003c2804417801e56521fec00f0ce10fce007917e82af003c0ab43e9801e3a721ecc00f249d0f2600791be878f003c8ed43c1801e2f6a1dfc00f24d90e5e00791328707003c2f24023801e008a1bcc00f098a162c26a965286a72cdc5a98b5b16be2d0c2bc9712867b0d3c1a683bc865315049d98179030258e40a8918285df19acac8428b801e05ac35f42738a36142c44240178582005a123c38306ee2cb20dac00f0a2e144402f917f227a008a0c6c877193a32a424a8cbc807f06340da803f0722099c0228378831b063426a803f0722099c3f2835706b2283c8b78e1b1baa0b746c440e5848e240407242479eb23d6c1628f52836b00fc1c882671ac1063601f839104ce01146b087e502d318148da403f8722099c02280a306ea04a40c6803f0a1215040b681690a7e1d146ff8b0f0cc60d349cb9287087a00cc1da83c715fd00fe0c682ef0722099c02281b5048e00fc1864247808a1d14a448b0e8477028c1ba8033067a2fe20dac39104ce0bbc0c680450f0a1d1458781b50baa31220dac39104ce063402282ef0f0a1d14587834d036a098411d84d900ca37f211dc267008a1e143a28192836b011428a87850e8a06d20c6c00f031a14cc177839104ce0984022800d0efe09cc01f87850a2a49a4624866906a60ca20dac23b1c3506361c88267008a0634a6d819398922c3a0c6c3910d26099c13585d50f46064c487839104d6099c05186930f46064c2ea858b05de098433d86cb072e0a2c388870909d20c6c232857106e60e640da83bf031a091c16290bc877f198438984270af60d0cab88cc885170e4434982670d4a162c022800d161e0d5c145844907890a2e00787a30baa0ff41458e1a872f17541c8869304d6099c3d181930d96162c130844508a20f143d184d50e120c6c2ba835386a20d4a0c9c58b008a028c21d861106ae064c0c88b0f2306119425682fb838e0efc7fa42ef801e0bbc30d866905f6011400685fd1a46179217dc00f05de186c022800d0bfa19a42f291330eb60bec3ee85db06a20d34308874518810bee00782ef0c36011400685fd0cd217943ad9639001e0bbc30d8045001a17f433485e50eb644ccaaa900b0722099c05187090eea1f742ed8351115e45bc22a82fb02b64a040b288a11a3e021c019831d9c1e553455542fba2ca195a177c045063a3a94ad382fb0baa17f4022837505de0fbc0438153037e55d2177c045072209ac13382fb063a3a9417787110baa0dd48d283b5072e0cf41f442ef8baa17f46ff86570ac6105c177435386a6431c13c908c86a70d4c16290bd04fa42121dfc1c70d310c7618e82fa86a740c413e905e863b17542fe8657234a14f418e42fb8722099c0228c4905f62c3a19ec033081a4fdc5b442fb801e0e44022800d0d2a18741338261071e536c99c84e72b4e0bec1098e0106a60d44308833c876b028c1ba8ae315f22c24583921f16010cf6331804501460dd41d8859f07de15d45808afd15f6111429796e0865301141c7832926710c6e70d8dd5058a3812145c23b0aea39a416f8dd28477375416f8e6a836b423413e90d0825f3fd41ec8fba802b3bcc0da801505c20b7c624812f0475091e6e990590aea1b9c22290548477312415f8f7b1efe) (ReplayFast.packedGroup 6 0x686246801c83172b9c1288b9a830b4214169909e81b300cc1a04067803a0cd4019837501b206141d28b0906ea007419a8185074a036401982ad14d2007419a818501b20dd4b07818b074a00cc02282af16be068459e808300ce31720d0c375003a0cd4a22818581b2007419a814d0066028c1ba876d16b104ee09d802281e341f481182d320cd03661478033003a028c06c80f116aa56a41c98b5681e30a3c1c983752c1e036400e8335029a0e7401987710af64fa492484b30a522d3c38891711671036601980d9014600741ce8335051e05341c98b5706ea471c2a484b30e3a2d2c1dc885f228a06143d086112e7a2d0206cc39d003a0cd4147814d07260dd41dc886522fa217c42791c70a9206142d481a1008a00341ba801d27d214841ce814d066a13d419682b7072a1e8401980a3087e51e424c80d90c2203c206cc0450f420a3c019800d0c22036452e41a1873a053400e833506ea0ee442f884f27d213d419682b70a521484432917d238e15242d49249051e0e4c8a295f3018200cc022800d01462d4459984b30e2211ec21f8499224a2cfa0c5c03306ea0e945b1418380662ce2042cdbd1b7e18a480d401d808a028c042801c81db15fc8e2408583da01141bb804503da2c6402281ed030631b42bd821118d60c446378085152a0dd407681870e220de463291712562318409491d70b89060e02281ed042231ac1888c6f010a2a541ba818b072600d42be80a50306061c1bc81a118ca47549d7889d0b8a31821bbc34303050c4602281ed010a2a54188818306ee31ac1c5851318d90e2e02281ed06ee31ac1888183010a2a541ba818b072615f40c384e486ef07b40228085152a0ddc63683f107250dde3ab81ed008a021454a831103061e842bd87e318c60d8c5dd81de862307b40228342810b01140f6808518d60846108803525ea060a042c04503da0e2c6378211006a060c006831103be021427f8376810b011418881df03da0e2c6378211006a060c1bb81ed008a319429184d1071631bc10880350306038c1f08c5d18c20f8c0424311808a07b41c58c6f042200d40c1838d062231921c6c04503da0e2c6378211006a060c0c3857d06ea0e3469289b3138a31b21c6c04503da0e2c6378211006a0eb40c1438bae1a01140f68211071a319401a8183029a1504006837507320d348dc838b072b06ac23d438d842200d4a6a8182871704a4108804508220e440f68035030614cc26a87a1001a03642c583dd039a318443b8e54810b021463143798a4600d46dd818286ef36c463643538ac611aa1a1c03516310cbe24d8493152a31842858598845f00344724211831607b6022819b80660a5457b418b808a2c620c1c04516ce2e020a2c38d00660e2a09ec183032904ae1258d4a81e303c45a08495166903c624f84991661033e07886e3080901de03b96f6819b010c01e811480ef0334067850b0bb201dc2c7839108c2377a067c0cf025603fc7d6872a8257131403b858f019e0e4437c853d07c9035601980351981033e06680d103a2164c025802300ee162c405860f0176163c06a9167008a033c09583c3027a0f4c262819b1bc637a209eca8d0bba19d42694077828a062c2f985930ade459c03b84cd036604f42e3832e83170514005814f098a07b430186fc829f18240f6850a828b13140e880d101660334011804b0b26119c28d8045019a17646ef412b862a4a2496341059db20a0477f40cf86120bc496340bf8bda100c10840979e1e3b8c16a8f26810b0114006843b0b1e1a6c43c808501721e6c26d81cc8093162ca9a84b908765334361859b072e0de41ea9654801f003c0248c691652025c6638385009a003c5948097198e13f405f8db11731025e007804918d22ca427e879b0ea6033c05f8b99030e053498083ab2902206440d8cc523aa49d40748cb50a46462c04b92b681d31634410872f02521f141ba89b2819f003c1ca8049801e2ca427e80491732033c09581870756492c0a240cf801e2ca40248b9909fa033ca6c88fc819f13f40078cc70f16003c0248b99245a13f2024c00f165202fc095400f820a01440678033086a01245ad83fb15de003c1428b4c801f00cc08280cf00922d6c1fd8aef09fa01441d1800f0b4210d470f813906a5012627e810500a20e8c00780cf009200cc39e8b4d0af2053a024c4fd020a01441d1800f019e00cc21a8b5d17725d44577923b1699003e08280cf03be00cc27e800f16b600cc0c58b5d068614ac3a78bd52b42473c3b483b9169a1e6c2c8400f83be00cc27e800f27562d72007c4fd020a033c117803306ee49241dc8b4d01d22084a9b8aef009204140288435027606fc2648153001e3daa1bbc1df06ee24520a7c0330a464444a74889b15de48fc0a7422f866a077a049c22f01250bbe11782ee802b08bc00a401f845e007a010c22f00411806117946881b3036495f45fda7fe4afa27bc4f7257d17ce3f492be81f703ec95f407f80fe4afa0d7c22f035d0f4e1e992be8337066c95f45ef845e4ba2236c22f08d917a611786a082e708bc0b9409b81364afa2f2c22f28a90f6e11783da8bc708bc9c345e1845e25f2197c32f257d138627092be8bbf3bac95f45dd97de4afa2ecc22f22c1175e1178de687f30fe495f45d1a97a4afa2e7cea1257d171e50392be8b7b33a495f45b7845e))))) (q (q (q (ReplayFast.packedGroup 6 0x10742e2814f0df9171604383470ad61404286916702d607442e245d980221b9c69f45c58e26136c0b8834900f61dc427b8e571c621924b28450d810e183c2b4850d0a22156c2819035086217f425f84bb0e26459caed96f902f61dc40e38e570c6a150e06a8b06876f395c72f8d291a961b8c0798ad8868f0edc26a80870a224bac17e83472a6644ba214c25b04ba16ea1a3c0871f5a143c28187830ad614043b88e19068e0cfc5ff43b78ada15ac23584291c32021c2b5846b0a0215a42ad85432d5611a42fe841d097600046948d4b076e03cc55845438ad611ac2b6846488d73eb4043446584b60dc2231c463055a0ac465a446397ee0acc609445980223522214c25d06e1072602281c8860f300c3c24233853216c2056c7c72bbd021e04380ad0c0202b404385690ab6146c23540ad810e15a42ad823308d6011430480ad1be619bc2eb42338852116402280872a9e1712056c235046634ea043c463204215a42ad830708d6100426a84d908c64ce4043825d1be610a425d84d51a5e36746d18d6d011602b2231c5690ab60c1c235825d007e411c21540878ad2156c183846b04ba00fc2b6856b010e011c6b19354810f10a425f84bb038e15a42ad830708d6136401f8401097a13542159339010e00cc01a8cc118ce503c659442b8022352a183c429097a07442b584d509b61434288855b0a06010c13484f704ca01ec217842b225e5864a7e87c92df238c41838e691cbe1ea47808b508857096c132856d0ad6135426d8d632a0910a62b4850d0ab6140c2318465085610a42a18268848b09140d245959ba637542ba4245848a34ca2b3c77b2231154e30293ef232d15362b3886314ed0d4e2a9822f06a50d0e0cd8b18842f07a40f5800b042d0cbe0108054845f17640049582837b00842ca414b833600740a5923918d9052e0cd93fd18ce2c6401a8b81029636c41178c6e8297066c305819b18d614ac0a5801d06862e04a189481228a31bc44d94672c5231b20a5c54d0296066c0de8b810c0e31bc58c8c67045e4bd4635422f8b3a066c58c801d045e30ccb86854118c60e645f28239019607cc83683610b320cba0dec19b0c0e31bc58c854d006a06f463346078336181c305d3fd18cd181e0cd8b19003a003401a8b811b6231b43038c6526ce5204635460783362c6401a943917010d0e0cd83428a9b066c54a45378a6e545a1e3d3bd26360dbc36383c687cf05342a643a187420f9a2f9c7570c31125e24b8678817f59bc2ca402b805602fa123c381048d17b6239803e899b0754266410d80f20432251c58d09451776778827083af075c38483828a2b1e548e489dd08f64eec3ab931281bb003406e433b8a2a0cea297c52f001d16566ef826c8a9f4eac533454d8b2a153c2a6886e8b2b16543a9889117a509d677a8274868f00cc3b88347160d148699983990a4115fe32c857f14b1171e64c8033166117166f98233046e389a2ccc033070e0e046364183830632820d4c2c103510dae1d686bb06d61f522c9c593101615422c8cec11da21ea4766457f95664cd4558454980ae05221d0c3a10a670e8c0fe4521918e1e648fc4513806a2be21ffc3f306e108661ff82191d8d13f65958035197d13e678482371e4513969088d6a87ff08641ff44cd8c3613e20d7c3af035d079608481e486b72aac01a8a58827b0d6c09e42258b4a0452001c683044a22ec001915113090c7e00e865f063e2cac01a965d09990c7e00e865f0a5232842918cb7007e2cac272831f1959139600e8035099a061c3e58375074e053432f91b9196e04a491a82531941133632f8b9a876b0ed40198bff16d24cd46004053a18e20f400e402980a600a2264d4f9032e05fa25cc10904e112ce01f8045093f003420b8270893b1a647fa449b803a028c5ab93ab16b112669d58b08892b15043be44618762380222ac96d02d6228a21fc04506ea0fba202c7e5003900fe285803e874b0fbc2d3427b85ae0072133c01d0f760b5a130d0591f420ba488141b7824a0d5c1a681b6807f00fc13083a504ce10147c0827d04ee09ec7d38f772a063cba133c26704c240c413e827704f6417c81195031e79101600e826105a2421413e827704f642f483395031e81100e1018dfc874b09840228203069a37f21a0c0db026600cc5fb423b803a08ec06d430184f23f8209ac13504d70dd41a080db00664bdc5b440db95c6019c57c403f807e05bc0b3815d04c2036c1c78d7b1fc236ac12a824081b700fc0b3816b04ce09ac02282d308060d341ab8359042a4a1c9cb8dab074a036c08c80c90602400206dc16702d60e948b7956102320f146bb80da8807099c1bb42d3803a0114169966c87cb375c60742d39ba60b4c734403f803a0e4c01f40ad8062445c26f8875100602b41eec0331cb50f56022834a87a7166cb1143b99c0a37541698e6a874b11548e0439d908a40521cac2d705cb059c172437785ca007216bc2d7207a0ddc85f438da1d6414c1748f9c871738547dd437785d23e3a18ec31d06ee1ecc1bcc32d0db22ab21bbc6610f660cb21a0c0a316de019c5fc432d865a32a424e8aaa865b129424c8aa6862300741ba93f70819094639191708423028c0c68067042219845d28493175d08460518251042212545d14251893e12645d0421181462eb40338ca883db028c53880671555) (q (ReplayFast.packedGroup 6 0x9aa0efc14b03bd07a6107830f049e092c11a90e3213600742bb910703d2011c1aa816083d3093c12590e3008a07a2187c20f09f23c8c1268f1d0aee00741878355012d08f611e8b22848f16641238342862f0c5c78682c71e250c5e17082d51e150c562ba859505d2361a0b9c17301350c1e00e80a3172e2e6c573912b0cb90c0e3cd92d085e7007405184fd164e4e8459240ad815a29a2136ce6104923752121c74509ba400c1218fbb2c3a0c0ca0142439f76400cb0e8e97079a403a0f6cbf900662c0209ec79b069e0d5409e41c5855e0ac407141a58a3a14242f785e302fd047e0d28ab114b209141c28a6d030e047c55581c70f96197c0028aaf03da07140948aab1562160c556933f228a226c2d19235154907b6555824514da4bdc52c411f848a29b40a68a59030e069455883850b06038c160801f155e34c43a8858717ae047c0949038823f2ac452c838501c6007c557824514da061c952800509aa028c2cb82c10b3a0c5c6f7868f0be617549fe9235023e2ab455281ed0a5a18cc0ba8e2307c2502a0f6caad155e2a94a0186332181071607191bd0f420d8cb62855d01c229fca488f8c834b29641228a6d038a2abc3a882c11a62038c3ca8919048600141368375014607b41c981c728ee15f43818129246a14d41ed8b65154a1ce43dd8581034a2ab41a784ce84db16341228a6d155e053452c80e30f2a09b4a0b881b112a1f1438882f30a5a14ac5528c3115550bce53d8aae84db09141d38a6c848707145578a590ea20b046989382838b038c3ca801f18862aac1cc8411000a148c52c8245026629b40a689b323160dd41c087110a01038e0718aab156609145368347048a29b40718aab14b215f40e280051566021c48c82f31a6a41cc55886ab26ce0c720e2c0e31556148c2bc8ab329d20c52071c26d01c6071400240e394b209145368ab301c65d3c5538243154a2bd48308aac8487038cba78aa7048a29b4559852507c60f9a071c4d1048a29b452c8ab3155e149c83980e30d560f841838aa507c6090a183ca59048a29b457a830715590c561228a6c860f516c55941c58b422964136873d038a2a52136c57f048b5d541ad42438e962a9a11ec033168e4eac5a441c994ce072453441e3866a0cdc19c8bfc83bb071c0ecc51317f1075674c9058837b30045b48d5917fd069611e885b1b3e17820b9c0970486441c0b0d0bb05aa3e9204dd0851f020b5484f4087815a2aca00fc587003d01cea968306803f007c29c80a30b5e021c039826f04ea1674b86844706c901ceb6285390eae01cc3c280870b5e44dc04d816107a5026e1bd85390eae01cc3c2830b003e026c9fe85db03b901ce0b9837b0c1a07543bb85390b5e007c04d93fd0eae028c0ee973907f217542748c890c4601cc891417386f61ddc0ea860d0e4a028c29c801f0b5e0c540b98d1d070505ce2e9879f09d20c8426683c3008611dc0bf408786f607549fe80a30906021c0ec839f002220ca043c01f06f61d5c29c80a30f0a05cc185808682e714e47ba87570f0a4ff40b981e30bf60a742fc417382e244da04dc0a30bd5007eba7801f0a72130200fc5390b0e16bc0b980a3003e026c136844507365c3204dc7a10b0e026c29c87570f0a4ff49dd887b200d026e1bd830b0146026c251872303b9026e29c837b0616007c3ab953103aa4ff4051809b2672145c2ea86cf09d105ce241853906f607542e0836f0eae54c400f84010692577a00fc5390eae54c41bd93fd0146167400f85890e6213040de8173045e091412581a4873f19d4334826e86f730c475893fd0a721e849dd887b0b8645b20eac1d503a214e405183b3098209ba184c95b006627fa0f0c54d06f61572076c71d01d90726019839f275653249b1819b0a462994ba88004815b02b400e83750392078401a8309076e196455893f7075600144e289b2876f02b40e481e1006a19641a3d481155d0c2605681e105e700d499a865883c329640e4c033003a07842a740ad81461f341798a60810f15ac2ad860d015900460438fad076e10a417880450ada15ac2b4855b002211942fe4011876e10a402282f10ada15ac23283b708520c2c1848459068e07243d4808703a213640088d4308a213b42708df304fa351430d86271a8234dc2ec820d0cc510a68b380868613021c02583b709aa136c1848146876f021c2b6856b22ce01141db84ed1ac6021c1db845f0856459a1dbc08709aa10a4a998fad076e096c8b380450ada15ac6b190ac8853021c7d683b703a2136c27b807b20690ede0439167008a3eb41a387a70c1e15a4287855b0a0616ec23485fd083a12ec23594f90f0610a41db800088d71444897442989b213543a08e68876f1ea472f4347810e0d1c02285630726021c1a380450ac609942b4855b007e11a420e85bb2d5617f41db437190962ac414f8cc6868f1354043860f09b214441a383712a6610a423587490e820c54b7c4429810e1354a9984290a3242b2235c56b0ba10dc61a38087009615b42b585690a1a1714235840110d2096c46883708b8b140c1a38429010e135430784d90a1e1712286c34708521354043860f09b2143c281850d0b8b1e143a0450d810e11442b592c28853021c0259618868f021c025856d0ad60d1c28694fd05e23eb421483708a1b021c7d6808700960d1c2b585010a1a) (ReplayFast.packedGroup 6 0x569c2ee803b01fe025c4b48286812f006c3ab832b008a003400985ff09520d3c1a8859d002a2604a5284b280770114896832904e5006e00a80130e2201140fc801b007602b4034809706f6157c2b086ec815b0e4c12c834f2df6385c1da40978076006c1c980130a820114034837b0c1a0c9c1d88e01061901a601f82708077006c05d8014803700540098541003a0114b9c83910e5e1ef43dd872d0e4201a400d8097077a0dfc01d4097808a003412f813d0456144426d837f079205fa00dc013008a5ce400d406980260e443dd80452e72083a01dc541008a0034a8281510242088c273401b8636007200ac0130146150400d8d0129f200542d3843f003a028c17d401b802a006c1c983f1010d005601d80130a820114006801d01461d5c4ee8b0d091e11243629399066a071c070806901ca005444b403b8076004c2a0801d01463404a7c80970eae4e6417d40978026028c2a0803b1a0253e400e82fb2762028c0078dff08b6077201dc5ab0726006e0228013032e00740518375080a00541d282fa802b00ec0ad8013008a16743ab832b0bfe577c07a4013802a004c00d801d00330b9458740158026006c13d4013803600542a0804506aa0d34b8680970efe1254b998759042a004c0fd80c5015a5bec1c8803f003a0e3400c855902e612e41c540ad842a007402280a306ea02f405681c707de05cc0ee84990a8505ce00e819304c1031604b84950a821dfc10a8507002a0d341aa801b02e60e4401f80c5250e05c4217843108a609c20c9c1d51ea20ba410d8e8082e7011404b84950eb21504b99801303f61dfc10a8507002a0d34b86801b003a028cb7d8083086209841c684912a4200640de82b48193011420140c5803a028c0e3838a812f0d541a68e008037005400d834d2e1a0114975839104b2459c1be803f0a82025c07380c52a5a53f4064822d00160afc2ea87550f0205cc36b865102c2167c0a98567068e19b437c4173801e05cc076c019038a1562062c09701ce006c1a6970d008a459c2a080a30efe125410a84f101da05cc0e380c508c505ce1ba8045074903b602291670a821dfc00d8495042a13c404b80e7002a0d34b86839104b20df401f801d06ea1b5c0b083ef01da126c156823c82c3028c0e38e0c812f005400d834d2e1a01141c8916706fa00fc043872b002a006c1a6970d072209640078e01002a006c1a6970d010e5bec1c8803f06fa01148b382590a821dfc24a973301d205843ac8215002613c40fd809702e2064c0b99012812f00fc06f8de10475006e00a839104b201148b3837d007e006c04b81cf0efe12540b3816b0eb21d5c007829f010e044446080e902c2037c0c9cf230dc63c820b0d09b0dc6425a074d0ef0dc643b206fc173013709dc83c4097803600541c88259008a459c1be8541003a028c27880e901ce026c04b80df08c60ac415981dd018903a600a839104b201148b3837d007e007404d809701d20584826817310623e7c2df90b482c3058400e41738062022c83a904c81d3022c01f801d220e43c47d48e752099037e1c8803f003a1c4c628871d220e2864878401b802a0e4412c804522ce0df401f8541001a1b5c23d80df039e006c07480870816118206fc045001a150423d86d7002a0e4412c916706fa00fc3bf86fd078a1314255808701d2059c0b5835b1b6e037a074c01d0136025c07980e902e23acc76882d51d0103a68018a192025005602280150726085c2f4837d003a011428d85e502e5005600e839305a600540ed8dd501d20d3c2988fd91b9903a61c9801527365c34152800e8033019c29940158f364e6c00a801d01460dd40f680192e1a064c06d840700664fdc2ac80e917ed064e1c996fb0b55006600e834d072900562a08045003a58e43bf91d10eaa00540e78192802b007402293d102fe54b47b48355057e0e4c0f28019034a005419c4379810e06cc06442bb8576008a17ec2fd2a810d6e1e28d76800717d43338002865b2dd40338bfe862f09dc7ed4047808e1772188c379065a198211ecb0715fe11e458440ed8722011407685bd2df503b6051835b03222cbc5938b2d008a003400e8375233623dc90580ed164a2cbc596857b0132107c11e4307846e372200bc01d0146005c1838067081e2bc40fe946b0cb90c1e18b8b2a802f0074019801706220c1a1c2cfd5161506ee0228fd503750dee2a0815309910dbea8281212ec234220a0c01d014603640ec413b828204ea1b1c04502460d34ac687dc868f018c209848107e902b610a93d6810f02b40198086866b0cd400e4317803a028c5928317165d0b7e2cf82de8673359c6be42df803a028c0e38da51b160b7c6ca43358cb2019c08f4321866a0ce45954317a8d62c9a163c0a30066019c578840f094e1c12054c0a3164e0c7c596402d814632fc18f87708037099401f8259008a54b400e83170036365c045903b106220d441b882f22ae20043f9802d058e02a473e42c7803a00fc00d82591b2e199c132831701160114a9682c705921a148b38f86858f2524054c027015100b600e82591b2e099418b808b007e006c02288a9005a0b841639167216500b600e8265062e00b412c8d9701160114a968321129202a607980a88643011400e82d522ce428a18bc31712590c3e5a78033196d04c600e80a3006a04c40ce424b83e6))) (q (ReplayFast.packedGroup 6 0xd3413c90c6810b007402980410fca00640429031069a3602042c01d05ba00647c0805300821f941a682791f3901c6029807500a6002c042810900e10216029800b008202141c8807d0f760b7a042c053008200742f68d6080fb01141c887b90125014e0058041003201141329493025a002c13280452a5a006403e8053046e425a03ec01d0016099402294930b6e01f416490bb07220d649684053803a002c1328045292616dc03e82e1059215542e585c90032003411b86e31f0242141c8835905fa57dc21b800e801701040058045012e00f4ae08f27010a014a04bc00b00823c5400e8efb05ba3b8c042c1651ddd01f600c909f046e441a03ac0191b9a36346e84071803201a67f082311f75019600c853100d100c600e814101b20d140164029803a1ceca9c400b8016028400c85310016028400c80688017011401e95c1014254b400581650062001c0b8802900ca1b8c00e910305c23e82014c07d0062199c005808b007a01140f785e722ce028403a817100520192018c0a1007a01d40058165008a570401f801d220e3e94170817100c9002e03e80452a5a028401e8075007e459c0f785e70016404c80790030cce1b8c0188070801701f401e804503de002c2e48daf0481002e050804506ea05c4005806480fb0064022803d2b82427c050801d1fc205940b88f8105c2019203ac04503e207a2014c03d008a5704014816500ea00c48ae868280eb007487882e11f3d019600c8045211a08d401f8271007a07bc2e482771b5e41aa029c01d1b263b8a026c0450f760e3c2a9403b8cc200d4594401980760e4c022800700321d1429a9401009a1d7c1a58045007600641a780070e8a1354a00835504b20074029831b03c6019413f906a809b011401d8019069e001c3a2853509aa0d5412c801d01464e5c75280410fca068c09481ed026209aa020c00707a9005600e8e6b0b2a0ba46c440098012005201dc01908e600642bb820f003200ec02280072996097a01dc39109aa15dc3dd87bd04da04f200cc01904b20e44022801904b20d7411792d0806f4f5c9cb402f8b1e0d4a00cc355003a006416b400b8666002c003802980660092005c033218a009401980290b4200d4005814b03be00047fe815f02ca071c204810f006e3182005d0c50016439cb1c82c905c21d544ca90ae801700bc82795c129f2002c161402f858a0b740174029a18a00cc026801f18ce0cdc0f6402583c62f9419f8c6a803714249f3401592d204da009c66f0a09001e003834d06aa0322003c0450026006c30681eb007e09640cb94f922ce0df400380150eee15041c98025005200ec0a996c706f205ea01dc0a3038e058480986e3201d00a6b868373010e064411680ed02c100962af8707015d006e00980150eee009400d8029025205ac09a4029804a068200dc007003500960518007038e006e02283752d8e0e92003c541008a0034014840b0036039c00980150eee1c4401d804106fa459c30681eb2eda096400381f7004a0ed46f0807504ee00fc06f907080eb0214106820b1d590096009976d000e07dc01280450c1a07ac01f95df04b2459c1be80e70eee1dcc2ce95a700ea05d403e80cd08fe0c8c1fb8105012e037c757909704423cb204bd0ed20e203a487782011d890216751822120c501f6ad3848709c901d6ad381112be21392020c0150a820114006802908160104009871100360ed401d8777003a578411c88a28083006c00a803b0a82011400680290816004c3b995a70d5601042a0973b00261ddc08688a3008a5c341cc859d00261dcc006801d01460dd40f6832d080e036c033818705b6369c0d68bf717ea0bb40d594a50421010601480452e1a0d44093834f00360e4401f849e8077011400680290036004c00a819700fa01e41f9812705160e4401f8417044e1772014c01b002a05ac00994f902521ddc3b9854100525cec9cc826b04960754755821b20ed00a61c8815d02d6059c00994f90eee150401480130e220ed40b5816729f21ddc2a080451a1608e41024029807e039c02283752df65bdc70f864b069e00ec36883ef0a5e417c83d8ecf220a3a7c014403b8202177200dc045001a004c00d89dd002a1cbc2a0801d07265ce4020840b00ea0d0401d4075866600740ed8075010a00cc0998cbb1f0a2e52042c3b1074207cc0424075876235bc6b8862906490106022801307265ce43bb872f025236dc0fb8455007701140068013014607b44ee872f06ea09acb7d8e1f01ae0fbc1cc8afb16122bfc57e85290ea615e424980748037004c3db87bb0f7a1cbc00a87770a820114006801b001e0e4cb9c803b1b6e083c0fb837f2a0a010422a8121039a0f943688457019d00ee022800d081600741d89485054a556200dc0130e421cb400a87730a820114006859d277a310c26387bb0f7a01140068351069e0e4cb9c85dd204a006c754815502a202ca00dc5dd003a37cc1bf8d5b05a20c1a00ac0130a820114006801d003616743ab832b0bfe12a43d095a706a20d3c43d80150e5e1ef43dd83c707262774942973909b61774a82833c802b005400d87570656011400680130bfe12a41c885bd002a006c0098757065617fc02287a110f6150432b92810076459c13984c88077006c3ab832b002617fc00a87a110f64a0432b8391007e011400684a9069e) (q (ReplayFast.packedGroup 6 0x2c1ca1480450b610106017803300322c2401581ed00822c1c99493ab0a46066cba88afe808300bc0198019161200ac0f680b90cc6474c47e917d2222282402040458e220a3c2ef404195f64ebc57f4019805e006414e86628033006401581ed005e00cc5838415007e2c14ad78ae32422169a01fc3e9002900be0178af9005607645b4818703da15f420a928b074e492c8a28bf7113616a49a188c30a522ff45f984e30cc612949b28a7e805f00bc6008af9005607645b4818703da156499a8dbb24962ffc2948bf72a6e0f445f9402f805607645b481ed180252045fe402b80564ff433180332a7617e2015d3fd0cc62be4a9d845a804f0354596402183ea07ea00bc0f30119005600685410eae007c2ce814b18665b1436086bd002a4914586878108921bac0d58781004e0c1400b87e52a0a02f200bc78106f6073c27795c100e635ac08a8d00802b5c34b6285410eae003400a877d08f61bac1af80a90042035a00ac01501ce1ddc00b8089014600342a085152d8a1b0461987570b3a1b5c11c803f1c26011401580db050202b4047808722ce14f40744015802e00342a0851503565b140208169002a142a00bc00d0a821454123814b003e30ccb63970d035600bc07881c7002d00be1af928902d202a200bc0e103c23cd416682cb1e5253e47984009802e0024131860d01b207a4009866f0b1e1ed40ca812b0145002603e80090b160d4a004c07d005e00242a3405386920caa01cc053007102163cd80fa8073046c042803882370934733410d8efe1e143ac83d882132f64238400380060a22082c0030b250406001859081ff000c1ff40fb80064b0a07ac0030c3d03c600185ce81db000c2ab40e980061542010c0030041039600180fa81bf000c0d740dd8006046a06dc003039503660018dde81af000c1fc40bf800602fa066c003078503260018938818b000c21940bd800609d205cc003247102ce0018cfe8163000ca7240af80061f12056c00321b502a6001826e814f000c70e40a3800638c2050c00306d9026e0018e72812f000c7e1409580063a32049c00306d1023e0019090811b000c78e408980064382043c0031e890216124801c80fb000c197407780063ff203acc9d006a2c82038c033006a32a2000c0030001002e005891480cf22f40a240658686066c01a8c6680ab08fc4fd405380063992026c0031cca142a00ac0030296146c93e80152d31011e0be84fd067e0762022c0031d81010600180411e8a000c14084b720d9010600186c52a06038483686a30006121201fc00320d900e6001904e806f0724530403180662cd2016c2f1040500a67eb825a804f17fc0eb401d8006438a00cc00328cd005e001951e802b000c28c951f00061464731400b80060152003cff70007001c09480170006002c0df804102f1001e0038017005a005400e83210072167c01f8003003200a40138e5f219e05740b796f704aa026a014c017003a0c842cf8003001634a475c815d02de5bdc12a82771d55006600b802d002a0074014839300060064022800d050a5bec1798745069a0a740c2800f00ee40c2013c017002a00741c9859f007e000c0738045001a009c018815d02de0a14b7d96f7006e1d141a684db04aa09dc77f826501e100c600e832100623c52013c08b004e029c8264039802e000c0df8f60806f00640229505008e051a016c017008a0dd41f780298052005e0038015072600b400b801d006e2b9c3828717058d00de00a802d00ce0e4c054402d802a00b40518033006e2e5c1c98eed003a00cc0518cc100062e5c1ba8187254a32cc022800d2ce614b49b28c9c806f00cc00a831f006e0e4c3824037a5ea00b600a8033072600b2018c0150176000a00bcaf100ce2caa00ac3910f360074022858f002e00c4a49844d0f7600dc1338357002a465c18a8e68806f005c018845f07221eec0229493000602e42c7879b003a0dfc0dd83850772465a018c01707221e6c02292d10b6e01d200bc0650722163c02282ee8007005c018804506ea028c0e383ef000e007419080870006002c0208f1501e63ae2018c0170146071c014c7a102a6002c00c82d927320d8c284804102fd005e0018eef00163a5c0798087237a0cd2001c02906fa000c003800b003a01146d48dab00624f5c0bc92f1091a0ccc0db8125069a147c01b85350e8a005c1c940319f76002c74b80191fc20114018803f0726587480991a70cce022436b8242806336ac00c807d08e100a61be8003003200a41a68301200100a61be8377000700a401f80a3038e001c00580190062059c6ff81d90282423482490cf08b6000a018c0290062028c0e38d0f000e011401c84d50b165df4229844b07260644b158574807301141c98744806300a405181c7000e00e4020800b003a028c6ff80310a862b1c0ce4039872600a668780a3038e0074022839103221e6c2c7809300520b5c3e082b7089a59b43df40299a1e028c0e38191000e013403a400b810a05940298041003a04bc0298041007202140b2801d0146002c01482fa8017002c042816500e202340474071810a0594022800d02da010404a8351001602140b28045001a001c01c837f2d86015c09d87450f6e0dba01cc00b010a059403880530072010400e804501620374091849c810b007402980410fca02140208019211a) (ReplayFast.packedGroup 6 0x41cc1f085ac81c3005c03885291b7602c206ac02f0f9a03ca057c0b9004d02661d483a703f902360c3808985d60062001c0090066035400140858432007608a8004801700740074009810a1a6c005858f00121e6c057400b810a2f640054053901611448af40158eae005401f8053069207441098018804f022401980e11982009c38280e305f2023400280e91b7641cc29494a70d5e00ac71b8651001d0236044803301c2009c3828187198215f407182f90c9e02641d691ad2dde00ac39f889b09d61ecc47f86ab011903a60718089006603a466080f101e74ff400740f181e20014071808905f200943a780f31dfa1c12079c089006603a4baa8cc081e3038c36b8089006603a4660802505f21abcb91870503864f7491440e981c60be40128089006a15f438294ff030e0bd444d40e3811200cc0708cc10afa038c01585292686226c01394cf0e09038e044803301c2009c38281871982038c946802481c70384044803306123304013870501c6005438981870afa00cc1d38bbb249600149b28cb881c7038c04480e10066009c382818719820e9c925975b1971038e04480e10066009c3828187198215f40158529297d0386070953b0009038607393fd06e102260448b2c81bb14fc01540498092041206dc0ad14510356382838715cd029605587fd0fea0294832827d20f5029610583ca813702541108006807312fc015401d8a5e00cc23e4017995200cc5a0400b9a56002a001c00305220012001c01d002e02b401c8fd700050076262801c802f07a406c8017044a026c00e80168137026c00b80db022a14f437d409b802e169408a86f1003b130c0004017800a005c06e809b01aa0a9c15580a5003a2ca406dc4510de2036a06fc4bd0055036e25e80f500550356127809a80eb077c1588074810f02547448e871d223a5474986670dc6019a03ac2b317c901a62458004806f04444cb8004806304240344003885a000c015400580620014071801f004a09145368a59030e0bac53f4031800a4ff40184005800a00dc03a80b900a101d6002829d01c5001603a8659010e2aac52c818701aa047c54a975129a6001206ac025010e2aac52c80751186226c8a2933f0cb1021e03a8659006624145308031007e0fec01240318062014203ac07500a20a741224075848a00cc53080452d8e01d40128a67010e13cc0024087ad8e091401989050b3a021a033c2cf0be21ea4033868080a3030402840b1972600cc575407f808a0ebc06081bf0162055c06f807e818354ec0608b2901aa036c1ee40d581aa10d49b240db81822ca401d8b9929aa1982060c03301822bbc908800e8183035421a80c126ca3142060c66101aa444444d914500660534af980c1224a4ae45a140d5811219840158529001e011459492931731032600781b9004903165a48033196100de0718033006d02b67d6803880231354008880a81472cbc01a8cc2811f020c015408d8faa1f4c27a9498804b0094044c2950031021e9b2831280ab12ec0154025804a021c0c78aaf1656015404483cf09fa2e6c1d3968b061e4d94129802a804b0094044c18f2a762aba03ec78b029a50243a986da804b009401583cf0a522cac0449293173500960448b9b165600942138537079e596c03e4089831e2abc9ee84fc804b00941e78189199a2bd43b8878b02b22caa012c441031e2abc02a80251c6e19343238422804b33345958db119960eb40c38019249650b40a688e3061e1cf40124087968a00cc656407d80660154515911114122abc0159365061d00363ca8991001a0312022c08700fa00cc022921105ed021e908808700eb0ebc0588074810f26d403ec07d2422091203ec67d008a039cb67802700ea0a7c01d407581920ebc4b9857124fe248c2ef4045a4220114b67897f048a01ce14b8018808b484401596c7008a0914a2c8035113e225459585a1278e0762022c045005658f444f8019112a4f1a022d6c715950106119801880630abc00c402f85320062015c031006600ac0178041053a00c2015c03100661684015940c80834ff459b4031808218eca9d8030808301045c8975500610106590818700620114650801f194a5bbc27588ff0082328c8d793fd193d010601880451942007c652875300810116590818705d62fca020c0c31642061c0188c1506d6327c17185c6806300bc59080750c7a00c497a81828063010459080750c7a00bc99f84eb11fe0e9c0c389e3007e00c427f924b193501064f18041228a01d4590933f0c79010644d880d193e00bc03a8b210c7a15f48888a2b030e16a464d863b031a1354ba8858b143a31840208ca3104216d40948381033d01065909335194a1e840e640319946466c652402b806602e459d802b030600c41a1801527562cf2018c02b030600cc4a2803f006600ac0c180312ea22cca018c02f017200cc59d8f71167900ae01783fb005618f49088033006100ae3b08033005600c614d8a5a8057060c0158e1f005e0fec31e402b830600cc01881a7005602e459d403180662cf42e3874f0c7a032c1b5402f80623272015c02b00662cd40178b330a6a129c32f8711267a066a017c03309e62cd2015c033005618f459996cf02a6070429d80330a422cf2015c585252a18f200cc02f0066006458483a3005607b40208b0502fa14ac9b18bd5053a)))) (q (q (ReplayFast.packedGroup 6 0x102016c0032d3900a600180aa802f037429a8048802b005400b40218da202c200bc0170045007e0478039015d004e14f800c80131824004825c800f0064002c007005200b4009801f00d6586c01e80210416025c7de8fc901f2001403d8bd91c4a58647e682f11f9e1b940338fbe8043001c00f961b007a0144014820b012e3d540108fcd0de22f647738199008100860148007003e586c01e80511eaa00b404b80130cf6035c06682c106160bc42298fcf1f7e3f1c2f887a909be1bfc38f88cd1a79007e010802d002600a400386d7003e00dc7438205012a3a1402d820917b238947458e9306160bc474a80671d1100de0149607000e00dc375802d073900de003952d0dae00b400980771fc2404c01e8c0305e2405c0338fe8803f00b400980070dde1bc405480d7019a3a5c00f891300ae016401e82f102ee024c01b84831ed500b601680431d2d016e737800501ee3a3a021c02904163f42016c02d0052581a016c02d007b00a44f0403782c654b41318603292e0d242a5402d807a001cb0c82570606009c03b90130f52405a014c0071b1e001c31088c1000e00dc15e80291af5008614c800c800f38240108007005a2f643048043002616cc2b28036808709746f8805a805b001c0169491121100b60168d9b000d00b601680070042027c04d80431be200da021c04304b658640438221201240347f380671fb500b600382a3054a004c236800d013202c2003c09f004200b40408c0300ca001c045820d00ea3f32033c66700cd022e80480758f520c0c013402d8102300c032803d000e2f6430495cd2bb6159416082a104ba00b41068316805b3efc7738fbd0dfe047404581990572211c420880110aa58c415683888043027c178802d0102300c01e80652b9a0082032cfcf041a4032010c09f05e20084101871105e2459c003807520121ea4032802680eb001c1068ee71f8e3f343d4898d09ba137c17e82a08043027c178804303de172403a802101030204110813e804317342e4802081033f2c1058e9080eb027c0b58daf0542001c173807503be020407e86e50dce4022003c097041a001a04fc09f043e0f5c1069742813f3fc410e82091d22366c7e5405b83a609a401b805b007a02fc07f83f30ade027c66880228163033c37b800c811b1a1c06d850a80d30234034801c815f028c002400d89f60032048c0e70121029e07381c6800b0464002403980720012047c08f0009028e05d800481331314002408d895a0012044c1070009020e08780048103042c002407f81a2001203ec0d3000901ee05b800480f301e40024071837e0012018c1030009004e018972e801300240094065801203b2028c6032bb501261fb83de808b0fdc32d402b886200aa01fc41b005500ee20e802a806b0f4401540338c8e00aa017c4210055007e212802a80371064015401780f600aa00ac0810055003e1f6802a801b2ca4001c00f27fa00640178035002e11bc01980030aba007a001c03b006600bc01a896f0afa003c00a80250a5600fc00693430296227c44a93c726564bfc01587110c5e14fc04184cb0776006c8ca800303fe151445189750ca6079c17883bf0e1e135c25a86f6807f00ec017857d006a005c04c81fd2482011200ac00f007600cc017803512de15f400b80b9002a009c04c81fd276e1d4c9bf88fd005645f49b291110cb900be01d800f002e00cc4f9840f005e330c1d4804511f2225400c8297000a00fc01280b91772019201fc761278e00ac09c8282805f00ec207802f00fe01f201dc00f002e00cc0c380cb007600140a683a7036213ac47f803f008a330c00a8088808b1aecba6403f874e061c00b80cb029a003c1299683249600ac012840d010611d201dc0170196069c23780e7003f071c8c0400f802e11bc017803300a20304063800f0cc200ec1888d510551003e0178051001e005c00f8025186200ac02284970551005e0178033009200ac00b8cab007e12bc902803f005e005c007801f004a0234154403f805e005c0608051001e012401580330cc200ec15481c7030e030c0a683a71e72492cb418361196a009418e8a4104a203ba00bc04900564ff401f80a3002e01c406280b11b6202ba051c0a7034e061c1d881a700320bac0f983a701460092053c0190b3614fc01981f3014e2e5c1d881fd0132028c012833f01aa0cc471b40d5838e3f146cc862881470fac258865118ba5ba40e38d9b1f8900fe024802b02264ff4019801700e227a4058803f267e4e240124049809200bc01993fd06ce32aa024c049005e00cc06a80a30a5a14a401289f3007e1982051c04901aa0fdc051802f006603845cb89f30cc2061c01f808981120092070c57d009203541fb80a3005e00cc9a1889b113e451444a933f173225bc01f8025278e0062006c0250066062c32f865d001a009a06ac3f7014600cc66181fd0a524a4a051c033008a028a024c0d500920382032c02703520192053c033014d01260198049005e1f3400780a78872045c03ec0730009012601787cd001e0ec4024840f075214a403e8009095616d400281c709423ffa03ec40f2652009a024c7cd076200bc00783f70066269c024852d0a4a009465980b92ea2009c0d48c66809300cc4f983ad030e12ac21d80e3000a02e40248027070e029c03e40e3829a1d4c1d680c31392) (q (ReplayFast.packedGroup 4 0xf048cf401399a2183c025801703a200e42278089009206d40a1817a801f098c025860f0022074403f805f00fa0c64114802113a210f2002c019001e00c4002400f801e028c00082630096183c00881d1011e334403c804901ca008c009858b013a0d92009c0ff21920aea007c04b03a2003a003c083000d003e03c83f2800300a4000803901461a1c02180090c1e07441cb800f0f461e842b7801307fa188401784890016000e76780031e49004e00080290072028c343860f03a20e5c0078035011e014a000c60f03a20e5c014804b0002004c0a780330df9000601480350c1e07441cb879b0f4a012c228801b007e037c02a803b001a0004016803d0032009c012863521fd00f62b9855f03a20cec2fb402d83a20c2c086820680531e6c025860f00920064013803d0052053c021806f02020c2c39b8eb9067e0092014c03d0c1e012c02481d1072e00a430e80452e121cdcaed91b0805300640068637008200641608ecb216e01bc03680a31e4200a43fe8807005a050c7d040418abe0bfc854403d8c1e012c024801103a20e5c020855f007a010e0518099011900f600c826301225d4429a815521520094a4b8c030c72432c0be803c8083183c02580490032157c0069751215201140128c03009d000e00180a4807b000cb3d40378006) (ReplayFast.packedGroup 3 0x54c0c88d112a960282001c0010146001400180990096053c066800704521994131860f00220744047801719a2007c0a4807100c6467c01583c100660e0c38580b2800f012c30781d10092162c00b8cd10286002c2a481b502fd001600082630096183c00881d1000a00e42278443000e01242ba800907e5002eb0c95db24c90026025860f002e05548548143061605fa002c0a3000a0072001c00501460004131804b0c1e00440e8801719a2004c034800f0ac20fcc33281b500c2467c0048517078216e400584d304c619fc0648002801f0004002801319a2183c02580170146098c00881d122de03341148149001e))) (q (ReplayFast.packedGroup 2 0x32000ccd10096053c0008005016a089c06640058c1e012c00b81d10046055400280150092002c94f400582f6576c0c04001a7fa012c0a78cd10c1e005c001800104c600440e880a7032211740668229044e008c002844f26910016668826303a200140b8805d0a92134c02380ea800b00140d98084800b) (q (ReplayFast.packedGroup 1 0x42858036800b000c00280ad08ce01340028003015a119c34586970bae0362002c2930019000e051828d0031000623380bd22ce000c00c80010562) (ReplayFast.packedGroup 0 0x398001013200da000c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36616 : (runProg 6 (evenMask 217) (s36616,get4 s36616 0) p36616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h64 h76 h78 h84 h87 h93 h96 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u88 := (R u24 Z1201 24)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u24 Z990 24),(R Z4584 u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1850,(R (R Z5381 u84 84) u96 96),Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6526,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3684,Z7584,(R u76 Z182 76)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R Z4793 u84 84),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨Z2029,Z5639,Z2029,Z2029⟩,⟨Z2756,(R (R Z6763 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z383,(R Z3934 u96 96),(R (R Z7847 u64 64) u128 128),Z383⟩,⟨Z1343,(R (R Z5083 u78 78) u84 84),Z1343,Z1343⟩,⟨(R u43 Z2225 43),Z5958,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2908 49),Z6961,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z616 76),Z4236,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1536,(R Z5237 u96 96),Z1536,Z1536⟩,⟨(R u45 Z2336 45),Z6218,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3101 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,Z7408,(R u65 Z32 65)⟩,⟨(R u24 Z1008 24),Z4672,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1879,(R Z5411 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6574,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3762,Z7688,Z247⟩,⟨(R u24 Z1212 24),Z4836,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2067,(R Z5758 u96 96),Z2067,Z2067⟩,⟨(R u102 Z2777 102),(R (R Z6792 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z437 65),Z4028,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1362 27),(R (R Z5148 u78 78) u96 96),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2242,Z6014,Z2242,Z2242⟩,⟨Z2973,(R (R Z7030 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4276 u84 84) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u23 Z1580 23),Z5278,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2435,(R Z6284 u16 16),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7286 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,Z7447,(R u65 Z66 65)⟩,⟨Z1104,Z4716,Z1104,Z1104⟩,⟨(R u109 Z1930 109),(R Z5468 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2653,Z6634,Z2653,Z2653⟩⟩,⟨⟨Z300,Z3817,Z7736,Z300⟩,⟨Z1307,Z4887,Z1307,Z1307⟩,⟨(R u102 Z2089 102),(R Z5781 u96 96),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2818,(R (R Z6855 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4150 u78 78) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1424,(R Z5173 u78 78),Z1424,Z1424⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6082,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2993,(R (R Z7127 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z810 76),Z4336,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5304,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z6322,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3205 u128 128),(R Z7310 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R (R Z7488 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1130,(R Z4763 u78 78),Z1130,Z1130⟩,⟨(R u102 Z1989 102),(R Z5608 u96 96),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u49 Z2682 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3864,(R (R Z7790 u64 64) u128 128),(R Z350 u87 87)⟩,⟨Z1323,Z4903,Z1323,Z1323⟩,⟨Z2176,Z5855,Z2176,Z2176⟩,⟨(R u24 Z2850 24),Z6915,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4186 u78 78),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1504 93),(R Z5190 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2317 109),Z6138,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z907,Z4468,Z907,Z907⟩,⟨Z1784,(R Z5325 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2518 113),Z6382,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3262 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z7388 u16 16),(R u65 Z20 65)⟩,⟨(R u24 Z994 24),Z4600,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1859,(R Z5397 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6538,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3713,Z7593,(R u1 Z195 1)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R Z4797 u84 84),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨Z2043,Z5645,Z2043,Z2043⟩,⟨Z2762,(R Z6768 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z390,Z3984,(R (R Z7852 u64 64) u128 128),Z390⟩,⟨Z1347,(R (R Z5087 u78 78) u84 84),Z1347,Z1347⟩,⟨(R u107 Z2229 107),Z5970,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2928 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4244,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1540 u29 29),Z5243,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u109 Z2358 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3105,Z7242,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,Z7414,(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),Z4682,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1884,(R Z5415 u84 84),Z1884,Z1884⟩,⟨(R u113 Z2616 113),Z6588,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3769,Z7695,(R Z270 u38 38)⟩,⟨(R u24 Z1216 24),(R Z4862 u96 96),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u102 Z2077 102),(R Z5769 u96 96),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2782,Z6803,Z2782,Z2782⟩⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,⟨(R u27 Z1381 27),(R (R Z5153 u78 78) u96 96),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u43 Z2247 43),(R (R Z6026 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2979,(R Z7037 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R Z746 u16 16),(R Z4294 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5283,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3176,(R (R Z7292 u64 64) u128 128),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,(R (R Z7452 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u24 Z1108 24),Z4724,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1975 102),(R Z5472 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2662,Z6654,Z2662,Z2662⟩⟩,⟨⟨Z318,Z3835,Z7754,Z318⟩,⟨Z1311,Z4891,Z1311,Z1311⟩,⟨Z2093,(R Z5785 u96 96),Z2093,Z2093⟩,⟨Z2830,Z6875,Z2830,Z2830⟩⟩,⟨⟨Z512,(R Z4164 u78 78),Z512,Z512⟩,⟨(R u76 Z1455 76),(R Z5177 u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2301 45),Z6094,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2997,Z7158,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4350,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1746,Z5309,Z1746,Z1746⟩,⟨(R u113 Z2506 113),Z6334,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,(R Z7314 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z7526,Z139⟩,⟨Z1140,(R Z4767 u78 78),Z1140,Z1140⟩,⟨(R u102 Z1993 102),(R Z5613 u96 96),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2708 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z3874,(R (R Z7814 u64 64) u128 128),Z354⟩,⟨Z1327,(R Z5064 u78 78),Z1327,Z1327⟩,⟨Z2201,Z5859,Z2201,Z2201⟩,⟨(R Z2861 u64 64),(R Z6919 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 Z604 76),Z4196,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u93 Z1513 93),(R (R Z5198 u84 84) u96 96),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2322 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3075 u64 64),Z7192,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4562 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u43 Z1801 43),(R Z5347 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2523 49),Z6394,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3322,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R Z7392 u16 16),(R u65 Z24 65)⟩,⟨Z999,Z4618,Z999,Z999⟩,⟨Z1866,(R Z5403 u84 84),Z1866,Z1866⟩,⟨Z2575,Z6550,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R (R Z7604 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u24 (R u23 Z1204 23) 24),Z4809,(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨Z2049,Z5649,Z2049,Z2049⟩,⟨Z2769,(R Z6774 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R Z400 u88 88),Z3997,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1351,(R Z5097 u78 78),Z1351,Z1351⟩,⟨(R u107 Z2234 107),Z5980,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,Z6995,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4253 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1552 93),(R Z5268 u96 96),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3117 45),Z7251,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R (R Z7422 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u24 Z1096 24),Z4698,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1888,Z5434,Z1888,Z1888⟩,⟨Z2636,(R (R Z6598 u64 64) u128 128),Z2636,Z2636⟩⟩,⟨⟨Z276,Z3795,(R (R Z7711 u64 64) u128 128),Z276⟩,⟨(R u24 Z1220 24),(R Z4866 u96 96),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2081,(R Z5773 u96 96),Z2081,Z2081⟩,⟨(R u23 Z2797 23),Z6837,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z477,Z4048,Z477,Z477⟩,⟨(R u27 Z1385 27),(R Z5158 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2270 107),(R Z6040 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2985,(R Z7053 u16 16),Z2985,Z2985⟩⟩,⟨⟨Z750,(R Z4308 u84 84),Z750,Z750⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),Z5296,(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,⟨Z2483,Z6300,Z2483,Z2483⟩,⟨(R Z3182 u64 64),(R Z7297 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z7464,(R u1 Z89 1)⟩,⟨Z1112,Z4732,Z1112,Z1112⟩,⟨(R u102 Z1981 102),Z5495,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2671,Z6674,Z2671,Z2671⟩⟩,⟨⟨Z331,Z3847,(R (R Z7767 u64 64) u128 128),Z331⟩,⟨Z1315,Z4895,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5802,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2837 u87 87),(R (R Z6883 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4172 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 Z1495 93),(R Z5181 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2309 45),(R Z6108 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7172 u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4368,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1768 102),(R Z5314 u84 84),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2510 113),Z6342,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3234 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3637,(R (R Z7551 u64 64) u128 128),(R Z162 u12 12)⟩,⟨(R Z1144 u88 88),Z4779,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2006,Z5620,Z2006,Z2006⟩,⟨(R u113 Z2718 113),Z6717,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3879,(R (R Z7832 u64 64) u128 128),(R u24 Z363 24)⟩,⟨Z1335,(R Z5070 u78 78),Z1335,Z1335⟩,⟨Z2205,Z5864,Z2205,Z2205⟩,⟨Z2878,Z6933,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z608 76),(R Z4216 u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u93 Z1517 93),(R Z5204 u84 84),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2326 109),Z6176,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,Z7198,Z3080,Z3080⟩⟩,⟨⟨Z934,(R Z4568 u96 96),Z934,Z934⟩,⟨(R u107 Z1827 107),(R Z5351 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),Z6440,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,(R Z7357 u16 16),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,Z7401,(R u65 Z28 65)⟩,⟨Z1004,Z4656,Z1004,Z1004⟩,⟨Z1874,(R Z5407 u84 84),Z1874,Z1874⟩,⟨(R u49 Z2588 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z7628,(R u65 Z233 65)⟩,⟨(R u24 (R u23 Z1208 23) 24),Z4832,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨Z2057,(R Z5754 u96 96),Z2057,Z2057⟩,⟨Z2773,Z6779,Z2773,Z2773⟩⟩,⟨⟨(R Z405 u88 88),(R Z4010 u96 96),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1356,(R (R Z5117 u78 78) u96 96),Z1356,Z1356⟩,⟨(R u107 Z2238 107),Z6002,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2962,Z7005,Z2962,Z2962⟩⟩,⟨⟨Z688,(R Z4262 u84 84),Z688,Z688⟩,⟨Z1572,(R Z5273 u96 96),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6262 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3139 109),Z7263,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,Z7440,(R u65 Z62 65)⟩,⟨Z1100,Z4706,Z1100,Z1100⟩,⟨(R u45 Z1905 45),Z5442,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2648,Z6620,Z2648,Z2648⟩⟩,⟨⟨(R u102 Z286 102),Z3811,Z7728,(R u102 Z286 102)⟩,⟨(R Z1279 u29 29),Z4875,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2085,(R Z5777 u96 96),Z2085,Z2085⟩,⟨(R u23 Z2805 23),(R (R Z6847 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4127 u78 78) u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u27 Z1417 27),(R Z5162 u78 78),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2274 107),Z6048,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2989,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z774,(R Z4329 u96 96),Z774,Z774⟩,⟨(R (R Z1648 u16 16) u64 64),Z5300,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6314,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3193,(R Z7303 u16 16),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R (R Z7482 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1126,(R (R Z4758 u78 78) u96 96),Z1126,Z1126⟩,⟨(R u102 Z1985 102),Z5500,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R Z2678 u84 84),(R (R Z6688 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z344,Z3860,Z7777,Z344⟩,⟨Z1319,Z4899,Z1319,Z1319⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5850,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,(R (R Z6900 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z556 107),(R Z4180 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1499 93),(R Z5186 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3033 107),(R Z7177 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z883,Z4443,Z883,Z883⟩,⟨Z1772,(R Z5321 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2514 113),Z6358,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3255,(R Z7325 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3656,(R (R Z7563 u64 64) u128 128),(R u76 Z172 76)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z4783,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z2021,Z5633,Z2021,Z2021⟩,⟨Z2731,(R Z6732 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u24 Z372 24),Z3883,Z7837,(R u24 Z372 24)⟩,⟨Z1339,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1339,Z1339⟩,⟨(R u43 Z2221 43),Z5868,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6944,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z612 76),Z4228,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1531,Z5209,Z1531,Z1531⟩,⟨(R u45 Z2330 45),Z6198,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3094,Z7216,Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R Z4576 u96 96),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z1838,(R (R Z5377 u84 84) u96 96),Z1838,Z1838⟩,⟨(R u49 Z2531 49),Z6498,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,(R Z7366 u16 16),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z991,(R Z4586 u96 96),Z991,Z991⟩,⟨Z1853,(R Z5385 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3688,Z7586,(R u76 Z185 76)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R Z4794 u84 84),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z2032,Z5642,Z2032,Z2032⟩,⟨(R Z2757 u38 38),(R Z6764 u16 16),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z384,Z3970,(R (R Z7848 u64 64) u128 128),Z384⟩,⟨Z1344,(R (R Z5084 u78 78) u84 84),Z1344,Z1344⟩,⟨(R u107 Z2226 107),Z5960,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2916,Z6962,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z617 76),Z4238,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1537,Z5238,Z1537,Z1537⟩,⟨(R u45 Z2339 45),Z6222,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3102,Z7238,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R (R Z7410 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1042,Z4674,Z1042,Z1042⟩,⟨Z1880,(R Z5412 u84 84),Z1880,Z1880⟩,⟨(R u113 Z2612 113),Z6581,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z249,Z3763,Z7690,Z249⟩,⟨(R u24 Z1213 24),Z4837,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2068,(R Z5759 u96 96),Z2068,Z2068⟩,⟨Z2778,Z6793,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z4030,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1365 27),(R (R Z5150 u78 78) u96 96),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2243 43),Z6018,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2975,(R (R Z7033 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z696,(R Z4280 u84 84),Z696,Z696⟩,⟨(R u23 Z1581 23),Z5280,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2456 u64 64),(R Z6286 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7288,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3557,Z7448,(R u65 Z67 65)⟩,⟨Z1105,Z4718,Z1105,Z1105⟩,⟨(R u102 Z1970 102),(R Z5469 u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2654,Z6638,Z2654,Z2654⟩⟩,⟨⟨(R u23 Z308 23),Z3823,Z7739,(R u23 Z308 23)⟩,⟨Z1308,Z4888,Z1308,Z1308⟩,⟨(R u102 Z2090 102),(R Z5782 u96 96),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2819,(R (R Z6862 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4152 u78 78) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1426,(R Z5174 u78 78),Z1426,Z1426⟩,⟨(R u45 Z2298 45),Z6086,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2994,Z7131,Z2994,Z2994⟩⟩,⟨⟨Z812,Z4342,Z812,Z812⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5305,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2500 49),Z6326,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3206 u128 128),(R Z7311 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7496,(R u65 Z127 65)⟩,⟨Z1131,(R Z4764 u78 78),Z1131,Z1131⟩,⟨(R u102 Z1990 102),(R Z5610 u96 96),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u49 Z2686 49),Z6702,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3866,(R (R Z7793 u64 64) u128 128),(R Z351 u87 87)⟩,⟨Z1324,(R (R Z5057 u78 78) u84 84),Z1324,Z1324⟩,⟨Z2177,Z5856,Z2177,Z2177⟩,⟨(R u24 Z2853 24),(R (R Z6916 u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4188 u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1505 93),(R Z5191 u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2319 109),Z6140,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,Z7188,Z3067,Z3067⟩⟩,⟨⟨Z908,(R Z4554 u96 96),Z908,Z908⟩,⟨(R u43 Z1789 43),(R Z5326 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),Z6384,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3263,(R Z7343 u16 16),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z7389 u16 16),(R u65 Z21 65)⟩,⟨(R u24 Z995 24),Z4608,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1860,(R Z5399 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2556 113),Z6542,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3715,Z7595,(R u1 Z200 1)⟩,⟨(R u23 Z1161 23),(R Z4798 u84 84),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2044,Z5646,Z2044,Z2044⟩,⟨(R u102 Z2763 102),(R Z6769 u16 16),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z392,(R Z3985 u84 84),Z392,Z392⟩,⟨Z1348,(R Z5089 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2230 107),Z5972,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2934 113),Z6982,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4246,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1541 u29 29),Z5244,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6236 u16 16),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u45 Z3108 45),Z7244,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,Z7415,(R u1 Z39 1)⟩,⟨(R u93 Z1088 93),Z4690,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1885,(R Z5416 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z6590,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3773,(R (R Z7696 u64 64) u128 128),(R Z271 u38 38)⟩,⟨(R u24 Z1217 24),(R Z4863 u96 96),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u102 Z2078 102),(R Z5770 u96 96),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2787,(R (R Z6805 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z465,Z4040,Z465,Z465⟩,⟨(R u27 Z1382 27),(R (R Z5154 u78 78) u96 96),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u43 Z2248 43),(R (R Z6028 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2982,Z7044,Z2982,Z2982⟩⟩,⟨⟨(R Z747 u16 16),(R Z4296 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1591 27),Z5284,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R Z7293 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z7457,(R u65 Z71 65)⟩,⟨(R u24 Z1109 24),Z4726,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u102 Z1976 102),Z5478,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2665,Z6664,Z2665,Z2665⟩⟩,⟨⟨(R u23 Z320 23),Z3837,(R (R Z7762 u64 64) u128 128),(R u23 Z320 23)⟩,⟨Z1312,Z4892,Z1312,Z1312⟩,⟨Z2094,(R Z5786 u96 96),Z2094,Z2094⟩,⟨Z2834,(R (R Z6877 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4166 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R (R (R Z1461 u84 84) u91 91) u96 96),(R Z5178 u78 78),(R (R (R Z1461 u84 84) u91 91) u96 96),(R (R (R Z1461 u84 84) u91 91) u96 96)⟩,⟨(R u45 Z2306 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2998,Z7160,Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4352,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1754 u38 38),Z5310,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2507 113),Z6336,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3210 u128 128),(R Z7315 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R (R Z7530 u64 64) u128 128),Z141⟩,⟨Z1141,Z4771,Z1141,Z1141⟩,⟨(R u102 Z1994 102),(R Z5614 u96 96),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2712 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3875,(R (R Z7817 u64 64) u128 128),(R u24 Z356 24)⟩,⟨Z1330,(R Z5066 u78 78),Z1330,Z1330⟩,⟨Z2202,Z5860,Z2202,Z2202⟩,⟨Z2867,(R Z6922 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z605 76),Z4202,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1514 93),(R Z5199 u84 84),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2323 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3076,Z7193,Z3076,Z3076⟩⟩,⟨⟨(R Z931 u84 84),(R Z4563 u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1815 107),(R Z5348 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R Z7353 u16 16),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u24 Z1000 24),Z4620,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1869,(R Z5404 u84 84),Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z6554,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,Z7608,(R u65 Z227 65)⟩,⟨(R u24 (R u23 Z1205 23) 24),Z4810,(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨Z2054,Z5650,Z2054,Z2054⟩,⟨(R u102 Z2770 102),(R Z6775 u16 16),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z401,Z3999,Z401,Z401⟩,⟨Z1352,(R Z5098 u78 78),Z1352,Z1352⟩,⟨(R u107 Z2235 107),Z5986,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2952,Z6999,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4254 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1554 93),(R Z5270 u96 96),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6254 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3119 45),Z7253,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,Z7434,(R u1 Z43 1)⟩,⟨(R u24 Z1097 24),Z4700,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1889,Z5437,Z1889,Z1889⟩,⟨Z2645,(R (R Z6599 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u102 Z277 102),Z3799,Z7716,(R u102 Z277 102)⟩,⟨(R u24 Z1221 24),(R Z4867 u96 96),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2082,(R Z5774 u96 96),Z2082,Z2082⟩,⟨Z2801,(R (R Z6838 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z478,(R Z4122 u78 78),Z478,Z478⟩,⟨Z1413,(R Z5159 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2271 107),Z6042,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2986,(R Z7054 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z758,(R Z4312 u84 84),Z758,Z758⟩,⟨(R u24 Z1627 24),Z5297,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R Z2484 u128 128),Z6306,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3184 u64 64),(R Z7298 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R (R Z7467 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1113,(R Z4751 u78 78),Z1113,Z1113⟩,⟨(R u102 Z1982 102),Z5496,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2675,Z6678,Z2675,Z2675⟩⟩,⟨⟨Z333,Z3854,(R (R Z7768 u64 64) u128 128),Z333⟩,⟨Z1316,Z4896,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5809,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2838 u87 87),(R Z6885 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4174 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u93 Z1496 93),(R Z5183 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2310 45),Z6110,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7173 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4430 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1769 102),(R (R Z5317 u84 84) u96 96),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2511 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3235 u64 64),(R Z7321 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3639,(R (R Z7556 u64 64) u128 128),Z164⟩,⟨(R Z1145 u88 88),Z4780,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2017,Z5622,Z2017,Z2017⟩,⟨(R u113 Z2719 113),Z6722,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3880,Z7833,(R u24 Z365 24)⟩,⟨Z1336,(R Z5072 u78 78),Z1336,Z1336⟩,⟨(R u43 Z2212 43),Z5865,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2887 u128 128),Z6936,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u76 Z609 76),Z4218,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u93 Z1518 93),(R Z5205 u84 84),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2327 109),Z6178,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3082,Z7200,Z3082,Z3082⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R Z4570 u96 96),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u107 Z1828 107),(R (R Z5373 u84 84) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R Z7360 u16 16),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,Z7403,(R u65 Z29 65)⟩,⟨Z1005,Z4660,Z1005,Z1005⟩,⟨Z1875,(R Z5408 u84 84),Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3758,(R (R Z7629 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R u24 (R u23 Z1209 23) 24),Z4833,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨Z2058,(R Z5755 u96 96),Z2058,Z2058⟩,⟨(R u102 Z2774 102),Z6783,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4011 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1357,(R Z5118 u78 78),Z1357,Z1357⟩,⟨(R u107 Z2239 107),Z6006,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2963,Z7006,Z2963,Z2963⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4273 u84 84) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z5274 u96 96),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6264 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7264 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,Z7442,(R u65 Z63 65)⟩,⟨Z1101,Z4708,Z1101,Z1101⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5464 u96 96),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2650,(R (R Z6626 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u102 Z289 102),Z3813,(R (R Z7729 u64 64) u128 128),(R u102 Z289 102)⟩,⟨(R u93 Z1286 93),Z4883,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2086 102),(R Z5778 u96 96),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u23 Z2807 23),Z6849,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4128 u78 78) u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u27 Z1418 27),(R Z5163 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6066,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2990,Z7073,Z2990,Z2990⟩⟩,⟨⟨Z775,(R Z4330 u96 96),Z775,Z775⟩,⟨Z1678,Z5301,Z1678,Z1678⟩,⟨(R u49 Z2491 49),Z6316,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3202,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3603,Z7484,(R u65 Z117 65)⟩,⟨Z1127,(R Z4759 u78 78),Z1127,Z1127⟩,⟨(R u102 Z1986 102),Z5502,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R Z2679 u84 84),Z6690,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z347 u87 87),Z3861,(R (R Z7781 u64 64) u128 128),(R Z347 u87 87)⟩,⟨Z1320,Z4900,Z1320,Z1320⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5852,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2843,Z6902,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z593 76),(R Z4182 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1500 93),(R Z5187 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2314 109),Z6126,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),(R Z7178 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z894,Z4444,Z894,Z894⟩,⟨(R u102 Z1774 102),(R Z5322 u84 84),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2515 113),Z6362,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3258 u128 128),(R Z7327 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3680,(R (R Z7565 u64 64) u128 128),(R u76 Z176 76)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R Z4784 u84 84),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨Z2022,Z5635,Z2022,Z2022⟩,⟨Z2734,(R (R Z6747 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R Z375 u16 16),Z3884,(R (R Z7841 u64 64) u128 128),(R Z375 u16 16)⟩,⟨Z1340,(R (R Z5079 u78 78) u84 84),Z1340,Z1340⟩,⟨(R u43 Z2222 43),Z5871,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z613 76),Z4230,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1532,(R Z5212 u96 96),Z1532,Z1532⟩,⟨(R u45 Z2332 45),Z6202,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3098,Z7217,Z3098,Z3098⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4578 u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1843,(R (R Z5378 u84 84) u96 96),Z1843,Z1843⟩,⟨(R u49 Z2532 49),Z6502,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3372,(R Z7368 u16 16),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R Z7383 u16 16),(R u1 Z18 1)⟩,⟨Z992,(R Z4588 u96 96),Z992,Z992⟩,⟨Z1856,(R Z5387 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3708,(R (R Z7587 u64 64) u128 128),(R Z190 u84 84)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R Z4795 u84 84),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z2035,Z5643,Z2035,Z2035⟩,⟨(R Z2759 u38 38),(R Z6765 u16 16),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z386,(R Z3978 u78 78),(R (R Z7850 u64 64) u128 128),Z386⟩,⟨Z1345,(R (R Z5085 u78 78) u84 84),Z1345,Z1345⟩,⟨(R u107 Z2227 107),Z5962,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2921 113),Z6967,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4240,Z618,Z618⟩,⟨Z1538,Z5241,Z1538,Z1538⟩,⟨(R u109 Z2356 109),Z6226,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3103 u128 128),Z7239,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z7412,Z35⟩,⟨(R Z1067 u29 29),Z4676,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1882,(R Z5413 u84 84),Z1882,Z1882⟩,⟨(R u113 Z2613 113),Z6582,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z261,Z3764,Z7691,Z261⟩,⟨(R u24 Z1214 24),(R Z4859 u96 96),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2069,(R Z5760 u96 96),Z2069,Z2069⟩,⟨(R u102 Z2779 102),Z6796,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1371 27),(R (R Z5151 u78 78) u96 96),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2244 43),Z6020,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2976,(R (R Z7035 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z697 u16 16),(R Z4290 u84 84),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1582,Z5281,Z1582,Z1582⟩,⟨(R Z2457 u16 16),(R Z6288 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7289 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,Z7449,(R u65 Z68 65)⟩,⟨(R u24 Z1106 24),Z4720,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u102 Z1972 102),(R Z5470 u96 96),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2659,Z6646,Z2659,Z2659⟩⟩,⟨⟨Z309,Z3830,(R (R Z7740 u64 64) u128 128),Z309⟩,⟨Z1309,Z4889,Z1309,Z1309⟩,⟨(R u102 Z2091 102),(R Z5783 u96 96),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2821,(R (R Z6868 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z505,(R Z4154 u78 78),Z505,Z505⟩,⟨Z1428,(R Z5175 u78 78),Z1428,Z1428⟩,⟨(R u45 Z2299 45),Z6090,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2995,(R (R Z7144 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z821 76),Z4346,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1731,Z5306,Z1731,Z1731⟩,⟨(R u49 Z2502 49),Z6330,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3207 u128 128),(R Z7312 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R (R Z7500 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1138,(R Z4765 u78 78),Z1138,Z1138⟩,⟨(R u102 Z1991 102),(R Z5611 u96 96),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u49 Z2687 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3868,(R (R Z7795 u64 64) u128 128),(R Z352 u87 87)⟩,⟨Z1325,(R Z5058 u78 78),Z1325,Z1325⟩,⟨Z2178,Z5857,Z2178,Z2178⟩,⟨(R u24 Z2856 24),(R Z6917 u16 16),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4190 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u93 Z1506 93),(R Z5193 u84 84),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2320 109),Z6160,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3073 u64 64),Z7189,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z926,(R Z4556 u96 96),Z926,Z926⟩,⟨(R u43 Z1792 43),(R (R Z5342 u84 84) u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2521 113),Z6386,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R Z7347 u16 16),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R Z7390 u16 16),(R u65 Z22 65)⟩,⟨(R u24 Z996 24),Z4612,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1861,(R Z5401 u84 84),Z1861,Z1861⟩,⟨(R u113 Z2557 113),Z6546,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R (R Z7596 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u24 (R u23 Z1202 23) 24),(R Z4803 u96 96),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨Z2046,Z5647,Z2046,Z2046⟩,⟨Z2764,(R Z6770 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z394,(R Z3987 u84 84),Z394,Z394⟩,⟨Z1349,(R (R Z5092 u78 78) u96 96),Z1349,Z1349⟩,⟨(R u107 Z2232 107),Z5974,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2937 113),Z6990,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4248,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1544 u29 29),Z5245,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u109 Z2361 109),(R Z6238 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3111 45),Z7246,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,Z7419,(R u1 Z40 1)⟩,⟨(R Z1091 u87 87),Z4692,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1886,(R Z5417 u84 84),Z1886,Z1886⟩,⟨Z2626,Z6594,Z2626,Z2626⟩⟩,⟨⟨(R Z272 u38 38),Z3774,Z7703,(R Z272 u38 38)⟩,⟨(R u24 Z1218 24),(R Z4864 u96 96),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u102 Z2079 102),(R Z5771 u96 96),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2795,Z6813,Z2795,Z2795⟩⟩,⟨⟨Z466,Z4044,Z466,Z466⟩,⟨(R u27 Z1383 27),(R (R Z5155 u78 78) u96 96),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2250 43),Z6032,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2983,Z7045,Z2983,Z2983⟩⟩,⟨⟨(R Z748 u16 16),(R Z4302 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1592 23),Z5293,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2479,Z6294,Z2479,Z2479⟩,⟨(R Z3180 u64 64),(R Z7294 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3570,Z7459,Z87⟩,⟨(R u24 Z1110 24),Z4728,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u102 Z1979 102),Z5491,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2666,Z6666,Z2666,Z2666⟩⟩,⟨⟨Z328,Z3842,Z7764,Z328⟩,⟨Z1313,Z4893,Z1313,Z1313⟩,⟨Z2095,(R Z5787 u96 96),Z2095,Z2095⟩,⟨(R Z2835 u87 87),(R (R Z6880 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4168 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1493 93),(R Z5179 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2307 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2999,(R (R Z7166 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4360,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,Z5311,Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6338,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,(R Z7316 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z157,Z3633,(R (R Z7538 u64 64) u128 128),Z157⟩,⟨(R Z1142 u88 88),(R Z4774 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1995 102),(R Z5615 u96 96),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2713 113),Z6713,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z3876,(R (R Z7826 u64 64) u128 128),Z357⟩,⟨Z1333,(R Z5068 u78 78),Z1333,Z1333⟩,⟨Z2203,Z5861,Z2203,Z2203⟩,⟨Z2869,(R Z6928 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z606 76),Z4204,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1515 93),(R Z5202 u84 84),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2324 109),(R Z6170 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3077 u64 64),Z7194,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4564 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1818 107),(R Z5349 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3324,(R Z7354 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u24 Z1001 24),Z4650,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1870,(R Z5405 u84 84),Z1870,Z1870⟩,⟨(R u49 Z2578 49),Z6558,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3724,(R (R Z7611 u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R u24 (R u23 Z1206 23) 24),(R Z4828 u96 96),(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨Z2055,Z5651,Z2055,Z2055⟩,⟨Z2771,(R Z6777 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R Z402 u88 88),Z4000,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1353,(R Z5099 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2236 107),Z5990,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2958,(R (R Z7000 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4255 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1563,(R Z5271 u96 96),Z1563,Z1563⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6256 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3134 109),Z7255,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z7435,(R u1 Z44 1)⟩,⟨(R u24 Z1098 24),Z4702,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1890,Z5438,Z1890,Z1890⟩,⟨Z2646,(R (R Z6600 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u102 Z283 102),Z3800,(R (R Z7717 u64 64) u128 128),(R u102 Z283 102)⟩,⟨(R u24 Z1227 24),Z4870,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2083,(R Z5775 u96 96),Z2083,Z2083⟩,⟨(R u23 Z2802 23),Z6843,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4124 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u27 Z1414 27),(R Z5160 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6044,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2987,(R Z7057 u16 16),Z2987,Z2987⟩⟩,⟨⟨Z772,Z4318,Z772,Z772⟩,⟨(R u24 Z1630 24),Z5298,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R Z2485 u128 128),Z6309,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3189,(R Z7301 u16 16),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,(R (R Z7478 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1114,(R (R Z4752 u78 78) u84 84),Z1114,Z1114⟩,⟨(R u102 Z1983 102),Z5498,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R Z2676 u84 84),Z6682,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z335,Z3858,(R (R Z7775 u64 64) u128 128),Z335⟩,⟨Z1317,Z4897,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5845,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2839 u87 87),Z6891,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4176 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1497 93),(R Z5184 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2311 45),Z6114,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3028 107),(R Z7174 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4432 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1770 102),(R Z5318 u84 84),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2512 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3236 u64 64),(R Z7322 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3641,Z7558,(R Z166 u12 12)⟩,⟨(R Z1147 u88 88),Z4781,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2018,Z5623,Z2018,Z2018⟩,⟨(R u113 Z2720 113),Z6726,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,Z3881,Z7834,Z366⟩,⟨Z1337,(R (R Z5073 u78 78) u84 84),Z1337,Z1337⟩,⟨(R u43 Z2213 43),Z5866,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6937,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z610 76),Z4220,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1519,(R Z5206 u84 84),Z1519,Z1519⟩,⟨(R u109 Z2328 109),Z6190,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3092,(R (R Z7201 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R Z4572 u96 96),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1833,(R (R Z5375 u84 84) u96 96),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3353,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3464,Z7405,(R u65 Z30 65)⟩,⟨(R u24 Z1006 24),Z4664,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1876,(R Z5409 u84 84),Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z6569,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R (R Z7631 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u24 (R u23 Z1210 23) 24),Z4834,(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨Z2059,(R Z5756 u96 96),Z2059,Z2059⟩,⟨Z2775,Z6788,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z414 1),(R Z4012 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1358,(R Z5122 u78 78),Z1358,Z1358⟩,⟨(R u107 Z2240 107),Z6010,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2965,(R (R Z7008 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4274 u84 84) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u27 Z1578 27),(R Z5275 u96 96),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6266 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3143 109),(R (R Z7271 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3548,(R (R Z7443 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1102,Z4712,Z1102,Z1102⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5466 u96 96),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2651,(R (R Z6628 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u102 Z292 102),Z3814,(R (R Z7731 u64 64) u128 128),(R u102 Z292 102)⟩,⟨(R u93 Z1287 93),Z4885,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2087 102),(R Z5779 u96 96),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2815,Z6850,Z2815,Z2815⟩⟩,⟨⟨Z495,(R Z4130 u78 78),Z495,Z495⟩,⟨(R u27 Z1420 27),(R Z5164 u78 78),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2276 107),Z6068,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2991,(R (R Z7081 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z776,(R Z4332 u96 96),Z776,Z776⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5302,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),Z6318,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3203,(R Z7307 u16 16),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R (R Z7485 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1128,(R Z4761 u78 78),Z1128,Z1128⟩,⟨(R u102 Z1987 102),Z5503,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R Z2680 u84 84),Z6694,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z348,Z3862,Z7782,Z348⟩,⟨Z1321,Z4901,Z1321,Z1321⟩,⟨Z2155,Z5853,Z2155,Z2155⟩,⟨(R u24 Z2844 24),Z6906,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4183 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1501 93),(R Z5188 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2315 109),Z6130,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3042 107),(R Z7183 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z904,Z4458,Z904,Z904⟩,⟨(R u102 Z1775 102),(R Z5323 u84 84),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2516 113),Z6366,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3260 u128 128),(R Z7328 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3682,(R (R Z7566 u64 64) u128 128),(R u76 Z178 76)⟩,⟨(R u24 (R u23 Z1152 23) 24),(R Z4786 u84 84),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨Z2025,Z5636,Z2025,Z2025⟩,⟨Z2745,Z6754,Z2745,Z2745⟩⟩,⟨⟨Z380,Z3885,Z7843,Z380⟩,⟨Z1341,(R (R Z5081 u78 78) u84 84),Z1341,Z1341⟩,⟨(R u43 Z2223 43),Z5872,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6954,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z614 76),Z4232,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1533,Z5219,Z1533,Z1533⟩,⟨(R u45 Z2333 45),Z6206,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3099 u128 128),Z7223,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z4580 u96 96),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1844,(R (R Z5379 u84 84) u96 96),Z1844,Z1844⟩,⟨(R u113 Z2549 113),Z6514,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,(R (R (R Z7369 u16 16) u64 64) u128 128),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z993,Z4598,Z993,Z993⟩,⟨Z1858,(R Z5388 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6534,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3710,Z7588,Z194⟩,⟨(R u24 (R u23 Z1157 23) 24),(R Z4796 u84 84),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨Z2041,Z5644,Z2041,Z2041⟩,⟨(R Z2760 u38 38),(R Z6766 u16 16),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z388,(R Z3980 u78 78),(R (R Z7851 u64 64) u128 128),Z388⟩,⟨Z1346,(R (R Z5086 u78 78) u84 84),Z1346,Z1346⟩,⟨(R u107 Z2228 107),(R Z5968 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2924 113),Z6969,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z622 45),Z4242,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1539,Z5242,Z1539,Z1539⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6230 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3104 u128 128),Z7241,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,Z7413,(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z4680,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1883,(R Z5414 u84 84),Z1883,Z1883⟩,⟨(R u113 Z2614 113),Z6586,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z268,Z3765,Z7693,Z268⟩,⟨(R u24 Z1215 24),(R Z4861 u96 96),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u102 Z2076 102),(R Z5768 u96 96),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u102 Z2780 102),Z6801,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,⟨(R u27 Z1372 27),(R (R Z5152 u78 78) u96 96),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u43 Z2245 43),Z6022,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,(R (R Z7036 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z724,(R Z4292 u84 84),Z724,Z724⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5282,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6289 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3158,(R (R Z7291 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,Z7451,(R u65 Z69 65)⟩,⟨(R u24 Z1107 24),Z4722,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1973 102),(R Z5471 u96 96),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2660,(R (R Z6650 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u23 Z310 23),Z3831,(R (R Z7747 u64 64) u128 128),(R u23 Z310 23)⟩,⟨Z1310,Z4890,Z1310,Z1310⟩,⟨Z2092,(R Z5784 u96 96),Z2092,Z2092⟩,⟨Z2827,(R (R Z6873 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R Z510 u78 78),(R Z4156 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1431,(R Z5176 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2300 45),Z6092,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2996,Z7149,Z2996,Z2996⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z4348,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1745,Z5308,Z1745,Z1745⟩,⟨(R u49 Z2505 49),Z6332,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3208 u128 128),(R Z7313 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R (R Z7521 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1139,(R Z4766 u78 78),Z1139,Z1139⟩,⟨(R u102 Z1992 102),(R Z5612 u96 96),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u49 Z2688 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,Z3873,(R (R Z7796 u64 64) u128 128),Z353⟩,⟨Z1326,(R (R Z5063 u78 78) u96 96),Z1326,Z1326⟩,⟨Z2200,Z5858,Z2200,Z2200⟩,⟨(R u24 Z2859 24),(R Z6918 u16 16),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4192 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u93 Z1507 93),(R Z5195 u84 84),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2321 109),Z6162,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3074 u64 64),Z7191,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z927,(R Z4561 u96 96),Z927,Z927⟩,⟨(R u43 Z1793 43),(R Z5346 u84 84),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2522,Z6390,Z2522,Z2522⟩,⟨Z3321,(R Z7348 u16 16),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z998,Z4616,Z998,Z998⟩,⟨Z1862,(R Z5402 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z6549,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3718,Z7601,(R u65 Z225 65)⟩,⟨(R u24 (R u23 Z1203 23) 24),Z4806,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨Z2048,Z5648,Z2048,Z2048⟩,⟨(R u102 Z2768 102),(R Z6773 u16 16),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z397,(R Z3988 u84 84),Z397,Z397⟩,⟨Z1350,(R Z5096 u78 78),Z1350,Z1350⟩,⟨(R u107 Z2233 107),Z5976,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,(R (R Z6991 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),Z4252,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1550 93),Z5246,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6240 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u45 Z3113 45),(R (R Z7247 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7421,(R u1 Z41 1)⟩,⟨Z1095,Z4696,Z1095,Z1095⟩,⟨Z1887,(R Z5433 u96 96),Z1887,Z1887⟩,⟨Z2628,(R (R Z6597 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z273 u38 38),Z3794,(R (R Z7704 u64 64) u128 128),(R Z273 u38 38)⟩,⟨(R u24 Z1219 24),(R Z4865 u96 96),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2080,(R Z5772 u96 96),Z2080,Z2080⟩,⟨(R u23 Z2796 23),(R (R Z6817 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z476,Z4046,Z476,Z476⟩,⟨(R u27 Z1384 27),(R (R Z5156 u78 78) u96 96),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u107 Z2269 107),(R Z6038 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2984,(R (R Z7052 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z749 u16 16),(R Z4307 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1614 93),Z5294,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2482 u128 128),Z6296,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3181 u64 64),(R Z7296 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R (R Z7460 u64 64) u128 128),Z88⟩,⟨(R u24 Z1111 24),Z4730,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1980 102),Z5494,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2668,(R (R Z6670 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z330,Z3843,(R (R Z7765 u64 64) u128 128),Z330⟩,⟨Z1314,Z4894,Z1314,Z1314⟩,⟨Z2100,(R Z5788 u96 96),Z2100,Z2100⟩,⟨(R Z2836 u87 87),(R (R Z6882 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4170 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u93 Z1494 93),(R Z5180 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2308 45),Z6102,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3005 43),(R (R Z7171 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4366,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1756 u38 38),Z5312,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2509 113),Z6340,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3232 u64 64),(R Z7318 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3635,(R (R Z7545 u64 64) u128 128),Z160⟩,⟨(R Z1143 u88 88),Z4778,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,(R Z5616 u96 96),Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R Z6715 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3878,(R (R Z7829 u64 64) u128 128),(R u24 Z359 24)⟩,⟨Z1334,(R Z5069 u78 78),Z1334,Z1334⟩,⟨Z2204,Z5862,Z2204,Z2204⟩,⟨Z2872,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z607 76),(R Z4214 u96 96),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1516 93),(R Z5203 u84 84),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2325 109),Z6174,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3078 u64 64),Z7196,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4566 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1819 107),(R Z5350 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),Z6416,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z7356 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u24 Z1002 24),Z4652,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1873,(R Z5406 u84 84),Z1873,Z1873⟩,⟨(R u49 Z2579 49),Z6562,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R (R Z7626 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u24 (R u23 Z1207 23) 24),Z4831,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨Z2056,Z5652,Z2056,Z2056⟩,⟨(R u102 Z2772 102),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4009 u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1354,(R Z5101 u78 78),Z1354,Z1354⟩,⟨(R u107 Z2237 107),Z5994,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2959,Z7003,Z2959,Z2959⟩⟩,⟨⟨Z677,(R Z4256 u84 84),Z677,Z677⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5272 u96 96),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6260 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3137 109),(R (R Z7256 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,Z7438,(R u1 Z45 1)⟩,⟨(R u24 Z1099 24),Z4704,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u45 Z1904 45),Z5439,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2647,Z6614,Z2647,Z2647⟩⟩,⟨⟨Z285,Z3810,(R (R Z7726 u64 64) u128 128),Z285⟩,⟨Z1254,Z4872,Z1254,Z1254⟩,⟨Z2084,(R Z5776 u96 96),Z2084,Z2084⟩,⟨Z2804,Z6846,Z2804,Z2804⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4126 u78 78) u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u27 Z1415 27),(R Z5161 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2273 107),Z6046,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2988,(R Z7062 u16 16),Z2988,Z2988⟩⟩,⟨⟨Z773,Z4320,Z773,Z773⟩,⟨(R u24 Z1636 24),Z5299,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R Z2486 u128 128),Z6310,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3191,(R Z7302 u16 16),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3601,Z7480,(R u65 Z115 65)⟩,⟨Z1115,(R Z4753 u78 78),Z1115,Z1115⟩,⟨(R u102 Z1984 102),Z5499,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R Z2677 u84 84),(R (R Z6686 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z341,Z3859,Z7776,Z341⟩,⟨Z1318,Z4898,Z1318,Z1318⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5846,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,Z6895,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z551 107),(R Z4178 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1498 93),(R Z5185 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),Z6116,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3031 107),(R Z7175 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4441,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R Z5320 u84 84),Z1771,Z1771⟩,⟨(R u113 Z2513 113),Z6352,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3237,(R Z7323 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3654,(R (R Z7560 u64 64) u128 128),(R Z167 u12 12)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z4782,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z2020,Z5632,Z2020,Z2020⟩,⟨(R u113 Z2726 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3882,(R (R Z7836 u64 64) u128 128),(R u24 Z369 24)⟩,⟨Z1338,(R (R Z5075 u78 78) u84 84),Z1338,Z1338⟩,⟨(R u43 Z2214 43),Z5867,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2889 u88 88),Z6942,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u76 Z611 76),Z4226,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1530,(R Z5207 u84 84),Z1530,Z1530⟩,⟨Z2329,Z6194,Z2329,Z2329⟩,⟨Z3093,(R (R Z7214 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R Z4574 u96 96),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z1837,(R (R Z5376 u84 84) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z6494,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R Z7365 u16 16),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3465,Z7406,(R u65 Z31 65)⟩,⟨(R u24 Z1007 24),Z4668,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1877,(R Z5410 u84 84),Z1877,Z1877⟩,⟨(R u113 Z2604 113),Z6570,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3760,(R (R Z7632 u64 64) u128 128),Z244⟩,⟨(R u24 (R u23 Z1211 23) 24),Z4835,(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨Z2066,(R Z5757 u96 96),Z2066,Z2066⟩,⟨(R u102 Z2776 102),Z6790,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u1 Z420 1),Z4026,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1359,(R Z5123 u78 78),Z1359,Z1359⟩,⟨(R u107 Z2241 107),Z6012,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2971,(R (R Z7015 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4275 u84 84) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1579 27),(R Z5276 u96 96),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3145 109),(R (R Z7277 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,Z7444,(R u65 Z65 65)⟩,⟨Z1103,Z4714,Z1103,Z1103⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5467 u96 96),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2652,Z6630,Z2652,Z2652⟩⟩,⟨⟨(R Z294 u78 78),Z3816,(R (R Z7732 u64 64) u128 128),(R Z294 u78 78)⟩,⟨(R Z1304 u91 91),Z4886,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u102 Z2088 102),(R Z5780 u96 96),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2816,Z6851,Z2816,Z2816⟩⟩,⟨⟨(R u76 Z499 76),(R Z4138 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u27 Z1422 27),(R Z5172 u78 78),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6078,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2992,Z7119,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z808 76),Z4334,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5303,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),Z6320,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3204,(R Z7309 u16 16),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R (R Z7487 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1129,(R Z4762 u78 78),Z1129,Z1129⟩,⟨(R u102 Z1988 102),Z5507,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2681,(R (R Z6698 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R Z349 u87 87),Z3863,(R (R Z7786 u64 64) u128 128),(R Z349 u87 87)⟩,⟨Z1322,Z4902,Z1322,Z1322⟩,⟨Z2175,Z5854,Z2175,Z2175⟩,⟨(R u24 Z2847 24),Z6907,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4184 u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1503 93),(R Z5189 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2316 109),Z6134,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3047 u91 91),(R Z7186 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z906,Z4462,Z906,Z906⟩,⟨Z1781,(R Z5324 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2517 113),Z6370,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3261 u128 128),(R Z7330 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z180,Z3683,Z7578,Z180⟩,⟨(R u24 (R u23 Z1153 23) 24),(R (R Z4789 u84 84) u96 96),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z2028,Z5638,Z2028,Z2028⟩,⟨Z2749,Z6762,Z2749,Z2749⟩⟩,⟨⟨Z381,Z3886,(R (R Z7845 u64 64) u128 128),Z381⟩,⟨Z1342,(R (R Z5082 u78 78) u84 84),Z1342,Z1342⟩,⟨(R u43 Z2224 43),Z5956,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u76 Z615 76),Z4234,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1535,Z5221,Z1535,Z1535⟩,⟨(R u45 Z2335 45),Z6214,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3100 u128 128),Z7225,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z4582 u96 96),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1849,(R (R Z5380 u84 84) u96 96),Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z6518,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3376,(R Z7371 u16 16),Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36616 ok36616)
