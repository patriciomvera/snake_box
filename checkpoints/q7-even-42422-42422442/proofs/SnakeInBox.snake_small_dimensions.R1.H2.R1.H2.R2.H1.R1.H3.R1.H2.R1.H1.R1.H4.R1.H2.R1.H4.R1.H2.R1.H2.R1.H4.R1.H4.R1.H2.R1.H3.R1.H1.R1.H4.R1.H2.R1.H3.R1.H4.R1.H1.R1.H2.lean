import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s28184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 900806791724974110) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 134154579509308) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177963) (lf 1098992669294493732) (lf 16175177963) (lf 16175177963))) (node (node (lf 92919001325701) (lf 954857689941966892) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686309) (lf 1008900880973873196) (lf 11879686309) (lf 11879686309)) (node (lf 132505178595473) (lf 1062924286098374664) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107209818288) (lf 8707908134668730171440) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 97316511015049) (lf 7822104113566684741648) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825623077) (lf 9371864829330008408128) (lf 3825623077) (lf 3825623077)) (node (lf 1843417) (lf 1153019371074240532) (lf 1843417) (lf 1843417)) (lf 1148553160883421374)) (node (node (lf 2080595979) (lf 7379409281792660979736) (lf 2080595979) (lf 2080595979)) (node (lf 35738356260913) (lf 116009483894820) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 107762877497404) (lf 7315693605) (lf 7315693605)) (lf 3506477))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 8855337962174994251806) (lf 128104984289447) (lf 128104984289447)) (node (lf 5167996939) (lf 1152999579059339272) (lf 5167996939) (lf 5167996939)) (node (lf 69826438291535) (lf 114360349851686) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 131952334995510) (lf 1187979) (lf 1187979)) (node (lf 16040419495) (lf 8265060173910305767468) (lf 16040419495) (lf 16040419495)) (node (lf 1990867) (lf 828750301896310798) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 140749836877880) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 756683905859649552) (lf 12013723795) (lf 12013723795)) (node (lf 7852236837) (lf 8855365006862502707272) (lf 7852236837) (lf 7852236837)) (node (lf 14899888330) (lf 828752502127525924) (lf 14899888330) (lf 14899888330)) (lf 17248821441)) (node (node (lf 10805829777) (lf 774702702415675416) (lf 10805829777) (lf 10805829777)) (node (lf 141300197630113) (lf 1004393987374891044) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927719) (lf 1062977066146562152) (lf 7449927719) (lf 7449927719)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 878296495538143256) (lf 13221666949) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 8855211866882985787432) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027432139) (lf 738665109706276872) (lf 14027432139) (lf 14027432139)) (node (lf 9372026984762366017742) (lf 1044928579018129450) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 43432789811215) (lf 1144021520621748288) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055115281) (lf 1080969471201902646) (lf 26941055115281) (lf 26941055115281)) (node (lf 778263) (lf 882783596854083598) (lf 778263) (lf 778263)) (node (lf 17248985273) (lf 130855843250236) (lf 17248985273) (lf 17248985273))) (node (node (lf 3691241495) (lf 900799095143579664) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558553) (lf 9371954909019137376334) (lf 35737953558553) (lf 35737953558553)) (node (lf 193520556818524) (lf 792727003643379754) (lf 193520556818524) (lf 193520556818524)) (lf 3293455)) (node (node (lf 1400995) (lf 7379562404179991855128) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 140752454975524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960348811304) (lf 8707628904894762926116) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457359))) (node (node (node (lf 1122313) (lf 954870333990141982) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 7600959370658021179432) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405666967755) (lf 6789194527430081380360) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419363537) (lf 882802288551755824) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671480967) (lf 1144027568137027662) (lf 10671480967) (lf 10671480967)) (node (lf 16174686381) (lf 1008922871206674486) (lf 16174686381) (lf 16174686381)) (node (lf 2023623) (lf 738671706776043540) (lf 2023623) (lf 2023623)) (node (lf 2097396) (lf 1071984268622545000) (lf 2097396) (lf 2097396))) (node (node (lf 88520954929289) (lf 8265042144118633463824) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 87970460360718) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 140749300826160) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 11342766215) (lf 6346436652957855711262) (lf 11342766215) (lf 11342766215)) (node (lf 15503843527) (lf 1062972119417978928) (lf 15503843527) (lf 15503843527)) (node (lf 8855486620552901755048) (lf 936849888569131044) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1008893184392478750) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 17180647484) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057823917) (lf 8781713118765142343716) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110512261243017) (lf 1080958479508570156) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879669927) (lf 7527136367765052981292) (lf 11879669927) (lf 11879669927)) (node (lf 132505178579089) (lf 936853185225015304) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443662515) (lf 9002839868166017318962) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026940553) (lf 6198817656675055681552) (lf 14026940553) (lf 14026940553)) (node (lf 4094058517) (lf 9371873836529263165504) (lf 4094058517) (lf 4094058517)) (node (lf 1777817) (lf 882786895388966932) (lf 1777817) (lf 1777817)) (lf 17249067201)) (node (node (lf 10551960965571011592206) (lf 8264852997332330070040) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806208975238779568176) (lf 116010826072120) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 130852622024764) (lf 16443580645) (lf 16443580645)) (lf 3391797))) (node (node (node (lf 4630585349) (lf 878296495001272336) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222821) (lf 8855355976573503766558) (lf 101716705222821) (lf 101716705222821)) (node (lf 15772278987) (lf 747685508200841224) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735787) (lf 140748628918310) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187973) (lf 900825489529700416) (lf 1187973) (lf 1187973)) (node (lf 12819161231) (lf 9371873825534146887724) (lf 12819161231) (lf 12819161231)) (node (lf 102762974726248130400632900) (lf 1044923084010487822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023667) (lf 140751448506424) (lf 2023667) (lf 2023667))) (node (node (lf 5704425491) (lf 7600815242275805528080) (lf 5704425491) (lf 5704425491)) (node (lf 31339772796951) (lf 9371954905720602493000) (lf 31339772796951) (lf 31339772796951)) (node (lf 794719) (lf 1044925284241702948) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 10805780625) (lf 7600833261072361553944) (lf 10805780625) (lf 10805780625)) (node (lf 1153027619828400288) (lf 950357388916310052) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15638257863) (lf 140753864228980) (lf 15638257863) (lf 15638257863)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 1008913529116033048) (lf 2617319431) (lf 2617319431)) (node (lf 1342096881098178570) (lf 918826688061030440) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 130306155323589) (lf 8707601867903835865096) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913457) (lf 936856486041649194) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961593097067841052682) (lf 1008916278633300040) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 62125695672337) (lf 1008916274136809526) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038938879508502) (lf 140747018305550) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17248886969) (lf 1071984262045827132) (lf 17248886969) (lf 17248886969))) (node (node (lf 10671546515) (lf 1008885487811084304) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 9372026976508780085344) (lf 3825541145) (lf 3825541145)) (node (lf 141302345375905) (lf 1062942981286101034) (lf 141302345375905) (lf 141302345375905)) (lf 3490065)) (node (node (lf 88255274378863047984037892) (lf 9371810764144247308312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 122606955495466) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404841) (lf 7231916400593078714404) (lf 132506789404841) (lf 132506789404841)) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 1080971123556745246) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723179) (lf 8265060171711282511912) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297862) (lf 8560081958509419560968) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856721) (lf 1071953475719888944) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600770206283894702214) (lf 1080987063388209187) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460881) (lf 1144037459110920246) (lf 12953460881) (lf 12953460881)) (node (lf 1777753) (lf 6494019607249497178132) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 101715631349909) (lf 7822347307946563190800) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216672799) (lf 116012436537358) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892515) (lf 1062947379332612146) (lf 1892515) (lf 1892515)) (lf 3162407)) (node (node (lf 1384489) (lf 8264898036627138740254) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 116010422599730) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 1153022670682914852) (lf 7181262891) (lf 7181262891)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 7527136360068471586846) (lf 57728185999369) (lf 57728185999369)) (node (lf 7969930299079227113608) (lf 130856850686062) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676941) (lf 1153055656032239652) (lf 15906676941) (lf 15906676941))) (node (node (lf 7379454317793767399558) (lf 105564055535670) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819243175) (lf 8855301941074556616748) (lf 12819243175) (lf 12819243175)) (node (lf 8265082710607389065360) (lf 1062963870396416008) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852679253) (lf 140749434224690) (lf 7852679253) (lf 7852679253))) (node (node (lf 114909770817673) (lf 7379409277394614468624) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852154901) (lf 8855446067257749012544) (lf 7852154901) (lf 7852154901)) (node (lf 680011) (lf 1098959680723976212) (lf 680011) (lf 680011)) (lf 141304358904033)) (node (node (lf 86441664369572064459407374) (lf 756688303906160664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187618913452080) (lf 14161674400) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 140750240350270) (lf 15906676933) (lf 15906676933)) (lf 3522871))) (node (node (node (lf 1122437) (lf 954852740864573456) (lf 1122437) (lf 1122437)) (node (lf 128105521160357) (lf 8855392005370522796062) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 114359947821064) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 936845490925207594) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1417349) (lf 927848738507571264) (lf 1417349) (lf 1417349)) (node (lf 855780697633505422) (lf 8855446056262632734764) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1098997070630109380) (lf 738668408241160206) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783975) (lf 114362363183164) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408787) (lf 9371702673355143708688) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 8265096220299510841420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843423) (lf 792724804620124198) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 15100813457) (lf 9371720692151699734552) (lf 15100813457) (lf 15100813457)) (node (lf 1630403) (lf 122606552842276) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 936839992964333604) (lf 15503777959) (lf 15503777959)) (lf 3424585))) (node (node (node (lf 11208302727) (lf 774708756708950046) (lf 11208302727) (lf 11208302727)) (node (lf 1417387) (lf 1080956277062287400) (lf 1417387) (lf 1417387)) (node (lf 1062963875027697860) (lf 6789149491433807593480) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1657386792527921200) (lf 8707908131370195288106) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9731956875) (lf 1144024269602144328) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446929) (lf 954875276826345526) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023641) (lf 792721505279934484) (lf 2023641) (lf 2023641)) (node (lf 1153056760913526968) (lf 140753326932028) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31337759285257) (lf 7527136352371890192400) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 950356287525617672) (lf 12416524441) (lf 12416524441)) (node (lf 1153045214564843680) (lf 828759099197292592) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424537)) (node (node (lf 8412490009117514285188) (lf 9371846792941266337816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 1004403883784994864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145189) (lf 9002803831672416895012) (lf 16175145189) (lf 16175145189)) (lf 3375457))) (node (node (node (lf 79790579942186610048679940) (lf 92369915920424) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723173) (lf 8855446054063609479208) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 936846588155150344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057660081) (lf 936856486444302384) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 149536802742286) (lf 1144046259834699888) (lf 149536802742286) (lf 149536802742286)) (node (lf 132503030800529) (lf 7822320312737077985344) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510288969) (lf 792714902304587796) (lf 6510288969) (lf 6510288969)) (lf 14093884494345342271550)) (node (node (lf 119307817394313) (lf 9371900831738748370960) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575583) (lf 1004392886789505044) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 855785095008075832) (lf 1990851) (lf 1990851)) (lf 3326247)) (node (node (lf 57727112241189) (lf 7379472335485979164702) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098123534344) (lf 122607895019576) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040943819) (lf 1062939679261163556) (lf 16040943819) (lf 16040943819)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 9371810767442782191646) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 140753327874156) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 8560081975002093977638) (lf 1957999) (lf 1957999))) (node (node (lf 1171595) (lf 112163272884278) (lf 1171595) (lf 1171595)) (node (lf 16040583345) (lf 8855337969871575646252) (lf 16040583345) (lf 16040583345)) (node (lf 8855446076609772716176) (lf 1153049057083326472) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007269) (lf 1044936275599523896) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 8264852992934283558928) (lf 1204243) (lf 1204243)) (node (lf 3825508373) (lf 8265060189303468556360) (lf 3825508373) (lf 3825508373)) (node (lf 614427) (lf 747687708834709540) (lf 614427) (lf 614427)) (lf 17248952545)) (node (node (lf 999903581619609750) (lf 7600815246673852039192) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 141300197744801) (lf 129756533358700) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369543845) (lf 129756332032108) (lf 15369543845) (lf 15369543845)) (lf 3440961))) (node (node (node (lf 1220741) (lf 1080971122617221136) (lf 1220741) (lf 1220741)) (node (lf 128104984289417) (lf 774711498508697640) (lf 128104984289417) (lf 128104984289417)) (node (lf 1495254456089550922) (lf 6272631650169745866760) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 16040943823) (lf 8560118005998136262698) (lf 16040943823) (lf 16040943823))) (node (node (lf 918828891648376964) (lf 1080969471201902627) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 1071961176731336846) (lf 918839882200645686) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1098995421161226388) (lf 765690006005432334) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001657) (lf 1098986069003108412) (lf 17249001657) (lf 17249001657))) (node (node (lf 954846693886673028) (lf 8264916043329066860560) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543159) (lf 9371954907919625748556) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 1044926383753330726) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 319523) (lf 954846689523843096) (lf 319523) (lf 319523)) (node (lf 55530505183301) (lf 1062965521542905892) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282160193960349040712) (lf 6789167521225479897124) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 878307491057238046) (lf 13355835527) (lf 13355835527)) (node (lf 1400971) (lf 7822284270745919422504) (lf 1400971) (lf 1400971)) (node (lf 12322920488879339945998) (lf 1153012773199069192) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107185) (lf 828759092486406192) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13892722831) (lf 1080976073842098252) (lf 13892722831) (lf 13892722831)) (node (lf 11216124835161333628944) (lf 954876376337989686) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1728663) (lf 1044923084413141012) (lf 1728663) (lf 1728663)) (node (lf 1153055660596461752) (lf 1062963874020294718) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10330573028832560988168) (lf 9371810759746200797200) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1556658) (lf 122604673794056) (lf 1556658) (lf 1556658)) (node (lf 1892581) (lf 114361021759536) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 10846928731713944436742) (lf 9371900836136794882072) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302198343) (lf 122609506582576) (lf 5302198343) (lf 5302198343)) (node (lf 16175145161) (lf 936846590034198564) (lf 16175145161) (lf 16175145161)) (lf 3490145))) (node (node (node (lf 92919001325703) (lf 878307491996762156) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304007577771) (lf 900814488306368556) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573321) (lf 8560117987306438590472) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419117745) (lf 1062963873080770608) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715087) (lf 7084234350616960499728) (lf 10805715087) (lf 10805715087)) (node (lf 7717969971) (lf 7600977398250670227520) (lf 7717969971) (lf 7717969971)) (node (lf 14564368585) (lf 6789203541226405904404) (lf 14564368585) (lf 14564368585)) (lf 1153061708850118878)) (node (node (lf 7969822190145161576596) (lf 6198817661073102192664) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325151) (lf 122605479100436) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 1071957877122252856) (lf 7047258181) (lf 7047258181)) (lf 3244331)) (node (node (lf 31338833174537) (lf 8264916051025648255006) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 14966980668) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722662989) (lf 936856485638996004) (lf 62129722662989) (lf 62129722662989)) (lf 3342701))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 57727649128485) (lf 918821190502891550) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 134155384815676) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726093) (lf 140751448342564) (lf 15906726093) (lf 15906726093))) (node (node (lf 92919001391241) (lf 954870334929666092) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906250925) (lf 1080958476085542956) (lf 15906250925) (lf 15906250925)) (node (lf 123709085556937) (lf 1071931485487333384) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818464106941382832) (lf 9003074054247129382960) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 114908697059465) (lf 8264825971336519286800) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825623061) (lf 7822347334334842257472) (lf 3825623061) (lf 3825623061)) (node (lf 15101272217) (lf 828743699323617300) (lf 15101272217) (lf 15101272217)) (lf 2105599)) (node (node (lf 1319061) (lf 7526983234382605828120) (lf 1319061) (lf 1319061)) (node (lf 35738356228145) (lf 122606553661476) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564549) (lf 13959954492) (lf 7852564549) (lf 7852564549)) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 13086670883) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 9371846796239801221150) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302214667) (lf 6493920521460625080328) (lf 5302214667) (lf 5302214667)) (node (lf 13503584177088541573222) (lf 1044926379994873894) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1417355) (lf 131948912074806) (lf 1417355) (lf 1417355)) (node (lf 12819193999) (lf 8855355984270085161004) (lf 12819193999) (lf 12819193999)) (node (lf 1728659) (lf 87970460172302) (lf 1728659) (lf 1728659)) (node (lf 8523800691) (lf 936856486981173304) (lf 8523800691) (lf 8523800691))) (node (node (lf 945853788350218387) (lf 7084306408210998558736) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 7852236821) (lf 9371873840927309676616) (lf 7852236821) (lf 7852236821)) (node (lf 6510321749) (lf 90170691387428) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 12953329823) (lf 7084324427007554584600) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620231119024) (lf 1004396186398179364) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986798631) (lf 1099005863165591656) (lf 7986798631) (lf 7986798631)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 107212584697880) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 9371720700947792756776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886871749) (lf 7231862342004387381256) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 1062942977796046890) (lf 1974385) (lf 1974385))) (node (node (lf 43432789794827) (lf 918844288233209928) (lf 43432789794827) (lf 43432789794827)) (node (lf 62125695672361) (lf 1144019866924613686) (lf 62125695672361) (lf 62125695672361)) (node (lf 974919) (lf 114358739238926) (lf 974919) (lf 974919)) (node (lf 16443580601) (lf 134154378182716) (lf 16443580601) (lf 16443580601))) (node (node (lf 10268893331) (lf 918813493921497104) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 9372026966613175435342) (lf 31339772715033) (lf 31339772715033)) (node (lf 193520556818520) (lf 828755800662409258) (lf 193520556818520) (lf 193520556818520)) (lf 3375377)) (node (node (lf 1466531) (lf 7527136356769936703512) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 122606687060006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960214593576) (lf 1153014974101405732) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3539279))) (node (node (node (lf 13745036271623) (lf 1008895937332641822) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926672416811) (lf 7822320299542938452008) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858300559) (lf 792708305234821128) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419363505) (lf 114361020940336) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113810124955783) (lf 1008922877850550356) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953460905) (lf 1080980466318344246) (lf 12953460905) (lf 12953460905)) (node (lf 1630359) (lf 936838892378947604) (lf 1630359) (lf 1630359)) (node (lf 2097388) (lf 140753059315816) (lf 2097388) (lf 2097388))) (node (node (lf 101715631349911) (lf 9371846788543219826704) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356211743) (lf 122606285078542) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 828760198708920370) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 15503532199) (lf 756691602441043998) (lf 15503532199) (lf 15503532199)) (node (lf 13893165191) (lf 1071979318672736304) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 8560118002699601379364) (lf 7449976939) (lf 7449976939)) (lf 3228003)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 1080950779504148510) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035209) (lf 17181696060) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175177933) (lf 9003074047650059616292) (lf 16175177933) (lf 16175177933))) (node (node (lf 6198790635083801870468) (lf 1080971124496269356) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243179) (lf 7600923344060025405484) (lf 12819243179) (lf 12819243179)) (node (lf 132506252353737) (lf 1153025967338799112) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880243) (lf 114361155158066) (lf 16577880243) (lf 16577880243))) (node (node (lf 11879587985) (lf 6346391609265000529936) (lf 11879587985) (lf 11879587985)) (node (lf 7852236851) (lf 8265096213702441074752) (lf 7852236851) (lf 7852236851)) (node (lf 761931) (lf 114359141892116) (lf 761931) (lf 761931)) (lf 17249067249)) (node (node (lf 10551960982613777399830) (lf 8855148807692109463576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 122607895838776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 134151156957244) (lf 15638241477) (lf 15638241477)) (lf 3359031))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 2483200005) (lf 2483200005)) (node (lf 97318121808009) (lf 9371864810638310735902) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893197963) (lf 792721504474628104) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 1044949473900167206) (lf 16175194347) (lf 16175194347))) (node (node (lf 1417361) (lf 900827140743299136) (lf 1417361) (lf 1417361)) (node (lf 16040583335) (lf 8265096202707324796972) (lf 16040583335) (lf 16040583335)) (node (lf 102762089264516544363790356) (lf 1071944681774759950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089207) (lf 9003074058645175894072) (lf 2089207) (lf 2089207))) (node (node (lf 46730922074117) (lf 7822176171160722800656) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638441930791) (lf 9372026963314640552008) (lf 34638441930791) (lf 34638441930791)) (node (lf 778319) (lf 1062939682751217700) (lf 778319) (lf 778319)) (lf 3227907)) (node (node (lf 12953329817) (lf 7822194189957278826520) (lf 12953329817) (lf 12953329817)) (node (lf 1597507) (lf 1004400584444756004) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 6494001601647080685604) (lf 15638257831) (lf 15638257831)) (lf 3342661))) (node (node (node (lf 2617368583) (lf 1080953530968047640) (lf 2617368583) (lf 2617368583)) (node (lf 1342130966025822242) (lf 927833887449989160) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14027432133) (lf 9002749773083725561864) (lf 14027432133) (lf 14027432133)) (node (lf 62129722695729) (lf 1044949474168602666) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9961593097067841052678) (lf 1144024264971190307) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 35737416572945) (lf 1080973869248479286) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777875) (lf 140751448162318) (lf 1777875) (lf 1777875)) (node (lf 17248755897) (lf 140753058463804) (lf 17248755897) (lf 17248755897))) (node (node (lf 10671546503) (lf 1080943082922754064) (lf 10671546503) (lf 10671546503)) (node (lf 35737953443865) (lf 116009215262728) (lf 35737953443865) (lf 35737953443865)) (node (lf 1153045214564909264) (lf 1098971778305130538) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3522833)) (node (node (lf 95119098552453) (lf 7600959361861928157208) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111478853765) (lf 116012436766762) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257865) (lf 936845490522554404) (lf 15638257865) (lf 15638257865)) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 1144021518340046878) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538393350181) (lf 8265069178910537269288) (lf 33538393350181) (lf 33538393350181)) (node (lf 8191291231262545068174) (lf 8707655911099364409352) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856689) (lf 1098975073886765104) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187857) (lf 1080987066810892384) (lf 1187857) (lf 1187857)) (node (lf 16174817457) (lf 1144046255204073526) (lf 16174817457) (lf 16174817457)) (node (lf 6510288981) (lf 765693304540315668) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902529118)) (node (node (lf 101715094446217) (lf 9371873810140984098832) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581247) (lf 122609506304014) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1098976176351641650) (lf 1990891) (lf 1990891)) (lf 3211559)) (node (node (lf 26940786663461) (lf 8855193846986918133790) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 122607492366386) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 882795691481989156) (lf 16040960235) (lf 16040960235)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 89464347826477860678565896) (lf 7822284265248361283614) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560226109437932765320) (lf 134155385569396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676909) (lf 765703200144965670) (lf 15906676909) (lf 15906676909))) (node (node (lf 7379454317793767399556) (lf 107215269134390) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879637135) (lf 9371810775139363586092) (lf 11879637135) (lf 11879637135)) (node (lf 8855378520966094717072) (lf 1071971069651173384) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007283) (lf 1153055656971763762) (lf 2007283) (lf 2007283))) (node (node (lf 114910844559497) (lf 7526983229984559317008) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094107685) (lf 9371954901322555981888) (lf 4094107685) (lf 4094107685)) (node (lf 1007699) (lf 140747420958740) (lf 1007699) (lf 1007699)) (lf 2105585)) (node (node (lf 105014166282391) (lf 7084306412609045069848) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691389089) (lf 14966980768) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676901) (lf 114362363936836) (lf 15906676901) (lf 15906676901)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 954842291477438480) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 8855446048566051340318) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285601153092) (lf 1044923083607834632) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114734831) (lf 8707655929791062081578) (lf 17114734831) (lf 17114734831))) (node (node (lf 1679493) (lf 954870336271843392) (lf 1679493) (lf 1679493)) (node (lf 1071961176731369638) (lf 9371954890327439704108) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 972894631594852500) (lf 7010501416418004992014) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17249001717) (lf 1044942872669356092) (lf 17249001717) (lf 17249001717))) (node (node (lf 10268876933) (lf 774698304369164304) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 8855392030659290234956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 828753601639153702) (lf 1827023) (lf 1827023)) (lf 3547567)) (node (node (lf 15101075617) (lf 864774695634255896) (lf 15101075617) (lf 15101075617)) (node (lf 1663171) (lf 116012436717604) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 8560036937906308562980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539273))) (node (node (node (lf 13355786375) (lf 878296495940796446) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 1144006672784998440) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 747672308961034248) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 8781713122063677227050) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87420906365063) (lf 954875282128011340) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124835161333661736) (lf 1008918473160097846) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777815) (lf 801728704534691860) (lf 1777815) (lf 1777815)) (node (lf 1153056760913395896) (lf 140753461166140) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10330428896601853558792) (lf 7822284257551779889168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105565532782744) (lf 1004399483054063624) (lf 105565532782744) (lf 105565532782744)) (node (lf 843877) (lf 96767761154096) (lf 843877) (lf 843877)) (lf 3522841)) (node (node (lf 1026913085091496068) (lf 7822338305145354944536) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670170696942895236) (lf 116010288382000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241481) (lf 1153018272636338212) (lf 15638241481) (lf 15638241481)) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 864785690750451747) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865974057410602) (lf 9371954888128416448552) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 114912858317001) (lf 9002812823478508863496) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419314385) (lf 8707746005082144538672) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1225005488064806920) (lf 5829855753602429288464) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 132504104607889) (lf 8265042170506912530496) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288921) (lf 936845489448812564) (lf 6510288921) (lf 6510288921)) (lf 115457101795695841518534718)) (node (node (lf 119309428072601) (lf 8855446040869469945872) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114341567) (lf 950357387842568212) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 114361558630456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522857)) (node (node (lf 31339370061863) (lf 7527046288075924013086) (lf 31339370061863) (lf 31339370061863)) (node (lf 12101532535098123517960) (lf 116011630624828) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15772246187) (lf 1071946878650122276) (lf 15772246187) (lf 15772246187)) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 7600959365160463040542) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 140753462091886) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 1153018272770555942) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1400971) (lf 113262784528438) (lf 1400971) (lf 1400971)) (node (lf 16040468623) (lf 9371846803936382615596) (lf 16040468623) (lf 16040468623)) (node (lf 696403) (lf 936830095883141134) (lf 696403) (lf 696403)) (node (lf 2007253) (lf 1062950674377441336) (lf 2007253) (lf 2007253))) (node (node (lf 3422724115) (lf 8855148803294062952464) (lf 3422724115) (lf 3422724115)) (node (lf 7852204069) (lf 9371864833728054919240) (lf 7852204069) (lf 7852204069)) (node (lf 1007643) (lf 765702107344224292) (lf 1007643) (lf 1007643)) (lf 17248952513)) (node (node (lf 999903581619609742) (lf 7822176175558769311768) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 106115288670369) (lf 129757338665068) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449944167) (lf 130855843659886) (lf 7449944167) (lf 7449944167)) (lf 3473729))) (node (node (node (lf 1351813) (lf 1144021517400522768) (lf 1351813) (lf 1351813)) (node (lf 128105521160329) (lf 7084324435803647606824) (lf 128105521160329) (lf 128105521160329)) (node (lf 1495254456089550916) (lf 6493992579054663139336) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 17114718439) (lf 8707691958588081111082) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 1080969474624847936) (lf 1171471) (lf 1171471)) (node (lf 1071961176328683662) (lf 927847081589604406) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 729159) (lf 8707628892800135020558) (lf 729159) (lf 729159)) (node (lf 16577798329) (lf 140750642249788) (lf 16577798329) (lf 16577798329))) (node (node (lf 1237015) (lf 8855211853688846254096) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 9372026965513663807564) (lf 3825655849) (lf 3825655849)) (node (lf 1585320401457348696) (lf 1071947981517602854) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326217)) (node (node (lf 352291) (lf 1008889885857595416) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 1062972118612672548) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960349040680) (lf 765702100633337892) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3539277))) (node (node (node (lf 11208417415) (lf 900827138461597726) (lf 11208417415) (lf 11208417415)) (node (lf 1925291) (lf 8265006128515753967656) (lf 1925291) (lf 1925291)) (node (lf 12322920488879339913230) (lf 765686707470549000) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303419363561) (lf 936849889374437424) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671480971) (lf 1144026468625399884) (lf 10671480971) (lf 10671480971)) (node (lf 11879686313) (lf 1008919572671742006) (lf 11879686313) (lf 11879686313)) (node (lf 1827015) (lf 1062937482922655764) (lf 1827015) (lf 1827015)) (node (lf 8523833459) (lf 1062963874422947908) (lf 8523833459) (lf 8523833459))) (node (node (lf 10330573028832560971784) (lf 7527172381168909221904) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1556650) (lf 1044957718224109576) (lf 1556650) (lf 1556650)) (node (lf 1925349) (lf 1044931881311469616) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 10847144912192706764834) (lf 8855446045267516456984) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13893181639) (lf 1044951123838697520) (lf 13893181639) (lf 13893181639)) (node (lf 16175145129) (lf 9002812838871671652388) (lf 16175145129) (lf 16175145129)) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 900814494413422636) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234469) (lf 918828887084285996) (lf 11611234469) (lf 11611234469)) (node (lf 132505178595529) (lf 1153022668803866632) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107210014928) (lf 1071971072335527984) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11879456911) (lf 7379382255796850196496) (lf 11879456911) (lf 11879456911)) (node (lf 16308920467) (lf 7822338327135587500096) (lf 16308920467) (lf 16308920467)) (node (lf 1777877) (lf 801722101559345172) (lf 1777877) (lf 1777877)) (lf 1153061708849987774)) (node (node (lf 7969822186296669536392) (lf 6346391613663047041048) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325151) (lf 122609506353172) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 1098979474886524984) (lf 7047258149) (lf 7047258149)) (lf 3309867)) (node (node (lf 57728185999399) (lf 8855211861385427648542) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614601) (lf 127558314950716) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 1044949473765949476) (lf 62129722466349) (lf 62129722466349)) (lf 3162479))))) (node (node (node (node (node (lf 548871) (lf 3457393) (lf 548871) (lf 548871)) (node (lf 31338833158153) (lf 927828389891850270) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 17180549180) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 8707908128071660404772) (lf 15906726061) (lf 15906726061))) (node (node (lf 110511187435657) (lf 1008900885470511148) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218149) (lf 1144008871808253996) (lf 15906218149) (lf 15906218149)) (node (lf 132505178579145) (lf 1098953083654209544) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818463007429755056) (lf 1153051258790969392) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805715081) (lf 8855121781696298680336) (lf 10805715081) (lf 10805715081)) (node (lf 7852204083) (lf 8265069192104676802624) (lf 7852204083) (lf 7852204083)) (node (lf 1777865) (lf 936849887495389204) (lf 1777865) (lf 1777865)) (lf 17249067249)) (node (node (lf 1310868) (lf 7600770210677578252312) (lf 1310868) (lf 1310868)) (node (lf 35738222010417) (lf 116010289201200) (lf 35738222010417) (lf 35738222010417)) (node (lf 6778560549) (lf 127554087092284) (lf 6778560549) (lf 6778560549)) (lf 3211569))) (node (node (node (lf 1409359877) (lf 734170311808974864) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 7822338308443889827870) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893214411) (lf 936830095480487944) (lf 13893214411) (lf 13893214411)) (node (lf 13503521126143666995278) (lf 1062940778772791334) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1679499) (lf 131954482479158) (lf 1679499) (lf 1679499)) (node (lf 16040583339) (lf 9371864818334892130348) (lf 16040583339) (lf 16040583339)) (node (lf 1744981) (lf 882793497424855054) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 1044949475108126776) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 7379454313390888255504) (lf 1220629) (lf 1220629)) (node (lf 7852040213) (lf 8855392028460266979400) (lf 7852040213) (lf 7852040213)) (node (lf 6510321741) (lf 882795697656070180) (lf 6510321741) (lf 6510321741)) (lf 3187075)) (node (node (lf 15100813471) (lf 7379472332187444281368) (lf 15100813471) (lf 15100813471)) (node (lf 1153027620231119008) (lf 950356289404665892) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 1099008062188847212) (lf 16040927463) (lf 16040927463)) (lf 3195205))) (node (node (node (lf 1105927) (lf 918841536568459288) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 864783491727278120) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13758980293) (lf 936838891573641224) (lf 13758980293) (lf 13758980293)) (node (lf 62129856946281) (lf 1071950177185005610) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789794823) (lf 927851485340483656) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737416605713) (lf 927851479636181046) (lf 35737416605713) (lf 35737416605713)) (node (lf 581655) (lf 1044913185855340558) (lf 581655) (lf 581655)) (node (lf 16443449529) (lf 17181573180) (lf 16443449529) (lf 16443449529))) (node (node (lf 10671562903) (lf 927820693310455824) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 9371954912317672259668) (lf 4362543145) (lf 4362543145)) (node (lf 123709622460577) (lf 93469226270762) (lf 123709622460577) (lf 123709622460577)) (lf 3408145)) (node (node (lf 1351717) (lf 8265006119719660945432) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1044957720237375526) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175145191) (lf 6789194542823244169252) (lf 16175145191) (lf 16175145191)) (lf 3375445))) (node (node (node (lf 13745036271621) (lf 1008913529518686238) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538124898341) (lf 8265042157312772997160) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858267791) (lf 7231916385199915925512) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191877809) (lf 1044931877553012784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13892706439) (lf 1080980471888609364) (lf 13892706439) (lf 13892706439)) (node (lf 11879653521) (lf 1144030862041055286) (lf 11879653521) (lf 11879653521)) (node (lf 2023575) (lf 9002749779680795328532) (lf 2023575) (lf 2023575)) (node (lf 1999084) (lf 1071986467645800556) (lf 1999084) (lf 1999084))) (node (node (lf 101715094462601) (lf 7822338300747308433424) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956087) (lf 116008006680590) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990887) (lf 97867272781874) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 15503515783) (lf 7084306415907579953182) (lf 15503515783) (lf 15503515783)) (node (lf 15503777927) (lf 140751649767472) (lf 15503777927) (lf 15503777927)) (node (lf 7315742763) (lf 8707691955289546227748) (lf 7315742763) (lf 7315742763)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 1144001175226859550) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906121) (lf 122609506746436) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175177901) (lf 1153051257985663012) (lf 16175177901) (lf 16175177901))) (node (node (lf 7379382255801213173892) (lf 1144008874291871788) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879669903) (lf 7822284272944942678060) (lf 11879669903) (lf 11879669903)) (node (lf 132505178546321) (lf 1153029265873731592) (lf 132505178546321) (lf 132505178546321)) (node (lf 1108019665060905138) (lf 1062947375842558002) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 14027071633) (lf 711647909585862672) (lf 14027071633) (lf 14027071633)) (node (lf 3422855189) (lf 8855392024062220468288) (lf 3422855189) (lf 3422855189)) (node (lf 1007709) (lf 1044916484390223892) (lf 1007709) (lf 1007709)) (lf 17249067233)) (node (node (lf 10551960982613777399822) (lf 9371657641756916432920) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702576) (lf 14161281084) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 17181179964) (lf 15638241445) (lf 15638241445)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 878307490117713936) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289445) (lf 8265069173412979130398) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772246155) (lf 828750301493657608) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735783) (lf 1153049059096592422) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1679505) (lf 918839888039215168) (lf 1679505) (lf 1679505)) (node (lf 16040386703) (lf 8855392013067104190508) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726248130400632852) (lf 140748226936846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023655) (lf 1062953972912341052) (lf 2023655) (lf 2023655))) (node (node (lf 5704458261) (lf 8264898028930557345808) (lf 5704458261) (lf 5704458261)) (node (lf 34638307680295) (lf 7822347340931912024140) (lf 34638307680295) (lf 34638307680295)) (node (lf 1040479) (lf 1098968479770247204) (lf 1040479) (lf 1040479)) (lf 3252619)) (node (node (lf 15100813465) (lf 8264916047727113371672) (lf 15100813465) (lf 15100813465)) (node (lf 565315) (lf 1004403882979688484) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 6789149506826970382372) (lf 16040911015) (lf 16040911015)) (lf 3375433))) (node (node (node (lf 9597689991) (lf 1144021517937393688) (lf 9597689991) (lf 9597689991)) (node (lf 10994736873683535806474) (lf 954855485616865320) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15906513101) (lf 1153011673687425032) (lf 15906513101) (lf 15906513101)) (node (lf 1657386792662171696) (lf 1062963872678117418) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9961593097067773902854) (lf 1144024267454660680) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62126769446953) (lf 1144024264971190326) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827033) (lf 738678309751390228) (lf 1827033) (lf 1827033)) (node (lf 15638143161) (lf 1071986461069115452) (lf 15638143161) (lf 15638143161))) (node (node (lf 1253401) (lf 1143993478645465104) (lf 1253401) (lf 1253401)) (node (lf 12953526441) (lf 1004392885984198664) (lf 12953526441) (lf 12953526441)) (node (lf 1013431976446263456) (lf 140748898172970) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375385)) (node (node (lf 774711505958748292) (lf 7822320290746845429784) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670172896167502018) (lf 122609506533418) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257833) (lf 8560081973902582349860) (lf 15638257833) (lf 15638257833)) (lf 3473751))) (node (node (node (lf 40134926016521) (lf 774711505823563816) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416805) (lf 8265096200508301541416) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297806) (lf 1153018270757289992) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347153) (lf 140749300006960) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 26939175854089) (lf 1080987063388209219) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686353) (lf 7527172407557188288576) (lf 16174686353) (lf 16174686353)) (node (lf 5973385289) (lf 936842190913880084) (lf 5973385289) (lf 5973385289)) (lf 14093884496544902398014)) (node (node (lf 119309428007061) (lf 8265096187314162008080) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575583) (lf 1062972117136277518) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 140749435043890) (lf 1925315) (lf 1925315)) (lf 3227943)) (node (node (lf 31338833174565) (lf 774706000950558750) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098123534404) (lf 1099000916571226162) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726091) (lf 114360215633956) (lf 15906726091) (lf 15906726091)) (lf 3228009)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 8265006123018195828766) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 17181597904) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906480301) (lf 792724797909237798) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 109964249595958) (lf 1138699) (lf 1138699)) (node (lf 16040468647) (lf 7822320301741961707564) (lf 16040468647) (lf 16040468647)) (node (lf 8855446076609906966672) (lf 1098992667415445512) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16443662549) (lf 855785088431390776) (lf 16443662549) (lf 16443662549))) (node (node (lf 114910844690577) (lf 7600770206279531741200) (lf 114910844690577) (lf 114910844690577)) (node (lf 4094107669) (lf 9372026958916594040896) (lf 4094107669) (lf 4094107669)) (node (lf 679963) (lf 1098992668220751892) (lf 679963) (lf 679963)) (lf 2105569)) (node (node (lf 105014166282383) (lf 7379454317788934766616) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744825) (lf 127557510103144) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 140750643003460) (lf 16443547845) (lf 16443547845)) (lf 3375425))) (node (node (node (lf 11074084997) (lf 954870333050617872) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222793) (lf 9371954882630858309662) (lf 101716705222793) (lf 101716705222793)) (node (lf 1495245658989871172) (lf 140748226887688) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 16175194319) (lf 1153018273038991402) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758734469) (lf 1008911880586788928) (lf 13758734469) (lf 13758734469)) (node (lf 1071953479747289230) (lf 9372026947921477763116) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1098997070630109332) (lf 936838891976294414) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577896633) (lf 1062957271447273532) (lf 16577896633) (lf 16577896633))) (node (node (lf 14295441557) (lf 7084324422609508073488) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407757334) (lf 9371900864724097204300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2089183) (lf 91270203015206) (lf 2089183) (lf 2089183)) (lf 3178761)) (node (node (lf 8265006124671624741008) (lf 900803493190090776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1613893) (lf 122609506484260) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1153012775078117412) (lf 1908841) (lf 1908841)) (lf 3375437))) (node (node (node (lf 10134610055) (lf 89620801306654) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 7379562412976084877352) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879339946054) (lf 936839991085285384) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 141303419363565) (lf 1153051258388316202) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731956871) (lf 954875284275494988) (lf 9731956871) (lf 9731956871)) (node (lf 11216124826914660876304) (lf 1080976068271767606) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728711) (lf 828750302298963988) (lf 1728711) (lf 1728711)) (node (lf 1108019664322756792) (lf 140753863868476) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10330573011789929414664) (lf 8265006115321614434320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819259563) (lf 1004403881100640264) (lf 12819259563) (lf 12819259563)) (node (lf 876647) (lf 855780696961564720) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 1026915284114751620) (lf 9371864807339775852568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 122607358148656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241449) (lf 6789203550022498926628) (lf 15638241449) (lf 15638241449)) (lf 3440993))) (node (node (node (lf 79791760605869319544422404) (lf 864785697394393132) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532865974057410596) (lf 9372026945722454507560) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 123709085573325) (lf 828737102253850632) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419314353) (lf 1153029268558086192) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 149536802742280) (lf 6346364587667236257808) (lf 149536802742280) (lf 149536802742280)) (node (lf 8855301943827363070096) (lf 8855337980866691924032) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5973286937) (lf 8560081965106489327636) (lf 5973286937) (lf 5973286937)) (lf 141304358887615)) (node (node (lf 119309428007049) (lf 9371954874934276915216) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564831) (lf 1004403881905946644) (lf 1564831) (lf 1564831)) (node (lf 7315726437) (lf 1044936279357980728) (lf 7315726437) (lf 7315726437)) (lf 3162411)) (node (node (lf 26940786663433) (lf 7600833264370896437278) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 122608700391484) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1098968476816998436) (lf 1941613) (lf 1941613)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 101716705222823) (lf 7822320294045380313118) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302231115) (lf 720654014831771656) (lf 5302231115) (lf 5302231115)) (node (lf 69826572574799) (lf 8560118003799113007142) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1663115) (lf 116561319460918) (lf 1663115) (lf 1663115)) (node (lf 12819194023) (lf 7600977387255553949740) (lf 12819194023) (lf 12819194023)) (node (lf 1745107) (lf 747685508603494414) (lf 1745107) (lf 1745107)) (node (lf 16443547861) (lf 1071957873766400056) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 9371657637358869921808) (lf 10134659219) (lf 10134659219)) (node (lf 7852204053) (lf 7822347338732888768584) (lf 7852204053) (lf 7852204053)) (node (lf 1827019) (lf 792723705108496420) (lf 1827019) (lf 1827019)) (lf 17248952545)) (node (node (lf 999903581552427150) (lf 8264898033328603856920) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197695665) (lf 130856850292846) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274567) (lf 134154378543220) (lf 7047274567) (lf 7047274567)) (lf 3506497))) (node (node (node (lf 1613957) (lf 878288798956634136) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 7822194198753371848744) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082885) (lf 6567779555349635563528) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 882798990016872490) (lf 16040911055) (lf 16040911055))) (node (node (lf 17043571204107) (lf 1080969471201927232) (lf 17043571204107) (lf 17043571204107)) (node (lf 1450033) (lf 954868679756480566) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 792711603769704462) (lf 974937) (lf 974937)) (node (lf 17248985321) (lf 127557308317756) (lf 17248985321) (lf 17248985321))) (node (node (lf 2080579607) (lf 9371720687753653223440) (lf 2080579607) (lf 2080579607)) (node (lf 3825655833) (lf 9371900865823608832078) (lf 3825655833) (lf 3825655833)) (node (lf 1585320401457348696) (lf 1098969579281874982) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211535)) (node (node (lf 1351843) (lf 1080947480969265176) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 1099000915631702052) (lf 46734412128261) (lf 46734412128261)) (node (lf 108807456308923179341512744) (lf 936842191987621924) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359055))) (node (node (node (lf 13356032135) (lf 918841536971112478) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 8855301938875533361192) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 936842190108573704) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192074449) (lf 8560118009296671146032) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113810124955787) (lf 954876383787122766) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460909) (lf 1080977167783411766) (lf 12953460909) (lf 12953460909)) (node (lf 2023647) (lf 6567779561946705330196) (lf 2023647) (lf 2023647)) (node (lf 17248985325) (lf 140751448604740) (lf 17248985325) (lf 17248985325))) (node (node (lf 88520954929301) (lf 7600959357463881646096) (lf 88520954929301) (lf 88520954929301)) (node (lf 1458346) (lf 140746615939080) (lf 1458346) (lf 1458346)) (node (lf 1990885) (lf 1062946279820984368) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 10847144904496058220550) (lf 9371954879332323426328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 1044957720908464176) (lf 15503794375) (lf 15503794375)) (node (lf 132506789159081) (lf 1153019372147982372) (lf 132506789159081) (lf 132506789159081)) (lf 3539297))) (node (node (node (lf 110512261111943) (lf 900827139401121836) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125925) (lf 927836086473244716) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858284177) (lf 114358336585736) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818464107210014896) (lf 1098992670099800112) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14026940559) (lf 7526956208386795044880) (lf 14026940559) (lf 14026940559)) (node (lf 133052920774802) (lf 8265060184905422045248) (lf 133052920774802) (lf 133052920774802)) (node (lf 14564368537) (lf 936846588960456724) (lf 14564368537) (lf 14564368537)) (lf 1153061708313116862)) (node (node (lf 7969822190145161576584) (lf 711652307632373784) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1581121) (lf 140751649538068) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 140749837697080) (lf 7852630117) (lf 7852630117)) (lf 3326251)) (node (node (lf 57727112241161) (lf 9371720695450234617886) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 129756532932668) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429734148749317144620) (lf 1062963872275464228) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244399))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 954849988058726430) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 17181597756) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175177957) (lf 1153049058962374692) (lf 16175177957) (lf 16175177957))) (node (node (lf 110512261177481) (lf 1008913530458210348) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062946280693907620) (lf 7379562415175108132908) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353741) (lf 140746615652360) (lf 132506252353741) (lf 132506252353741)) (node (lf 1990771) (lf 828760191998033970) (lf 1990771) (lf 1990771))) (node (node (lf 11879456905) (lf 9371630615761105649680) (lf 11879456905) (lf 11879456905)) (node (lf 4094058533) (lf 8855365002464456196160) (lf 4094058533) (lf 4094058533)) (node (lf 14564270233) (lf 9002839851673342902292) (lf 14564270233) (lf 14564270233)) (lf 17249067233)) (node (node (lf 1302559) (lf 7822131139562495524888) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779568176) (lf 122607358967856) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 129753110380604) (lf 15906709733) (lf 15906709733)) (lf 3244337))) (node (node (node (lf 2483101701) (lf 878288798419763216) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 8265060166213724373022) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 738678308946083848) (lf 15772262603) (lf 15772262603)) (node (lf 13503584176538450182222) (lf 1071947978161750054) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 13758734475) (lf 139651063988278) (lf 13758734475) (lf 13758734475)) (node (lf 16040419471) (lf 8265069181109560524844) (lf 16040419471) (lf 16040419471)) (node (lf 64327135043605) (lf 114359947870222) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 1062963873617641528) (lf 7986798647) (lf 7986798647))) (node (node (lf 46730922074131) (lf 7527028265980833103888) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363464596172407341076) (lf 9371900862525073948744) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 6241820749) (lf 114360216453156) (lf 6241820749) (lf 6241820749)) (lf 3195139)) (node (node (lf 106113677910169) (lf 7527046284777389129752) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231053472) (lf 1004399484933111844) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16577798375) (lf 140753461575790) (lf 16577798375) (lf 16577798375)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 927848735823216664) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 900812289283113000) (lf 1400875) (lf 1400875)) (node (lf 15906480331) (lf 8560027915313891016712) (lf 15906480331) (lf 15906480331)) (node (lf 62129856946225) (lf 140748897353770) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9961593089371192508422) (lf 954873085252239432) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62126769446957) (lf 954873077803057206) (lf 62126769446957) (lf 62126769446957)) (node (lf 974871) (lf 1062927584633257998) (lf 974871) (lf 974871)) (node (lf 17248887001) (lf 1062977062656868412) (lf 17248887001) (lf 17248887001))) (node (node (lf 10268893319) (lf 954842291477331984) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 9372026969911710318676) (lf 4362543129) (lf 4362543129)) (node (lf 141302345441441) (lf 114360619106346) (lf 141302345441441) (lf 141302345441441)) (lf 3457297)) (node (node (lf 3020234789) (lf 8855301930079440338968) (lf 3020234789) (lf 3020234789)) (node (lf 125907840344261) (lf 1004399485335765034) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 792723698397610020) (lf 132506789404873) (lf 132506789404873)) (lf 3391829))) (node (node (node (lf 40133852209157) (lf 1080953531370700830) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926403964965) (lf 9371846801737359360040) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967695) (lf 936845488643506184) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347177) (lf 1062946276330930224) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892837519) (lf 1144030866671910996) (lf 13892837519) (lf 13892837519)) (node (lf 16174686377) (lf 1080987063388209206) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002143725928598) (lf 1153011674492731412) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17181868268) (lf 140753461969006) (lf 17181868268) (lf 17181868268))) (node (node (lf 88520954912905) (lf 9371864802941729341456) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 122605076447246) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 114361155977266) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 1035920284480454790) (lf 7379454321087469649950) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 140752455073840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 9002839860469435924516) (lf 7449960491) (lf 7449960491)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 7379562407478526738462) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 127558315802728) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057627309) (lf 1153052357497307172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7379454313395251101828) (lf 1144021519279570988) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468651) (lf 8265006130714777223212) (lf 16040468651) (lf 16040468651)) (node (lf 132506252353681) (lf 1044949471886901256) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 1098976173398392882) (lf 2007157) (lf 2007157))) (node (node (lf 14027202705) (lf 7084261372214724771856) (lf 14027202705) (lf 14027202705)) (node (lf 7852154917) (lf 9371900858127027437632) (lf 7852154917) (lf 7852154917)) (node (lf 761883) (lf 1062930883168141332) (lf 761883) (lf 761883)) (lf 17249067201)) (node (node (lf 10551960982613777367054) (lf 6346436649659320827928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 14966587452) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 114361961283646) (lf 16443613413) (lf 16443613413)) (lf 3506487))) (node (node (node (lf 4630814725) (lf 918841536031588368) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 8265096195010743402526) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634004080183119200394) (lf 87970057519112) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 792726996932493354) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758734481) (lf 918841539252813888) (lf 13758734481) (lf 13758734481)) (node (lf 16040583311) (lf 9371900847131911159852) (lf 16040583311) (lf 16040583311)) (node (lf 134704470204565) (lf 6272631653468280750094) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 140750239547452) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268876947) (lf 8855193839290336739344) (lf 10268876947) (lf 10268876947)) (node (lf 93694038668630720082395158) (lf 9371873843126332932172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778271) (lf 140748495519780) (lf 778271) (lf 778271)) (lf 3293443)) (node (node (lf 12953329809) (lf 8855211858086892765208) (lf 12953329809) (lf 12953329809)) (node (lf 1614019) (lf 116009483075620) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 747687702123823140) (lf 16577781927) (lf 16577781927)) (lf 3408201))) (node (node (node (lf 10134560903) (lf 878294296917508126) (lf 10134560903) (lf 10134560903)) (node (lf 1342130965958639626) (lf 1008898681950617640) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15906480325) (lf 6494001586253917896712) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662138928) (lf 140751448391722) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 87420906365067) (lf 1144024264971190339) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695639569) (lf 927853678659469366) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777863) (lf 747685509006147604) (lf 1777863) (lf 1777863)) (node (lf 1153056760913527000) (lf 1099008059235991612) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 13745439023113) (lf 7379562399781945344016) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 1004393985495842824) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564909216) (lf 801737501433020464) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3408153)) (node (node (lf 1026915284316102818) (lf 8265042148516679974936) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7822338331541218279556) (lf 950357389721616432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608430249) (lf 8707655926492527198244) (lf 128108608430249) (lf 128108608430249)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 878296496611885096) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477755949) (lf 8855392010868080934952) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092566125265038) (lf 801715504489578504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347121) (lf 1153025970023153712) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 149534722342920) (lf 1144046257687216240) (lf 149534722342920) (lf 149534722342920)) (node (lf 106114751733905) (lf 7600959383852160712768) (lf 106114751733905) (lf 106114751733905)) (node (lf 5973385241) (lf 8707628896098669903892) (lf 5973385241) (lf 5973385241)) (lf 14093884496544365527102)) (node (node (lf 101715631349897) (lf 8855391997673941401616) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114341567) (lf 950349691261059092) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 101165807665208) (lf 1925283) (lf 1925283)) (lf 3309863)) (node (node (lf 22542605918217) (lf 7084324430306089467934) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460469257547055112) (lf 116010825252920) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726059) (lf 1044925280483246116) (lf 15906726059) (lf 15906726059)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 101716168335525) (lf 8855301933377975222302) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 17181696208) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855504637150434525356) (lf 936845490656772134) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2885804043) (lf 112161125400630) (lf 2885804043) (lf 2885804043)) (node (lf 12819243151) (lf 8265042159511796252716) (lf 12819243151) (lf 12819243151)) (node (lf 8855446076609906933904) (lf 140751448113160) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662549) (lf 114361557811256) (lf 16443662549) (lf 16443662549))) (node (node (lf 7674638256168252850312) (lf 7822131135164449013776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7852236857) (lf 7822338331533634011208) (lf 7852236857) (lf 7852236857)) (node (lf 1007691) (lf 140751448211476) (lf 1007691) (lf 1007691)) (lf 2105537)) (node (node (lf 999887088878010510) (lf 7527028270378879615000) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 106115691323553) (lf 127558315409512) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547813) (lf 127557308776552) (lf 16443547813) (lf 16443547813)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 1008913528579162128) (lf 13221568645) (lf 13221568645)) (node (lf 128105521225897) (lf 9372026940224896368670) (lf 128105521225897) (lf 128105521225897)) (node (lf 1495254455082893380) (lf 6125057697579801018376) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 17114718443) (lf 828755793951522858) (lf 17114718443) (lf 17114718443))) (node (node (lf 1679533) (lf 1008913531800387648) (lf 1679533) (lf 1679533)) (node (lf 1071961176731369614) (lf 900825483422728246) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9002984002601856041108) (lf 8707601871202370748430) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001705) (lf 1071964470836232252) (lf 17249001705) (lf 17249001705))) (node (node (lf 14295408773) (lf 7822194185559232315408) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 8855446073854818779212) (lf 1515577) (lf 1515577)) (node (lf 1826975) (lf 114360350670886) (lf 1826975) (lf 1826975)) (lf 3211529)) (node (node (lf 303139) (lf 918817891968008216) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1044957720103157796) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129453998121) (lf 6494019616045590200356) (lf 62129453998121) (lf 62129453998121)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 107212987351070) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 7527136365566029725736) (lf 11611234443) (lf 11611234443)) (node (lf 12322848423038629232654) (lf 8560036922513145774088) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507192107217) (lf 801737494722134064) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671497359) (lf 1008918477656555596) (lf 10671497359) (lf 10671497359)) (node (lf 11216124835161333661712) (lf 1144026463994478646) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 2023635) (lf 87970862825492) (lf 2023635) (lf 2023635)) (node (lf 1153056760108089528) (lf 1044949475510779966) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10330573028832560988180) (lf 8855301925681393827856) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12752142506) (lf 116007604027400) (lf 12752142506) (lf 12752142506)) (node (lf 106994141370981130044981282) (lf 882802294725836848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 1368103) (lf 8855392002071987912728) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 116012436815920) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 801730897652367396) (lf 128108474212521) (lf 128108474212521)) (lf 3473761))) (node (node (node (lf 84122371432583) (lf 864785690951942188) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879686315) (lf 864785690750533676) (lf 11879686315) (lf 11879686315)) (node (lf 132505178595533) (lf 936849886690082824) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 1044949474571255856) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731956873) (lf 684626311821590544) (lf 9731956873) (lf 9731956873)) (node (lf 1466419) (lf 9371846814931498893376) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 8707655917696434176020) (lf 15101272277) (lf 15101272277)) (lf 140204310388927)) (node (node (lf 7969714099905612644488) (lf 9372026932528314974224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2089151) (lf 116008409333780) (lf 2089151) (lf 2089151)) (node (lf 7852597349) (lf 1062950677867495480) (lf 7852597349) (lf 7852597349)) (lf 3195179)) (node (node (lf 57727649128487) (lf 7822194193255813709854) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 14161674300) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712141) (lf 140748494700580) (lf 62129722712141) (lf 62129722712141)) (lf 3309933)))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 97318121824393) (lf 8265042151815214858270) (lf 97318121824393) (lf 97318121824393)) (node (lf 7181279307) (lf 936826796945555464) (lf 7181279307) (lf 7181279307)) (node (lf 69826438324303) (lf 882796790993616934) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13624500363) (lf 131948911968291) (lf 13624500363) (lf 13624500363)) (node (lf 11476983951) (lf 7822338316140471222316) (lf 11476983951) (lf 11476983951)) (node (lf 1728707) (lf 801728704132038670) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 1098979471933276216) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 6346436645261274316816) (lf 12013707411) (lf 12013707411)) (node (lf 4093943829) (lf 8265069196502723313736) (lf 4093943829) (lf 4093943829)) (node (lf 1728715) (lf 801730904363253796) (lf 1728715) (lf 1728715)) (lf 17248952513)) (node (node (lf 10805829785) (lf 9371702677753190219800) (lf 10805829785) (lf 10805829785)) (node (lf 141300197695649) (lf 17181696160) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274535) (lf 17181573280) (lf 7047274535) (lf 7047274535)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 774708756306296856) (lf 11074183301) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 8264916056523206393896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323595) (lf 6789140484234552836104) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114718415) (lf 114360618287146) (lf 17114718415) (lf 17114718415))) (node (node (lf 17043571204103) (lf 1144019869408149568) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416605737) (lf 1008911876090232886) (lf 35737416605737) (lf 35737416605737)) (node (lf 729111) (lf 1153018271159943182) (lf 729111) (lf 729111)) (node (lf 17248985305) (lf 129756331606076) (lf 17248985305) (lf 17248985305))) (node (node (lf 3691192343) (lf 864770297587744784) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558569) (lf 8855446074954330406990) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457348696) (lf 140748629737510) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244303)) (node (node (lf 1368227) (lf 1143997876691976216) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 140751649669156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 8560054952304818077732) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440975))) (node (node (node (lf 7305658333200028598407) (lf 927848736225869854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 9371810772940340330536) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858300615) (lf 8707628889501600137224) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192074417) (lf 855780690384879664) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13892706443) (lf 1008919579315667022) (lf 13892706443) (lf 13892706443)) (node (lf 11879686289) (lf 1144027563506122806) (lf 11879686289) (lf 11879686289)) (node (lf 1826967) (lf 6789140490831622602772) (lf 1826967) (lf 1826967)) (node (lf 17181868268) (lf 1062977069367787624) (lf 17181868268) (lf 17181868268))) (node (node (lf 101715094462613) (lf 7822320286348798918672) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 1004384090293698574) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 1098975076840013872) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 10847144912192639614982) (lf 9372026936926361485336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512007) (lf 1062965522348212272) (lf 13490512007) (lf 13490512007)) (node (lf 15638012073) (lf 828752495416639524) (lf 15638012073) (lf 15638012073)) (lf 3162467))) (node (node (node (lf 84122371432581) (lf 927848737165393964) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906218155) (lf 954857684640120876) (lf 15906218155) (lf 15906218155)) (node (lf 132506252353743) (lf 1044909887320457224) (lf 132506252353743) (lf 132506252353743)) (node (lf 8892402629997261095088) (lf 140751448440880) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88520417992841) (lf 7600743184681767469072) (lf 88520417992841) (lf 88520417992841)) (node (lf 4094107699) (lf 8855355995265201438784) (lf 4094107699) (lf 4094107699)) (node (lf 15101272265) (lf 9002812830075578630164) (lf 15101272265) (lf 15101272265)) (lf 9445881518900173848766)) (node (node (lf 2080595987) (lf 7084261376612771282968) (lf 2080595987) (lf 2080595987)) (node (lf 35738356260921) (lf 140752454844436) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 104464342564924) (lf 7315693637) (lf 7315693637)) (lf 3457325)) (node (node (lf 31339370061861) (lf 864777994169139230) (lf 31339370061861) (lf 31339370061861)) (node (lf 119311039013061) (lf 129757338239036) (lf 119311039013061) (lf 119311039013061)) (node (lf 110016382146554406048989228) (lf 1071971071530221604) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p28184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b40ab874d0e9e206440a87550f8e062c28784ac9f473e8c0d5898f0d3628f43908a3f1f971a3c7d04fc98a0a176436b4fa38d3628f47d68721147e13ac7dd89e109361a3c7e38337069e263c09e8fa28e4314c428087209f8f1c5c7e2c36b07493f0e40c88169f7f182c3714fbb9f7e3eec0d28a3e9f773efc34d8a3d0d1e3eea7e0c52d0d4a0d943764fbb8a463eec0cf898e9f7f14dc34d8a3d0d1e3eb47c98a3f1f3a3ef609281849f7704b47ce4fb98fa23be27dbc13503093ed629686a506d21bb2390c1b30e413ece3768fb1902e20643ca838a9f5f04cc09780229f5b148c7d44fab8a62153a7d4ca3f1f4f14c47c94fa587b6105a7d1c12d1f313e862778f9b8936148c0968f9a8e431c842a74f9f87e61ebe3e388150f5d3e7624d84eb1f3712b42e18ef89f3312b40ab8f978f8e20543a74f958316131c376470f86ee1bea1b7c6ab0a6a1c3c1b786fa9f2714047c54f91828a05e27c7c6930d3215ca7c6c7db0eb53e2e38a854e9f130e2c7c3c7551f0b20643ca4f83828a0662216c42d0a41072601781c89f0313e42594f7d878a12ca3b4c0730b631da440887348b5f16c42d784e680bb06fc2d8805c9ef3161c30b4c7798ee0014622831318f93dde2f38f749e6b134479a4f75812e09327aec5050bbe1b5279cc0051eba3ce27b9cf5f0ebd3d3e0e1868905f91ea63e787a89e9b15f43af4f4b8386157417e4f49888e14827a3c21d03cd3cb622285209e1b0f7c0114c95875a129c1e04c898386005417e4c718bce3bb262ac0051e71017602e81e68db3010479646d18da2134436c47ed901a1fb2612c7790e5a3d0a391c723000d1c9e3938006983f19242dd43d5875e113c1ea47f9888614823a9c1590e671ccc3a941d3837a16340e947f38b261f8e0de81d28eef01642734775875e0f523b6c05d09cd1cc62cb81d5837a073a002c1d500091c9639887f88afb20443b441d58376317412881b918aa075410b8c77037a3d3c612803f1e9107560dd81d518b907360de81cc83ab094413e4005837a00140ea81cd84ba07320eac005037a07542c981d3007e31f47bc8c2483ab00140de81d5000a076c64a827d04a23174648857d1e96319c2c68c8f0c963c343f987250eea3dca394c1bd008616640e9427d837a073601d81cc83b706f42cb81d58076074a002c7e318e200147be8c76800b1f8c63881d5000a09f40ed42f98ed21c943f985fc83b73d2c6338231191e32443258575042e31542cf81e905f2076c196cf470ed10be67a58c670462323c648864b0aea085c62a859f03d20cb46448f450e4a1da415181dd0096307a002c1d51e9a08c4647821718aa167c3f18c7103d231747ba8f7305f21ddc394876b03ba00143b68c910aea1f9a3b6c7e318e231f41858f7683ab1f8c63881d5007e30941848c7c83ab1f8c63881bd03aa165c64a830b18f91cb6396876c8fcf092c2f2877d0aae1cc43f34f4d84ba3d2c63381bd007607542c98f4d19213df617f8c7c9e9b09bc63e424b8bca092a3f1cf4d184a06f401f87e303aa157477547e39e9a30940f481bd04a231747be8c77042e08c462a8c8f1ee6167c77587770ef21a1c34487290e5a32543b587e30aee07747a18005183e155c2f38c93055e0d6a7becf7d18fa0c5c7bb4f7f8bda14827bec25118ba3dcc3ba87250f0631f4648825d03d23d2c6338317070a3254169864b191e1af464b4f7384ba3dca7bacc5d04ba07a47ba4f5185a61da440887829e9b3d3462e827b1e9f3d447b44f4d9e9a3d3c7bdc1bd0b2e1a240ea800d05f93d367a58c6704ba3d3463b8231191e3dec64885e50aea192c12587750e4a1fcc7864f7b98fa3de61918f77992a1b7464b4f75842e08c462a8c8f0b3e076c3b587290eee3dce12585e5050a32427b8c76b1edf204c3bb4f6d8b2e3da60de8f689ed706f40ea4f69807607527b3c3af008616641e84f65875e010c2cc83d29ec706e40ed4f61837a16340e74f5f90221dd27aec18318613d2e14081bd1e953d260ea85971e913d6e00a83df0272141c20b4f5989f212d23d3c80d0f4d3d5e1148f55837a07327a9c1bd008616640e847f58fea1d8e40687629e973d2c6128f4d18ee08a40e78f518b2e3d3e64a832318f93d3618a8c7c9e9700fc0e681d50452165c63b8f49992a0c5c63e4f478e4a3d163f485ba9e8706ec02581dc9e831d0c79fc8190ea93cf62c886de9e7713243ab880f0f953ce66228c7d063e309279bc0490b3e077279ac5310a8e1be2069c0d3032d3cce0fb81eb188d3cc629885011e5f1c742a74f198a6211d4212846a883314cc78c44138832133c2094f2d875e12bc2ca83d49e5706f42cc81d49e5317c42904f2788521482792c50702f53c8e283817c8b871f4c2e0c8150f8d154e2e185530b813c8620e84349e3f10ac23844c1898e13043764f1d8a660f6c212847308d53c6e128835a9e330f6c2374f178a62120c2a54f15884a1142789c75510321d32788c50902f93c3e376875b0fb6207a786c5e50bf93c2e2cd85e70c493c260a4819c9e0f158c2ac80ad0156185a782c6030c2215ca781c6050c2615ca780c4e109a23bfe04484149dfb067c0cc4efb86c63bda77cc52909d6148c29f4ef78282062a77ac52909e6150a779c5251de314a429dc4f30a753bbe04e85209ddb06ec1254eeb823e0bf2774c1b70391) (ReplayFast.packedGroup 6 0x4dc2c5903507a11d4e3a987dca0c704940969062a117141438985d90d9d3eee279868f0d362a3424d85231f75033e0678022a113035c1ba85370342066a843c031011542160568a88a067127434f9032a107061409b813121030284011507f8a660f6c273507d863a0c946ef40cf8a6e033a1fec3fd09cd41ee09f8a76a0f31c2c54947b98fb61ee2804c531201141de2c685e08e1f14d4387453f8a5214fa83ac52f027a062a7c2cf85071d3e2e2988f8aa0e71e541c65071901e1ec2837cfdb02a541b61a98ea0a0d715cc7c786a90d9d419e3039066a0d313d40ac50678c0215ca797c5311e5d205e40c852d102e1bb270bcbd71c2e419602e84e69bd337a425f84bd1e1d418e25a8a8c8957126c25543c989623fc41e48616a0c301b46364f878a5e3e1a82fc5eb0d5d41761ec83f0a0b703045455059824a415e27d84b4a0ab0cfc166838ea0a71b5c2d484e6a0a31c0c35586d2a09f01840428935059e03ca77bc52f208a3bdc549904d86c240c2825cf1d15151cbe00387cf0e5d401e2979006a09304f40ab504783d6354281bc377206d411629783691ded1d2e3d0874a82b705e4048815b18d9410e40c87bca0830b34165893a82b701a403689a482a7056c25f8152a07f1c647f450378a6a40da81ed0170f2940ee77e8798896b127425a4ff1893a3fc27bec49d1ef940e63ee879f072140de38286330df920164038804a06b182c36f5033879212c2818c5350e061aac37d44b58d3612d23c5c78b103240be3ca838ea05b181c3008a3ca0571c4c7df4f898a5e3e22814c2f51cd93c3e2968f0e9f6714b47d950278d1e1b82812c4250a41408e05d80eea0433d2405c501f827a3e62787cf0f0315407629a87090df53e1e0c58f87071d01fe03f807700453d6624e8f58a037126c1db84a8a03300c405c501790321e2a80ac6370d5d1ac640c87c909911abe35786b10ae5404e2f5858f0c2d404617b8332a01f3f441c7500b8a363ed2800c49d026a13f425a4fe98a62122c27f854a9fc30c1c690479f8f421e7a521c81d0f83201c3e04a4180d60562247c48f0aa128fe29b8379033105e60bc8a3f0e2a40020bcd0010e2e05e251dc06b147304b40aa49e1876e10ca4c7c4a10a41247e2d585e0839f12747f44179947205e451d8fe114860d940e789e10342067c48f8a41131d35c60358c3090df3bbc011417982f2278451d8fe114860d9c805486d80ee1d6e0508fae82f328ec3ad8fe1148628e41b28179131e0d041ba8d7082f314dc3ad886d10de14240a2817902fa065c0978133009a036c011500d890211ba805c1cf147129061a08a40a013121c2a54fdd8c021b7a3ecc5370fb114f6278853c8fb30db40cc47558f2a1e7440c87db0eaa1f647ee818aa00f14ec09e87dd03161d763d0875ca00b35bc6c5831b1a451d6e3ad87172001400e1908ddc8f1b203c3c64feb82ae3f6e3ea8efd901e1d4251ec6ad0d5215ca3adca3d13c228ec8008a391fc2290c1b38fdb039f3f84521852d039e3bf47da8817103e20643ed87d10eb63fac2878ef68f2320643c84a3d947a28ec19b81a5034228fc48f8a4114713ffe30e864c94833f8452183651ffe0e3c1688a410e2640060e786e09f133e240c54ffb89921d3440c87c89f530ccc1ba8d9185ee0d6251eca3b1b2227847d48337147a263c7fd8a389ffb1e543ce88190fb61d543ec818b0a1e14fa7fdcfe114860d9c7fd8efd9fc2290c29681cf0a36143477b8f951fd528f67f08a4306ce0cdc51c86a502823ffc1c58fb7030a28f409285231df23e743e8830b10321e2c1994d919b223bf47edc715147d3ec61b28fb11f813e167c288169dfb0d4c51d8d910a6e0cdc0a28efd14720d847fe891f1fb63ffe7f08a43039e1e543ce88190fb6205c3ec8fc10a1a3faa7fec537028a035c0cb4d9194763f8452183751b213fee2798fe1148604fc7e0881710321d347de81569ff314dc0a283751df936466c8836514713fde29b83751f053e567ca87549feb14d41bc87009fe7127425a4ff1878a12c27f5c5291df214fc51e84e909e612747f54d559ae20e146aa4fef893a12c27f6c7db0fb13e4e0d88f929f5b1aac29a8fac9fd7263c7f4c13509693f9e0d8854e9fcb17ac3298f789e273c4c0ab4fe3834206627c9c5351f25024e1ef84e68123024400480929fc3073c7efc7030dc13f7625f853e9fb316d419b86d69faf18dc31d85729fab126c7ddc12d09593eb631986f88c5b1c2c35585350d261a6437c86298c5218b42b94fa38a1205e20e7c1cf14861aac29a886d10de1c0c37186f90bd618ec7c74de98a5a37a27cac8190fa11e4629687909bd314fc3e888190f231d5440b8f9481a7052c06940cf819e065a0e7c69b147a3f5c4c78fad0f223eec4f08fa314760d9c347886d0d32073c7e78a3f1f3a3be47ec81250fb23f540c287db063e06a43ce8de9123e3f6e1c7871305a229027eccfa314760ce451c4fcd868e3f327ebcfa314760d1c34d8a3d1f4628ec7dd89e106ce14b43478fcc9f3313bc24d8f988f230cdc51c869b147a1a3c2968fbb13c23e8c51d83671f9a263c7d686a502823f547e78a3f1f3a3be418487dd06661e843c84fd59f7627847d18a3b06ce1a6c51e8fcf147e3f4e77c838b1fa31f643ed879c9f9f14c40d68f929f5b148c7d681ad147d3f3624d84ef027a)) (q (ReplayFast.packedGroup 6 0xed443b50af814a008a856c13f067a0562855c15b00c228e420b83b507b63c84545509387ae0f6c8494f7d89f6060c7be50a987b2115a43bc7d30b8221dc4d150a78b761f2c3f55093a1262a2a799c13b1e660562852c5050d561b543478fd4a147109c29050a1903e3e340c7509f8a021c742a5509d8a021c542a5509b81b2045a2e1c5c309511f2604385050bbe1f2284cc61d0e4e2a4a34ec4ab0b821f4c29f40cf819e1a747d350418292008a067ca8f213a033a393c37b2061033e4d190411dea1f5477e84f30d3a033c030810321320552067d09b134613cc3938a8d1dea1f5477e8f33019d426e820810921361c9e39389a309e6056c291853f0fa6170425684ab0d1e0ed47c58a87210b0edc8424f8b8a0a177c7c584148e4f268c7c18a8d14ee04fc393509d824a21cc84dd05715191c9e0568726a13304ec09e819713dd41068208f331345425e2ca83d0a12b41ec0aa50418d3a4104280854ca127107422b507d8a32115a83cc57b1dd1418e29f85c30959410654789a309e61a746b98f83151a415c7f880ce9f07268c2798523025a14fc7ed8f828f9b1cbc3e6500d8b160f42804cf9702a93ff60ac8ff19dfa3f9e3ea85429f9b3cfc3e885429f3b107422a4f8b89c21b527c1c9a3066e42527bacf9709553cde21f85209473177c209469d821a1a72393c9a31512149477887d51dfa3cda34ec9a303622a3c27981a113de04f40ad8727147213ec0568a890a4a3bc481a87d51dfa055409283191fe612cc002869d006e021c1e84f5ba0c6055251cc9a303622a3c27981a113de04f454685231de21f5477e8a388e4f268c0d88a8f09e606844f7813d0e4e150c3ea8efd13463cde27984fb1346418c0ab8f33867a29da393c9a309e62a342918ef10fa21f4c79f90430b821c9c54380ad15120edc43bc12d095521ce09689a28e4f01844d1813d01d6056c0f4887710e60fa428285df0f92105c2098a8b07ae0ed440984ab01860314012812700e61c9c39b4f2b87b6103a793c05309cd385e37586a514ed20565ec8e16902714ac83c43c9893a0f223f3c1bb0fcd20462948ffc8eab14a43aa480f80123d6a406c5231f3914be2978fcc900f14cc793480180763caa3fdc32320f91fc615f90408fcb14cc80641c98b0a07223f0c1b91ee91f6e0fa8f328f4307f479b424b8376092a0c6c52f031907660dc81d88a8714a42a141dd837207720efc1b903bd09360dd824c849306ec124424f8376093a1dfc3ad077d0f061d683c087870eb41e144578a56115a256c49b095912a624d84a88a8314a42a046ed8a5a1bb20c8c52f032106262978188831f14bc0c746ef8a5a1bba375c52d0dd51bce29686f288bb14ac22e445b8a56116a22ac52b08a9116629584588ee71e843b947498fb61d22003c80d000d1f2e40987ca8e4f204c39347a590261e923b0c8130ec11dfe403877e8e8f201c3a3472b901e1caa3dbc8150f6d1e2640a87888f271e4c40047cf8f261fc23d5c7930f551d063e787408e731f3c39c45579022155a391c8110e451f7e40887fa8aaf1f7c2ab47cd8fca155a3e5c7e10aad13263e684c88e571f2c26440078e56001a29ec5290a793e060a0818b8a5e062a7bbc6891e8f048417e4f1f89f23fc278bc19f1e111bc629686f09df714bc77d4f098a6e3e0a775c49d1f0135f60dd8f7681a714dc0694c458a663c7a1e6c3af07990f4e1d783d28d1b128434641238946048a0e8c1bd03a1079e0df81e68aa314c42a8454d8a6215322a5c5310a9512e624e84b88967127425944b7893a12da217c3b3085d0f3e1d783ce87a30ebc1e8446b8a6611aa1f3c3b107cd11b6299846c88d314cc234446f8a6611ba238c53308e11c0629a87008df314d437c46fd8a6a1bf2002c00518890bf60e182fc997f070c77541978a6e065a0ccc5370331066e29b819a8df714d437d46ff8a6a1bfa63dc4ff1e2d2d7629b8f088f7b021428481a90f7a20660d480a901421eb23dec509028e0f7c79186c9082d1eb60118faf028605da3a8c5090b6a08440fe8209041e104c20b8f5307be0f746f08dcb1e8e36c20adc15b0ea1123e29881b1091d153e0d2909702b1056e29889a302f214040ad871d20123cc47f38fe90a962a240d28935150e024423f89ef00d213d45ae8a8b027a0f6420e80c108ae1ef440c87ad0e861d341f880f3041a05620adca910a0214c44d181790f6224d417a8069059e1c542a7815b0a9631b40d2847913de2a2c0608cbf009a022c00580e88f6314040d88f8a8ea30d4c4d187b10ea112c627d84b08ea3268c0bc83490ea1067629b819c8ea32a3c4d18179126a01a42798ef50faa203c3a8907b02b11ec6547817921262a1c03787b115220d243898d7d020a31ea84bc13d13dd3f8e29b8fe28f6301bc27985290b6e150c3ea880f0f621d441f884c50692056284ad07b02ad424609e9090a1272a3c0bc9093151a0d2428284f31dea12d43ee8733019d424e2828a8f09e605e477c87d5101e1d4453b8343027e418c0ab5091825a055a847c3dd09cd033e43a8879024a04dc0988157027604f44f785370342034c06750798312146422b47c987b611f420b47c78fa620543e387d110321f2424d84a909921a3c35290790d9d423600a8138a06b13cc29dc52902b23f6c29d475389e61d4c77c44b1893a1a6c25a84b10d9e) (ReplayFast.packedGroup 6 0xf748458faf085a3e3a3dec5d9082e104c27086d9211518ee54687bd101e2a24067850702ee05144f787c7091a18ec49a480f819e21d443c84851cfe17644078fe69cff12143e3c50702ee138c2ec84168f7b033c546819f035227bc49a87c7151218ee27585230a7e1f4482187bd0fa61edc06785070c7611ec545841d1e4210e41da85f5082a19cc37147c7819e067c4f78a8d090a18ee29184eb0a5218ec29f47bd87b6416c849463b819e141c2ec8417082613841eb83b514ee05043e340e3951a3e7c54780cf01c601ec31d89ef028a065c43a8879019e061404c8fae8c7718ec06785070ea339fc53b40e3951e18ec3de80cf0a0e21d443c8a771cfe27bc0a281971e4605dc1a881331eaa1d4424a80dd01c63eba73fc52309d614fc3e88f3f1f8639fc40acef7152518ee3de80cf0c7627bc0a28197102a0134067887510f206147f3c0a51f5d205606787bd0c7627bc0a2819701762a4449a85071e4605dc1a88125026605e47aa82cf0ea211cc54590990a4613ac29f87d10fa61f5c82185c1100a116c255864f07ae431a3a8ca91126a033c791835102f20b3c17a850710ea3ce46e5875103de39dc35d88148c77148c275853f0fa21f7479f90430e9618ea3d6c1470f593e7e7cf8a8c90273f9c4094f9f951e1ef427585230a7e1f743a587d11f86410c79f80cf033e27bc283863b1cfe3c7e5498ef714ed268e2fa89a29def402c77b4e7f90ea21e438186ab1e3e18dc37c463b952224d4067904b20122a4c7cf9021151611cc31d8e7ea043187422d8459098a3eee28c81889cff24d454880cf0a0e3eec20b85df02f20bd41678e7ea01340c41b0818f1fcf050453b4fbb9e7224d454880cf0a0e1c0c5498f9f0822105c2ef86c902f20bd47a982cf1cb608146e54f9f87ae0f6c545861d08b53e0e1ed8494934716d42ef8651059e05e231dc089209e05e231bc63b0c6e3e3a3dec0ad019e06a453b8a910a0e148c275887510f214fc3e887d31f8617047c18125095a1a3c78f8a9313462a2c370847d0f793e0e06781a9010a141c43a887902ee051c40c4f1f8e061aac36f86cf0df2161c784c5eb0c2d268e067861d0d4a1bc41b083691e1227ba439c051047910f62708470819f033c21e89a309e63e9c54744b18f82207437840cf887a3e9c067415b876e149c7cf84aa819f2a3c0ad80cf126a268c82b869b024a12c4543806b1fce41c477e90228963268c78f8a8914ee149409f833d1fd614fa0adca8d1346033c49a815b0a0a2a1c03584d3151e148c29f87d51dfa10f44398155027a12c44f7415b951e033c49a89a30a4614fc3ea8efd02b62a1c03588732129056e54785230a7e1f4c2e080cf134610f40ad8fbb0bbe3e0c36a84d709ba06143728f7d9dde00e48104f5b807a0f423dfcefd0f7d385e071819690ef026405c454f87b203042a787be8e674024256454fa0e20fc2258c375033110f670b854f087a21d443c8733151a42d481684b08e6710f443b8f7d151e121c399852715111cce21e815b0bb6126c4d18e17150e13d42a78877019e24d42a2847f034a1ccc54589ef0d4214ac1ec80c1027a42da70bc43d10ee122c5478e170a9f1c4c21ec43d034a153a399c9a320f6432a2a7c877087a15242a790a51519153e4f78f5b151221dc21e85490a62149c8678a87076e153c26b8f8a8a9f268c067893500d613bc4f7813d10ee15142a490cb0b6a0fcc3d787b30d1e1ccc36983370a9d433e7ad8a890a4e268c09e8877087a15142a48a91019e24d40ad84790bbe2a2c865841d01821aac53b8a9306d218748674f5b887a069443b843d09062a1c23a8a8b07b2268c27a80cf126a01ac2a289ef027a03043df8efd1eb5434e026808ca1a31bec37c83610c32433e0c78459219b1f043ac409380aa024a865c9a30dae1b3c19b868f216704b47cc50b181ce42ca21ec0cf10ee10f424b8499084a06d407385370a4213648594f8b8dc61b84290858f0bda185a70bc15b0bbe1b8434d90b0887b2a3c282843d00c2268c27985430faa3bf470b443d819e21dc21e849507b62a3c4d184f30a861f4c2e081b502b6177c7dd84150dca164430b85ed0bde17ac1ad819508e110f65478877134613cc2a187d30b82033c0da853702b63eec78f843d1f062a3221ec5df1f161b5421e84d70a41432627086d6a18f0ed42da8414a18b146421a4f979f2e054a375c5170dd5430e28d86eca18309641ad50bf9dde02e285ecf3f1f8642ee805904490ef427443b504b8176030482550b98c7e11b23d7c3f30f5e12a285bc72b0f7f1d5c3df8812a1430da48508fb4a16b1c4c34d86e69efb056c38985db1ef9408e27d90570d3604947f78155076a13141f74f33806202e4009808c90ef21dc546818320ad21de067893510ee268c543806b151e148c29e87dd0e96408c3ea8efd09e63ccc06781b521670dd40ce4877951e056c2ef88770e2642ac858cf7d151942ae38990a58d361b827bec9a309e6148c7c1853f0da21f4c2e08fba90ef14140ad85df13462a3c2798a9110ee2a24292853f0fa61f543db8efd2156385e8568a7690ef2a3c067850502b6177c0da89a309e63df454685231f0614fc3e887d3208617048528a931c2e02ec43b80e7076a2a2c207909907ae116a70bc7d11f86410c282815b0bbe3c7454590991c2e145c22a83d7081e))) (q (q (ReplayFast.packedGroup 6 0x407a828d05102ad43ce3068286a1e304f47899074a1df01043ba50ed8a1a14fa875c527095916a620383f909cd169e2d485a709cd439e873846aa1d3148c25650e7855e11a286ac7b70871400e0dd825f03913a4e132826b1c6938467088e9320063a42749c30b061e37da708ce111d263b525f6cbed21a9433e305860d0171421635290850a7d2fb65f6830b219d43962c982851ed5438e7f58ef2a1c304fc0ab50d59b1643546b550df823e04e286ec0390271436e1db84aaa1b31a2465f50d7812e092286ac3071a59433e1908d1e97db2fb46b2455188fe15425f6c30f1a452ef65d58c0317620c3c5f54bab977a2fb41908baa977b0c2c1838bbca197143c2868f0e9d270c1c74950c784a20d7285bc4ff1f5542be7b78784a15b0d8c0a08811071542661e581371dd5425623784cf0a95424e39285fea10b205c3e8507b80d2054a82fc60b08a1416e0738f1ca0a33bf43ea8ef89f3714142ec840e81e701a40794f1f81ce11c21b9c08103660dca316c47f0c6a1a0a314c12d067a3e621b9c373010206bc0d18f1f0c523e6c316504f83ae090a316c9ad15563c7c316504b825a407619e81569f37068c7cd89ab12f6268482289b09f3706bc80e8f9b1559411677c9021a17a1f4280ec1af034618b27cfc051210d18b638b86e10d1e3e6c31689fa9f371c5c370869320561c2478ac36b06b11c2617e801b001a02e2316cab520122a0a314cf150e121b8c2c7868f1e3e1aac34986f91f3e18b47cd883f108218a44d7462d910e2ac4442862c9f3f220c440862d15593e561758a9386d60e8a51dcf951df10dce04081b301023c7c1b989ad15562a0438b81a313f20dbc8108ab286e70dcc0408f1f147620fc42089ab1342148c0d1853f12f61f4479f8fc306d6407485d89b09477068c1b78a931dea1f5477e8a3b209627c403590ac9477068c5498ef50fa23cfc7e18f9f0faa3bf409e8a3b14f242ec54d45d78b6a193a1b9cf1f01020dcc2eb89ad15562acc54081a313f21c5c810c6e10d1e402609e812d067a055c7cc874d0a1e3cfc8224e6f8f1e1e347c689a3903642ea2ebc08106e639bc78f80810bae26c44d58ef9034625ec3e88fc31e7e41422ebc9a30101173e2e785d70ae5268e0d18ef50fa21f4c79f8fc30b823e7c29189a31fa93e7e5578a7f217627da4d1ca931dea1f5c402868f0e2e1b444d186e695272a4c7cf8fb886e73c7c8048887110a0dca804d009107e21041b95009a0123e6c441888106e70dcc80ecf150e121b8c2c7901d20be1bf2804c68f1e2b1c243704e6f9e3e0e4c1cd839f209e408478a8ab3034627e454083691cde0b3c8045021a0421a3c82d89ab155e068c77a89f70fa23cfc7e190bb14fd416e77c87d11e7e3f0c7cd89b1034625ec828d0bb134140861cf86e0a0130d340bc4f9f9f863cfc7cf900921764082827c39320613eee0608fbb08b1412e0d189eca05b096c1ad5021835e24f2804c1af12653e7e0d781a312153c7e78f89ab09e62aaa78fc4ef09d626b278ac1af12713bde3d58766952706bc49b4a918bb61b421f3c59107a1033e1f384e68103033c7d38080819f02040d680ce8f8f1f1c0c44a8f9fda14fa546c0c1194d2a2e09a9056950f138420b4081819e020409a8a8695130f6c2344a87a0ae020253bc517087127be7f68540926b01e40a38e7e90f300f41e74875807a16541e9481587b23e72071c5090bb60d4436b408181022a3c40a80e28d3b148c27583b70d3920560928a8d0a4613ac23b868f20c51f962ed83510da111de38986e087e30674070c0db01c2008a071c1850102038c5438a8f151a148c2758ef90fa21f4c3ea8f3f1f86170483887e5126a033c284871310ea20541da83b71512182c23b8a8b07b20fc4030806d02f2176c1a88e7f09ca1b5a23bc4771e29205638983f3102a01b42ed817890eb1c4c067887510f216d453b8815076e2a24305819f13de3bdc549862d0dbd20560678a770a1212a434786cf033e1aac40a89ee8fcb06a406747518c6a1f92040c081151e038c5438a8d030a402449a80cf0ea2033c2758a910a4614f43e985c1024a12b434787d7100a1f743a587d520e21f447e18f3f0a123e7c0bc835120a23c7a804c125151a13ac291853d0fa6170484284aa9e471c0c409c6ab0df11d467fc89ee81df133c271817a8103060c06781a9126a067c4f78a8f01c62a1c5488a8d09d6148c29f87d30b821d44030816f1e4605e404080ef079e2a2424c83b7095612a418e8ea281df2a3c54680e3150e018427585230a7e1f743a587d11f86410c79f88131516109480480ef017611c431f8f1ea01717542b950098a663f9e26a852090270f6406088129e4713ac291853f0fae20143ee874b0faa41c47914751951e2a347f380cf0a121d427f3c0cf1fce39fc067887510f2051c0a180b3215d3f9e49a8a8f01c62a1c5488a8d09d6148c29f87d7100a1f743a587d520e205e47cfc06d1e4716dc16783f307e203cc32783b707ae0f6405d861915122a2c21284709cff14241a8817a885b16643ba40e381c62a3c2168f23019e06140b58e7e9e47033c0b78e7f90ea21e42ec87130da23f2434986990d5a15cc30086e2901f13940be463b8f821f5a216ca8d0c76033c09285070a4613ac43a88790bb210b420a83b50d391f1e2628456885b138426a84db07be) (ReplayFast.packedGroup 6 0x14c438391e0a3cb1fc41628178a3c7433422b503d859a0b1c0bc4fb5871e40f41994fb386be0b141c84f8986ce3e2428d8fb29e2704fc0ab8f130e9a146c7e18fb4a3c30ddc7c584d70df5477e8ed8d8694ef143453b51dd826204dc01151db9da2152475f51d993fa2aa4060893ca3af1c1c37d50dda1ba0612719cdcf21f238ca65dc3771e3532de6638cb704ca32ea8eac3b1093e139a87fc01b094643fa739c5fb0c99073e88a84fd212e073a3d6c4d30f5937267308dc904e239ca8e9c1e503cd47460a3805ea39f398473584a719e147361ef805ea397105c20891c98b161dd28e3c04d0062023a8e2c0df1889215e42a88570045096612c82510171470e88a81cf0d3e3d6a8e0c185007246fe78d835b230f096405c50db8a4e436a8b5c14b023a008a8acc1a922b1056e276815aa14305048504b758bde2dd20f2c1bf03c9044e089918698c3081c6304331840245aa18ec31d066143e612f90f89aab14d46aa43d38b2a0f4a0e4c1b70391069e0a281a6a37b13dc2594503835a140a819c4f92065034e0d080d2a277187489d86eea26311bc23683e322611f660cf8184834f069c3ec51bb87b211527c8c19f1f2146e629b85209aab127c1d885090d56139a1c0cd5506fe0e046a8510583424412770c1af0e2e0ba41d44eab9d563b8418b83211bc93b8674d8ecf063637c2755ceab1c160c4c7674e1989f63fba6d9c4f71fdd21fe43f888f0c3a222a62bc533235d313e76f8e770c8e3b823edcc4f1c321f6c6d9820118ad46de1d783b10a0e10528dac6b509cd46ce376818b898e062a81ac0692069417e1d783b320bd445627e9114a36314d48d7c3b3093e14828d6c3af0762021428384109c33313c6348dcd03de38627cdc3af07623e6a8d4c22d1ec1469e27d84b2947728ec0c54b7584f2185a5b8cb7116f20c4c5ba519f91b623441db88e69e571c2c40944af88f63caa1e9c4af07a5402e2e6900a9f9b3f340c750078a1a146c8034bc78a3237a25d3c1ab06e52e8e5d38bc7179209ac5d14bc784c246a25d3cbd5174e09945e34be18012004c05c4bbba34e2eec135827117c12eee5d3826f17750f5601e859107a92f9e5e08c0b04d62f9a8a8d1ad1769300e317862b0ae52fd65bc8c03094e2fd260ccbcd04ca2fe25e2c5330a6245425dbc06101e92e862998531182e454460c4b9b971e2e6c1388b8296b7070c0e0835c8f432e1c5c7826b170506e60dc87a0969f467c1ac4b4d969e2e845db81fd16992d3e5e28b4f03e22d6a5e2c1ef04122f125eec05101152f465e88bdca35b2f641358bf8a35720441c751a984be2ec28d3cbff17aa09b45d851a189ba13348d051a5a0723be28d1c2a306b907462c681d0a3431b7436a41d1846600d40e85193844e464a8cfc28b06b9467639c8764a31b158c30b5187847219dc17a425384aa094c0f2918703cd2f465e88b5b04022eda5e8c20323192d562d681e696a72d545e88ba7040a2d4a5e8c20b03fe2d325aacbd1175a08045aa519b8816023a0f2c56703ca008a5eecba716a608245ee519980a2013415a519781822d8a8cac75f1ebe35f28c9c5ab232301440f3518f8bca09328c6c20f16990b5e85782d6a3171924169423d83c608f28c4c4f115e1461e00c8572a30b01248bb4f6386563d8a8c1c097049946062f3824ca2ff19248bec59b0b7945ee0259176a2f3012c0ee46538b4a14cc29a85eb0ca619028bbc5a103b945d604c80e8a2e7012c2cf81dca2e307748b7c5bd22db1f3c3b84f739ee60932281c5031f550cc618a83191be90cbe19884c7065d3186101820918c145ae12f9169804e3ba28b3c4031ecd45962f382d5215e09328b1c0730f561cea67cd16319f20c7c6ea516386120c1c66f4ea99a2e380c18c8ea8a2c313ec34d8feea2bf161c2c786cea2bb13c42a1515b903a207c3e08fed08aa12ec29f5159826a13f42598ff30b2a02a405680a107a202143d68176a2af175436a4405806e162c20283d09d4b3a9c72d864b1d49445609a84b29c3b38746f18db303f2311a70ece1d03da081462b4e1d98f207bc70e42f385e644526d5c5910b2a1b9a627cc4f040607dc1078c36989f36ac10481f1189d36ae6d58c3aa2ab18443715153986634e40f78d28a2a3113424a4017802e0064357514f8e961f728a6c4750a953cf634f8f3d1fdd36ae0fe8daaa297164c0ea514989ee3eaa8a3c4590a1614fa8a2c5250a7d450e14f823ea28300fc02184b2a27f408429f50d5a1aa1f4a89ec5c90c5e1a0a89dc51708a944e678186e2a26f094414351358bba105a899c1e30b6544c62158022a25f17b4217512d89f2105a895c123004544a601c803d096543962c3823e81a3034406a8022a02b00ec87246fd8df6405437e5127900208fa892c7cf0ecd448e26984e3082944862bd8ee91e9a077287ec08721f9447e38d8fbea0c7148c83150818152420288ec6a50665446e77b83bea23305243ec51178346061288ac1af074d444e0d78184a2231854371510f8b7a01cc886c7390fdd119e2338494a217107422c51098c1a1b8a883c61d0de141060a59040a20b035c0cd510386d60e9a7ccc68f1f3144062b58616a1ff10bc290478f9f1a1e3a789c1411e263e0287ec5dd091a104a87dc25f04da09ac72150f984ca099c733508d8012423287bc03f21eb165c7b5501f8a46)) (q (ReplayFast.packedGroup 6 0xb4427592f695bf0d8c1b38adea4c31f743a587d120fa0d8c1b38aeb05a2498290dc0c125e2150c287850b09760634866921aa60b2df40d58b09234714cc8128fe721434b548d1835896132a2c8158b08831312fc0c44b0996123be45878b0321422af2584c7d10fba1d2c9829307161242f455d5307a0fa0d8478d808105924982982cb15217a2b02981c50f0a810626060818908b14c0635592ff8c7e1c0297ec2d125f70ce41c752f7871a4bdc1c752dda5de4b7297cc4eb25ef0c5418b9062a3cb47943ee52f5a17a4b72979c35f07191e461b38790898306340c7851b09814bc62a0907d0fa14bbe58790bd15794bb627884eb16394bae19c8f88a48314142ec86cf0da249041a952e986ee40c2973c33921594b9627d84e68e030ddc38052e39df21f440c5cf3f1f861bbc378851b03154b861b387950f3a20447e18fed21da130296fc6ad0dad42861b480c1214241f428692dd8fa2150296dc021002204e27f5cfeb1de92df60c18b7ca5b324ac0358a62a5af1c5c85252298b961b5a7edcfdb02a92f0687b92290dc92dfe0968fea96fb02b429c8187036a02dc0598b7d16fe1c5c3718bc1063e302c6038f4897832f045df8f4896ff3d5487a8f6b069a175438b86d096fb1c5c5bf8b7d1e921b8a96ac4a309420bf28ffd1ff1d8949fe35283670c3a1bc440f8fed1f1a49fc2a052d3867e0e3a89dc6f1098644ea967c68f10193c763a68efd1e7e1f549674a899e3a0a6c5445203884a480a968cfed1f1a4b3e778850f20e93c3e279813d06d21a9489f90070a1e3c3a966c6a51e1d4b2e27d8ff2a593176420945d18ba21b4283ed0431e7e03040c7818d098a41f2963c13d031d3f4604492c68f9b3f442a140c3818618843e6526d807649b2963c507224605ea962c2c501e148d691a87d097972fdc1328bca974317d4223844d1742305429052c3884a11b230ac6150dc93bfe2838efea583148c2544fe7884a3f9c23852558c061b7492a51d183c2474295fc2c5059605e2812c53320493ff60358ffca4031134223846881bf037c90052bd8882148295dc4e100bd458e8b183bea5731e943f552b781823eee7dd84c508b52a2621284731511263e4c78572a28f143c29f478f8f1e063a3e3c0c10f8d407e3ac8f3f0f821f448a34e2b825a407a3a8c3db0ea1323e6478dfb03de38aa437c4d9028e21ba95ac1d70c320ad27cec3e109cd12c630e84b11f39203e268880ea183430401152b38b221dd2958c2671a8934fe69781eb1a7d0f4e02083d2a3d7047c8f552af8f3a3fb48ae52ad9ac20e146c650f1a1e2412428791e8a5570d7c1c552a98f261dc2259c4b3212e3fca953c3d922ba1f448218f9c951f2a3c3ce52a5807e3d52951cf050dc94a860a08363031d4a7e1af8a9aa53b07d48c2529ba07a0afc538529986fe0e0c6a95297a3ba3d6294ac3811afd4a4e0e181c106ad4a466d58774a51f00fc90250b9817642e23a8c0d90ea11f0e02b81e683131f0c3ae8188a483138426885dd24814a360268022a5170d8c0a08f869e6b3cd40c651e58f3e0e323f8c7f123ca40f44975289858a0e32943d03b07214a16777842ea5070f1488a528186ee0d6293fc50f1df549f63c987668d0b1234342527b9ac230d41008d2ea4f310b420a527785960e3a8f1c3d923c549d63838502a4e70edc5705271858a2aca8f1c0c1083a478a937c2cb14e149b613d9186a4d7097485f43cd8b220f328acd115075e45628e5c3db08fa472a8e1c4fd238539ce1638e728f771eec7a0526989fe11e42a55267850e49962fa8438a3c7478c0c752638be610ba930c0c101e11dfe3bf879a8e231c447d6525f89ee3fca786c3b11e194976163835f0721496e38c91088f7703c43a587baa4b317d421b52578e8603c292ac6af0e1d488e27b91292445494e2c88587081d49463cc838e9e8317ec21c4f359e8203c22a8c7110c6211fc2a88f350a95493e3db8432a49b097c6fb524b8caa0ad2924c36706c62ba2922c0252489491e1658a72a48b1cbc3b7524388fa1062920c087082d48fe34b8fd69bcf3a7c18f8de699f333e46ef8e87061a340a91ec51f08e148ee2d781e6a47302241215237933601b448052359f861bc2216c043085948ce1e783cd1ece00dc2c58244a46336ac1e6522f807e1f8a916c58f16e948ae73783690665426e23e909aa45300fc903522789723d649068f5a8adf15842b78616a44b2e8c7774e839d9e3a0c1358e0aa44713dc7f99097237944062ae9100a44309ac706443b860e379a21bc4370a1610ea806c4012019487e1ef807d082948760f0823ea437030422b5219809a022a90bc5970502075290ac277230d484e2ca9211807a1dd2907c4cd0a4148362c785910971482e7a7918706b948261ef8416a40f164c7b5471b86d23c4a179c71b05e548162cb87e2a3e33d648f842f386d60bca4d1c757134538d67238e3504d6370a901c3e308e10e4e1c98d8ca403039401151ff863e380a439c24510e602328fec06901e947ee17583a6a2d71c6c37041998332066c04c916a9f0710547c18412a3f30f5420950ef8b2243ba8fbc21f23eb014404745c3876e170c29f51f388da11c41ed8498a3e33d9c25c51ef87be472a1e4c6e509f20f228f6d0070dd947ae65f8f4f0aba15ac30b86e4a3d33f6c77851e789fe11e47d251e19976) (ReplayFast.packedGroup 6 0xcdc4a389658282431c17b8e9092bf1f3448b836712be1e5485e894692bf0e3c1a38fcf120120ce8398fa69013428c2b947e786ea3c6a3e6c5010e2a06947d5475586a23d72378c37b1e2d1b6e3ca92e10eaa3f0c25dc4bd218512c64b6865312ca14944a386a5096225bc25d890109e604fc1a08f0f0a7e245c2fcc7d1097f405c7d444bb928e194c4b285250de2194c0c28039025e1c4c37186e10c1a482a258c9470672251c4b6865312ca1a9429285f909d212fc25d84f309e212c4480895f12d21bc429988351062061436d8039025e4b5465f886f16111bc60cf85412042245a36dc359128e1a948638375126e245c30dc35f1f1117e632989650d4a149441990850a7e1b6c3e887d31f861edc378861b14ee17d42fd85f90c8a1b9437189370fce1af436082511c711b461ba83588ca7194c05b8937205625bc5d08953058e48344b887cd1f4e140438a81a5229a245c4b4861d06be1b423e6cba112a624044b684f3205625bc05b8937068e1f3492e4653816e24dc815896f1742254c163920d12e2194c1af8809181e251c1b283391d423a5435e86dd05323a6474d86451d39303e05b902b1742194c4b78953126e0b1c1af88091cb20ce44a348098d820d448144653816e24dc815896f1742254c163865306a224ac17a835f038e371c8a586e48ca71b947e78509016e24dc815896f1742254c1638835106217d44048f0509421aa436a85b5241a25c4815896f088e1134329480992da142435686d50b6a172c4af84f10ca3194494c88088ca740942908969181e194c30e8c1097431c5c8158ba10dc54b3638986e2a5830d047d852b7903e4a667f68542a52b3b446fb82671c8d48de1a384f30f9a0e2a906cf23106a20c438186370dc141ce38c81ad12021b8c83989530c1a24dc38c81a5122e04f484f8657068e0d7c906881312e148367c486a5128d41ce0d98f308da30d9c0c59072816b161c36840a7814e02d40114381a52a0e0494c8d6e984b30943f044b9a41a12e47f9844f09f23d6a4e6c9cd25b201bc034895e939b48dc4e651838bca460a951c25d0c2d48462c59210a28f451c3f14ddb8b5633fe02e81e700b6139a188c3111d1e4a8c190830719fd0c4695b8ddb1bea0c446eb4ddb86120c8c6ed52b799ba33841858ce4a5473a3c67d830f1a213a3e192831f061a3a3a009c0130016022a206c175081a02428cec029233a01ca93fc0971afa031c3a0877aa4af1dc43be922b83ba000c12650e186824382856c141031d290627a8a409f2f030485692569daf3e5c76b4e918d4a48aa70dc1ef0402386a6eed1c71a033e0c24c4ce79d22340467383091bb9340618f83071a013a466fb8d13061a3a42930cc8707d63aea92ac3dd0829007600f80110171003e00e800f0171486e2ca8f5aa38f14142808498a34710a42384f3b8c3a3cea8ced19d0391453e39487e30b1a10523e3d14f01e11bce37987c6886b0edc21a51558306066222ecf170346117288cc57903720efc3d2876aa1d305bc0454f638b0a1e948744e9f9a46097c6a24e8983e63d8a21dc43b1bb63a3c1898e88887710ec6fa83011d3d10ee17f843aa1932e445c985209f1b14dc8d74f3ba0863f0c22c45d18d5a1aa42b98f8f0ba118c63188f2a948714042a546d38a121b4a40dc03503a51f1e68e8d21041a34a2379c6f3040607fc6ba46f39ab6081c6a840cf8b5e033a289c7070dc10cd63528334898f410c79f87c6898b14942a04455900620248218fed0a82150c28584bb08a9130e1b6845da232061486e81370331116622d845909861baa0c8c45d0dda206c40f872b1f1a14540c8445d8a36144c79d8190831342b43e89303031106360c7818d098a131c28c851b08ba290c379501fa0fa407c3e890c8a28f003400482fd0aca079a874c12d0781341e1f583be99bf340c683832119bd32ae30e8caa89830d9c26050db8c7e204a865c339070d13067e18f3f098143260c7818d097e451a856d0431e7e4ada80fc759203e3eee3e084bb08b506262a085430a16062237fc0c11e7e410c83e83610dfe18647dd50a1a0fa1f4490d500989d643a276cc4eb25813b5e27690da81ef03dc8e34253837e094a3dec5050f791ebe27687ae96fb13bc804473389de1cca584c6a920fd2b7e1a682e307471c5c1d143c5878a4582377c4cf219118e697486ef0a6646bc81284a10a662d6c85086391fcd25ae1b3861d03151bbe5be81a903561bbc56f8a8b20562c244b580b71dad25ae4b58969208a251276bced724fe25c449e833906be13ac8564ed7929a251c1b3861d25c52c264bb894b208a25ba213cb5b09ae137435686a90a4246bc782842723452b7e545895912a613ac291913f127d1bbe3778535235e2d6c38186e122aa49543714ad99db2191476b46ef8dde2b7c5ad8b7d20562a2c56c8533204a46bc25086398c7a18e47c792a28ddf2b7c30c8b5b16fa06ac8158a8b161214cc8d790cb0dde2c3c58a8ef90fae02dc40280810592193431e86390bea468e7c786e48ddf1bbc3e88ef925ba2af4287850d1477050496646ef9f864bbc37786f10a36131c51d50cba04a0d8496a8358967b41f47dc4adf96fa4c14545902b23462b6656f8ef924c2486c59e8ad90d4a05048658540a4c30d8c1b38ae495bf1f443ee879f24c22b7c97b90bd25fa2d0a97bcadd15b2)))) (q (q (q (ReplayFast.packedGroup 6 0x43c17a50858376025c02387229ef309747bc506389fa3fba810c1fd20413d5e68d826304d235242fa8e9f1aa63d5c0f4822b045a08546178d851a6a40862cf83eb005215fc88c81b90bf645ba7abc5f51a92073474f4d4b84ba3d522dcc7ef0b71346e6a4825d1a36352c6a18d45007609bc7ab8d409a97352468d8f051a96351264ac02d19293f8e12e88009a970c5c6a54f798b1a3da27b6c25d006a3d520b2c04f02ca022a7b1c1f10b3e012c8b84f598806073c046432d8b3e012c1964f0584ba3db277bc7ab0e7601d274fcd1b1a5609a46914e87807a0f447ac8774988b31146a4c271256131166a482651b0d2f1e3358f7896ff1fac3f78f630e7201d2575c59f06592b9e01b83e695c713843674adda2da16fa56ac735159715f40dc4a8395062b065608f0504c23a7a560ca831a82346c1358d449507405453bca77150635241308d86950709bc1318d4494ef35046ae82691aa5294604188a0904313bc09f834116fe3be23aec2cb25a51d660699080896f3d4c25b418b86ce062a0e7c1cf079d11663ae88210eb21f04060861d08b1282e2c283c1137b3bdc0e4494ba3ba415a452d04109cd1e36352878d0e560cd41eb81d70b65228e09a84fd02f52286284835102f9227e0a2819f01ae065a403d2af071d0ade0cf8fb681f3094407c82b68dd71bac8dd47f7a076054a387ccbf06b118de2ef90208ba70fa41db9084884f1f1c2a043bd8c6e3c8a1ddcf7f0dc50dc61de86ab15d60ef4350837115822284452870f14160d9c3fb889f15c63be43e88fc323da26f421383bb1295109e21384dd09ae06a40558f8b0d723e8a1ddc37115820d9c3fb83bd0d42227c5718ef90fa23f0c8f689bd0316186426080bb0a46109c35486ad0a72138426b84d11142229407592f115ba201c2378c451f1e15cc24c86e10dca174c1dd85911f5e01ec20a489f951643e44de47f795ce0ef426e84d7114222943fb87150d5a1aa43718f031f151fde21383bc8e1f0ef421383bd0e1e1394858470f877a137426b84e50a420dd40ce835b01b6498a2f8c1451c920a5c78b4443876e39c21dec3bd1416110c45088a509ef1f640a28e49026604bc0704443937a110c571812d06e22b041a384f715ce13cc1de8a0b1df21f543ee8efd0f3e055c09d870f06c23f8c4a587e70be11c3e1b88ac107160d7c3f38a82888726f424e91610d360ed427b8ae709e60ef450585370a42106c37285f508862b54292853f249e1f4a1dec3bd222e0ef427b8ae706e22b0429186e10dc61a3c2fa870f15d60d9c4068ef9024a1f4c0c287b70c7229dc56a470f8e1e0ef61de870315d50ef627b8ae706e22b041b39155137a2a2c5718ef90fa213040c580bb0c320eec1de8ad5015a3a1c4a5907d15b90ef61b88ac109ee2b9c8aa89bd15162b8c275812520c61a3c37285f506ce3be43e987b70a4629da1ddc37115822b9c5458ae30a463be43ee874b0fa617043db83670fa2062c26084eb0a12228c44f8185035218e44a58ad5017e02f453b85f50bc61b9434786c10d7a484c76c90090b860eec1de812915961cbc7e88f830fee294403080f5057e17f253bc43914ee2f1a8aac37115820d9c27b8ae721f313cc78e837115820d1c8248125025a415c57144f78e2a1f345058371158213dc575836721f2445e8528ae2a1f30dc45608fcf137a14bc3478f3d8e2a1b8227bc37115823f3c4de87cd1416475c383836109ee2b8c813852e89ef1c1c37c88a1114a13dc3708f3d247d06660c2803906ea06622f8cfb3150510be2f8842ea1870d447d150359dfa49423a4c7490f390dc61b8894b205306bc48b437186d60dc45059073137a04f41be891703662b9c31c8ad50a4a3bcc3ee90290e960e8c15e82e323fa2942814c337206a40a21b8c3710346228445291170072066284fc50520fd421643c8d92a0e706ac48b4fa38a120284054906f00ee01fc7d781431f4541be3d6817ca0532b041a68a50a043141420b4d078af2341a7f3c37906b53ea62d085e7245536c614182811bf91f862be8f5f1e8615543f04c8f9f5236c40fe8c8e9f5307141048c8e9c93067c0cb432d865a077262ece4907d631727aec3eb1bf13c166a08d5304ca347274ec60d25993a1e2998fe69c2f050435283391d220c247c44de7828e385a6ead05722c204dc1e84cdfa0de14fa52ec4330c8a0fb23f8c7f10102337c52e82c91245337e16082c312ad30460a38f26981f4a142904ba183ce05942d74b09837e070415a486f828621ba4b8c68f0a5d25be27a90e092db3b0475e86451d7d25a64b490fb21f238ba4b4cdc71be2098c6dd4917922e06123fdccdf0ff6379a4afc3211ba9254e185843a928f251c182831b1bad251e6ef830f1d0d1ebe1db87ae926f00942bb83eb094e0f0495c85be920305cc0b184e6820305ac01982350202486241ac03922a912c62588953106a24040d5893703090e9638b83a4926f12c448b8952906b12c44a98835122f1c5c3708693197e3c5241ac947030a20d44b684b112a60dbc4b881a31e1e245a495c37123f520d6258872112a512c6329920d12e2251c1b284b090672a3c1c64813902618dc289483188fe427a386c6ab0e1a1c3a329c83112e220cc32991e0906320cc4b787cd122e20d441885010e2a257c16382cd126e24ac37186050dc23e3c35685cd0dae) (ReplayFast.packedGroup 6 0x125c3a58bb7236d06267fc88470022008400f80190312030442b84c910b60ca4375905f10d11bae27885430fa2410c7e186eb236221aa375c6a50dd51326423818901823fe401080110032007c42b856d0ace38c44fa8869109e079c16791b110d6190430e84551a76193c0fd91fd1af20d3c42c4329815a14e4815849683130064056801f1ff203a442383292362132445390a1195a06241b3861d11261c7c1b844c986520064056801f1ff203a44238ca70a72159c264849713ea079c64e90a106d20d8c19588c1069e3282264ccad0e3e42841b4836311810ca600c80ad003e3fe40748b63075e329428480110ae2008442b87c11aaa475441e84c91c622a6442d8ca907d63074047835119420ca417e8c9e8f83006400f8ff90042004442b813b2362132600c80ad003e03a45b088470a5621ac352883d1c62216c1ec84f109921ac43e087d12152142c29e483d90d6211c2b6856710d2190465543a1874202b442383b3093e007c00c91b9235e03a441e8639232d0e861d9849f23720064056801f01d2211c29c80110ada159c8d883a1011a2f8c05b8c350c82125c5468b9c986b323442d885300d630c461a871f0cf221641628c2a97c702b40088019011a46c429c8639036a216c035911f10d6211c2b685670c82125c434861d19250e868d880ad09e6211c29c856d0ace38c43208f130c7206d443588690a8618743e8845906c246bc60d8f1b0742214c1648be29e2715b48d885671c62190400c80ad003e03a44238c8d173b21ac434861d173a46ba0bbcf9106a205da718c4851f351bae30e86ea9c2f1a9442c886911ce0d9430e92351df132368cb91ae98f71f4c8a24c459c7e38c41358dbc9257068c4954b9f85a20e3a52ecef90faa41c43e987b70a4613c41ec841d076e29749534aad9c8e39b41318ed08e931d241c745c389d6170a472c8470ada159c321861d0c82125477348c791ca237c463495f88762ab44af8946955b10ec18b89469533142400880190d76176c2ec808f02f927d604485df236d239e1d7916110c1238e276872a91c31c7428148df891a3e6a1f7c3d913ea05641f785790696429a46ec3af22c2239a458c3af22c2238a44dc3af07661142423caa3108d217e03583b71919211e8d888e11136211c54c88b111be13cc1d78f8d10be0d9c1a390f1025a2ab244dc89b1546237a44dc89b1f1a217a44dc3af222a237477c87d11e7e46c44708fc32176226a556d16111b92a8e29891ae95332a6444d4a9d83562e7a40dc23310352a6654c872111bd2a6654c836f11c12a664458a99108e237429184eb227e069c42f4a9991ba13ac54ac12d027e0cf48284a7d988a3a7a53dc34f1dc127d6278905c8feb178c2c085fd0fea45a23e3c7c70a7d153e09e854e935315dc1f58c94934f08bc90249a58896073a313c5e70c4d24ee09f901c91170ebc8b04889988207d46d7487d8d4a21ee1a0913a908304fc409c4f321c51db609f89f48e9f1f347d381b30eda3e9c04081ad0362210453d83630e9e24ec47a87190ca51d3e04081ad0362210453d836302821d3c4d7903f134a121c4d3909d08fe478c4d4474f81021c543a78a7d10f6222c4448813155a2ad243dc34106c640fc551887d10f62a5440984ef1536385c7894a7d98f62a64243c48721391d3e0a0834123761efc520874d0e9e3cfc3db8efb0a1e146437185f5087229f4305888b11122ad41de851294fb2a7484e4a7b836206b44998371134240fc53c909d090e2a8c53d91e114fd21060408841126623d438a83630ca5210616888411342427409e92e9150a47ec0c68a7d08f229e481ac347071e40ec520484182820d8c420834113ea0e3c3ca8f3f217a4a8484e870d153611e48ec48418e2a0ce441f884106c60e3c3ca86e1217a0ef44d849f580d613d41a0903502b11db67d389ed0f62242c3b681b3010206b44bd806b027e13d41a081591dfa1e644fa89fb05a20e3c1b08365206227f24fac1ad12f60fa484e848713e62a8c8f089f68edb1ec44f68fa70eda27c484e8479035a06cc4bd89f50e2a242c429885101020d048fe881313f947f6168836508b240ba8ddc13d217a0d048dd51fb86c60d9c5424653a14a1b844b88652a3c301ac76b50c196b643028ebc521088242fa7dcc18b1f7146ee3a68a409cdf05047378334a27704fc2798543246e1f443ea90171dfa0ccc18490e09c930d9485e8341205d11667e190430c3a44ea0c6c367031905160a28e48831b187422c80c1031945c67a681b89daf0d1c76b5091868e42423dfc0c107b204f43df8a40a2df450487a454f89ea01ac2a7476d93f640fc4f840cf8eda033a8b6c40b0931455607185db05ce1744300862b0cf93c9635685c50dad3c062728f0101121b647925117835e0ea27f0cd631fc235ba683c0291a0d41a60379068a1f334641018d38a16b128c24e90dc806700cc09c4ed7825a3b5a858c3dd216206140b79213082942c60b586d9082905de0a2819f032e03dc0bb4f5785d6440a3d7c06d0a4e1eba6ead14b0e621b9a551d161216a16446ea4a9d954611fc54e4aad8dc242943478b7d15593526225900c9a37352468d85f51d3d346e7ab8d1b04d209744008d80a12f0544012807488e30f3c84b925f0966126424884cf0cca11c2565c59b0b7a2b2c3f44f2d807a3cb485f46778cee)) (q (ReplayFast.packedGroup 6 0x236674982611ba511a61d883b308d20042468c96911a22364130826f1b8123666e782691b6d23464b490fb04e238ca463c2311ec1171e31785c70d05230e2678ae28e63149c39848c18d2e1b82459c6350022300a457c60d226d1b4e69f8d608ba314247928f8f0ba21b4a400c801115d22c601a82191ea922be8b78fee915702242ef8244914f17147c7489d984e07c4614489b80d6279a182c89d060a359444d8313062e347c9478d6a860b0c0418282ff0606362c691928f19ad22766b78d631fc20c241858cd5251e35ea44dcd631aca0c5466948039006193244cc8991ade348c18c8cd691332264690831f19a92266189831519992256802889506420c5c69048959af60c4c69646fb8d561bea449c3071ad9222e4cb83b7133521fe43f82050416373243fce5d0402378a435c5c118f521a638186e282ef14240bb486192c62c8c0608a228b6301c42d8918490bb15ec1048ee890b715648c6468d8d261a3242cc5050821215e13180ed0a5642bc16a484f887605a4188484d80de1d4a424c00d011d211e1568e28807f00fc0e948458b264392421cc57002120f61ba83f0907707dc8b943cd893a135426592b3079a00dc20b45778b3615dc1068c1e907308348c54837806a08bc87440ff81fe4862417c4a109460bf41ae482d8462074a2cbc5970da920a601b92b2904f15ec0f8859f0b79208e1f48090806705ac01945d787d6175a40fc04701da01ca40ac66d0931127e018849f0946026494647fb8996483a3e0d2a90c491eee33c84988f231274290473189da406a38fc7fb0db60c74670831b1a2110ee38f894708751c7e4a9895e8dd7152424c46db8ff60c74189831719c907660ec8f7104951a8e35e86e48c9f0fac648464187d60f02310c1c714e1187e1b386da8baf00a488c45c389ea3ff207cc02f01f116d603c91d08b0700bc505456d8182407a2b3c5250b850e862c283a08a57098c8c14515833e379a206c23b081913c62c18c94896f00d44d34435850246a21f7c2852295027e04f926287db123492043c389ea408a1dcc2c90f750ebe27990f08757050474843a789e641221d0c02f07850ca6168928b071e143c4f7879c83131cc425b40f98b0a446c0e440c5807a0f54227912d07cd019e6f181fd1b5900862c09168803f13642904019947e13947fa40119546019c00888b700ce3e3443288b1094a211c00f8019235e008442492db025a444c074883701822d7a010c7171539004603380110ae200842af91af05fa0d641ae90c70516221c7b587a106be2ec45f58183061a2de2061c34123f9019e1949089065206244238067018a03e446c92e911b60e8406187d1217a2262061c54309e6030a1d0c61d075e3ee48b088d481f30ca403392e9018a03e447885250a821f44179d0bd06e103e642380c501f20bcc292854108aa1f441d0896b1ce602ac44743a18a4a15043e888c1217a224a179c8470a4a15043e987b7083a02ac7a0887e81f315b42b3864105d20dac17983a10bf621fc07c8717074d0e8642385250a821f4c3db841d08710bce2b685670c821c5c6d3810d1dcd0316423856d0ace21a4179836f0c8221ac30e871701890bce01080110032007c42b884705e6385c791886a85e715b42b392e90c81031660d91ae80cf0ca40c4884711be019c42e885b083a13c48a287d30f6e237c42d8525086a239a061c8af14f62112033c84703120ca446f85d7074214ac1798f2b00ce22ac45788c111260f64278814106d21a948a287d11e7e1ac428a8f8080cf062419488df108e019c46d88d1114e1494278853f0faa3bf4061884d21c204b446e40c391a213c446d85250a7e1f4c3db83af222a467c790406783120ca446f8643108e019c06188c3112a149497a40c3a2ba1f4485e8899108614948ae87d30f6e211c1d79115113a0edc790406786ce187c31083ab09e604f4787900725a23c742a188991046225440f87d10fa61f5420e852507b247b426087910f6e41c435180c502fe0fbc03785b500ce0fb41dc80c28c7708341038c3a8743237c79586eb05e60e8446188d11156149431d854087434a9c1d0864f115d1bae46f86ea8baf237c42386190bae1bae42e92a710b5175e46f85d7118618641d0864f05e622ba327d15d0c77062c3e845d7908e0bcc445861911be190c2eb863b20861f448a28ef909e2231a31dc61911be190c40a88c70c663ee446845d7915622cc40a863b1df10ca60c48f8d06510e8681b88da86530e8442383290a720ebc1d884950c9e1bac060885d10d2216447392e905a2297477c886b10b61f5c30e8505081e20142eb46eb8a72125400c801f01d22dac8d7464f8e2e14e424a8019003e03a4423832906de332c060886911ca21aa2dad0a70af215d421944c98a0a1052194c32910720e863898011003e433c3714329908e20bc29c83af22c212c4974883b11ca0ca438b882c86533be430e87d7100a39cc7dc88290fce209a0c4c847075e02b40c48f8d104e4584258852309d60ca4416902b107214fc3e8896b25d220ea194c0ad075e45842588847002215b42b3855f06de447c38b86e1107620e432091110d1e18747b5880d1da60c7c70741898742062431c80ad1ff206248d8884710d640ac434861d0356211c29c886908aa0ebc42c82d1222a193c32688610b6a17d477c889b0fba) (ReplayFast.packedGroup 6 0x337e0f9820b1c5246446434c35866e30d452d8a4f02821a947c44c35859630d43208abe9997491c589499d82821a94975483781fe30947368919142a0b1488489f881ff3eb46128e6d06d63e547ab8eaf106e06ac1a6899d0bb23b2c07f894906d225d207fcccb1992337c1b489bb01fe293a66fc9dd14e603fe0348203190e37dc01a80fe99970304762847b16820da456d48379eae06ac4c489191f2a3094736834d13d2267461a80690bb238a4643805116aa20dc34142b19cda33240768c870062088c12c82b0984b3b145cec6710dc5077e65680ab03bd28fe57e8b0b076e2bca0efccad1976077c7368c25191e2e7451f86271d5d28fe7368a3f195a0944723825d19be332415782a91da638a463887790e5a4a746654cdf9cda28fc66f894912aa0d4419c8ea099bf03b46654b9d946624641688a14947f28fc5ce8b11059e296a51fc973147e2552612ccad0e7f0dac78d41df995a077c78d4627a4922c4c1b48abe83bf32b416e82511c8e337c229825d052e0a641488cc91da638a404b90d70b42179c025873f0ef21df4612835d019a1cb43c982f703be189c19d83aa99973b146438089093132b66038c0b1f1520de0348c87081620dc6654cab84ba02e253dca7b20d926764ce8091190e32b40348caa99533ccc643499d812226746548c868e7f179c39f873d0e5a3dbc8bb824d03d2347e12e82f49a2349847654ce58342363259acafd116a22dc579908310f22cd266fc4951d89335647c89c100da264a44dc89b130201b44bc489b80d2226a669c8791d753336246881899973b2c1018df6986b07dc0f581f51d9630d46fb4cad92c201bc4964cab80d62992654c90300da273a59acb351615329609684ef21d5327e0d48d8c993b124c7624c9583623632649c1b31b1932460d78d8c991f06d46c64aeb8c9615d45754c8d9a36361a63dc5910ff20e5240ec1f51b690e666f883011d190e567bf861687270e6440e839507250e666b78ea107323a5251dc3691475315e3718c0720a63c0a628c61d22153116622892300de253a622c06b00d2295240ec81d1d5d2a9e54b905b154d30d640d8c86983f0d948834c1d858a0b1c4bb437b8b1e0dea4cfc06b00da267a4d2c03d134919061b48e6e834f168431241a3834e068a234c46922610ece2bc864083134a940c443b187620eca42ec02710b91a36354868c983700f46a4478d8a5a1e32601c5072161174e25285d2832314b40c84b7f80562dfa565c1fd159521be0d48fa28987137c43741a38346130a5b0c57b1ec515c6786841686f70dec37e43f1a0820fc22afcc8f1e71119623284e68767157c2b883b291cb1a6c82b87131fba239436f456d8e2615b2546c347074d0ca61b1832894f72d84546470194f61c0242cc3db10b126561b2899497d702446434be38b5e16ca5dbc069069605625cec2d124dd0fc61ba929307e12d8e8518a3c897f12fc3ca4b6186820d2c52745c58b8a1a0a5afc2f70755034600880d0966b0edc75d48d385463ab2270c4e10bb6234c7804b3386720d1452743b391660ecc78f801096631764257417d828e01dc0be4631868218c2596c3b716552c5e350901087e716dc1f94afb86824a1c8704ae38b22104a568cb5d05f92a8e66b8d81094e362a54fc6f90c0a1aba54ecd311ab607f46154a99928e0a1a547c33913752a364dd833f1339033e2d480ce94f718fc0088fd694bb177c91c4a3f85a20b344964a25824a4b3a505c3650ed902162838085239527d60a3817c93cf192c6cb49d3869241ea4ded1f30929269e74d826d1bbd23564d38540903b0e7c6bf44598d4a0d9422c91070c3a1f4440e8fbb0a85109e164842691a7121404486368b2f16342cb443d884a18fc21e87008c630d94279838b13ce4b022a8c4f3256e3f020ccc55115f626f43188a2511aa234c0cc4551937a23542a88a25034e130a2a8c9bd0aa20d3c7e345518aa22cc49748b3513a63c3c56849e78a1a2a3a4ded2e9166a2b4435289e7153e26f457d863106ca28941ba91051e2e0d6425889d305ee0b1409f83411f6926f64de8ad093df1a4c38449e795a24ba459a8551166227bc57d81a313ce28924f7c6310fce28924dec9bd25d22cd42a88b3113cf3c3c0d589d2937b068c51245518f9a28942a8872115f5269e16891e493370b4481c46318c622b424cbc60d0dc918c631892e9166a1a940a083391f120d7c74e8a9e8c634ba459a90bd0f2a2ccc19c83ab24ba0bdc8638a9e8aa318c44e9855116661404797909d207e2b440d8847f162e0d0425887bf165918c62a888e1166515b61a891548aa315b459a8f9309621544568456d95a20d9c85e87951f9e1ec44e984b106822e7a2a8c63113a60d041b18997166615442b68b308aa31c2c4e98551165a1efc7f48b16932f18c44e9834106c60ca43868b308c630d8c93a8b310c622ccc19c83288c630d8c2b6cf230c6218642b68b2c932b3f041a08f849117222c4ca496983e231424afc09f0a41130e261836d2525254e4de83a0928f00ec0e948f19f1e1b9a473c8e7068e0ce44c848e7948a0cf44c948dd89e6337a46dcc4511b623746f6481981520214283881922b247ba472c6070c16458451e804121160f9a46fc0490b3e443a46dc26511b50ea61a683a891bb31141308dca91b738fc12f8e6291b338d446c924d1cd9))) (q (q (ReplayFast.packedGroup 6 0x2e207fc45301fd02e604180b91d890cc610180f98af6167c41387e90fd615f43b081dd00023ba205ccdf71cda00c42fa853902120bd476582030686461c05c8e4711b202541988ed30cae3c2424c8dab07d203e21a1c53902120bd476582030bea097413f8e4706623b4c32b8467093233241f48403012e03e675d90030b0603e43af85231df23d7c3e9824d0f6e17a421c433185ea3b2c2bd820306620fa4201917f1d761fac3b0900286630bd476586490406124457384531d763c2c93e900285eb19a48b642a38506043c85f40839d8a020c33882a30b1e1b82151c283180e302c1ca4083a02a020a0d9c0290af2207c886917e8107020c05480ab1d8a03ac6438e6d1bee080401380fd19920a8c765857b05ea16441f383e9091a207c78481b30e750bd66fb857b190e011c7368201004e3aec930881f233a1cd439d88d90afa1f3c41d917f1c520a8476942a39bee39b42c386691836185c7848ebb0bde3b4c2c28e4711b2465419840839d8a321c7368df70a72020c76582f507d20a8c42e825d11b2461c00680391a26339c1928f4f1da90a8e2bd8201004e1d943b387390f9e207c8bf8cc905463b4a17acdf70af6321c7368201004e126432b8ed301b63aec930917f0fd21fac3f7857d0ec21ce40e4881f11b20d0c66440839bee39b42c3866905ea097404142f598363aec2c285390cd212641f48201004e17d48b4858301f21d7c3b285231df215f47af87390fa6207c3db8cc908720a8c2108ed323024a7417a8e4688bf0594047840924750eee018810923350ec62cf85bd0f9e495a1d4d29d2552069a1a1d29d05eb0a7c71442dd81da0b5216cc6bb09cd0b4e322917c8547195c23342599ee607220f0c1f103bf1f843af81c883671f3c8bf8ed2829f097490341038206023a071c5a5046641da06dc5911eb5020e30b85ef11b1016635d8cfe803b020c64a80830a06007406d86431fd202446438059029e39b40f0817903be0fbc46c85030122321c0f08259007200f40c292231d7606cc4e6888b188a4afc07141e18402082c1078df71d42231c76541df9da239b40bc834303bd053e37186711485016638885031fd2024464382e104a239b47238059029e08041f78df6829f09740a7875f1d8a0a143348df710ba3b2a0a7c57d1ebe435c1248eed1992000c2aa85e703ba211c76940599c8e39b412e85031fd2024464386431da20a1c12585e501463d9c3be8f5f1d761c943c1857f0bfe3b1423f82a30a0602446438c071816215c16982d5199236340d281830a8a226c0748d132446016402a89cd1116139c1db814f02a21a847c48a6681c7249c1db892481b7036c64982f50fe239b206dcc071816078437180db24d23dfc60740db8dc639b42818091190e036c10081f5041e37dc7148ecb0b26247a06dcc9d0dc60944723825d0dc20fbc07180db0ebd0a8e1078a991d95078612882dd0506391c12e85031da2092c3bc876303c242dc1408df70306344c18c906c83c309740488c87050237dc010820520d9038e6fb81c924363aea06dcc07181614847af90d71992118c762401d8106038c17380db24b60b64040801d11b20a8c01d91be803b0b9c73680db01020d0c7688c0b180e07840e0801d0dc214841ac8689013e419c2e4862c868709b49368df685b3020c071925b05ce3634151835b05ce39b41518fe90e9e0b140c182591a26488c006803d09623aec2538ed51e9e0d62151cc071816078415186e11ef60d72151c8d90e9d078615182a512be11fc84a41df9da239b47238aad04961de47af87630f060b540ef8df71e6600ec64380b901da026466441df804232a2071c08301c6301c60581df07d249a44af85df1d963e2c7238e6d03d2301c605825d03c23b447bf86e1218e0ac634990ff05f90786125864b0ef21fb42a941df980e302c64e850114863e2c6038c0b03be1b8486386930a421ad47a380d483bf301c60588430dc21b8c1dd90c70d26184c5ad8a3d1e8e315a071cc0718160b6c7c540db83660ea206ac45f09cd020e0418ce501aa020c1ba892b1e2e036c1a1892b06ea3c5c53d80db86ea4a4c1d88f1712560b9c0718955157e27143f388351a260cf40968ea116160ac427d80db225202e207fc3e90921038e1738e6d06ea3abc7d6910901c60d944a482c51501038e938897481ab020c3f38cac8107077c27080d501fe038c0f0808305b23a841f6c347151d0b660f080831f5a189c19b838b0f2a1e6477e90a505b20fb485e8ae113761676277909087db2ba44ee8b29168a04b44b742d9a1fa484c1f641e1993e29ea071c0ff05da39b47d6886510c628d4504910913f20afc4f4808313120d0409f8fb10a1a1b84472868f216628ba041c1a901060d4440780e281ab03fc50a82ed116a27147d68b131cda03ac3218c0518122afc0a086a5068607a42ed82d91d961e1c3f6872d0aa60fa427a80d5166a20dc4d18f670e5637dc2ce857b0b75035606a81e1199220ec7144343957e271452d834320d922d645b88b503523edc6668a3f19a520de93081111d891f9604390fd0bba449a270c1df192203fe07f8c8f184a20dc1a887e501c63a8427091c324663aec51f833915a649cc5644837984a39b407f8837191e3eb461a894912ea255449681410d4a0cfc7c44c358a123eb46658c351d423c9466f8b3314b5) (ReplayFast.packedGroup 6 0xd8c540434d81863fe44d640c3818617e41f689f9027a2a041b4833d217a0eac32083930e9a075c184830b14821c6c0a989d316fa2a5c274806102f200641a685df100209021f6c8870345030e0a68081031227e406187271565030e0a68081031227e4540813f07da221444380c3154212fc55888e50e260064370812d0a4e3e6225fc3650d4a0b4425f838e81870534040818913f22a048158ab105a2030c5058aa68ff3049409683c9a0ae00620c4c9ad100e2acc0c48367135a04f4442888715020d043528641075642f47c481d705ee1e541ae838f057a096c43e868d0032402c24e84fb11ca200434d9161175608fc37283c90ff22b9a0c4c9ad06fa05e41a5887d003213ec0c4869b06a62a045af843a90fb26b42778347025a1c6c54048078e0640c437090a506c21a3c29780188bf30dbc559455186821c6a22ec81120a90de62ce8a8d20b200621b6c339100d034e0699082803300643a78aaa803329fc6a489f70032067c4d584f306da020409f834106f22abc35283650aa214342fc853e86f3352439389f6803335244fb845d155e0de400c445d9a9227dc22e8ff71355117653f836d01020d9443e436d9a9227dc1b6888311021172079c179257e03ca6a4d2e9155e29fc78789ab1a9241cc0404d49a5d22abc53f861f217a1f446a48369030a2f0419c83ab07160bdc1838bed1a5e1b046904d498c7213140cc4d2b86de0202657c2bd195e313a66ed29519ba38341348dc299bb09941388e54993332640f78e2c90b339dc42c8e78995f19247724115822a15243dd4c5184d232ba61ac06119f530b6616826b04e23572616cd1d04de34aa512c899144a22524d3cd51041e30b2180c9a71cb1095e61a893081b3095c1ae40d181b2034217fccf906020c5417f8cdc947713f43949141240a418a312c50d147512ce0588183096503fe07f86248257030462841278256049c0034d3f8b9a4b7a4fac07d241101e603c89f49a7702242ef904e8fcb14143f24cff8d5a14149144cd98a4a148c0cc48dd825a2372667c31f1a3932466488cff184e083c6944c59999e07dc66c481d98b234ec70d881c98b334ec62681eb18b134ee6368e1b1ba534b68f483a6985307dc6144cff9922080c1008c32912736340c28d2f197e224a29dc4f3027a14ea67dc4f3027a3f6c7784849802a2122672c3510ba10fce03683f28f7b12343de4cdf8d921f6a42cc6451cf51f96356908e88f711ec20946858bb21a120cdc47d10b1006600c819b1fcd19760fa865c88bf088c22f40f983e203e202cc22500b10bc617887e4866300dc7ac425f84be0cc2669c25d25352066056881891570d444554a8f820a2a3a666c4a30a410c0618983008367083c0d942d38aea0b4a457c2e1115d115630e84548eef08643bb40db889e036a5b1c4d716c5237e0fe88de903346b440c45d18e2617422e9c6ad20a5038621885d28023039c00880e099970d9c6654afb89e62bea30fc3670c3d332e1c6861f8f2a187c79f8fc30a1e14348d949d79df2275a3a1c4eb2311131e162883287730b24060841d01e20ee43a1850f098d32b62778fd49953324c25846d7846a1b5a64fc0c120fa1d0c9624c9d85964182649c4f5192532560f88c589927149c09683b71eea42423dfc13f2165153e3df8fd90a9d18f631e9132992330ac6ad82091a39066e153819a887b02ec21e48e38936238a4cec99d06e1323e293843898af30ac6ab83eb1ab530d64cf8a669823028c0c1912a981702d451e8fc8981339fc0da4c05889a1262600c051174314245d043b380520eca5f9c1431cfd2f7618c8e9696ab09fc5564b458c4e285259acebd18fa0fac7584ae1806a1f8a0cbc091210e1414029840e829305240cb4aad81364062431c6930dc102d62c780b48b93218c2e48e14953f184c54f4a8f82de3e7a2f4c5e91b8e318c1048e6494f715147314a3f8436102c01a91f493bb139495d49cd998e098c65c462d8c5a354a366c3e90931013e0278f268d7700d490243fd8d761b340b283fd0f0d218e2e488631b8d26ee7918299206125be24b9203093124ae71b8e9b04ce377a48fcdf304ce391245bc8b71d8d231e6208c8104ce316a181c3011bae0c0c670430186020c6467d488b91163afa444c8891c4922de6f782671c8122d665882671971229624e92e4911738fc1338dec911336bc1338e1290cb3ca4607486383de318a42bc17102c2139a423ce8b1bda0c3468548378a6e2292407d041032d1fbe820819c8a8b151463e462d8c5a328a3f6d1490f83060c9114777806a2f7202ac0e900aa1dda3c3c08f01221424608405580aa03a2395cc0117e6129c5bb47119ebe3ea232ecf51253918b60768c2e80b316ac36680588bff09b4763445f80a200c4084845e8bd317a4620820f1bdd17a6101820118fd1726444820103d6314a2dec45307d2124a2ddc59b0b42388a2aad12503910f461f483d083670fac0d9454581da330a270c5a10f824612206c10d1b0d0776206840b0776024435d8c10800300040ee401d803a3b121cac59f0b7a1fa43f5857d0f4a077400083be86874ae48bf401d803a1b8a196c1f706590a8e028821916a9040e02681028107102c04140e38bca424c92b40b980a2089c1dd401d889a0072041c65d01c5007600e86e31d8a02e40418031180e302c15140b9a02a)) (q (ReplayFast.packedGroup 6 0x185a1d7c0ab00310e9e42190c28727210c437437b90863c8c35587030a1202ac1de86df0d9e02b47f2437982820d8c275845c86e713cc09e836306823c740ac42df85be00621a6c2711ba5055665d801881a333642a04081889a152a03fc99b1de900660688155010200644d888f5206e02b41a6401980fe02041b98fb700320614092880d0d1e1b841bc80ad178204bc1c98bec86f30344381893c86e7034403f819f0352242c49e8639206e0d363818f2310d2404c37041ab876a3ef42554081869a02040d586f102aa21a441f91b10dba0dea1a6cfdf035702040aa80d1111e223427b89b082770ce41944081827602040aa807f035625ec4d08339065240dc4d741ab82760204075807f069a06ac00c903713f6413419a434d81020dcc1a6813301d614d485f8f4910d10dce040807f01d61aac29a81850c720d3485f800d25020bf42b592ff181d0d3696a9280835714d424e8f2d222904ee695808182aa034403f89b113fa0dcc0d5808115160064275837901a205544d8834d0fa62a2c00c807f0b8203ac97c8a8502760ca455a4379a5ce2a121b9c0d113fa05544d8834d06e62a943e985c100fe0de454d83a7238600621d3c4a50e620edc34e8879064636021bcc0d113fa05544d883731f6e00640c2807f09d6141c0688aa50a4a0d343e985c113fa03ac09284ab076a245c040837921420cd45548b3115690de61b091c086e70dcc31c807e86e701fc1b98019030a0494406868f01871b9422680c286e703440aa8a8b13610d36068807f1df213148ae8019154a4a0c54d433d8d363f7a122c0ed1f9905569748155010203445428245015a01fc27980d1154a149429f87d51dfa1fe4870424581a202041a0813f00fe091455287f9102509160688081068224f4068807f027e170c54d84f3078a2a5400c41a3827e412a0aac14d122e0df496b837281a3055406892d7003105560d1807f01020d9c0aa8f1d06f1055604082450d1e0cf40aa88f503460d9c03f861f01a2006427d8801069a42ac44a89af066e2e7a122c0d10032020419e815511ea068c1b3807f0c3e0d3434d8da90e2626bc1688245071d0cf60688a8b003105e61b3817885df187c1b3838a8347034400c81a305de2a2c4bd42ef8346055448580d1003201fc17789f100d645743ea90711dfa0f0a177c1a301a2006417783c513e50bbe0d1807f05de04944f6833d10810d360aa81a301a2006403f853915164b5c0da415582aa0bbe06883c8848b020419c89a082f30d1c1d7415583060e9c0688019026a05540bc833713420eac17b84fb10022fb43608695112505e6068801909f620041f64155874e0d34092807f09e604f41d78f1d02aa018419b80d100320d1c1a4808102f20bbc88b824509f62002122c8950d7a09121d3c0d1003204d409281a300fe25ec27983a70a7e1f5477e8bc1087e055c09f89ec887f034400c833707db1a6c44a43a7834601fc29283ec869b01fc0d180d1003204d41a6897b09e6049405689f30a4a14fc3ea8efd127627b21a6c36706d202040688019026a268403f84f3024a3b8419b8ff1074d068e068801901e71a6c8b08537093a4294372871318f5034603f80d101e612940c28125101a1a3c372901521ba047c5f640d189d210fc07981850346020403f834d01a2242c77c83350fa627ec2e0813a81a3214c4288133098604bc092807f10da420405689f30726034434e835d06b227c414e91cc89d303cc7fb443f80fe13ac29181a3010214fc3ea8efd227e187c1b380f3087e1a3c1bc89a1030a1b843898bc106e2289419b8351207a0e3a21fc07f09d6148c29f87d30b8203cc7de900882a7496437240f383460204079819f02a60d361b3836513d9054e1a680f3035201fc27585230a7e1f4c2e081a3010204ec19a8152869b03cc0cf81a900fe13ac2918933227e242a19ac4eb0a4614fc3ee879f05a213a446a415381e6067c03f84eb0a460dc489f89fa82772d6c421807f0e2640ac37086e30d1e1a4c30090090e1233940928dd519cd03ce03f84eb0a4614fc3ee879f0346020407989a106ca44fc4bd81a111ea0ce41ba838f06b20b444d78713205627bc37040f380fe13ac291853f0faa3bf43e985c10346020429c80f3104204ec0da8933068e04b40a9880d09560184035868f076a1b94370871314f214142ef8a39082a3e0c21f84d5237104ee0d0807f09d6148c29f87d51dfa068c040859d13d903ce03f84eb0a4614fc3ee874b0f3e1f5477e81a3010212940bc834b027603cc0d089ed06ce3ee409e853b071e18641a68061057a40f453c8371091a17648fc867e81e7020403f8539036a03cc499413b869613ac291853f0fba1e7c3e8901706ca04fc19a838f03ea1d4a079c17906964afc034838f02b20d8409d819d017603ca274d2f9071d12fe27585230a7e1f5423bcefd0b390fb605689f2869b0d2c42641a3894a0df45d389168313210c0d140c3888e432203fc74f00fe030c49c834d13f206248148080869b030c844893880ff0d3409780c3127206a44428887015a0284840807f028e21bc52892a502f20e4c1ac835d05160a7466f881c87273d3c23b91ea869b030c49c81a90309030e06189ad20e6030c4d68885110e02041a689f907262a0419c92e9156642f43ca875d071e05e4168856d15610e4e1a689f90102) (ReplayFast.packedGroup 6 0x2a2c051815906e20d8c19c838b1fa6187c5a345d38a06131e0ac8a8b098e2c5458684eb0a460dc47fc913f142d131e263835f0039131e37086930dc62d6c28488e90c1e3c1c30a84c7093230546cf89971a2e05740b485d2932f1b8c80a91fe898f1b8434986e316b6183c4748a8b098d242e86c835c86df1c54852425d84ba0dba00cc90b0031263e12e8f7c878709741e140f384ba03ca06cc0d9003112ce2598018814f029c00c473f8e7e006243bc25d10ed229e453801892f709745f0497384ba2ab2178c25d05e125964cb80189297442400c4887910e006249eca99003122be45780189163097445847f184ba1fc249cc25d254924ce12e91d6923709745e348f584ba3c2233bc25d0ced23c612e8f2c91df36c400c48eda4ce0062475ce9d003123a6888801891cf09747b4400f84ba003a468c25d1781216e12e90f4909b09748f547e784ba4a7a3c7c25d220115be12e856e8f1709748c341d184ba0742089c25d02251e2612e8f608eb7431c00c425384a600623acc25d22951c2612e90f68c430974384461b84ba3e2a309c25d1ea5183e3ad80188c0b181400c4285850a00620e5c1cb0031182612e8f6a84f709ec00c428185020062141c283003109fe13f8018816302c400c427984f2006213bc2770031095612a801883ab09740ea42e185c200622d1c60f003112a63098018887b182400c43a391a20062193c2e302b21ec47e78977120a0dc409f86a512ae0d1c3e6891b1f120c9c1af8018872f415c258433386ea20d2057c0af00310b8e390815991d6056439f82e306660dbc00c86e3122e0d6c80a839711b10dbe37186e110b644042f7858f0ae50cce38b815885c705641b5815906de2d240c48a3306e20da40a086a5015a25cc1ac835b05ee4b548128b3f01820b8c21e8333066e0e8a21ec36902821e3a171c1590e7e0064171828d11ca1884659415982b22d247ef8159169223ac1de43a7903a3fca193c34112c90566588832713b60d1c0ac8019074e28cc4b28370874f05641bbc7e700310c9e193837687230ce485e902e86ef0dc45198b110672056413ec96500310566588835f02b1063e3c5836522390566588815914660dd478b89db220a25cc1628371027e0d041c88795202e1c9c5888b4906ca1a946c8833281af035c0a4c1a102921d620acc371031e2c444ed8341028205645a486a50c350566588827d057e0d041b188e911da0ddc1ac82f725560d040a083630f2a1e6479f90171dfa4a8483a832f066606040bf85a3009612f48bc8157248a056213ecb111c924ba45a4418f86e22c440c78b3f04fa0e9c3c487951e7e42f4950843d169109f60c78b3f06e22c441b18b3704fa25cc16284a9071a1e5485e9301169112a61af8b10874f2c4416280ad12e5063e1b8814116220d8c1d38973058a03040c78f3f0f2a12a23c4cb1106c612a61af90ca874f09f40568b3684fb2c440d488eb074e29c4669843104ba0d7c0e3818504fa47ac25444c799fe172c6014327828a23ac00840b78e2a1c5c0558b1115161c0c5868b15208a0dc2055cff901561c5c50b40ab8e06028e0518a37028a23bc008c7d9026604bc00840a3816e1c5454585091ff2219c5198a3109d6148c0c28133025e02ac1a883a700f2246c3fc80a300320d7c2638361109902ae38a8ff914662a2c51889eb064e0dc4055891b1df20b2c3ee879f11e10c9e05b8ff9030a27ac1a28133024a00647aa82bf06be071c47383270f121e5c1c4836506e1239e17b84a986ba0d641458dc6835b1fe43ec40b791ce1f743cf80b7033e06a448d80191f660ce41b840b7833e06b447387d30b8206a448d88f5059627ac0c18a3306a22a2c518852309d6242c34786bd09520ed47e88a210ace02dc514490b8e3e0a1437246d591021b5247ac8e70fba1e7c1b888f186ca4bea473c1ad033e28cc77c8a8b1461239639f827c8e2315f438848d59d7e37b41368e62908730b46c38d2304da354a3acc8430eb1034e42180d287e3210c1f848d1908644e206fc84301bd029e42180a6914f210c60848939086302a447c84320d520de4218836901f210c40747ef90861fba404c843101122364218b62910f210c54f4885908623c2441c843114d174642185d09103210c51e483d908620f237ec8430df921f6421906690df210c837486d90864102429c8431295214642192968987210c261484d90864302420c843210120fe421898e906b210c41a47ad90861eb240ec84323b9201e421900a9003210c84145cf9086173a1dec84307791fe64218fae8fcb210c7c746af90861aba3adc8431e0515ce42185728047210c011475390861d6a182c305112a436444c474f8e9e38141328e508e9f09c41348dbe8bff1d3c6f785ff1cc91d3e3a7826b04e23a023a7ce0504de3732398cdf51c1609bc6e8425184a2006238dc8e706760d141a489b28de31bc438f45e187d21782378c18311291b7e5ae8f4e8c83142436a461789ae13747a446158a66125460b460d9a5e09946a645f997662ed429045c390861f947c7456d9a36366229dc60d003113de879801889d302dc00c44bb9336150a16dc2db00310c0e17f8302850f0a1c468801886af070c1ab43c38d320f0a255c0a30031117630a8018887f3c6c00c43ed834a06121e4c7991dfa1e547e18f3f20ea12ec82443c39e92))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdac1ad400f84ba0ba4007439d88260f5406283df1001003e1cf800f04ba0e7400e8039242a0e6c80a860d0e7d0e7e007825d0736061212ec25d03061c5c881425d801e1cfc45b81c101360614889839f1956238c12e49c7977e09ac5f248b7a02a1cfc45b800f073e236245bc73f202a2b02007c00f0e2e1b82007c6dd15261b7439f89d30216003c175825d202a22dc4e3882f0a41275e4178f7e93a71b747e249c78a3a2f145fc85f904ca2f32228c14f08a118ee108863a93633dfc7a492a2935f029401149ad892a222a4d5cb99170209c45c640798ff2142403c49a387d6341c0148ef69343351c6c182651a4d2676027808a93373a6c0fd8e24933337ec1388ede92f3349c6cc82711b05256e26c84d50946266a49acd211aee09c46b749279d2e3a9c1388de08f0f102c35b8786916b32dc45a8271124d222e445893504d209c46de49359c9a09946fe4929987209a4624492798a232da492ce391d3209941f78de2922b394c76682651c1123fe41a83ec916f17b4370858f25451d3e3a788b68a971fec2a548e3801a45ac7a78f149137006c0068caa911b352c0ea800d1e9520c637086930d320f6445985c48ad7158c2b547f786ca0e3c3ca879d1f863fb48768fc08fdb142438985d11e4a15ae2b583d88eaf40ac290809f06b51c6608681848dab027c89782868d430d0480745c78a0245322cec18500721e2a2a8c5ef25450b8e38182e28a9f1a9460f452d8fee0e3a281c1f715d512ce27484b289eb2d6c36a43fd8e26171a199c0290665068e27781a281a70684069422384462a3a03bc1a900ee1d4c0c241c383861a242b941dd82120772071c26301c50ec60fb83b0847708ec1fe44bd8446300223bc4dd11190f6643e86e283230f640c8871905ce252c162835f1cd90f6638c84bd1fd2123c4ce848707b224443f68941096211dc4d143d98e3212f427a8fe9091e2674296848710621fb4258849b0a06245448683d90d4a04fc7fd81a28a0713d4281812d0aa1140e6498942897b3fa4247899d0a0614b424388fb11e620c43f688ff11ee12c41ec86a50282238c4d141918e323fa42478503090e064425e88fb11fa1fb491884b1076e14ec75d44bd897a0d9c0c887190a06153c4188999193e252a2a7c2cb097a0d9c0c887191fd2140c2a7806d1062272c83e8345205d153e16584bd06ce064438c85031fd2123c0488c8b18da0a5c61080c11342272c5ce8934897b064438c85031fd2123c048899d11e625e44c0889b193a2e7464b41918e32140c7f4848f133a064425e89ab0a770d7c4a544bd9fd2123c4ce8911121201bc243891321563b5c25841918e323fa42478487032212f44928927215632a225ec13d06ce1c647f4848f090e0d2c25e90750a1e146429d838f0f2e1e643db8efd20d2256c93286e28a770afc475451b8a7619f225ec7571dfa42ac2ce84b083230d9c41884bd01824b1c79f879503220d2c93b419186ce20c425e80c1258e1d5c77e87191fd214040c890ab0b3a298a25ec7191fd2123c4ce850311d6153c1b3813d097a24a453082c5206912f609e836706960afc1c78f870f2a1e6428d8fc31dfa1bb483484bd176e25722a7c91506be26aa0c8c4f5027a153c1ec80c10d4206424d5c89b17d5268623f8635212926760d28f30914f229c632499b80be008a4cbcc4519a924ae49589971b7209c471d499784ca09a46f2498b93162e945dc826f175d262e4c5826b04e22f7a4c5cbfd04da2f4a4bbcd59194e03b4618493580da3ce2482c9051cf1237e49a897711be30ea4bbc26d04de310249acc6b189209ac640490584e2372a46fc27118c5229e1358c42914b09ac6fc424f8bce025c127476980921da494e4863825a01d2217c461085d1aee94786bb02f521661a8864082bf057c0b685ae909707fc634468590fe1a141048dc49093029440e47f3976a2dec1928c12822305bc08881b48d0b083c43f460787f620da2ecc9010369171e17685050bb2123434285c70c0e1804447475590b232bc3258c4e8c2b220445245d38b6615ca228cfe308a10cce2bc83eb11bd06be0d789df0e06212c171c3bd0dc106be0d789c705c6262c199835f06e209f619c827c86670b8c4c581af133a271a158c2b10eb50b8e42582e302b20ccc1f642e3a1120dd421f81af138e0dc41b2890506be06bc4e382c5071a1e740798fed13ad06be39f82e3122e1c5c0d786e10dc6218c34c92a30bde18841ae42e38312262c1718639122d131e30f836706be4a2205bc61f06ce028c1c54019a0e63f3c00c80b7098d00667e78b5b00310bfe35486ad0267183c37240198c2a0064051c35f075d00662e9815906e2185454580a3003204cc1af833909d2336436d86e505fe4acc30284a906a222043aa849925ea3a8c5a38b2d16751b6e86c875a85ff174c051861500320d7c17f81330dca1fcc0c1830485ff056454584e919b20dc436086c902d205ac3728283050a324497a8a748033174c0ac83710c2a142454580a3030a18e466c835f0162130c00c82ff0d821b240b786e525663e0c6ee8c5525ea29d44bb806d16550bfe28480a302f60bfc37282850db50bfe1b883630d261acc35d833905fe0bdc96a82fd075621244bb907f21422d0a00cc0b115160d4449a8e7f114e022419c801905ee0eac3478b471676159c59546158ba6) (ReplayFast.packedGroup 6 0x3d7400240cb830a25cc38b80cb112608d411c890f234211345c88f48921f1c5c0658893045625cc4d58b9b257a25e2065c0cb10861c2437280cb92e6111c80a80c98f4214845c08b8504d62e32001c0c90006032a485c6970d3e15ca483cb6704de2db2482c26f04d233a202ac09900a90986677826119ed240e75e864b1cc523f67338ec70c923b3247cc30b1abd17ce2f9852091ef061408f90dc8e631cc4741477f86460c946f847318e6209c41368e6a8d2b1a5496546d795e204b44e0414f806a053a232c53308c919d62f283b08ba7135425085d28c0f005400684a30c0e02320fdce1d040e07ea314c4f31fd518960d782d103110e2663c8c61187d09d613a877f0711175611a88928b8f01241f5802915aa01ca266d2f50a1e189223bc675046e347a184c497204a1262183c30719fa0c7c6ec430786120c1c671442589d21b7478283c393162eec95e83c48243057c181871f1e9e128c05684e90b8e109444983c3024214c495e8a428243224c0af83030242128c38f8689030a2d6c23b858f0baa165466e828d05162d740da8fd1092e3aa223bc4771012133429b86d718110f0e2b18d3f0dc613341e145c782be0dac1d2902d03060c0c38f8f4f0946007437183c316e20c5418f8bac8997132c2e383030e3e18a444d8f4e8c53171c08581848b8f2d6c0c180390b8e0e4c5a790a521bd171e0af88930b3a18a43c78621169d10962e380ad084a23ce26a9024884b2a24212815f0dc6301490090e711c30a3c1ad488d842e223246ec89310b206d246ac12d0311231e6c08d89185e36146a981b31945224e0af8d1e911f0a0c371482b8a120d4469f430f861e3104625830b18790c3e1878c73064231ba187c307061e32123c6c2c9058e02023bec2cd059e020232cc1bd03820a1a314ca7d05b50f1646a890504de09ac6fe4397810220ac17140818102255432c818909e60e5c09283c5129e24fc49d8efd0faa45721e2c397024a02044aa8659031213cc31484b1078a254426287d51dfa24ec49f43978c520e5a32cc629151612c2040cfcf06de0204258462981023f3c4aa84eb12b2148c49f8ff9227e243a29fc13f0c51020632c80810a7d19ee1ba827c8cb3062432c81a50e1a1c5448789590dc21a3c5be893e81031f4c2e080808a7f3e9c4aa8523031213bc29f4081831204b427786590a021c5437086e30d1e43ac04089508cb306244aa8ef90faa3bf40d1893e89371c1c3714257a332022a034c2570936258c03489d08be300ec43b45d19efe3d24607455f918e24a4138826518bd126e12b899f00de06221b4caf9018228420afc15f0e260bb62ac855d0ac221f42ad888485d7112c01e921485cf3b447658ebb1c52408464342e183fa34620afc2e102be0d7c3898c2482bf0bac17385d106a617c42848b5b11260b843be815f038e29144f2814105d60b9c4dd87132156297c52c856b06d2126c2758ef91102157c44787d50c5e1e320afc77d05d60b9c2e883530be22d6c449815f148a27944dd87132156050437086e314be29642b586c30d6a1f9432c8369093613ac77c878d0fa9057e0af86710cf21b8a0afc71305c20b9c0ea82eb0ba20d4c46e850916b60bb42b5855f111e18bc0af455f8cd6220c373415f96b615ac4408bb3176a1424367888f0cf61a4c30586211bb20c24671816b02be157a3bec2eb05ce17441a988e10a120b840ea8b5b05da296c0e3902b0e261b8c370877d0ad619ac32c86710d6a1f940b18bb51766303c1f08be291bb37b433c8df691270cdc2e847ed923e24522e8cb5b0e261b8c17382e10fda1c4c17682eb0ce218042e888931d420d7c46e47ed85d60b9c3f6871a91c703d43a387d70989237604889971e7122de29188dc904b381c6da81fd189907ee0fd8211186d175e76385d71d690d2e0c4834b06822482181c30319f10df61be875716e60c7c5d4475786120c1c5b746d784721b5a390ce6118c639942eb8e148dbf062409e813f12190ef65ad83bc86fb2fa45d7830d16ed09f641a818483130624412890683130624479827d11f20df436f87170dc618e400746df84fa245c47c437d84fa23e4390890284fb0624479827d06be0df4481853103221c5484e86e3180e3cdc30d437d86fa14e466581b5058e363438981ae831309f40c488f911c61b7c0d782c711ee1a941b288b71f8603cc37684b10a1a13ac1af88328dbf0dd41ac818911f214dc13e87130dc21b7c1af80e7180e1d5a13ec8f7104a241c13e890311fa0ddc47948fda17a1f4427484c511f909f641289070e7e23e43e6827d11e523ee17b83390755209641282e291c71f3448148b78fa23be4262915d096223f41e288fa90030134011477d9f7e1b840c2894b0b3a242a265c00f0dc50ba61d6802d076642143d140a78aea167c07140439002010c3be82e9093a10b435e88e880872004174849d085a06f425184cb11c6010c05389f503b5010e1748043093a10b40de88b691c71274174844b085922de30984a30996029422589f5004520061748fe3093a1174216477d9fc60ba2392c21b0f1118362558022873f0e7c16582cf16190e7e52c82d114dd0ba601d84d509960ba420a85df229d0ba617484d50996206c2078109073d17f63be858d8e4a17f21cfd26d105d0ba60de84a3099613a401d81cd11ce163490f89ae84bb)) (q (ReplayFast.packedGroup 6 0x89474d8399063232fc68742259be201146408003052638948c2876b0ec2103475f808d02021dc43e785a11da23ad4206871708ee3b1c2bd81dd87d616fa080c44b007a21da022c003008a279475f80031be210345fe8bff020208d42ea8d0f00560a4c1468e251c861c440ee875f20f23b1a10fce6705263892022ce9b1be20e6418c8b5b1a1e047c40040039d7e331c0018e67008a32040768df10402009c0238287081a2ff45ff821f029a16c40388e250e6e1d84046871d044a3ad474d81b306363b1c76783990b5617cc199421f998e000c7338045190203b46f88201004e011c143809b081a2ff45ff8189043e1c7475a81b31d8e0b7474d82251c4a45dc3b4876b07d21e941758273807209ca175ceb5081a343c09684b1074246f42188ed10ce6126216ec1511a1e060c6c342258006399c663804519021034143871d1d6a06cc76380ed1be2080411282dd0e1e24ba16ec40d0c8627943f8421f9cce0804013840d011a1d943b087390f0a207c16e83e90c86477c2748498811b21740e48ec718363ad2022c0031cce37c475f808d008a014471281eb22ee1dac3b0821f03923ad46c3844b0806486c3bf421f80620baa046cebf043e00c40018287198e399c6f88619081a1c3c763867d0b360f04198808c8783080c2bd840d07d21214201917f12e6155475a43318cb200c47338df104060a1c04d840d0ff2343c015833120f21b942128caa86632ff45ff875f0afa45e47128319044f117c74d421f9d7e00c40018e671be2103410f81e90e7a089c0288ec70af60bac27483311d6a07243b387cf22fe0fa41e0473d843e07a40188003050e026c6638df1081a2ff45ff8e25009645dc3b5876104e610340e48eb50896100c1e0d1df0931087e01880031cce331c6f8840d043e389402581eb22ee1dac3b083c103923ad420189a501210f0600182eb850e026c2068bfd17fe09ce95e8caa843f00c40018287013619642068bfd17fe01448fa908700461024063c1432475000e6638df1081a2ff45ff8003190200c406382771c8635f43bc87630e5a3afc10f82731c4a02e48fb845f1d8e100c74d857b1d6a081c0178ee8843f07a410f89de84e72ff45ff917b043b07b40f88e9b03ba3b1a063c9e50006320420685d51d3637c4755831907324364687400380c2331c4f28df11902009c02381b700063afc6c381831a1e031c13b8e43012e35f43bc877b0ec61e9c42e8ec718363ad41d6858503921cbc03681290781031e6f88cc7190227946c3840d1126031c0c18d0f04e6087418c8e9a84e7390c0f48cc71c4a45ec4f8876a818f07a40c18d0f1d7e0af42068bfd17fe091c17582731d6a1e0414487b91c4a45ec18c876b1d361e9411b85211d8e175c20d8c8f0765000e6f88027198e011c2068ed123be27b444981e9018e1cf4023840d051238948bd876f0e721d040388003029a061c0da8d868e7b009c023840d08a63afc33c82eb092e125475a83e9086227ba063c1e91be2009c6638047081a390c39e8431018e114c75f86790896125c75a83e913df16148b140c7812e011c063473d998e390c04b804713de031e063873d13e33dbc12749ef881a114c4d686791d7d27b6206827709d2390c93f84531d7e19e424a49eb9126279638b8ed093bf45ec71249db8f1209ea4ebc44b1d7d1dfe767877f0b13060c68743338b12070a16ac33305a916c60fa80490b61239e08c80069183083c1008ec70f1237c2206c40d1d7d1c3e3398ed086673b1c1998fe31d6915a62c884490ae64a8c3ba866d118107962c781e50ad217162f592a28ad31c242238183019113765d1882f131d07960f287090dba070446c41e583ca1c2436e88d883cb07942f787e483cb079436e862f0b89079630580390e12163c32b866903ca137404d922489bb19a432b85650ac600e46558481181e137426d8ba30b660a7438741e58ad2158c26b84a3105e174c04d81e48bdb2d6c2b945eb908e18142f7855b0bd6043c2f68f7f11ce2e8a2f6c5ef105d17ae4eb8185007217b442386030c0a17ac300889b178a21dc3c889bd1f9e43724ebc8470bde18040868bc513ad211e302855b11ce276a183c307108d276e2f685ef0bf22f2c60c8f7e93a7347c46d49cd89b6333478649af9c063b141328e4e933f26d455b8a01097e2b1a4b4c9cd1979235680a86099e0a1b922e3c03b1a9607a47f18f79150618246c18d811b0a03ac07e8109118e30bc15085c71a69182601d8609202a3c1446a855d12d20c2c1918d4f132f32fc66849698076182480a8f0511aa1574137830b064635a465f8cda91ab362c6d2826f1abd1a1601c8caa869f0d3c1a8889289fb13f489484c283f72354258406783f6019a1c4c6850711019e70e806712d230fa033c20900cd16362ba85e5041a167c2c69256900300c404c88008a57041c44942d785ae14aa4acc22f15c1007e29b801e92ab1104217401f803e06724a8c8b3110244cc2b9494b89a22a1a265cec104e237fa090c12109951c76225803d0f1515ae04d8521257a498a247c48f08fe427438a8f3d0dc61a642f7844d2545123e84e8fa7021a1c5437186e1089a226c7a7835c88ff2d6c38e86e10d3215ac84e847f0a023cbc243853111ce123c0c18c0f1e9e0df2247c487091e226a494c7150dc5247e255881d0309245669f87e4921f) (ReplayFast.packedGroup 6 0x3343898c1c819b012c0418e67058e3b4431883710006031c766408180063b34768840d030e06d40408ead0dea012c0418e670f1a0064063c6611d7d020620680831cce012c768802500063b3406680c701020d9c319894c81031c2c04040cd881a00941b18396818f24fc16383708107000c766807185322382025c40d00063b3476884e91d7e198424a8461018d00960b284e900e2331c0128e670206059413d8e43012e3afc0768c8100063b340418ec71b0e477c768866113ca103424a849922ce114c1f48eb50af20a8c712804b10761dbc3a080cd030e04444cd859f0fc21fa42df41659d7e00947338071198e03b464080031d9a040c0418ec723be3b4433089e5081a0b0416487f10432389441d87710f9e059424c83e90aa5059608180251cce01c466380ed190210344f280031d9a3afc76886610fe2086471282c901063b1c2258eb50af20cb2081c0031d9a009475f828701362554063cbfd17fe1482038c40d00063b348ef8ebf1da219842338bfd17fe4af2022c2a7050d00964f280c71c4a000c766840d051e390c6c38071190201240818e9b03f205d44498173045a00ec76381650b3e21dc66381831e86343c3b7802502a21ce403a83e907d601120b9cd87020605cc74d41759d360a040b9cdf106321622081cd87081a040c0b986c30efd05ce0388c81081a040c6f88d87018e3894763816302ca226c0c18d0f064a3b3c1868f4f1d1905960388c81018e389421889d70bad058e8b8885c82273f3c0d74103845205d2038c0031d9a01c47688ebf00c2361c0638e25057a000c766840d0536040c2a480f5198e224c08987470e9608ac76387d7101637c43268b6122ba0562081c2811be2000c766828f1c8610345fe8bff0536331c08181630122269475a821d03bd058e20584031d8e078475a41039be207a411a87e11d361d7c75583190392343c75a840307a5031e00182951d9901c63318ed0808b3d9c75a40039d7e000c0b28e67018e320403880ed198e040c0b18e25042e086c1548e9b1d8e3ab41c1804504f620e4721878302d3179c7af8eec808b000c08181631c4a086c76380c719020594733807101da331c022840d0be204042188eb51a0e15e41f5834282c7031c64081651cce01c40768cc7000610340b185f1020210c47bc85d682c7031c64081651cce4a743b58f6f000609ec6388e428207031c64081651cce361c0818e25253a1dac3d280030b1200ec0e9872903b63b1c75a89a91d9d040e00181cd000600ec9028ecf0206361c4f28045030613a48f88d0f0e5229642538eb48207031c64081651cce01c40768cc71b0e0aa4756805713ca2ff45ff83831d360d4c0b18173247501c66c389e5018e32040b28e67008a000c20681031d3605a449183831d5a060c687802502a206242d88e250552331c023850900e205ec39a829d09ca3d7c721859703aa35f20b4c9e502ca18640b481b3081a020447e89570e0a19f20d9c1b3000505a60b280030c3205a40d988fc82d3000c0b481b3843638940818e9b1b0e031c64081651cce306c0c18eb51a1e00a40a885b082d3059473381031d360e0c75680c719020114001840d1d8e090c1548cc703663ad4225926d1c86025c7f191648207031c64081651cce01140018619020608c410b88fd1c4a4a742be878305a9040e6c391db008a10344f28923066e361c30c8ed1125a040c0da818909e6150c3ee879f0716248c49083650d723fd44984103808a10344f28923066e361c0638c8102ca399c5fe8bff029a058c0b48173033e343c484802505de16c44988e250d564192063c003006a05940228619081a077472181ef018e38942d0810304663b1c47e820721a6269475a8579043e1c447a2421f8006103401a8bfd17fe24ca103c1650c32000c081823311fa3b1c0638e2503de399c0ee8e430bce011420683e90806081a081c0c71c4a07bc02681651cce077472185e7000600d40228619081a040c1dd83e908063b1c47e82079d6a15e41ca83b1086217c2063c003037a07bc400804d006a10345fe8bff04321ddc8fa8507018d07be0b281dd1c86000c01a8e67008a10346638097256a389410c91f5147e0fa42018ec71d6a15e48bf87e91ebe22c48c041dd800609ec001803502ca399c0e88ec70b36077411782191d3638940f78cc7040e3b3c2bb87e90afa3a244694207800600d442d41ef800620ec3b887cf0aee216c76741dd9eda000a0b2c045000607bc115822d042a32047638e250b7605948c287710f9e081c75a857903b9081e7f1800283df2794001840d02eb224c14041658502000a022c00302ca07a4206804482cb07a40018e6702ca320410788c11d8e09ec49e4165800600ec73381e90c3210340b287771c4a07dc76389db04ad05960f78e9b02ea07a42068003007605947338bfd17fe081c76381f71c4a014491d420783de3a6c206800300762ff45ff823a83df399c106820b03e63b1c64091931c4901164f58280800737c40018ebf008a07bc640804d03d22ff45ff83bb1d8e07c410382271c4907be10081ef043d01160018045050e3afc5fe8bff044a0b74073856a85bb10345fe8bff22ea118c290422581ca15aa046c29f050d01166f8804519023afc00181b7081a0a4c1468e251c8616848c285e70ed61d8404681011d6a0eb42c287cb0d0e))) (q (q (ReplayFast.packedGroup 6 0x13cc81b8b2115de20441a3925d02a906ae46282e283370d043fb4195828213cc1a091aa82fb199c3348ec481f71c4c04240d79912079a051c1950565021604288eb039a23ac0af8120810b028c5ad80850cae057c41840a3810a18ac3178b5b110902162ed815f16b619f404286ef152202d42ed86010d262542042c15f0bb619f405180850d8a1b82051cb5b0d521ab443e408582be176c33e915f0d9e1a0c5ad808508fe40ac300869307b225440d983e509b60f7487f8841092102160af85db0a3501be03781a9030a01bc7e78085113e282442a81a922b2281c29184eb0a1201dc092875302fa02b4501869d140205241ef841510d606aa037c0fb0146087404281a10362282412180d7031601bc503869b22c21ca4378406f801e08a44be84a51f423be445b91a50d1e1f5c030806f06be259437286e1100a267c22e83710bea43bc381819b141a3ffc50240a3843a021407d81a112fa090c06b9057140e04b40518d0281f7003c1a980fa82931b240fe40fb848606141d780d703160afc6a88939001e057c1b880850316087c4958175021e14ac07d85eb0ade246c0a48925073a16dc500421f801e0a2449a85ef015a14ac48d806681af003c042889101ae27fa042c00f010a087c3d88abe843f4ba43d8800f010a189c0c58229043e0dc459983af015a0d7c0e38ad30bf609d210fc7130a76057c7364085810a062c1138b5b015a08a411d824304ae13cc09e91ab06c240c41ad8ad704a21494696812520ae087a12bc2e3137d090e007871a8477003c0c58085044e08a41b3861f0e360e3a114c2cd057e23ac1b8422796b60dec54583af057e0e4c19b821f044b0d9c113421f95ca0d7c8d24085801e062c448821f010a0dec561421f801e02b455c85251366087c55e9057024a1c6c696421f831608941b887130dc21a3c10f4225801e02b455c89b30a4a04b42798d2d19f6203410582110d1e19442fa86e4810b003c0568ab9112206a48ac807701520ebc0c28abd024a1a7455b87bd010a0dc455d82c30bf611547ff421f801e26cc38d8e2a8317087c49088710316035c4f1418b801e089410f8921149e291443882e314a6187c1b3818b057a4bcc16f418b801e21c410f8921044a293c11482e314a608ec5228371015a292426287d1031613044b586190176292c20c846f08da291c02e83e308560ad44298251149a21e416384428477003c10f8921044a293c1148a4506e202b438c8a49024a13143e8818b098225ac30c80bb1496490c523869d149a1a6c09bd161026e0f9c3724229843e24841128a4f10e2057c38990ab07fa20c45268a47091229248138566843f0894527821f14a640c4393870306c2278c86d90a11495087e10f822906ea278a114c00f148a08a41628225149e0d7c665421f801e087c075822911262914162835f1cbd087e00780eb0452224c52282c506ce278c1af821e845308a411ac361087d08a60078229148a23ac1b88347001e08945278a4513222a2c19a8a4c8453003c52288eb06e20b441128a4f06ee10fc4f18361044f187c1c74225844a1f344f14225844a1ec44904225801e03ac1128a491f9e2644522870d0e2a294c0c8837106de06345268a4b24d2291c048923110bd08960078a45090e02b41b889210f9a278c386909d14a611d40c68a4a843f354c007819f043a1c6c72c421d801e0d4a094c1511aa6060c6784127825233c2039c2870076000c71780970376318c02380bb00ea01cc316818319e2473c093877910b6463a066c0490199085e0de81c102e907f636186e08243012c0f0400f8e2e048448b81fd0e7e0e6c0418be703c23d2400741e1842e076e0ed81e11bed076e0ed9220842f39b40ed8e8482431c5c549873f06d60e9438b81fd030604820fec1fd11c9081e1f78a7683fb0dac56f41f985923e5a0f7c807110221620f0c26d000507760ee800319d6098c67841df9c6e098c72c41dd920a09820edc26f0699076625189b083a73af472582651bf505d6056817509d226bc2268cdc82eb13a40ba81d3174620bc7a441d383a605d436e86110c0609742748447089e123c8b0847716b60d3c44081d9007204e408f8bbd1999076618892d5030a148429b88dc83a713a40ba86dd0e3e13740ba86dd0e3e10ec08f825d09d2224c5ad844f007202940c1916100f204e20bac4e9111613a40e981750a92113453e41d38c1619e4143417584ba13a42268287105e29f42268b5b01660294220844b0d46409424b850502e906ce1f0863c82eb224c90f802302ea022437281b50d66181a0bac9cd099105ce22684470a9505965e585f8822304446f083151bd9044618f8bdc819b07f44d1408186560762000c59f0ec61cb400090788097040c46c8be7019a020c02586830c6a257a025c04b010623645f380cd0902257a025c0cd0dc2226c025869305fa0202081c8d90bde070444186e08097236406681110cd2012c11f810912e5012e46c85ef0096078c0814111a27a012c46c85ef02070bb40e186e0819b168c063cbe71e92020e4e38c0681031d64025ce1103ca339a012cec10bc631f47608e210752398a001d1df13ca361c012840d072e3b44381804b0106399c1638ed1004a000c38983268007012c0418e67058e0204768802500063b3420680cd0312031c05540cd8096020c7338ed1081a) (ReplayFast.packedGroup 6 0x112c01e87fb02261354251849d02ee262c417813b0382026c3728893004621d403e91348277044c09d8177893a010c7b2413b889e262c08589aa8227113c22285211fc6057c5dd40f39506210c2e3926c81a7104c00840b78fca1b8203fc089002101de289849b0e0e163c37e406f9a2219b459a4011a5d2004403780fb165501a63508ef480234ba40378077016e034c7e789d100fe258c008812509d206143e0812d164d0046008806f016e034c7e789d101e62b341b1813f068201dc46788cb01d60b441c7852d1f0e1e64032806300d205fc0c08efd000e0b6c12890e10ef214042778249164e12cc6a040f380de2b3400880b701a63f3c4e8834100ee233451181a511fe0ebc25580b106c2258c40782d101761d2407840b780de02dc4e8807f12c600441688077159a03cc09d8a2281e701bc15b814509d22c9c66c80bb09d61f1a05bc06f00fe258c0088077159a0d041948377144501fe1d7807780de2b344668011058e01fc5118363016e034c0ca89d101e6258c0d480a122b202a403b8b270f5a29441bc8a6681e701bc00880b700fe288c566813b01a502de008806f0fce01bc3d8801100fe288c7e789d1159a0d041b182c7070e1e543cb8f3f0f6e4a8477d80bb0a1e14644308f41163623cc78c407f80fe1f34069407f80de00443f3801100de0b1c56688cd00fe09f40c28361024a2bec4e8889f016e258a03fc06f159a00440d0819f12c627441a0807e816f004403782b7066a2c9a037c06f02ee01bc089801101e6034c05b8185024a05e4500417781e6034c00880b7030a04941a0813f0c5101be00880f300de044c06980fb035e26d44c083390c3e089492e83af0c49044e05b8b5b0cf503ce7d380b7833602dc0bb80f30226190c0e34113802206440cf81a902250646008898103421892079c00f002202dc0bb80d30336053427980fb01e612940968ef90faa3bf48708371058e0ddc4cf40f381f6053405b8177033606445108b2509f603cc2594191801e0044163837703f1044e48882d1144102de007801102260d1c0a681870322034c05b81b4832307f4089801106ce064438a836f0dc225c459241fd822600441b3819b05a207f40d887150ca507f6007801103360b1c089814d030e07e61d781b4822700440fc8113038d07e60cd801105a20624037801103360b440c480d3099a26d20c4c1b11f9e06220cdc1f90022066c4da86a506ca0ce41c787950f3a3f0c85e8fed0dda05dc286854101a507e60088fcf00dd066e008834703f207f40bb80d309e6066c50081a106ee25041af84ba83fb00441a38367044a39241c780d307920dbc0968ac683f300440fc8191034a044c5108e4906e107e600880d3038e13cc1a387f701f60dc20e3c01100de03ec0d7418f825a0d1c29641138322044a0bbc011032206c40d28fcf1222260451082d1091e00443ad8a0105ee063a09bc3472165030e1418d60802f14c430d8549030a00e49354011801e005c578869b001e07e40698011002e2bc415b89c109e6150c3ea8efd2596049449d8ab6802f003c0fc80d309d6148c25280111df21f4c2e080170d1e12b409281770dad005e00781f901a63be43ea8efd0fa207f457b801111521b843898af5038e27040d18ab68023087c81b821f002e055400781f901a604dc4a78aed098a1f4c3db852509322bd410f8a0f07723d040088427083642e200bc00f03f2034c10f8535141e22a431c80c3030a1a3c092880d15e21274424869f0d2e428c00b8700843f003c5078af703f2034c2668ab6826f003c50781fd15ee04dc00781f901a62bc42918743227e2ada09bc0ad0d3604dc82b41fd801e22a417141f9891e003c38a86e10d1e1b8c0fc8aed1f9e27043e68a0f027a22a4302850106de2bc429390b3066e0d2448a8a5483f307e423a909c83f3003c3e68a0f015a253c2438af5115200440fc8af703fa0b2424d87070bea184430186af0df21bfc30c880283fb003c0fc8af70e0e23a20fcc00f0f9a283c2438af5015a253c008861d03f213a2037c06f0dd203ec00c8b5b01a607f40a282b701ba02ec5638459002107f603780d3151628742668ac680df034c5ad86e901f6006477c87d1038e13ac03781fc838f051406e81c683fb07f4500894106ce0cd20fecef90fa20d9485e8335122101be374801916b606a41d780a9014201dc16387ad1e22228403783370fed071e05d8f3b002103760a285150fb203743fc41ab8e12210a069c00f15e6034c0d58a1f16523fe41ba89cf220a25841bb86d1058a0bdc564818f86ca0d0409f818e8357071c0d589ce838f2ca41b388c903fa258405680fb075e0e4c58c815906be0cdc1a882c70bf629940e3827483fb07f43ad88fb159107f61b382c506be0e343ca90bd15910736058860c83572ca409e8ac906821a941d58f8905ee0d7c3ad40d391920b8a008c00f00222c7c57780d30e1a427438a8b230322124c24788e881a700443d88b1e802306ac50d88c501a6272c008814481a7003c0698b1d15de208456240d3801e06ac50d88c515de0adc19e90ab01a6272c5918b2112ba13cc1a382d10fee2b120d5c00f15de06ac4e581cd16460d9c78e84bf151a416458e41cd835607344e541ab83fa06ac59141fd83fa470c66c92ed227e2b120fec00f15de02b427484c712b90736826800f027a)) (q (ReplayFast.packedGroup 6 0xcc402b8051210e05c40b081d90cda0cac5e281cd094648ea0ecc24700ae024c111818307de05e674b8ded0632342a02bc331012605f40f2818307de016c0ec81bf0a8a236c0a48bf917ee026402b80b109d203141ea85911efe008c27183dd02f2489a0ecc183089a07641a5c3d5068b1b7491341d9889a19b40e4c5491bb905f600880db00de052422686ea81270cc40f283ef00b6354c691817d0c5a08046178d83004e1134336832b04fe35140498d850af641e43af87670afa1f7c3e781b91a6a0ab46c4864922fe16f47854093866207946a9805b02fa360c336832b01621134100862d07de348c8068d8103920fa420383f90b062e3c5c686bd0d6e2a8c5ad809309ce047608e81cc839319b40ec417d86622e3c5c6803102fa1e1c6c1417d82fa0cc40488d831f9e113440a417d86620d146c083ef1a4636142bd81e51aa605f41f4834b095607243b387cf22fe36245c78b8d1b062554290434b83ca032c103434581b6100c6c14331866204140848d82840f081c5604331860a0cc41d7834506be2b041438ba3105e3dfc5ad834a86bf0fbc3098c8d021a05221a2c30506620ebc054835f1a960d121afc1c1075e028405480ad0bde0d2c5c68b8f06be19b407e8f070a4215a421788c686bf05241ce80da869702b40c1810d0292031406d83d507ba242c9134345875e02b44218183021a052482b92130dc90cc61d7878906620d0e1d780ad0d46199c2c3855086630a1c5d1882f0cce161c4d8432f89a6376a100c3ef0bd21b24100832f18c608146e3432f841607fc620420198ea377c1008e58860b042c0878d82858f237c2ff83eb1bd507ee2e283ae83df0fac73041e585ba0a0a0ecc7151809075e2c8844f075e211c95140d380de034a0becd2304063612037c17d00dd06ae32386451cc906966418eb707d63b220c5cc531c3e0fac7114157815a03cc1d7414988262cd400840c78daa148202dc157018e062c37289650292016c5e28b9282930cc4063815703161b94142828312ca1b8427481850072141428486cb0d8e471c439834b1ae5016e0ab80c716b606140c586e504fe0d7408f81cd0c0a13a40d28c0f07c600e406f85210952220414282830956013c273814700b60ad4217908d22c23d6c062863702920c120d2c15703161b9413f882e8317055c3ad80c721b206120abc0c7030a055c0c590d9169d062e0ab80c7030a07940d54157818e1b942f5818516b6055c0c5898f09ae128485a880710b1062e37280c70dc21c4c0ab818511a200e45ad84db0f422d3c08f884d02ea0294227828d004645842da908c82af031c0c288d105ba13742ce84470191031e1988157018e1b94370871303161e3c0d286210da1069606386e10e261b9419881570f1e405424781b50c42213a0c5c183018e1b9425c84b10bd60f5437087130662055c5ad84470166029430881a503160d7c2b28bf5107d069629b81d907e1062e06386e50c22060c25c84b10bd60f5437087130662055c24792e916b606d400c81ef06be0b1c16e91ce818f0cc40ab8f05018e1b8c35986bd0e261a4c1988157091e4ba45ad818b169e188496a81750516096c1468289051e2b443f285b3036a136c00c92bd06be25b20c5c0c70dc61b0435e86bf0e260cc40ab8b5b17760a1c4c585ff11e2096c3f2823d065637240c5897324aa237c1f5801083170cc40ab83c3018f1a6419881570dba405404285eb2546031c5a7833102ae0b7436e8085202a1a64349848f16b64a8c05b817510560a2c1468ad10369055e2748157034a07ec0cf8a8b096233642758155087e1d6c1b082f703ae062c0088395122644fc4a1418b83ae2a2c2588ef90fa213ac66c819f065e4be419c83451066243415e818a865f2a2c2588ef90fba1e7c3e89017033e0e3c15e834303162434484832f06a234ea0c5ca8b096213ac66c8509227e25ac0c589450bbe022445583db24f1075e54584b11df21f743cf87d1202e067c4b3891d129a0e5419c8379065e00441c7893103ae0af41a88a5c872b3be43e987b702a507ee0ab8539072906961bb88eb02ae14e45ad81b503130b8c00c415789d20e5c38681a503121c541b786e109621a3c0ab891d12ce04f4293813682af06241b784b109de1c54370868f034a3f3c27486df068e07ec85981570a4e1d344a190bd12250e5e1bb891902aa1d6c4ba88fb12910e561bb81b482a7159c1db868f02a50e4e03e8010871b0f6c008438ba13e00421c3c4ff00210e0e0af8b7486d713fc207400f801e17521b4c00f13a50d4e0078476869b003c5a24349801e0e7a1a1c00f0ef90cce00783688663003c1cb432d801e1762195c00f0fe10c6e007867685df003c45d42ed801e296a175c00f11710b8600788bc85bb003c44941b5801e06d216ac00f16010b360078a568587003c57c42bf801e284215bc00f15710ace0078afe8553003c57e42a7801e22b2151c00f16050a6e0078b0684fb003c5824275801e2c3a130c00f161509760078a5884af003c52f4249801e270a11dc00f138908a600789b2844f003c4e44225801e264a10fc00f117d07f60078a1483f3003c50b41c7801e27fa0e1c00f142506860078a188337003c4bf4195801e2c320c8c00f162906060078b1282ff003c55f41798386048a09dd15304120b82081c6670205044e007844f088a) (ReplayFast.packedGroup 6 0x19628e845080870f147f18042804b009406f80ad078a3d9c021cf790291009605680df003a0cc45fc87c90cb2037c012801d103201940d780a10662031c02181570306038c4af800301e607740a881de81c73f8c1188148818f262c063406581be000c00e83310bbe240a012c0df004a044c0328148804b037c01280e30d0219fc2ee833081c7038c5dd898b004a1d4443240e3804a037c7f180e281e7318c1318c5a81c7052487e8788804b037c1e28f67004a3b1206fc10d01a702b407940af82523962032cf790789009605686430662000c03286730cb6398c1318e3f00062fe45fb83c504360094229895e80cb052407e810d0cc2231a031c0eb029201940318b5716b24af45ab8149002e3772055c00311be098c9368c5a811b0304151406581d605240328b5716b2321c33688df007624ca032c2c101d60524076801d000219b4001826d04c6019405585f1011902ae242829f01260042032ccc1198a25a465883eb24da12140084063803a03b40758149065602bc6ee844d0882018c4838b650a41018e0a480eb003a0cac0578ddd0166052407582c505923774226800302b20bbc19580ed00c6004424b806b00ae037c0d7818317e5018e04c852905d60b8417780eb08e61414264829b243e0f5c78691750232061c0558371035e04fc03280631dea13cc3e8904308b6115c2f1851108461ac439786a50d4e1ffc31140af81d605242a4862d00ae004424185f122862a0a053c05b1cda321c09080ed0be23322048c44d178a49aa029c8d50501011600083af0662043408780ad01e602b442281fa805706ac734864b1d91000602280010cf212342448331047e3d9c08680a680030114336867900a60004274802188822eec4c585208003011433c80530cda0a1c0018001177617fc46f898b0e3a096c607847b00220b1c1f5826d1cc1000602286790cc219b402980af0a92000c321802118a631fc6208c830b3e178c00080f90ffa03fa010c003005639947118ec91bde4a747a680208057000c0158e270fea36ba015c003009202440158df2815f210c6918d35185e058c6c24053808a014c2438549091600447b38056814f004402bcc2f1b0a0fac6c04053808a19e402b844b090a004402980a398c607bc7324053808a015c22584850022110402980a316ae2d6429040a38126235413d40939c820fac71e4053808a112c2428011031619840d285bb086219b400186790c86091c13180e300a602442bf8eb280af00ec022866d0006198433c864324da024c1f480a300ae38547138e231c260b4c13181690fd1015e02b8e651cd215d45654057814e179402b40a780b603b47208e45197221dc048405784c6015c764929d0ed63dbc638405784c6015a051cc6318a631fc62d857504c619d2049c0111ece12440c581a508a6178c2dd84e118c6316c0d3879304c6495a048c5e30aea0be40dc404582be01140a48091022602ba048c149066208fc7b382f1075d015e2ba83b0808b057c0a4805b14f600f404c8045202a06f42cc867f00ae3d9c21684f9082e15c427183df0262048c42886891165015e0a490150006190c218811304f6398c7108ebd014e38fa029cc6318a631fc0538c5a808b057c02d8a7b047e004c022867e8057014c01581830a0633c202acd45030633aa029c59f03e24482009c7150126004c33380530b0e060c19881e507de016c02a844d180a306c17a83e91dd6080402b832b069202c425580910dba1caa048c667180a11341a585a916b621b426181b480af2f4c6e38e611362160c36e91ce80ab0cc40f28e630126004c333858703060cc402d832b09d2342c36e84b91d0e3b0c1a484a71d61014e1988bc517f1004e19881e500a6004c5ea8bc904fe0cac3368bf88027014c049833103ca004c02a816100ae0244274832b17a63d22048cb551c7d015e2268c0508120fec5aa835e80ab024c0c1833103ca016c1f685470a9202440be8a7b1296479c02b805481233f3c843809107be0dac92983448027004c32a866d01260cc40f2805b02fa034c53d844f007a031443b83cd099e138c1ed83df04fe45d40ec80a28027024c198818307de004c0b786dd0e3d015e26a849d07aa103a009c0310026433a029c0930662058402981710a0a0242029c1610662079402b824704be024407b8fcf249630145fc816100620cc412f808f00a602447e781e501263014731832b09d22fdc111425f82c20cc4123809304be113433683fb178a0d7e41782238062088c1a5c6dd16b649ac17f425f8126060c12f83db24a6103c1a2c44f0dba3a1a12fc33103ca0fbc123825f11b613a212fc25f066207941f78bf9048e0da42558bf7018d097e1f48057066207941f78643068a2ec45ea8bfb04be2f0a1a2c345081e12bc26a85d0868b05840498183089e0d14414422390ae26720b0c093066207941f7805b02fa0d2c11181610a8a052420b8fa50132113c1e684db018d088e198822301250d2e198809302fa07941f78bd517a614140be805b02c229ec0a48fa50132113c063416183061134336854906963e0a02bc09303060cc40f2805717aa2f4c0b0817d06be0764891844f06950d7e19882238a0a05f20ecc331012605f47bf81bf24760f7c20a84e70b2222020b0c3ef066207946e38093030633c411183191cb1015e0df82470126)))) (q (q (q (ReplayFast.packedGroup 6 0x12e42a488f70621031e06f8fe3021e037c22580c702be20bc53e8549135a14cc47840df818e182406f854914f9037e087860902ea20bc063815f05ba1eec4d685330bbe3774018926a818f1b9c7828cdc815f112c3ba40ab9c963b7c1348ebc814f10d444540a589b20672051c2e5242d024e7f18092814310d47f18412812f4a8c48d8ae281270b74115822d0825024633c8495051a0a3c8f9407588f20042031c25500c501ce342818480df141c00840638bd60a1a02bc3890c7621fc4258c4680ab36646cd86471ab101160228ede809731741348044808f104c0088999008a09c448740458c9e3b6a00ec4cb1dc9005e264801080271a6c372400b9ce20fac73b400191aa002c00082950026002c000828f0cbe005c37286bd0dc5005e2c380448027002c00080130292043c3328017089a123c6ee8148802f004c0058001051e000c2af874f111240846f582671c7900060058047002e0a34000401780160a2402340018016004c00b8149021e0b74023824100020a2c00e844d178a48b48e086e10a9205f424a89bd1a02448c1ed851f008713440ce832c803b0074010c6c10dc9000600580130292043c16e81e900860004173401780160084023815f05ba08dc025805517622ebc6ef8d23030633840c1831d002e0c0a02ac2dd046e012c02a809b171e2e34139889880ab0b7411b804b03061c7c181805506322de45bb801680ab2fbc5f880178d120704290825b0882173c00b83088097360c0c18178808f012c023800b002601540a48043089a17142c7810f0f1e1884187404b808e012c009814900ab161c02181750b89012e02380430096004c22685c50b1e015402b8d090306360202bc3251d71015602580470016043c22680430b8a163c3c780550c423a3a02ac0290026015400883eb1a1a060c02b40558026010c005810f00aa11340148cd70392344a02ac44d113625ec2b780290072008c43b809d137a13fc20a84d50121011e02580130016000c2af87ed04ce38f47238063021e0b740f4806f116a011c0398e4101260b4c5bf805480e7043c001826706a624ac18c805480df0a5c1ad40638006099c71f404b9be6012c031800b1882222c18d8221111207a402491770ede1ce411b892b00de0fa46fb8e9f0016043c2a481750f7501be84b8ce103063232031c0131bd6012c001857f1b76310400581490e9e043c1f5864505ba2b2c0f48daf05a61fa47af8293049e22d2025c0131bd631040058043009605246f7810f089a166c16e85c503d2163c6fa8d23030624dc670404b805237b2022c17511e9010e009800b0ce219ac0a440138042004c005803d008611142258fe3008a2d6c02580a503061fec0ba828905160a344ad801f0a4206d426f834f02f5012e5ad85311116026c144828d12b61482022c0430896360a021cfe3007a0084655809d10ee1e2c00582dd03d2004c001855f191a222c0c1900d08e21d3c1f4857502be010c2a489bd052a22242cf8add0371010e01e80210f16004c66e402b92da0a3c4454021860a002a009c44f0b22002c0af85c480170084005844f0b22171406d83d509f212745ad90150096199c009866d0dba03144fa84db1dde2142012c4150021002e010800b004a009c2c98587003a05242f48045021a2b04056829d0e3221341ac4027815a07ea012c00b004201bc008848d2591002e00581490042161c012802117f22fdc4d840258042199c762400b80b6008422680270052018c01280211b8e11342f592a30b1e39ac0058cab00720c94678400b80422f4c0058090805311342c386690b89009e80a8020804b19b40534021804a010c01080c70142009c01492bd24d9009e0558021004e1c9406f80a31cc2000c732857518c600942f882ad086239a40158d070b361ea42dc4029815638bc0dd8c6301be398401483ad0042009c39280a30022399401d865912d2011c04b80730862341c3d187230232029478684c880e702ac7178969012e318c023802500b618b40dd80df0042009c392897b03060774071807303d207542ac81e680e702ac63180471c5e037c7308029075a0084013872501463994039807505d202bc08d888d1cad038e6318e6100520eb473287350e6e1c8c3d281270765037e7f180208157008401387250086009402d80630202112c38e896901da02aa050c021004a016c5e981770141031e010802500b62f547bc8fe300c5009e0138021018e037c7f18e651c2a000c07990211cc1037e7bc8020818f000c07980210086009402d80ed12d20404050cf7900c5009e0108043004a016c38e926d08623de403187208043010c012805b050e1c7401080630d46076a010c025050e00840638cf10142009a063c05b03060a7c31640a18142371a013c003050e00841508e690bc6010c012871d1cc20eb46e3858111be009c0db809b014617fc2f4859b05a61fa43f585570f4a0ecc1df869108621cc444d8cab007233c41868f4f1cad00860218025050e1c74010801101462eec4c580c7007224ca063cdc719e2028619280de8043237c70a80490b92000c6e3858100860094143871d1cc2026c1f48021195600e484c8cf116fe02842fd88271cca031c27880df8e62371c18c86c30601031e6e380270f561cec19280750e621b0c05740a1804e0efc0cc87ab0e76218a010c0210085) (ReplayFast.packedGroup 6 0x3e370800f01050226787837081070ef400c80830a7206d40c280830a720ef400c81b500b6021c0d7807b027a1a3c00081250db220346ca86e3050a0a0c0618d2f255a0b2c4098952810f00042744083877a01ec0008159064e13a400c81af0d1e021c04180110d362d1c8dd8370810714c493480010dc618140414087827a14bc09b83670a4e2cea041c001056101ee03d886705c501f61d7805a80f70dc400c81af03f20d1c51b83650d4a01ec347869b1462068c3df874d0a1a205a03dc1f90dc21c5443d815880e7000444386e280cb209464c82091929012e26a923c808f177c008404589060042021c001026500de000842d0d360a14372402b9206000a013cd4f11f2354a002c005004e10b47b380891475009e00280370002073c03d8027025e2d6c3064027800a009c0b78184804f009c909871e804f2a2c00240138222004c67183131a15004e0888d04800b001401b80130eea007e2ca86e480271a6c00286e4801f00041d7400595ce0fdc2018829080a1a6c00784f91fe62d6c00084a90c0a0874043807d000a047430a400f800212a427c86050d3613d2002c51d219214dc29881b48003007c000800f002600c432c8005004e2354372898b050e1a8c35f86930d821acc34c8973009e4af485188f1101208f40cb808f0986170a013c013001e23545dd401f8dc6004e0008005001e004c0e08b550bde1844223801f03a2009c015883f0a4216ac2d2849f17a60ae41aa8b85179e060c3ab402b889a2f62013c001003e0744002801316aa111c22686110c1617bc0e0800f22a2001419585cd107d007e00080050026026c5aa8617088e1134308860b0bde0704018805b001e007c16282c90656009c41f8521199a06cc24f83f1053607e40608b68804f01948a8401f800200140098b55088e11340078bd7202a454429040138002004c0a781748027001400080311956003c015814f0003004c38a80008027235400781e10002004c370858f02e61712000c8d50026003c00081e101062f9c370858f1361000646a8013000a003c00f80270086085c308844d089e111c0009151107e26c42e6832b17ad010e2e285870b22377400040278026156c30185c4803f23540078bbb1316004c00286a30a4223c400084411bb9004e96690150c16001400781210cce19b446d878b007a0002002c005202a004c002800f0b0e040c0134013800a007c08681050026036c22783d5007a03141e684db07b62d6c27c8eef0ae244bc6664013803e04140868005001e4054000400b882600440058c66800300040218413002200040098045114a002a022c8a70001004e1f58f38800b011c0098011003e003c086810500020f140e28fe3000a002c13780448027004c023c00f1ef20a1c1a181e08027007c0868105015a104c37280132425007e007801f01a500ae5d1882f1ddd007e02580010bd602b407d92a30b22161c80a800f003e004462b804704d601ca00fc04b001e02b401590152136007a039cc2707d63492025d015001e042401cc0391b05011e694826b1ab5010e6fd826b1ced00e6693826b1ab100ae80a800f1581007e04f80c8803b1124959400f801e070404d828f007202b405982dd003a1c74220844d0dc619e4144828b051a007c0218ccd008e008c4ad802b0a92032a021c71d0a62136c29984970d463bfc02184c8808f00e495e801c805725bc03e91cd0d46448a00ec039003a1b8c60a8c171e9100760078039015a0a3414482dd0166026c14781c1003a17bc30884470dba185c80a85f900563d242e9823912b500ae609832117f10076007803901361b9405682dd00b602cc14781c1057a1c4c4dd848f0d7a1b0442d892705120a2c146801d04821fbc03080430032022400880f50e8e1f5c8ae8ad900560dfc1a64043836a032a01cc043021e00e437280a3021625e2021c00f013600e437286e301260004655926d007a010c35e80468087003c04d80390dc60a3414582890cf232ac01e926d05ba1b9404981c104b60d6403986890a9204542e78091092a34041ed91230482147c28e80428073003c0498039021e012a049c10712e500e6007838301360a2c1ac855d051217bc146828f038200e4310404b801e0e0c2ae828b0c420d6201cc0a90216256c0c2811f108211a460784df09b6017a007c039001e057c08380ad009617ac48d81fb03ae164c049404b801e02b408380391116029c02580aa812700040e984130199003e16e80390126003c44580a7015608ac025c0a100223d9c025400f812602d40c182dd007217ac48d80c7135e1b7433784b907aa025c018800f1956468404e816524d5025e48d81d30002025c066cf3900220fac62e82651bf1031e2f5891b038a08ac0508593000a00447b385c50cde3b8c1f58edc81270b7401c8175045a08ac0499015002203340ba40b585ba016c01c80b502ea0714116822b042a024c002801100d6031a066c0ab1fc6012e0258000818f10c42b68d971a6e113c0668d92816b00e405a8cab013a432205ac0390076268201cc10f05ba031c3388029089a226c2e280b50306163c2c880391f9e36cc86e4039807216442268c05092a40cc1ed8eff027102d60638671021e11342e2858f0b222f1401482dd01be471c6ee8031001e455c05a84d70695037e338844d0b8a163c2c986e11f9e)) (q (ReplayFast.packedGroup 6 0x17a400e80d7063e308a06bc037013602a4055807d003a003c16782090bd20c7c67a40cf80ae07a410e401d803a13a436c82830dc9007600e81e9013602ac0548037043a015a020cbdb174a08245a8401d89d204d436c8041003a1b92063d15301da227204dc07d006e026c06380a7087a0152063c15f0137026c274810481731644053c03d0225026e1b7809589d200f40614037810e00da047cb5b00f5022e0ae80fe810302041ab88348103070441a405d80363d3c063405b81de009202ac251050d01461528286809f051c08b4049828e04ca01dc429121500e60818028806b000414140299b3e00a46938d8306420c4c6ce86c11ae500ce1b0835a8063025c0278010805300041408001050a356400080290066351c6cc8031043208cc1178d371b2e279c2c68d72806300cc6a385e5006a356400080290396009c6c1803118620abc1568d8f1a6e3bb4024877901021cb46b981b9105a365a01acd59000200a40e58d831b360a1402a8129105a08cc10d8d7318ee34dc1c2865c8067000412840298002009c274807d006600d403e802905a2036c0074033805200cc143803904a100ce013803909d200a408580330bea09fc01d800f05a20bb416684c50a4a349c6a387d30f6e23b421b841f0842096201dc03904fe00a406f4039805200e201ac2cd01c209747db8225020235c2019c3870a9900a601d80290fc6157465f8184805300ec9028d831b3a0c2c6b34027804e07a40198207127a07a41f78029004e1b2402d4029806a00a40458d32806700cc013805100ba1b24045c035208e348202ec03300b700a43694051806600a43698027006600d401486c91a6500d601480351a6207fc68c403583e607b468e4033804e07a44ed4029804e00a40f48946805300a40138d1d006635441028c2b01723562019c02700522e145c380588053009c0148033232600c2019c02703d216ac3e14029804e00a4143858703d216ac05c8669001e178416780a7012249ec35b86c916a600cc19780ce80672d2c1058b88806325dc02d402983d2009c14f85ab006200cc0f380151e9e00a413f86e48053009c42182c10052016a019c29d06b100c68c980278066009c143884304a1009e0138033011e43e4648803503d20174103809504062e0c5c0803100a201f45d0808a812b00cc6488027011e43e401a8b97172a117c6cb408f83ee07ac694405d800209fa019c05d006609ec1ae405d83d224e40c24033804e00d40f4808f00ba12dc0198d3d03ee368a047c08f228d00ce0f48729004e00ec3f185590066023c02ec05d041e30a2047c55d0ab2035a02ecd3903ea30ca019c68f004e00d40f48033232231641918d3503ee3612019c11f1c3200ca013c0351aa6356c02e8a9d1a6207c468e84b71abe009c4ac855d0646265a013c0351ab6017454e8d3103e2347425b802680bb2e145c3803503d2023c02e8729043a12f42848c570049023e0478cd1199e354a047c03503d2023c648816b0439023e91785590e5201748c8821d18ae05b40124035811e356c6a88211006a30aa047c1e90de60fbc04740358de607a401a808f1eda0a1201ac6f3006a07a46a98d51240a0c5c6af408f83d204c404d820d03ee192c4d38d33011e03e415682ab054232841c080e31a85023e37981e9013608344d3803503ee34cc0288b89171604c43258575025609bc045808f00de04dc2ac85650b5a16bc6bc81430bc6474c12980951a8617f48c0413783d2026c10689a703ee4644699409b825604c413786f31aea082c0f98c331a72014404d81e681f303e4094409b806a16b409480f90b5a04a40288b95172e1964045808f013616bc099c143039904c66bb820d1b4104a63aa8128825735bc1068d84825319fc00741278bda207434a4111813e0442060c0c1025643348564123816a00140084121819206b200cc0010032061208ec2d101f5046e07f810a822f025c273411586720ca407dc0fb001d044e27483d08223024c05a410f871a11ba086c0f31f4d042e000807c821300448e480b2820f1a2c17e400f8196003a075c38d08d5023e075808e820b03ac366408b81d6022a081c0eb092903a607580e8820303ac41140ff81d606d202dc11700b5029e053805a81fb0b7c02d40f98212016a07bc1a900b503ce0d8805a810309a4040407986a201e2076c0610275038e13182d6815f00f405740df800213da06dc001115d0366000875a81a7000421f40cd8002183a065c00106ed032600084aa818f000406c40c5800212a2047c3e9011d030e1f483ce8023105c00840b5881e0042059c411002102b61e580108157100400840a988060042053c47d0021028e1fa801081430f1c008409f8b96004204ec3ff0021026e2048010812f0f7c008409387ba0042048c505002102265ad886e8107000417f407b80020e8a00cc3af0369003e03d800f010602440c88019064e02240d740918e1a02440d7800f02b21c0c19e86e11f960652048c08300b6003c177837a8107003c177818900f6003c04187030e1a1bec19e815906c2065459e90db0535020e007807b035e02443e287d10106000438a836f0dc223a40ca868f194a0aca048c2f30321020e00081591de613a4159400f80f600040078083003206bc1b880910e2a0562048c34106c604f427991ab06e6091403e40838e06) (ReplayFast.packedGroup 6 0x3d1c00a801b001a415c00c805f00fa1424040804b00c614cc60680e9076e2dac04681c280c73e74081405d81b22d6c00086e30dc203142f586930db6017496a88811e8e01f4142807300c60206032838b00ad01ce298850101164272012c10b014605340408072802300440198024814700042988501213a1c545ad86e30dc203142f5869311021d6c02e92d51e8e022a035c06100d6024a050c065005101ce039814d00ed027635281c680ef061486e811f01b101ce00080a68073000403e80cb0072000406780a901a201cc051815501c501ce01c80a1013a02a406880cf00e6038c38a807680e71c1c0394077807202b48138b7c80e700e405280730c7e00e4052807700e61bdc289868f06c2028404e80a901a2033c09e813501be41f486887c50a1632b2054c36f0142000407f80a7805200cc8b040a181422a2c06840a180723f3c05480a51df21f443e985c10142033c05182e301c5028e01c80a9208a02b2050c0391f9e02a405287d901ba051409280df0176402408b868f1fbe038a04dc06f021100e601c810a802f019400b40998bd602da036c0a100da13b41db87af02b6049c19287b30ee6084a049c09300cf019c3704093804a023e46180930d26023a045c5210a3e0354098401780ae00cc1c6801680eb0e3402b4069800208d201cc03900ea032c0698361023a01a408a80a3013101d603a80390196029c063808b05c6036a045c363023a0e4203ac70d00ea022c3e680e4811701d401c811d1f9e0dbc38a87cd01a21b8404c868f0a7e14344ca40759f9e1c3401c811d01161c3401c8363023a0d043b68e49071e1e5484e907d00ea0382045c3630722026a01cc08b007202ac7e780ae8073022c29c80c3015e03c406b819f01ba00e2078d2e901e20d9c051ca8b02560342045c08b01460004019916101a203ec06580d681f712fc05540a38116047438680f10f9a0dbc06b80d106ce044c051807500d6063a043c08724210196043806501f5015e07d808700ad030606080fa807303ec04380388247021c091402b805603ea084c087021104d604383328267153c07d4131810e44ba095c33501f5049e1f980fa822f3cec07d4113831a03ea087d1fd01f5041682a80fa8207021c87f41019d4a03ea07ec2cf01f503e630e80fa81e3021c56b40ef8bee03ea076c5fb01f503960438a2a81c7021c16a40e1810e2cba06fc0870585036e0438b3881af021c50140d1810e0662067c087057d031e0438a268187021c44b40af810e26da056c087056d02ae0438ad28153021c15440a7810e235a052c087054d028e0438ace814316dc07d409d810e092204dc08713a90266043898281170534042c029213a020606580fe80cf1a4c04f807a801f02441c9809700ce003c008407186ea0202033c047012e0092032c6430209015e32181028073190c01c404b81220442002c04b00aa0012020c16702de004a01ec0ff005100160028057008200f4025806500ce0aec1ba803301fa00a407f8b5b09d2472402488a30d864002033c27700950196019803d00ca00a4274818320ae1dd2032c067008200cc032803d0ab6158405084ab12b6024400884db181d019e01980290306029c04a85952595019601e803308de043c96184ab099e0f8c06183d10ac216541d340418082012a031d1ff1a2d015e019909c8097015c019804b007a13a43ba405f810e1dd2002c4e90009015e019905700a3060c014404b8b22162c094404585320142019c00f0066026c007809d1f56011401e818320ae4a42019c5491f4d007e7bb91b4803b4b541be400f84a2003c01b844b00fa007408184610a661e4400f401d82be007200fc037001e01941ea8286803b195c143400f8066112c007807d076a007415e82db02be007c05d8057009603c43a287470f6e1f5c0688a6913d229b479a85272189012e225807d003a057c081801f01ca015c04d80a3238a02a404e849d16b6247c40e80ff1fe6012423286b502f5007e5ad809b014600dc225807d003a057c081804b2346471429982db01520274031801f015e02b402f86d9030a019c27e861480cf03fc440883680bf3fcc800881d00be052c045821d1129007e2c8801e80c70074148835a803b007458482b5006e0a1c1ea859100c6026c05580a90956019c90e81e3024d019e01b828707aa1644031809b0156027434d9001043a13d200ecb5b013600dc04e844b050e0f5403e801d01ca040c3368037089601f404d809d050e0f5400e80e5010a040a00ec099103a12d2007c09b015602a401b800f0fb601c400e406585320d6a00ec09b0152003c05580370fb6007402ac29701a5007602a809b015602a401b800f0fb601f40328679169a019c05180c701fe007402586b91201015604d80ab015200dc00780c7006e01f404d80ab0152003c3ed80650cf2015c5a680670146027402a8299014a2d7435c8b5b09ce052c0e6405781ce112c0814055813602ac0548037001e1f6c03e80650cf22d3403380a3013a015414581930d7205d4273804b0205015604d80ab015200dc00787db00ca019c15d82790041003e007804185220a241ad401d89d2040a007c00f010a00dc007866d00a9003e01b809b015202ac5e88057037e01f4051809d001e0b3c020801d1ba6033c35c804909cd007601b809b015202ac03e800f059e))) (q (q (ReplayFast.packedGroup 5 0x3747e7800300172a2c000809501a60d840068039023a002c1db812b1ce2282416d833900da27a2005c00d023a28bc1b68a06800f02140854005a13a00f2001c10b0052060c002800300a6003401c811d1cc639e467980ed006e02c418a83231cb639f441684b70015001680a8003800600d400340038002000c0028045087d001e0068029023a398c0038dca8007003408e80031b96398c014800783060c7c6794003800201541418039005200040108eb11bda330c00183ad036e00bc05f80bd01de060c13b8d0b1c7e09343bc8007064a04641838f4f1d8500860118df90626008475140238052009c05f80bd004637f418980211d4d008e000825100020eb40c18307004606dc0178321063e3454676868904961de447382fc80470c1c1d680231b7a338c3bc81bb005a0c8c0038e0102323d3a013ccb503060c7c64d402391de09dc1258dbc80430084371401780ca011c00b40138112060c0bd400f898a00e2006c00f001a00040118fa70025008e007815500722d6c00681811f9e14043e6836f0e2a427407986e1044e068413a80330d1e04f4293812d00d61cca009c1550301003e00081550072004c29c800d004e01448d382751df21f4c3db802b0122087c02580010bea149406285eb00fa10e402b8025083614cc666883f039a027c008800f00c2010a009c05100560244013800d043e012c0008111018a17ac06680990fca2204250868d050a02c425582fb0046004c3f986c900610146013804b20ae0f52015c04b000202e401c85250a7a1f4c3db8027001a469c0a98274804f000403e8539004e015c02840278096003403881a100560004255838d00720244092800d043e000429282830306009c12b804700f2004461a82268057060c015404b8072003437186e510d21a3c34d86bd0d7e1b0413a8ef90ace1f4c2e090091db2329409283b5044e016c085806100fe010e47180fd04ad00ae29c80a0804b019403a400d821600947e7800d000203645ad8185023e041c96a8049010200a2012c00d004a036406581850452066c86c86e1099a1c5411d400d81b2034c1b082f70196017438a92d50032003434986a90dca17d401580430072149437285f521aa1312021c039098a1f447e185250a32145c6f4809d0dd900ae01c8025047605fc0fe80f71516030485e83ab04c209f43da83370676149c299864105da1484023841b13c1006606286990dc900365ad800d0d66020a006c001197e01f438a80190a123d1c96a8b5b001a158c2f580430d460204360817b00261aec1158129020200ac794831516f5006e065811a801b00e45ad85730e2a000496a82fd197e) (ReplayFast.packedGroup 4 0x8607f803d0066458403b400d805e050401092e902160114018800d14e600d40138795202e036458b8042801b00bc085802300420032018c021008e1e540188a73007629aa023c02120fa42f45a040458002042c011802f06a20b6c00b80071cb5005e000806500fe005a017d2e916b6042c01780430d5a1aa404186b300f5010e001800101b22d6c02492d5010100be0858adb00762ba200cc70d0032008c0864019803217d449440198032036400fcb5b070e14c438a92d50dc61b84033808f0132007c96f401980023f3c2988b5b01a603641b082f725aa148420d8019213a0dbc38a8033137200b44478e7480333f3c0a08043000a00bc1d587970a1e1edc1b78019005a2762021cfcf066e090c79e85010e2a1a4c69f807a801b0e44006403991c600e2020c133001900ee089800c806f043c00640358eba0032018c105001900be7c3800c805b0edc01c402b883a00e2014c5250071009e19f800c80470474006402186c6003200cc4330071001e19c800c800b0e3c0064003821600140738003000202c2001c00301d610ac214851f16b621b400c8881071500160028003071a01bc00380b3016a206c0208028800f000c037838d000e021c09140078002000c800849d00de0e34299812316b601242d3803b0f21000e5ad810b000e)) (q (ReplayFast.packedGroup 3 0x25c002806f00222d6c7e78033001e005c04986bd007e1b24378400f9f9e015c000809700de0044004814702f620b400e80010a66025c0378011009e148402c846313b9001e000800516b6003c7e78121002601240e684a31412001c012806500de00640bd4025800628b401b92e9146900660008057004a14cc16c8010802700045ad812f039900165ad8005028a1f64064804d0ff100160078fcf00c22824003802301ea1d1c3cd8069000900360068019001f000408580230a122d6c00787dd0f3e10fc1b08005066e000401180b10956012401c8061002500660008019030e009a006c0010032061c00680278216) (q (ReplayFast.packedGroup 2 0x8c00680cb000a0dbc4c3909d00661c5406c888f003e00b473a40038002032c006800513124ba44c68007130a000c0199161003601da003c02901960014006802b01f2456c020897c800b0034000807d000e051c00a800916b6001441e8fcf00ca002a002c0070012001404b800f1516026a007c001000e) (ReplayFast.packedGroup 0 0x28c00080030216032c0104003829a00040018fa701e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28184 : (runProg 6 (evenMask 217) (s28184,get4 s28184 0) p28184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h40 h64 h70 h78 h87 h90 h91 h93 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,(R Z5249 u91 91),Z1001,Z1001⟩,⟨Z1875,(R Z6594 u94 94),Z1875,Z1875⟩,⟨(R u126 Z2762 126),(R Z7477 u40 40),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z181,Z4346,Z181,Z181⟩,⟨(R u70 Z1133 70),(R Z5449 u91 91),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2085,(R Z6852 u94 94),Z2085,Z2085⟩,⟨Z2890,Z7678,Z2890,Z2890⟩⟩,⟨⟨Z385,Z4745,Z385,Z385⟩,⟨(R u26 Z1309 26),Z5767,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7247 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u45 Z633 45),Z4928,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1627,(R Z6234 u16 16),Z1627,Z1627⟩,⟨(R u49 Z2529 49),(R (R Z7363 u16 16) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z5281,Z1022,Z1022⟩,⟨(R u45 Z1899 45),(R Z6747 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2804,(R (R Z7533 u40 40) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4498 u91 91),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1187 87),Z5483,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7058 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,(R (R Z7740 u64 64) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),(R Z4787 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1325 26),Z5798,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R Z7297 u16 16),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u78 Z805 78),(R Z4954 u91 91),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1671,Z6296,Z1671,Z1671⟩,⟨(R u49 Z2588 49),(R Z7388 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1039,Z5323,Z1039,Z1039⟩,⟨(R u70 Z1973 70),(R Z6784 u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2834,(R Z7600 u94 94),Z2834,Z2834⟩⟩,⟨⟨Z309,Z4588,Z309,Z309⟩,⟨Z1213,(R Z5668 u91 91),Z1213,Z1213⟩,⟨(R u43 Z2221 43),(R Z7138 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3091 124),(R (R Z7784 u40 40) u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4840 u91 91),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1419,Z5846,Z1419,Z1419⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7320 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3388⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5012,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z6348 u64 64),Z1755,Z1755⟩,⟨(R Z2653 u60 60),Z7419,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3684⟩⟩,⟨⟨⟨Z141,Z4232,Z141,Z141⟩,⟨Z1097,Z5383,Z1097,Z1097⟩,⟨Z2025,Z6819,Z2025,Z2025⟩,⟨Z2874,(R Z7653 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u87 Z343 87),Z4672,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1231 87),(R Z5693 u91 91),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2238 107),(R Z7193 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R Z7834 u40 40),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z596,Z4871,Z596,Z596⟩,⟨Z1572,(R Z6105 u16 16),Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩,⟨⟨(R u87 Z968 87),Z5193,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1827 107),Z6480,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2677,(R Z7447 u40 40),Z2677,Z2677⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z5253 u91 91),Z1005,Z1005⟩,⟨Z1881,(R (R Z6599 u64 64) u94 94),Z1881,Z1881⟩,⟨Z2773,Z7483,Z2773,Z2773⟩⟩,⟨⟨Z187,Z4354,Z187,Z187⟩,⟨(R u87 Z1175 87),Z5465,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2091,(R Z6857 u40 40),Z2091,Z2091⟩,⟨(R u113 Z2928 113),Z7695,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u70 Z392 70),Z4768,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u26 Z1313 26),Z5773,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7258 u94 94),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z746 u16 16),Z4932,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1647 u64 64),(R Z6254 u16 16),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3992,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1026,Z5288,Z1026,Z1026⟩,⟨(R u109 Z1930 109),(R Z6765 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2815,(R (R Z7538 u64 64) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4554,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1191 87),Z5493,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2176,(R Z7063 u16 16),Z2176,Z2176⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7758 u40 40) u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u26 Z469 26),Z4792,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1363,Z5810,Z1363,Z1363⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7302 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3320⟩,⟨⟨(R u78 Z814 78),Z4959,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R Z1677 u94 94),Z6306,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2604 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5355 u91 91),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1981,Z6789,Z1981,Z1981⟩,⟨Z2847,(R Z7612 u40 40),Z2847,Z2847⟩⟩,⟨⟨(R Z324 u23 23),Z4602,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1217,(R Z5675 u91 91),Z1217,Z1217⟩,⟨(R u43 Z2225 43),(R (R Z7144 u64 64) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3096 124),(R Z7788 u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4844 u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1427 26),Z5865,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2481,(R Z7328 u16 16),Z2481,Z2481⟩,Z3397⟩,⟨⟨Z906,Z5020,Z906,Z906⟩,⟨Z1771,(R Z6416 u94 94),Z1771,Z1771⟩,⟨Z2661,Z7427,Z2661,Z2661⟩,Z3716⟩⟩,⟨⟨⟨Z158,Z4240,Z158,Z158⟩,⟨Z1104,Z5392,Z1104,Z1104⟩,⟨Z2043,Z6824,Z2043,Z2043⟩,⟨Z2878,(R Z7657 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z348,Z4693,Z348,Z348⟩,⟨(R u87 Z1235 87),(R Z5701 u91 91),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2242,Z7215,Z2242,Z2242⟩,Z3211⟩,⟨⟨Z603,Z4883,Z603,Z603⟩,⟨Z1591,(R Z6146 u40 40),Z1591,Z1591⟩,⟨(R u113 Z2514 113),(R Z7349 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩,⟨⟨Z989,Z5203,Z989,Z989⟩,⟨Z1837,(R Z6498 u94 94),Z1837,Z1837⟩,⟨(R u49 Z2700 49),(R Z7452 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,Z5269,Z1009,Z1009⟩,⟨Z1885,(R Z6664 u40 40),Z1885,Z1885⟩,⟨(R u126 Z2777 126),(R Z7488 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z192,(R Z4474 u91 91),Z192,Z192⟩,⟨(R u87 Z1179 87),Z5469,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2097,(R Z6870 u40 40),Z2097,Z2097⟩,⟨(R u26 Z2956 26),(R (R Z7704 u64 64) u94 94),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z397,Z4775,Z397,Z397⟩,⟨(R u26 Z1317 26),Z5779,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2306 45),(R Z7263 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3298⟩,⟨⟨Z750,(R Z4940 u91 91),Z750,Z750⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z6270 u16 16) u40 40),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4026,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1030,Z5299,Z1030,Z1030⟩,⟨Z1943,(R (R Z6773 u16 16) u40 40),Z1943,Z1943⟩,⟨Z2821,(R Z7572 u40 40),Z2821,Z2821⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4564,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1195 87),Z5499,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2202 u110 110),(R Z7073 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3042 107),(R (R Z7776 u40 40) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z492 78),Z4798,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1382,Z5823,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7308 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3328⟩,⟨⟨(R u78 Z818 78),Z4965,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6316 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7405 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4194,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5359 u91 91),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R Z1990 u110 110),Z6796,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7623,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z329 87),Z4620,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1221,(R Z5681 u91 91),Z1221,Z1221⟩,⟨(R u107 Z2229 107),(R Z7176 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3100 124),(R (R Z7793 u64 64) u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z579,Z4860,Z579,Z579⟩,⟨(R u124 Z1459 124),Z5982,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R Z2485 u110 110),(R Z7333 u16 16),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3434⟩,⟨⟨Z932,Z5028,Z932,Z932⟩,⟨Z1780,Z6456,Z1780,Z1780⟩,⟨(R u124 Z2665 124),Z7432,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3758⟩⟩,⟨⟨⟨Z162,(R Z4266 u91 91),Z162,Z162⟩,⟨Z1113,Z5408,Z1113,Z1113⟩,⟨Z2048,(R Z6833 u40 40),Z2048,Z2048⟩,⟨Z2882,(R Z7667 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z377 u6 6) u16 16) u40 40),Z4720,(R (R (R Z377 u6 6) u16 16) u40 40),(R (R (R Z377 u6 6) u16 16) u40 40)⟩,⟨Z1246,Z5755,Z1246,Z1246⟩,⟨(R u43 Z2247 43),(R Z7229 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3236 u64 64)⟩,⟨⟨Z609,Z4893,Z609,Z609⟩,⟨(R u87 Z1606 87),Z6176,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2518 113),(R Z7354 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩,⟨⟨Z993,Z5213,Z993,Z993⟩,⟨(R Z1862 u40 40),(R Z6536 u94 94),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2719 113),(R Z7457 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,Z5276,Z1018,Z1018⟩,⟨Z1889,(R Z6700 u64 64),Z1889,Z1889⟩,⟨Z2787,Z7507,Z2787,Z2787⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4484 u91 91),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1183 87),Z5477,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2101,(R Z6877 u64 64),Z2101,Z2101⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7736 u94 94),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z406,Z4779,Z406,Z406⟩,⟨(R u26 Z1321 26),Z5791,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 Z2310 45),(R Z7293 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z773 u77 77),Z4945,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1661,(R Z6278 u16 16),Z1661,Z1661⟩,⟨(R u113 Z2558 113),(R (R Z7384 u16 16) u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4036,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,(R Z5315 u91 91),Z1034,Z1034⟩,⟨(R (R Z1967 u6 6) u40 40),Z6780,(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨(R u87 Z2829 87),Z7592,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u70 Z296 70),Z4573,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u87 Z1199 87),(R Z5664 u91 91),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2206 u110 110),(R Z7098 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u124 Z3085 124),(R Z7780 u94 94),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z509 u90 90),Z4808,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1414 26),Z5831,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2435,(R Z7315 u16 16),Z2435,Z2435⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4996 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1743,Z6334,Z1743,Z1743⟩,⟨(R Z2649 u60 60),Z7413,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4216,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5376,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R Z2020 u40 40),(R Z6805 u64 64),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2870,(R Z7643 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u87 Z336 87),Z4636,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1226 u23 23),(R Z5687 u91 91),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2234 107),(R Z7183 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3104 124),(R Z7804 u40 40),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4867,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R Z5996 u94 94),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,⟨(R u113 Z2506 113),(R (R Z7337 u16 16) u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩,⟨⟨(R Z957 u23 23),Z5046,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1789 43),(R Z6472 u40 40),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2671 124),(R Z7438 u40 40),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3762⟩⟩,⟨⟨⟨Z175,Z4332,Z175,Z175⟩,⟨Z1125,(R Z5445 u91 91),Z1125,Z1125⟩,⟨Z2080,Z6843,Z2080,Z2080⟩,⟨Z2886,(R Z7674 u40 40),Z2886,Z2886⟩⟩,⟨⟨(R u70 Z381 70),Z4741,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u26 Z1258 26),Z5761,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2270 107),Z7238,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3258 u125 125)⟩,⟨⟨Z614,Z4921,Z614,Z614⟩,⟨(R u93 Z1614 93),(R Z6200 u94 94),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2525 49),(R Z7359 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3521⟩,⟨⟨Z997,Z5217,Z997,Z997⟩,⟨Z1869,(R (R Z6580 u40 40) u94 94),Z1869,Z1869⟩,⟨Z2746,(R Z7468 u40 40),Z2746,Z2746⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1002,(R Z5250 u91 91),Z1002,Z1002⟩,⟨Z1876,(R Z6596 u94 94),Z1876,Z1876⟩,⟨(R u126 Z2768 126),(R (R Z7478 u40 40) u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z184,Z4348,Z184,Z184⟩,⟨(R u70 Z1137 70),(R Z5450 u91 91),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2086,(R Z6853 u94 94),Z2086,Z2086⟩,⟨Z2891,Z7683,Z2891,Z2891⟩⟩,⟨⟨Z386,Z4746,Z386,Z386⟩,⟨(R u26 Z1310 26),Z5768,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2275 107),(R Z7248 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4929,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1630,(R Z6236 u16 16),Z1630,Z1630⟩,⟨(R u49 Z2530 49),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3926 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5284,Z1023,Z1023⟩,⟨(R u45 Z1905 45),Z6752,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2809 u23 23),(R Z7534 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4499 u91 91),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1188 87),Z5484,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7059 u16 16) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3011 43),(R Z7748 u40 40),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z455 u77 77),Z4789,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u26 Z1326 26),Z5801,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 Z2330 45),(R (R Z7298 u16 16) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3317⟩,⟨⟨(R u78 Z806 78),Z4956,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1673 u94 94),Z6300,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2590 49),(R Z7390 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4076 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1040,Z5326,Z1040,Z1040⟩,⟨Z1975,Z6786,Z1975,Z1975⟩,⟨Z2840,(R Z7601 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z315,Z4592,Z315,Z315⟩,⟨Z1214,(R Z5671 u91 91),Z1214,Z1214⟩,⟨(R u43 Z2222 43),(R (R Z7139 u40 40) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3093 124),(R (R Z7785 u40 40) u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4841 u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1421,Z5849,Z1421,Z1421⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7322 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5013,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R Z6368 u94 94),Z1756,Z1756⟩,⟨(R Z2654 u60 60),(R Z7422 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3688⟩⟩,⟨⟨⟨Z146,Z4234,Z146,Z146⟩,⟨Z1099,Z5384,Z1099,Z1099⟩,⟨Z2026,(R Z6820 u94 94),Z2026,Z2026⟩,⟨Z2875,(R (R Z7654 u40 40) u94 94),Z2875,Z2875⟩⟩,⟨⟨Z344,Z4676,Z344,Z344⟩,⟨(R u87 Z1232 87),(R Z5694 u91 91),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2239 107),(R Z7196 u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R (R Z7836 u40 40) u64 64),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z597,Z4875,Z597,Z597⟩,⟨Z1578,(R Z6108 u16 16),Z1578,Z1578⟩,⟨(R u113 Z2511 113),(R Z7343 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3491⟩,⟨⟨(R u87 Z969 87),(R Z5196 u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1828 107),Z6484,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),Z7448,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R Z5254 u91 91),Z1006,Z1006⟩,⟨Z1882,(R (R Z6600 u64 64) u94 94),Z1882,Z1882⟩,⟨(R u126 Z2774 126),Z7484,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z188,Z4356,Z188,Z188⟩,⟨(R u87 Z1176 87),Z5466,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2092,(R Z6862 u64 64),Z2092,Z2092⟩,⟨(R u113 Z2934 113),(R (R Z7699 u40 40) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u70 Z393 70),Z4769,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u26 Z1314 26),Z5774,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2299 45),(R (R Z7259 u40 40) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z747 u16 16),Z4933,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6256 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7368 u16 16) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4010,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,Z5291,Z1027,Z1027⟩,⟨(R u109 Z1931 109),(R Z6767 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u87 Z2817 87),(R Z7552 u40 40),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4556,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1192 87),Z5494,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2177,(R Z7065 u16 16),Z2177,Z2177⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7764,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z474,Z4793,Z474,Z474⟩,⟨Z1365,Z5813,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7303 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3321⟩,⟨⟨(R u78 Z815 78),Z4960,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1678,Z6308,Z1678,Z1678⟩,⟨(R u113 Z2605 113),Z7399,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4106,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z5356 u91 91),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u70 Z1982 70),Z6791,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2853,(R Z7618 u40 40),Z2853,Z2853⟩⟩,⟨⟨(R Z325 u23 23),Z4617,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1218,(R Z5676 u91 91),Z1218,Z1218⟩,⟨(R u107 Z2226 107),(R (R Z7162 u40 40) u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3097 124),(R (R Z7790 u64 64) u94 94),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4845 u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1430,(R Z5966 u16 16),Z1430,Z1430⟩,⟨(R Z2482 u110 110),(R Z7330 u16 16),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3399⟩,⟨⟨Z921,Z5022,Z921,Z921⟩,⟨Z1772,(R Z6426 u40 40),Z1772,Z1772⟩,⟨(R u124 Z2662 124),(R Z7428 u40 40),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3719⟩⟩,⟨⟨⟨Z159,Z4252,Z159,Z159⟩,⟨Z1106,Z5398,Z1106,Z1106⟩,⟨Z2044,Z6825,Z2044,Z2044⟩,⟨Z2879,(R Z7658 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z353,Z4694,Z353,Z353⟩,⟨(R u87 Z1236 87),(R Z5704 u91 91),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2243 43),(R Z7218 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z605,Z4888,Z605,Z605⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z6148 u40 40),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u113 Z2515 113),(R Z7351 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩,⟨⟨Z990,Z5204,Z990,Z990⟩,⟨Z1853,(R Z6500 u94 94),Z1853,Z1853⟩,⟨(R u113 Z2708 113),(R Z7454 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1015,Z5271,Z1015,Z1015⟩,⟨Z1886,(R Z6668 u40 40),Z1886,Z1886⟩,⟨(R u126 Z2778 126),(R Z7492 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z193,(R Z4476 u91 91),Z193,Z193⟩,⟨(R u87 Z1180 87),Z5472,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2098,(R Z6871 u40 40),Z2098,Z2098⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7732 u64 64),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z398,Z4776,Z398,Z398⟩,⟨(R u26 Z1318 26),Z5782,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u45 Z2307 45),(R (R Z7264 u64 64) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u126 (R u124 Z3301 124) 126)⟩,⟨⟨Z756,Z4942,Z756,Z756⟩,⟨Z1657,(R (R Z6272 u16 16) u40 40),Z1657,Z1657⟩,⟨(R u113 Z2555 113),(R (R Z7377 u16 16) u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4027,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,Z5303,Z1031,Z1031⟩,⟨(R Z1964 u40 40),(R Z6774 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u87 Z2822 87),Z7574,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4568,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1196 87),Z5502,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2203 u110 110),Z7074,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u124 Z3079 124),(R Z7777 u94 94),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4801 u91 91),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1383,Z5824,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7310 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3339⟩,⟨⟨(R u78 Z819 78),(R Z4992 u91 91),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6326 u40 40),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,Z7406,Z2626,Z2626⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4196,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1071 87),(R Z5362 u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1996,(R Z6797 u94 94),Z1996,Z1996⟩,⟨Z2867,Z7627,Z2867,Z2867⟩⟩,⟨⟨Z331,Z4626,Z331,Z331⟩,⟨(R Z1223 u23 23),(R Z5682 u91 91),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2230 107),(R Z7177 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3101 124),(R (R Z7795 u64 64) u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4862,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1460 u90 90) u91 91),Z5984,(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u49 Z2490 49),(R (R Z7334 u16 16) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3439⟩,⟨⟨(R Z933 u90 90),Z5030,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1781,(R Z6458 u94 94),Z1781,Z1781⟩,⟨(R u124 Z2668 124),(R Z7433 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3759⟩⟩,⟨⟨⟨Z164,Z4329,Z164,Z164⟩,⟨(R Z1119 u6 6),Z5411,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2076,Z6837,Z2076,Z2076⟩,⟨Z2883,Z7669,Z2883,Z2883⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4734,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1247,Z5756,Z1247,Z1247⟩,⟨(R u43 Z2249 43),(R Z7232 u40 40),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3237⟩,⟨⟨Z610,Z4894,Z610,Z610⟩,⟨(R u87 Z1607 87),Z6190,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2521 113),(R (R Z7356 u16 16) u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3515⟩,⟨⟨Z994,Z5214,Z994,Z994⟩,⟨(R Z1863 u40 40),(R Z6574 u94 94),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2726 113),(R Z7458 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,Z5278,Z1019,Z1019⟩,⟨Z1890,(R Z6708 u64 64),Z1890,Z1890⟩,⟨Z2792,(R Z7511 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4488 u91 91),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1184 87),Z5480,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7047 u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7737 u94 94),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4780,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1322 26),Z5795,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 Z2311 45),(R Z7294 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z774 u77 77),Z4946,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1668,(R Z6280 u16 16),Z1668,Z1668⟩,⟨(R u49 Z2576 49),(R (R Z7385 u16 16) u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4048,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,Z5317,Z1035,Z1035⟩,⟨(R (R Z1969 u6 6) u40 40),Z6781,(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨(R u87 Z2831 87),Z7593,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z300,Z4574,Z300,Z300⟩,⟨(R u87 Z1200 87),(R Z5665 u91 91),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2212 43),Z7103,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3087 124),(R (R Z7781 u64 64) u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z512,Z4809,Z512,Z512⟩,⟨(R u26 Z1415 26),Z5834,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7317 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4997 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1748,Z6336,Z1748,Z1748⟩,⟨(R Z2650 u60 60),(R Z7414 u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4220,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5377,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R Z2021 u40 40),(R Z6809 u94 94),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2871,(R Z7646 u40 40),Z2871,Z2871⟩⟩,⟨⟨(R u87 Z340 87),Z4648,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1228 87),(R Z5688 u91 91),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2235 107),(R Z7184 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3117 45),(R Z7819 u40 40),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z591 u16 16),Z4868,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),Z6012,(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,⟨(R u113 Z2507 113),(R Z7338 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨(R Z958 u23 23),Z5047,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1815 107),Z6474,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2672 124),Z7442,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3763⟩⟩,⟨⟨⟨Z176,Z4334,Z176,Z176⟩,⟨(R u70 Z1127 70),(R Z5446 u91 91),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2081,(R Z6847 u64 64),Z2081,Z2081⟩,⟨Z2887,(R Z7675 u40 40),Z2887,Z2887⟩⟩,⟨⟨(R u70 Z382 70),Z4742,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u93 Z1299 93),Z5762,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7239 u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R Z3260 u125 125)⟩,⟨⟨Z615,Z4922,Z615,Z615⟩,⟨(R u87 Z1618 87),(R Z6212 u40 40),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2526 49),(R Z7360 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3524⟩,⟨⟨Z998,Z5218,Z998,Z998⟩,⟨Z1870,(R Z6584 u94 94),Z1870,Z1870⟩,⟨Z2750,(R Z7474 u40 40),Z2750,Z2750⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3829,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1003,(R Z5251 u91 91),Z1003,Z1003⟩,⟨Z1879,(R (R Z6597 u64 64) u94 94),Z1879,Z1879⟩,⟨(R u126 Z2769 126),Z7479,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z185,Z4350,Z185,Z185⟩,⟨(R u70 Z1140 70),(R Z5453 u91 91),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2087,(R Z6854 u94 94),Z2087,Z2087⟩,⟨Z2892,(R Z7684 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u70 Z390 70),Z4747,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u26 Z1311 26),Z5769,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7251 u40 40),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u126 Z3292 126)⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z4930,(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1636,(R Z6246 u16 16),Z1636,Z1636⟩,⟨(R u49 Z2532 49),(R (R Z7365 u16 16) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3974,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1024,Z5286,Z1024,Z1024⟩,⟨(R u109 Z1918 109),(R Z6758 u40 40),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2810 u23 23),(R Z7535 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4500 u91 91),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1189 87),Z5487,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2155,(R Z7061 u16 16),Z2155,Z2155⟩,⟨(R u43 Z3018 43),(R Z7754 u40 40),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z459,Z4790,Z459,Z459⟩,⟨(R u26 Z1327 26),Z5803,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2331 45),(R Z7300 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3318⟩,⟨⟨(R u78 Z807 78),Z4957,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1674 u94 94),Z6302,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2602 113),(R Z7393 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3633⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,⟨Z1041,(R Z5353 u91 91),Z1041,Z1041⟩,⟨(R u70 Z1976 70),(R Z6787 u40 40),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2841,(R Z7602 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z318,Z4594,Z318,Z318⟩,⟨Z1215,(R Z5673 u91 91),Z1215,Z1215⟩,⟨(R u43 Z2223 43),(R Z7140 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3094 124),(R (R (R Z7786 u40 40) u64 64) u94 94),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4842 u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1424 26),Z5856,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2479,(R (R Z7323 u16 16) u94 94),Z2479,Z2479⟩,Z3393⟩,⟨⟨Z883,Z5016,Z883,Z883⟩,⟨Z1768,Z6384,Z1768,Z1768⟩,⟨(R u124 Z2659 124),Z7424,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3707⟩⟩,⟨⟨⟨Z152,Z4236,Z152,Z152⟩,⟨Z1100,Z5385,Z1100,Z1100⟩,⟨Z2029,Z6822,Z2029,Z2029⟩,⟨Z2876,(R Z7655 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u87 Z345 87),Z4680,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1233 87),(R Z5697 u91 91),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2240 107),Z7200,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z7837 u40 40),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z599,Z4877,Z599,Z599⟩,⟨Z1579,(R Z6134 u94 94),Z1579,Z1579⟩,⟨(R u113 Z2512 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨(R u87 Z981 87),Z5198,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1830 107),(R Z6490 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2688 49),Z7449,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1007,(R Z5257 u91 91),Z1007,Z1007⟩,⟨Z1883,(R Z6632 u40 40),Z1883,Z1883⟩,⟨(R u126 Z2775 126),(R Z7485 u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z189,Z4366,Z189,Z189⟩,⟨(R u87 Z1177 87),Z5467,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2094,(R Z6868 u64 64),Z2094,Z2094⟩,⟨(R Z2942 u125 125),(R Z7701 u94 94),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u70 Z394 70),(R Z4772 u91 91),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u26 Z1315 26),Z5775,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2300 45),(R Z7260 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z748 u16 16),Z4936,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6258 u16 16) u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,Z5293,Z1028,Z1028⟩,⟨(R u109 Z1936 109),(R Z6769 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2818,(R Z7560 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4558,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1193 87),Z5495,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2178,(R (R Z7067 u16 16) u64 64),Z2178,Z2178⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7772 u94 94),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4794,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1371,Z5817,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7305 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3322⟩,⟨⟨(R u78 Z816 78),Z4961,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6312,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),Z7401,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1065 u23 23),(R Z5357 u91 91),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u70 Z1985 70),(R Z6792 u64 64),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7619 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z326 u23 23),Z4618,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1219,(R Z5679 u91 91),Z1219,Z1219⟩,⟨(R u107 Z2227 107),(R Z7173 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3098 124),(R Z7791 u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z565,(R Z4848 u91 91),Z565,Z565⟩,⟨(R u124 Z1457 124),Z5972,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2483 u110 110),(R (R Z7331 u16 16) u64 64),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3432⟩,⟨⟨(R Z930 u90 90),Z5023,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1778,(R Z6428 u40 40),Z1778,Z1778⟩,⟨(R u124 Z2663 124),Z7429,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3721⟩⟩,⟨⟨⟨Z160,Z4254,Z160,Z160⟩,⟨Z1108,Z5403,Z1108,Z1108⟩,⟨Z2046,(R Z6828 u64 64),Z2046,Z2046⟩,⟨Z2880,(R (R Z7659 u64 64) u94 94),Z2880,Z2880⟩⟩,⟨⟨Z359,Z4695,Z359,Z359⟩,⟨(R u87 Z1237 87),Z5753,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2244 43),(R Z7221 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3234 u64 64)⟩,⟨⟨Z607,Z4889,Z607,Z607⟩,⟨(R u93 Z1601 93),Z6156,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2516 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3501⟩,⟨⟨Z991,(R Z5210 u91 91),Z991,Z991⟩,⟨(R Z1858 u40 40),Z6528,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z7455 u40 40) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,Z5272,Z1016,Z1016⟩,⟨Z1887,(R (R Z6670 u40 40) u64 64),Z1887,Z1887⟩,⟨(R u126 Z2780 126),(R Z7503 u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z194,(R Z4480 u91 91),Z194,Z194⟩,⟨(R u87 Z1181 87),Z5475,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2099,(R Z6872 u40 40),Z2099,Z2099⟩,⟨(R u124 Z2975 124),(R Z7733 u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z399,Z4777,Z399,Z399⟩,⟨(R u26 Z1319 26),Z5785,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u45 Z2308 45),(R Z7281 u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨Z758,Z4943,Z758,Z758⟩,⟨Z1658,(R Z6274 u16 16),Z1658,Z1658⟩,⟨(R u113 Z2556 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4028,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z5306,Z1032,Z1032⟩,⟨(R (R Z1965 u6 6) u40 40),(R (R Z6778 u16 16) u64 64),(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨(R u87 Z2823 87),(R Z7577 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u70 Z292 70),Z4570,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u87 Z1197 87),Z5505,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2204 u110 110),(R Z7076 u40 40),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u124 Z3082 124),(R Z7778 u94 94),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u78 Z498 78),Z4803,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1385,Z5827,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7311 u16 16) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3351⟩,⟨⟨Z828,(R Z4993 u91 91),Z828,Z828⟩,⟨Z1731,(R Z6328 u40 40),Z1731,Z1731⟩,⟨Z2628,(R Z7410 u64 64),Z2628,Z2628⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4206 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1072 87),Z5373,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2017 u40 40),(R Z6800 u40 40),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2868,(R Z7629 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u87 Z332 87),Z4628,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1224 u23 23),(R Z5683 u91 91),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2232 107),(R Z7178 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3102 124),(R (R Z7796 u64 64) u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4863,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1503 93),Z5992,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u49 Z2495 49),(R Z7335 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3460⟩,⟨⟨(R Z934 u90 90),Z5035,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1782,(R Z6460 u94 94),Z1782,Z1782⟩,⟨(R u124 Z2669 124),Z7434,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3760⟩⟩,⟨⟨⟨Z165,Z4330,Z165,Z165⟩,⟨(R Z1121 u6 6),Z5414,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2077,(R Z6839 u94 94),Z2077,Z2077⟩,⟨Z2884,(R Z7672 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R (R (R Z379 u6 6) u16 16) u40 40),Z4736,(R (R (R Z379 u6 6) u16 16) u40 40),(R (R (R Z379 u6 6) u16 16) u40 40)⟩,⟨Z1253,Z5757,Z1253,Z1253⟩,⟨(R u43 Z2251 43),Z7233,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3246⟩,⟨⟨Z611,Z4897,Z611,Z611⟩,⟨(R u93 (R u87 Z1612 87) 93),Z6196,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u49 Z2523 49),(R Z7357 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3517⟩,⟨⟨Z995,Z5215,Z995,Z995⟩,⟨Z1864,(R Z6576 u94 94),Z1864,Z1864⟩,⟨Z2734,(R Z7459 u94 94),Z2734,Z2734⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1020,Z5279,Z1020,Z1020⟩,⟨(R u45 Z1892 45),(R Z6732 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2795,Z7526,Z2795,Z2795⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4492 u91 91),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1185 87),Z5481,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7054 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2986 124),(R Z7738 u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4783,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1323 26),Z5796,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2319 109),(R Z7295 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z776 u77 77),Z4947,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1669,(R Z6284 u16 16),Z1669,Z1669⟩,⟨(R u49 Z2578 49),(R (R Z7386 u16 16) u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4056,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1037,Z5321,Z1037,Z1037⟩,⟨Z1970,Z6782,Z1970,Z1970⟩,⟨(R u87 Z2832 87),(R Z7598 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z302,Z4575,Z302,Z302⟩,⟨Z1201,(R Z5666 u91 91),Z1201,Z1201⟩,⟨(R u43 Z2213 43),(R Z7109 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3089 124),(R (R Z7782 u40 40) u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4812,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1416 26),Z5842,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7318 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4998 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z6344,Z1749,Z1749⟩,⟨Z2651,(R Z7417 u40 40),Z2651,Z2651⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4224,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z5378,Z1095,Z1095⟩,⟨Z2022,(R Z6812 u40 40),Z2022,Z2022⟩,⟨Z2872,Z7647,Z2872,Z2872⟩⟩,⟨⟨Z341,Z4652,Z341,Z341⟩,⟨(R u87 Z1229 87),(R Z5689 u91 91),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2236 107),Z7191,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3195 126),(R (R Z7822 u40 40) u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z592,Z4869,Z592,Z592⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R Z6027 u64 64),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,⟨(R u113 Z2508 113),(R Z7339 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨(R Z959 u23 23),Z5050,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1818 107),Z6476,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2673,(R Z7443 u64 64),Z2673,Z2673⟩,Z3764⟩⟩,⟨⟨⟨Z177,Z4336,Z177,Z177⟩,⟨Z1128,(R Z5447 u91 91),Z1128,Z1128⟩,⟨Z2082,(R (R Z6850 u40 40) u94 94),Z2082,Z2082⟩,⟨Z2888,(R Z7676 u40 40),Z2888,Z2888⟩⟩,⟨⟨(R u70 Z383 70),Z4743,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R Z1304 u90 90) u91 91),Z5763,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2272 107),(R Z7242 u40 40),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3261 u125 125)⟩,⟨⟨Z616,(R Z4925 u91 91),Z616,Z616⟩,⟨Z1625,(R Z6230 u64 64),Z1625,Z1625⟩,⟨(R u49 Z2527 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3525⟩,⟨⟨Z999,Z5221,Z999,Z999⟩,⟨Z1873,(R Z6586 u94 94),Z1873,Z1873⟩,⟨(R Z2756 u62 62),(R Z7475 u40 40),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R Z5252 u91 91),Z1004,Z1004⟩,⟨Z1880,(R (R Z6598 u64 64) u94 94),Z1880,Z1880⟩,⟨(R u126 Z2771 126),(R Z7482 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z186,Z4352,Z186,Z186⟩,⟨(R Z1143 u94 94),Z5464,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2089,(R (R Z6855 u64 64) u94 94),Z2089,Z2089⟩,⟨Z2893,(R Z7688 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u70 Z391 70),Z4750,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u26 Z1312 26),Z5770,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2277 107),Z7255,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u126 Z3293 126)⟩,⟨⟨Z724,Z4931,Z724,Z724⟩,⟨(R Z1646 u16 16),(R Z6248 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2549 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3984,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,Z5287,Z1025,Z1025⟩,⟨(R u109 Z1924 109),(R Z6764 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2813 u23 23),(R Z7536 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u70 Z283 70),(R Z4512 u91 91),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u87 Z1190 87),Z5489,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2175,(R (R Z7062 u16 16) u40 40),Z2175,Z2175⟩,⟨(R u43 Z3019 43),(R Z7755 u40 40),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z463,Z4791,Z463,Z463⟩,⟨(R u26 Z1328 26),Z5806,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u45 Z2334 45),(R (R Z7301 u16 16) u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3319⟩,⟨⟨Z809,Z4958,Z809,Z809⟩,⟨(R Z1675 u94 94),Z6304,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2603 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4096,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R Z5354 u91 91),Z1042,Z1042⟩,⟨(R u70 Z1979 70),Z6788,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2844,(R (R Z7604 u64 64) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R Z323 u23 23),Z4600,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1216,(R Z5674 u91 91),Z1216,Z1216⟩,⟨(R u43 Z2224 43),(R Z7141 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3095 124),(R Z7787 u94 94),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4843 u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1425 26),Z5859,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2480,(R (R Z7326 u16 16) u40 40),Z2480,Z2480⟩,Z3395⟩,⟨⟨(R u26 Z894 26),Z5017,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1769,Z6404,Z1769,Z1769⟩,⟨Z2660,(R Z7425 u94 94),Z2660,Z2660⟩,Z3708⟩⟩,⟨⟨⟨Z156,Z4238,Z156,Z156⟩,⟨Z1102,Z5389,Z1102,Z1102⟩,⟨Z2032,(R Z6823 u40 40),Z2032,Z2032⟩,⟨Z2877,(R Z7656 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u87 Z346 87),Z4692,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1234 87),(R Z5698 u91 91),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2241 107),(R Z7201 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7841 u40 40) u64 64),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z602,Z4882,Z602,Z602⟩,⟨Z1582,(R Z6136 u94 94),Z1582,Z1582⟩,⟨(R u113 Z2513 113),(R (R Z7347 u16 16) u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩,⟨⟨(R Z986 u91 91),Z5199,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1833,(R Z6492 u64 64),Z1833,Z1833⟩,⟨(R u49 Z2694 49),Z7451,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,Z5268,Z1008,Z1008⟩,⟨Z1884,(R Z6656 u40 40),Z1884,Z1884⟩,⟨Z2776,(R Z7487 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z190,Z4368,Z190,Z190⟩,⟨(R u87 Z1178 87),Z5468,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2095,(R Z6869 u40 40),Z2095,Z2095⟩,⟨Z2946,(R Z7703 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u70 Z395 70),Z4774,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u26 Z1316 26),Z5778,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2301 45),(R Z7261 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z749 u16 16),Z4937,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6260 u16 16) u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7371 u16 16) u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,Z5298,Z1029,Z1029⟩,⟨Z1939,(R (R Z6770 u16 16) u94 94),Z1939,Z1939⟩,⟨(R u87 Z2820 87),(R Z7569 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u70 Z289 70),Z4560,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u87 Z1194 87),Z5498,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2201,Z7069,Z2201,Z2201⟩,⟨(R u107 Z3037 107),(R (R Z7775 u64 64) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z486 78),Z4795,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1381,Z5822,Z1381,Z1381⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7306 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3325⟩,⟨⟨(R u78 Z817 78),Z4962,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6314 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7402 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4192,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5358 u91 91),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u70 Z1988 70),Z6794,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7622 u40 40) u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z328,Z4619,Z328,Z328⟩,⟨Z1220,(R Z5680 u91 91),Z1220,Z1220⟩,⟨(R u107 Z2228 107),(R Z7174 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3099 124),(R Z7792 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z567,Z4859,Z567,Z567⟩,⟨(R u124 Z1458 124),Z5976,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2484 u110 110),(R Z7332 u16 16),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3433⟩,⟨⟨(R Z931 u90 90),Z5024,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1779,Z6450,Z1779,Z1779⟩,⟨Z2664,Z7430,Z2664,Z2664⟩,Z3756⟩⟩,⟨⟨⟨Z161,Z4256,Z161,Z161⟩,⟨Z1110,Z5404,Z1110,Z1110⟩,⟨Z2047,(R Z6830 u94 94),Z2047,Z2047⟩,⟨Z2881,(R Z7666 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z375 u6 6) u16 16) u40 40),Z4718,(R (R (R Z375 u6 6) u16 16) u40 40),(R (R (R Z375 u6 6) u16 16) u40 40)⟩,⟨Z1244,Z5754,Z1244,Z1244⟩,⟨(R u43 Z2246 43),Z7223,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3235 u64 64)⟩,⟨⟨Z608,Z4890,Z608,Z608⟩,⟨(R u93 Z1602 93),Z6174,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2517 113),(R (R Z7353 u16 16) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3505⟩,⟨⟨Z992,Z5212,Z992,Z992⟩,⟨(R Z1859 u40 40),(R Z6534 u94 94),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2714 113),(R Z7456 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1017,Z5273,Z1017,Z1017⟩,⟨Z1888,(R (R Z6672 u40 40) u64 64),Z1888,Z1888⟩,⟨Z2783,(R Z7506 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z206 1),(R Z4482 u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1182 87),Z5476,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2100,(R (R Z6873 u40 40) u64 64),Z2100,Z2100⟩,⟨(R u126 Z2978 126),(R (R Z7735 u40 40) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z404,Z4778,Z404,Z404⟩,⟨(R u26 Z1320 26),Z5790,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 Z2309 45),(R (R Z7282 u40 40) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨(R Z772 u77 77),Z4944,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1659,(R Z6276 u16 16),Z1659,Z1659⟩,⟨(R u113 Z2557 113),(R (R Z7383 u16 16) u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1033,Z5309,Z1033,Z1033⟩,⟨(R (R Z1966 u6 6) u40 40),Z6779,(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨(R u87 Z2828 87),(R Z7588 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4572,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1198 87),(R Z5663 u91 91),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2205,Z7078,Z2205,Z2205⟩,⟨(R u124 Z3083 124),(R Z7779 u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z503 78),Z4807,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1413,Z5828,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7314 u16 16) u40 40),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4994 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,Z6332,Z1742,Z1742⟩,⟨Z2647,Z7411,Z2647,Z2647⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4208 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z5374,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2018 u40 40),Z6801,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2869,(R Z7634 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u87 Z334 87),Z4630,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1225 u23 23),(R Z5686 u91 91),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u107 Z2233 107),(R (R Z7179 u16 16) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3103 124),(R Z7803 u40 40),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4864,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R Z5994 u94 94),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R u49 Z2505 49),(R Z7336 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3463⟩,⟨⟨Z936,Z5043,Z936,Z936⟩,⟨Z1784,(R Z6470 u40 40),Z1784,Z1784⟩,⟨Z2670,(R Z7435 u94 94),Z2670,Z2670⟩,Z3761⟩⟩,⟨⟨⟨Z172,Z4331,Z172,Z172⟩,⟨(R u70 Z1124 70),(R Z5444 u91 91),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2078,(R Z6842 u40 40),Z2078,Z2078⟩,⟨Z2885,(R Z7673 u40 40),Z2885,Z2885⟩⟩,⟨⟨(R u70 Z380 70),(R Z4739 u91 91),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1254,Z5760,Z1254,Z1254⟩,⟨(R u107 Z2269 107),Z7234,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3255⟩,⟨⟨Z613,Z4900,Z613,Z613⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z6198 u94 94),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2524 49),(R Z7358 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3519⟩,⟨⟨Z996,Z5216,Z996,Z996⟩,⟨Z1867,(R (R Z6578 u40 40) u94 94),Z1867,Z1867⟩,⟨Z2737,(R (R Z7460 u64 64) u94 94),Z2737,Z2737⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1021,Z5280,Z1021,Z1021⟩,⟨(R u45 Z1898 45),(R Z6742 u40 40),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2801,(R Z7532 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z239 65),(R Z4497 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1186 87),Z5482,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7057 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2989 126),(R Z7739 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4784,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1324 26),Z5797,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 Z2322 109),(R Z7296 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u78 Z804 78),Z4951,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1670,(R (R Z6292 u16 16) u64 64),Z1670,Z1670⟩,⟨(R u49 Z2579 49),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,Z5322,Z1038,Z1038⟩,⟨Z1972,Z6783,Z1972,Z1972⟩,⟨(R u87 Z2833 87),(R (R Z7599 u40 40) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z305,Z4586,Z305,Z305⟩,⟨Z1212,(R Z5667 u91 91),Z1212,Z1212⟩,⟨(R u43 Z2214 43),(R Z7117 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3090 124),(R (R Z7783 u40 40) u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4839 u91 91),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1418,Z5843,Z1418,Z1418⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7319 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5001 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z6346 u64 64),Z1754,Z1754⟩,⟨(R Z2652 u60 60),Z7418,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3683⟩⟩,⟨⟨⟨Z139,Z4228,Z139,Z139⟩,⟨Z1096,Z5381,Z1096,Z1096⟩,⟨Z2023,Z6814,Z2023,Z2023⟩,⟨Z2873,(R Z7652 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u87 Z342 87),Z4656,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1230 87),(R Z5692 u91 91),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2237 107),Z7192,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7833 u40 40),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z594,Z4870,Z594,Z594⟩,⟨(R u26 Z1530 26),Z6104,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2509 113),(R Z7341 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩,⟨⟨(R Z962 u23 23),Z5053,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1819 107),Z6478,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2674 124),(R Z7444 u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3765⟩⟩,⟨⟨⟨Z178,Z4344,Z178,Z178⟩,⟨(R u70 Z1131 70),(R Z5448 u91 91),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2083,(R Z6851 u94 94),Z2083,Z2083⟩,⟨Z2889,(R (R Z7677 u40 40) u64 64),Z2889,Z2889⟩⟩,⟨⟨Z384,Z4744,Z384,Z384⟩,⟨(R u26 Z1308 26),Z5764,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2273 107),Z7246,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3262⟩,⟨⟨(R u45 Z631 45),Z4927,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1626,(R Z6232 u64 64),Z1626,Z1626⟩,⟨(R u49 Z2528 49),(R (R Z7362 u16 16) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3531⟩,⟨⟨Z1000,(R Z5248 u91 91),Z1000,Z1000⟩,⟨Z1874,(R Z6588 u94 94),Z1874,Z1874⟩,⟨Z2757,(R Z7476 u40 40),Z2757,Z2757⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28184 ok28184)
