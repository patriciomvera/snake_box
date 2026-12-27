import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056435) (lf 7231952429390097743908) (lf 57349)) (node (lf 1269787) (lf 711647910256951312) (lf 1269787) (lf 1269787)) (node (lf 1432213955031851038) (lf 123159127523406) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 6510321749) (lf 6789149493632830849036) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605864921497911300) (lf 3244303) (lf 9002839863767970807850) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 954846689523925016) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 134154579869812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693605) (lf 8707664921597154050062) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 3457357) (lf 9003083062545895768114) (lf 918828891447050372)) (node (lf 26941055082509) (lf 1008919572671741980) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 1099005866588143720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 8707745989688981749780) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 89619861864464) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645356941328) (lf 9371864818334892130348) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 134704470204565) (lf 1153018270757289992) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488242360368) (lf 1062950677867495480) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1335443) (lf 16980484317) (lf 8707908128071660404772) (lf 1335443)) (node (lf 1302559) (lf 9297933711458680799248) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 950352988990685192) (lf 1613893) (lf 1613893)) (node (lf 1135030266232471756) (lf 8560081960708442816524) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 110511187435657) (lf 3490077) (lf 7231925414389403238448) (lf 110511187435657)) (node (lf 31339370061833) (lf 139648178307096) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388872717) (lf 1099000915631702052) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274535) (lf 882793497827508244) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955787) (lf 3473751) (lf 8781713129760258621496) (lf 113810124955787)) (node (lf 130304007577765) (lf 1144046255204073500) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395921) (lf 1152998479547695112) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127639757) (lf 828752502127525924) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108257235077) (lf 13087637548) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825623077) (lf 1008916274136809536) (lf 3825623077) (lf 3825623077)) (node (lf 1827033) (lf 8707800026287440527368) (lf 1827033) (lf 1827033)) (node (lf 141303419347121) (lf 1062977066146562152) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 11074084997) (lf 9408965512754617893054) (lf 8707655927592038826022) (lf 11074084997)) (node (lf 123705863954577) (lf 8265060158517142978576) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670172895966150788) (lf 1098994316951322636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890896033) (lf 1153022669072302092) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624254603) (lf 3309863) (lf 1153029268558086192) (lf 13624254603)) (node (lf 128104984289445) (lf 1080956277062172700) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323589) (lf 950357389721616432) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960349040680) (lf 9002749779680795328532) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 44533509398537) (lf 3211625) (lf 1153049061915164752) (lf 44533509398537)) (node (lf 16040583345) (lf 8265042151815214858270) (lf 16040583345) (lf 16040583345)) (node (lf 132505178595473) (lf 801728703729385480) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298226494919463764140) (lf 1098969579281874982) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546515) (lf 927853686511222860) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 1080980466318344256) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 6789068428839538032652) (lf 5973385241) (lf 5973385241)) (node (lf 16443662515) (lf 9002758795676143108132) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208302727) (lf 3293443) (lf 6789194546121779052586) (lf 11208302727)) (node (lf 3020234789) (lf 900803493189877784) (lf 3020234789) (lf 3020234789)) (node (lf 99135754527527676485861384) (lf 122606553661476) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 738678309348737038) (lf 1925351) (lf 1925351))) (node (node (lf 81000833945388945089052676) (lf 3375425) (lf 7674674294856513683506) (lf 81000833945388945089052676)) (node (lf 10994736873683535806474) (lf 524316) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806735) (lf 950367285863284792) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110232232) (lf 9002803822876323872788) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450033) (lf 954855485616947240) (lf 1450033) (lf 1450033)) (node (lf 8855446076609772716176) (lf 6494001586253917896712) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718443) (lf 1044931881311469616) (lf 17114718443) (lf 17114718443))) (node (node (lf 88520954912905) (lf 7822104113566684741648) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564851) (lf 8855446071655795523656) (lf 1564851) (lf 1564851)) (node (lf 1007643) (lf 1098966279404814348) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 7231916400593078714404) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548875) (lf 1711436586065756252) (lf 8781478931584518651940) (lf 548875)) (node (lf 2080595979) (lf 8264852992934283558928) (lf 2080595979) (lf 2080595979)) (node (lf 17114325151) (lf 123159530176596) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 6567806579146423091212) (lf 6241820749) (lf 6241820749))) (node (node (lf 84122371432583) (lf 3408145) (lf 8707746001783609655338) (lf 84122371432583)) (node (lf 31339370061863) (lf 7822320290746845429784) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302231115) (lf 950350791846445092) (lf 5302231115) (lf 5302231115)) (node (lf 15906709733) (lf 8560226076996030562318) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794823) (lf 3440975) (lf 1153025970560024632) (lf 43432789794823)) (node (lf 11068532859376786243596) (lf 1144027563506122780) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62127843434573) (lf 140753327775852) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930605) (lf 8707800032884510294036) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013756563) (lf 286748) (lf 12013756563) (lf 12013756563)) (node (lf 11879653521) (lf 9371873825534146887724) (lf 11879653521) (lf 11879653521)) (node (lf 9002984002601856041108) (lf 9002812823478508863496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107217) (lf 1044939577892864062) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 872488965) (lf 14093884496544902398014) (lf 1153051257985663012) (lf 872488965)) (node (lf 10551960982613777367054) (lf 927820693310537744) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 1004417075240370184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778271) (lf 6789203536828359393292) (lf 778271) (lf 778271))) (node (node (lf 7379382255801213173892) (lf 3440927) (lf 9002812845468741419056) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 927828389891653660) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344237589254090412032012) (lf 950356289807319082) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 1071944682177413140) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892837519) (lf 3408225) (lf 1153055657374416952) (lf 13892837519)) (node (lf 15906218149) (lf 756691603112132638) (lf 15906218149) (lf 15906218149)) (node (lf 62127843385361) (lf 720657313366704136) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 1044925284241702948) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954846693886673028) (lf 113260637044800) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7852154917) (lf 1008918473160097856) (lf 7852154917) (lf 7852154917)) (node (lf 1728711) (lf 1153049057083326472) (lf 1728711) (lf 1728711)) (node (lf 132506789224625) (lf 1071986464424575084) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13221601413) (lf 141304224686305) (lf 9002812839971183280166) (lf 13221601413)) (node (lf 123156108132496) (lf 8855364976076177129488) (lf 123156108132496) (lf 123156108132496)) (node (lf 13490512007) (lf 122606285127700) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397716005191840) (lf 1153029266142167052) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 11476885643) (lf 3244331) (lf 1153035865627951152) (lf 11476885643)) (node (lf 101716705222793) (lf 918828887084204060) (lf 101716705222793) (lf 101716705222793)) (node (lf 130306155323533) (lf 140751649767472) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282160193960214593576) (lf 6567806583544469602324) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10035389090457605734408) (lf 3178861) (lf 1153052360450097232) (lf 10035389090457605734408)) (node (lf 12819193999) (lf 8855355976573503766558) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353741) (lf 1044923083607834632) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574799) (lf 828755800662409258) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 31337759285257) (lf 14227767363) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 1135030259721961536) (lf 4362543145) (lf 4362543145)) (node (lf 15101272277) (lf 9002677717688710758412) (lf 15101272277) (lf 15101272277)) (node (lf 2007157) (lf 6789167521225479897124) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 8707655929791062081578) (lf 13355835527)) (node (lf 774711505958748292) (lf 1008889885857382424) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128106595147913) (lf 116010289201200) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 801728704132038670) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136398098436) (lf 3506497) (lf 9002866889763781591090) (lf 81000834017453136398098436)) (node (lf 11611234443) (lf 954873077803057180) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929432590) (lf 1098994319904112696) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742795) (lf 7674647256766074994708) (lf 7315742795) (lf 7315742795))) (node (node (lf 114910844559501) (lf 3391869) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416605713) (lf 1144006672785080360) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 1153012773199069192) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017742) (lf 140749300826160) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 119307280490633) (lf 756683904920027152) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466523) (lf 116561923440716) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 6493992581253686394892) (lf 1810635) (lf 1810635)) (node (lf 17114783987) (lf 9002803831672416895012) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1204357) (lf 16980599029) (lf 9002866882067200196644) (lf 1204357)) (node (lf 1269907) (lf 7527028265980833103888) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 131956428636256) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241755165) (lf 8707628891700623392780) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370119) (lf 3522833) (lf 8707908131370195288106) (lf 110511187370119)) (node (lf 57728185999399) (lf 7822347312344609701912) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 1004399484933111844) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 1153051256509267982) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956875) (lf 3244369) (lf 8560226100085774745656) (lf 9731956875)) (node (lf 11611234469) (lf 1135023662652096540) (lf 11611234469) (lf 11611234469)) (node (lf 44535523123217) (lf 720652915320127496) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016824881924623630630956) (lf 9003074038853966594068) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5704425491) (lf 138546786885660) (lf 5704425491) (lf 5704425491)) (node (lf 132503030833321) (lf 131952938975276) (lf 132503030833321) (lf 132503030833321)) (node (lf 729111) (lf 8707691939896383438856) (lf 729111) (lf 729111)) (node (lf 132507192074417) (lf 1062957274937262148) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1409392645) (lf 141304358985975) (lf 6494019617145101828134) (lf 1409392645)) (node (lf 105014166282383) (lf 1134986279256588304) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377215173) (lf 116009215295500) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826975) (lf 1153019370537369612) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793767399556) (lf 3178789) (lf 8560118009296671146032) (lf 7379454317793767399556)) (node (lf 101716705222823) (lf 10603446300) (lf 101716705222823) (lf 101716705222823)) (node (lf 100344827939109294114897932) (lf 950367284923760682) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 6272631656766815633428) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854093) (lf 3514795) (lf 1153049061109858372) (lf 26939175854093)) (node (lf 11879669927) (lf 900806791725056030) (lf 11879669927) (lf 11879669927)) (node (lf 123709085573325) (lf 7674512142180183867400) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127590605) (lf 140748495519780) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1677910035) (lf 1335360) (lf 1677910035) (lf 1677910035)) (node (lf 7852204053) (lf 1144026463994478656) (lf 7852204053) (lf 7852204053)) (node (lf 1826967) (lf 1153055654153191432) (lf 1826967) (lf 1826967)) (node (lf 8892402629997261095088) (lf 140753864228980) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 7231862348606289805445) (lf 141304291786976) (lf 9002839861568947552294) (lf 7231862348606289805445)) (node (lf 319523) (lf 8855446040869469945872) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 950356288330924052) (lf 1646665) (lf 1646665)) (node (lf 876645) (lf 8707908114877520871436) (lf 876645) (lf 876645))) (node (node (lf 15944059559947) (lf 3178801) (lf 1153049059767681072) (lf 15944059559947)) (node (lf 6789194545579406164104) (lf 11543085084) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306960629901) (lf 950367285460631602) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388489) (lf 9002776801278559600660) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114908697059469) (lf 3342701) (lf 1153051262549065832) (lf 114908697059469)) (node (lf 16040386703) (lf 113260301500446) (lf 16040386703) (lf 16040386703)) (node (lf 123709085524113) (lf 6272631650169745866760) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735787) (lf 1062942981286101034) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573028832560988168) (lf 16107724912) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825541145) (lf 17046683712) (lf 3825541145) (lf 3825541145)) (node (lf 15101272217) (lf 765699906978791436) (lf 15101272217) (lf 15101272217)) (node (lf 7852564565) (lf 8560054952304818077732) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1122313) (lf 3293449) (lf 7674647268860702900266) (lf 1122313)) (node (lf 1026915284114751620) (lf 86871619387416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 116010826072120) (lf 119310502109321) (lf 119310502109321)) (node (lf 8929278100447367282850) (lf 6567779558648170446862) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 3195205) (lf 8560226096787239862322) (lf 95117487743109)) (node (lf 1925291) (lf 1144024264971190300) (lf 1925291) (lf 1925291)) (node (lf 131405666967751) (lf 950373883738456132) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846266603) (lf 7231952420594004721684) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844690577) (lf 3506557) (lf 114910844690577) (lf 114910844690577)) (node (lf 62126769446953) (lf 139649252048936) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632900) (lf 8707628889501600137224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 1062947379332612146) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119309428072601) (lf 918813493921284112) (lf 119309428072601) (lf 119309428072601)) (node (lf 1126004372394033306) (lf 138552156323916) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1728715) (lf 7674584201973245181964) (lf 1728715) (lf 1728715)) (node (lf 8523849851) (lf 7231925407792333471780) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1204359) (lf 17249050861) (lf 8560226089090658467876) (lf 1204359)) (node (lf 1279072873654468628) (lf 7379472327789397770256) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 565315) (lf 139654083887216) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 6567833600744187363340) (lf 16980386013) (lf 16980386013))) (node (node (lf 110510650499205) (lf 3375389) (lf 1153051258388316202) (lf 110510650499205)) (node (lf 57727649128485) (lf 9371900836136794882072) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 1004403882979688484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547813) (lf 792721505279934484) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671497359) (lf 3473749) (lf 1153035866164822072) (lf 10671497359)) (node (lf 15906218155) (lf 1135030259721961500) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395977) (lf 6789032397843495747592) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623227781164) (lf 747687708834709540) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5704458261) (lf 10603749406) (lf 5704458261) (lf 5704458261)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 1153025967338799112) (lf 581655) (lf 581655)) (node (lf 141303419347177) (lf 1062963872007028816) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4630683653) (lf 9445881521099734106334) (lf 6567833615037838524454) (lf 4630683653)) (node (lf 8191210140627843072142) (lf 8265042144118633463824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172896167502018) (lf 950360685840629772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348696) (lf 8560117989505461846028) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2885804043) (lf 3326245) (lf 8707718983484380266544) (lf 2885804043)) (node (lf 128105521160359) (lf 918826688060915740) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 1071972721200316458) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 7010501419716539875348) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398543) (lf 3228003) (lf 1153055658179723332) (lf 44533509398543)) (node (lf 12819243175) (lf 1008893184392560670) (lf 12819243175) (lf 12819243175)) (node (lf 132505178595529) (lf 738678308946083848) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368016167116) (lf 828753601639153702) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 253975) (lf 139648916504640) (lf 253975) (lf 253975)) (node (lf 4228325415) (lf 13825065024) (lf 4228325415) (lf 4228325415)) (node (lf 9076798002143725928598) (lf 6051198665889813790732) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1990771) (lf 6789149506826970382372) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 1153035864956862502) (lf 4764803079)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 1098994317488193556) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925349) (lf 1153051256375050252) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3326257) (lf 1153052358302613552) (lf 42333143965709)) (node (lf 8560118009301034107016) (lf 113254932676636) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8707854109071898132620) (lf 1098994319501459506) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080992019110461640) (lf 7231916391796985692180) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 97317584773263) (lf 3457393) (lf 1153052362329145452) (lf 97317584773263)) (node (lf 1071953479747289230) (lf 138549069316126) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8265082710607389065360) (lf 7674584199774221926408) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194343) (lf 801737501433020464) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094462613) (lf 17046683715) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515672) (lf 8855355999663247949896) (lf 1515672) (lf 1515672)) (node (lf 761883) (lf 882793497290637324) (lf 761883) (lf 761883)) (node (lf 138554908754132) (lf 1153014974101405732) (lf 138554908754132) (lf 138554908754132)))) (node (node (node (lf 40134926016521) (lf 3244301) (lf 7231952432688632627242) (lf 40134926016521)) (node (lf 15503532199) (lf 92369177608216) (lf 15503532199) (lf 15503532199)) (node (lf 128107668906121) (lf 127557510103144) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258181) (lf 7674593210272011567118) (lf 7047258181) (lf 7047258181))) (node (node (lf 774698310208405636) (lf 3408201) (lf 1153049059901898802) (lf 774698310208405636)) (node (lf 59926672416811) (lf 13690830876) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297862) (lf 140752455237700) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 1153022669609173012) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252850312) (lf 3408255) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11216124835161333661736) (lf 109962706092076) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 119311307415701) (lf 7674638242969750470664) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695761) (lf 855785095008075832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7969822190145161576596) (lf 9663905808) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362592287) (lf 116562057658446) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 9002749775282748817420) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 8781451909986754379812) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 90117) (lf 2056427) (lf 7674674287159932289060) (lf 90117)) (node (lf 2080612379) (lf 7379409277394614468624) (lf 2080612379) (lf 2080612379)) (node (lf 1564831) (lf 131955220676686) (lf 1564831) (lf 1564831)) (node (lf 6510321741) (lf 8707610877302113878028) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869319544422404) (lf 3293455) (lf 1153022671085568042) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 1080947480969347096) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 134155385176180) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564549) (lf 9002812826777043746830) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401540) (lf 3490125) (lf 1153052358436831282) (lf 918828891648401540)) (node (lf 59926672416805) (lf 1080977167783411740) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 140753059340392) (lf 1712209) (lf 1712209)) (node (lf 68727060930661) (lf 9002893894868871446548) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403094675) (lf 10939924496) (lf 10403094675) (lf 10403094675)) (node (lf 11879686313) (lf 8855364991469339918380) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406084) (lf 6789203534629336137736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312604388730732592) (lf 1071957877122252856) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1597587) (lf 9445872513900345131228) (lf 1153049058962374692) (lf 1597587)) (node (lf 10551960965571011592206) (lf 9371720687753653223440) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 950357387037261832) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 8707655913298387664908) (lf 794719) (lf 794719))) (node (node (lf 110512261177481) (lf 3522845) (lf 7674647272159237783600) (lf 110512261177481)) (node (lf 57728186064937) (lf 756691601501437980) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162573) (lf 140751649669156) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 936836693356052500) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892706443) (lf 3391835) (lf 9003074058645175894072) (lf 13892706443)) (node (lf 11879686285) (lf 16912449564) (lf 11879686285) (lf 11879686285)) (node (lf 62127843418129) (lf 720654014831771656) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307900154029) (lf 855774099891798052) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83572884127876) (lf 112155286831139) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825623061) (lf 1080973869248479296) (lf 3825623061) (lf 3825623061)) (node (lf 1777863) (lf 8781587002582412951560) (lf 1777863) (lf 1777863)) (node (lf 132507057660081) (lf 1071984265401319528) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13221568645) (lf 141304359002353) (lf 9002803832771928522790) (lf 13221568645)) (node (lf 123705863905425) (lf 8855355968876922372112) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 140751649472524) (lf 1630279) (lf 1630279)) (node (lf 141302345375905) (lf 1153025967607234572) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10403045515) (lf 3326247) (lf 8560226095687728234544) (lf 10403045515)) (node (lf 101716168319113) (lf 11274616860) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724033677) (lf 950360688256548912) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807456308923179341512744) (lf 1153011674492731412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10035389073414974177288) (lf 3228009) (lf 8781713142954398154832) (lf 10035389073414974177288)) (node (lf 16040468623) (lf 8855337962174994251806) (lf 16040468623) (lf 16040468623)) (node (lf 123709085556937) (lf 828750301493657608) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007367613317292) (lf 140748629737510) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546503) (lf 13691805772) (lf 10671546503) (lf 10671546503)) (node (lf 532537) (lf 14227767360) (lf 532537) (lf 532537)) (node (lf 6510288969) (lf 7231790286609372577804) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 1153012775078117412) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 7010555475006696325162) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 918817891967795224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 116009618112550) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990887) (lf 747685508603494414) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3408193) (lf 8707691962986127622194) (lf 81000834017446539126980612)) (node (lf 10994736873683535806474) (lf 138546787123228) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929465414) (lf 1044951124375568440) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992018976014504) (lf 1153018271562596372) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 114908697043081) (lf 3187075) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416605737) (lf 1008898681950699560) (lf 35737416605737) (lf 35737416605737)) (node (lf 696403) (lf 6789149491433807593480) (lf 696403) (lf 696403)) (node (lf 17114718439) (lf 1062946279820984368) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715631349909) (lf 8855121781696298680336) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564843) (lf 139651399532616) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 140748226920460) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800691) (lf 7674638258362913259556) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1711436586065690716) (lf 9002839860469435924516) (lf 77978150488493595035746308)) (node (lf 10671579283) (lf 8855148803294062952464) (lf 10671579283) (lf 10671579283)) (node (lf 35738356228145) (lf 131955623329876) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369941) (lf 6789167508031340363788) (lf 8389369941) (lf 8389369941))) (node (node (lf 92918464454791) (lf 3440913) (lf 1153029268155433002) (lf 92918464454791)) (node (lf 26940786663433) (lf 109961363914776) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181295691) (lf 950352990869733412) (lf 7181295691) (lf 7181295691)) (node (lf 16443580645) (lf 1153035863346249742) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961376916589078724614) (lf 3457359) (lf 8707746009480191049784) (lf 9961376916589078724614)) (node (lf 97318390292645) (lf 1008922871206674460) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523155985) (lf 140753327874156) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722466349) (lf 9002947938064399990804) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 1335324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686377) (lf 8855392013067104190508) (lf 16174686377) (lf 16174686377)) (node (lf 9003002017000365523092) (lf 1153019370268934152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 140750240350270) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1409359877) (lf 14093884496544365527102) (lf 9003083054849314373668) (lf 1409359877)) (node (lf 88521357615247) (lf 1008885487811166224) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115943859833552900) (lf 1098994316682887176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 7674647252368028483596) (lf 1843423) (lf 1843423))) (node (node (lf 7379454313395251101828) (lf 3473695) (lf 1153019372953288752) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 954849988058529820) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827885064449117683724) (lf 950357389318963242) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257831) (lf 1098966279941685268) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600770206283894702214) (lf 3440993) (lf 1153035866567475262) (lf 7600770206283894702214)) (node (lf 130303739076749) (lf 8264898036627138740254) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192721) (lf 6493920521460625080328) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091597) (lf 1062939682751217700) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 116558232961156) (lf 131952334995520) (lf 116558232961156) (lf 116558232961156)) (node (lf 7852154901) (lf 1080976068271767616) (lf 7852154901) (lf 7852154901)) (node (lf 2023635) (lf 9003074032256896827400) (lf 2023635) (lf 2023635)) (node (lf 141303419117745) (lf 1099008062188847212) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 11074183301) (lf 141304291885296) (lf 7674674288259443916838) (lf 11074183301)) (node (lf 1008894837821472912) (lf 113259361976336) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893165191) (lf 950349691261059092) (lf 13893165191) (lf 13893165191)) (node (lf 9445746397716005126304) (lf 8560226075896518934540) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13624500363) (lf 3309867) (lf 8707908134668730171440) (lf 13624500363)) (node (lf 128105521225897) (lf 927836086473162780) (lf 128105521225897) (lf 128105521225897)) (node (lf 130306960629957) (lf 140752455073840) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 6789167512429386874900) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79724190736521) (lf 3195245) (lf 1153055658985029712) (lf 79724190736521)) (node (lf 16040583339) (lf 112160789856286) (lf 16040583339) (lf 16040583339)) (node (lf 123709085556881) (lf 1062937482117349384) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438291535) (lf 882798996190953514) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10330428896601853558792) (lf 14228676692) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 1144037459110920256) (lf 4362543129) (lf 4362543129)) (node (lf 14564368585) (lf 1153002877862707212) (lf 14564368585) (lf 14564368585)) (node (lf 8389566579) (lf 7010528450110397169700) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 11208417415) (lf 3178761) (lf 9002803834970951778346) (lf 11208417415)) (node (lf 1026915284316102818) (lf 10200776728) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107132035269) (lf 122607358967856) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925315) (lf 828750301896310798) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743115) (lf 3522881) (lf 1153025970157371442) (lf 95117487743115)) (node (lf 11611234443) (lf 1008916274136809500) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 1099000916973879352) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742763) (lf 8707664924895688933396) (lf 7315742763) (lf 7315742763))) (node (node (lf 97317584773257) (lf 3416479) (lf 97317584773257) (lf 97317584773257)) (node (lf 62126769446957) (lf 7822320299542938452008) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 6494019600652427411464) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 828760198708920370) (lf 1974385) (lf 1974385))) (node (node (lf 119309428007061) (lf 774698303697944592) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056371) (lf 8855446073854818779212) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 6567779557548658819084) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 1153018272636338212) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1335429) (lf 16980599021) (lf 1153025969217847332) (lf 1335429)) (node (lf 1269899) (lf 7822176171160722800656) (lf 1269899) (lf 1269899)) (node (lf 175926223028272) (lf 138553498501216) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369885) (lf 8781415867995595816972) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261111943) (lf 3375385) (lf 1153049059365027882) (lf 110512261111943)) (node (lf 57727112241161) (lf 113259898847256) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 950357388916310052) (lf 15772278987) (lf 15772278987)) (node (lf 15906676933) (lf 738678309751390228) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 3375445) (lf 8707800052675719594040) (lf 87420906365063)) (node (lf 95119232770189) (lf 1144030862041055260) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 6051162634893771505672) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016382146554406048989228) (lf 1153051256911921172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 15944596496389) (lf 138546787147804) (lf 15944596496389) (lf 15944596496389)) (node (lf 132503030833297) (lf 9298239971626505338924) (lf 132503030833297) (lf 132503030833297)) (node (lf 974931) (lf 9002839845076273135624) (lf 974931) (lf 974931)) (node (lf 141303419363537) (lf 1098986071956291652) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 2483134469) (lf 141304358985967) (lf 6789167522324991524902) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 1143993478645547024) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111478853765) (lf 950349690724188172) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 7010591487311040937996) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3195173) (lf 8707691961886615994416) (lf 1138699)) (node (lf 97318121824393) (lf 1134993975837704220) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082885) (lf 950373881993625642) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 6493992585651732906004) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 3539297) (lf 9003074065242245660740) (lf 44531361898509)) (node (lf 12819243179) (lf 918821190502973470) (lf 12819243179) (lf 12819243179)) (node (lf 132505178595533) (lf 8707529810309797806088) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127590573) (lf 765703206855852070) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080579607) (lf 548928) (lf 2080579607) (lf 2080579607)) (node (lf 7852040213) (lf 954876376337989696) (lf 7852040213) (lf 7852040213)) (node (lf 2023623) (lf 6789041407241773760524) (lf 2023623) (lf 2023623)) (node (lf 9445818464107209818288) (lf 6272640672762163413028) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1105927) (lf 141304157569248) (lf 1153022670817132582) (lf 1105927)) (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 950360686377500692) (lf 57729796874309) (lf 57729796874309)) (node (lf 876647) (lf 1153049057351761932) (lf 876647) (lf 876647))) (node (node (lf 42332338626571) (lf 3211569) (lf 8781713125362212110384) (lf 42332338626571)) (node (lf 8560081976655523119240) (lf 1135001672419213340) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132676) (lf 1044951123972915250) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388457) (lf 1153014973027663892) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 88520417992841) (lf 3162479) (lf 1153052362060709992) (lf 88520417992841)) (node (lf 16040583311) (lf 116558836432926) (lf 16040583311) (lf 16040583311)) (node (lf 132505178546321) (lf 6567779555349635563528) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192090831) (lf 1071950180540858410) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10330573028832560971784) (lf 16913031292) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 7600977402648716738632) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564270233) (lf 792721504743063564) (lf 14564270233) (lf 14564270233)) (node (lf 139104664576213) (lf 8707628904894762926116) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13745036271623) (lf 3326217) (lf 8707664936990316838954) (lf 13745036271623)) (node (lf 1368103) (lf 756688304577249304) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 122607895838776) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876069) (lf 6789140487533087719438) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 3227973) (lf 9002947954557074407474) (lf 112709673787525)) (node (lf 1417261) (lf 927853678659469340) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 1062965523690389572) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726091) (lf 7674674278363839266836) (lf 15906726091) (lf 15906726091))) (node (node (lf 6493974569610265067656) (lf 3539325) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 62125695639569) (lf 11543248940) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762089264516544363790356) (lf 1153014972222357512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 1071954578587369522) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119309428007049) (lf 927820693310242832) (lf 119309428007049) (lf 119309428007049)) (node (lf 2072749) (lf 139651667968076) (lf 2072749) (lf 2072749)) (node (lf 2056403) (lf 8560027917512914272268) (lf 2056403) (lf 2056403)) (node (lf 8389615723) (lf 7674647265562168016932) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1597575) (lf 17249050845) (lf 8707800041680603316260) (lf 1597575)) (node (lf 1279072873654468620) (lf 7527046280379342618640) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1614019) (lf 139654889193596) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 6789194529629104635916) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370117) (lf 3391773) (lf 1153052357899960362) (lf 110511187370117)) (node (lf 31338833158153) (lf 123155503644696) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 1062965521542905892) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 801728704534691860) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124972175) (lf 3490133) (lf 8707908139066776682552) (lf 113810124972175)) (node (lf 130303739125901) (lf 1144037459110920220) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 7231754255613330292744) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 765702107344224292) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1946329093) (lf 13087522846) (lf 1946329093) (lf 1946329093)) (node (lf 942131) (lf 918844280247222336) (lf 942131) (lf 942131)) (node (lf 974871) (lf 7674728314962298044424) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 1071971071261786192) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4630814725) (lf 9445881521099733975230) (lf 6789194543922755797030) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 8855337954478412857360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7822338331541218279556) (lf 950367282910494732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348688) (lf 8707691942095406694412) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9597722763) (lf 3162407) (lf 1153025970023153712) (lf 9597722763)) (node (lf 128104447402121) (lf 927833887449874460) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 1098994318964588586) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227529) (lf 7231862348601457147924) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 26939175837705) (lf 3309923) (lf 8707908152260916215888) (lf 26939175837705)) (node (lf 11879637135) (lf 10603724830) (lf 11879637135) (lf 11879637135)) (node (lf 114912858284177) (lf 747685508200841224) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368016167084) (lf 882796797167697958) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893331) (lf 918844288233209928) (lf 10268893331) (lf 10268893331)) (node (lf 4228276263) (lf 1135020364117164096) (lf 4228276263) (lf 4228276263)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 7674593222366639472676) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 1153049059096592422) (lf 2617368583)) (node (lf 1400995) (lf 139647641436176) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877828) (lf 140751649538068) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990885) (lf 1153052355886694412) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3359031) (lf 1153055656837546032) (lf 42334217707533)) (node (lf 1400875) (lf 116553870213148) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1099000916571226162) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110461608) (lf 7674638249566820237332) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114909770817679) (lf 3482023) (lf 1153055660864077932) (lf 114909770817679)) (node (lf 1071961176731369614) (lf 139648580960286) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8855378520966094717072) (lf 8560027915313891016712) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735759) (lf 828759099197292592) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416516248) (lf 8265069196502723313736) (lf 12416516248) (lf 12416516248)) (node (lf 680011) (lf 936836692819181580) (lf 680011) (lf 680011)) (node (lf 134706416615636) (lf 6567833613938326896676) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 7674674290458467172394) (lf 40134926082057)) (node (lf 15503515783) (lf 7379472332187444281368) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769540) (lf 127558315409512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258149) (lf 6789167509130851991566) (lf 7047258149) (lf 7047258149))) (node (node (lf 918813498284261508) (lf 3424585) (lf 8781713126461723738162) (lf 918813498284261508)) (node (lf 24741897609229) (lf 1135019264605519900) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 1062965524495695952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 9002866873271107174420) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914660876304) (lf 8855355984270085161004) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134704738771093) (lf 8560081958509419560968) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695729) (lf 882806692772347960) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7969822186296669536392) (lf 1134986279256293392) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523358271) (lf 9298113889528636407886) (lf 8523358271) (lf 8523358271)) (node (lf 2056347) (lf 1153011673955860492) (lf 2056347) (lf 2056347)) (node (lf 17114816755) (lf 9002812838871671652388) (lf 17114816755) (lf 17114816755)))))) (node (node (node (node (node (lf 90119) (lf 2072701) (lf 8560118002699601379364) (lf 90119)) (node (lf 1946378259) (lf 7526983229984559317008) (lf 1946378259) (lf 1946378259)) (node (lf 2089151) (lf 138552290541646) (lf 2089151) (lf 2089151)) (node (lf 8389402717) (lf 1153012773467504652) (lf 8389402717) (lf 8389402717))) (node (node (lf 79791760605869320014209030) (lf 3326223) (lf 8707718980185845383210) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 10201071640) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 17181597856) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564517) (lf 8707691943194918322190) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3359055) (lf 1153055656971763762) (lf 1171471)) (node (lf 59926672416781) (lf 13825064988) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 1099008065611399276) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722662989) (lf 1153029266679037972) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12013707411) (lf 13087408144) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 113261241024556) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 7674647250169005228040) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 1098979474886524984) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 7158066364012550996100) (lf 2089087) (lf 8781713118765142343716) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 900799095143661584) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55530505183301) (lf 950360685572194312) (lf 55530505183301) (lf 55530505183301)) (node (lf 778319) (lf 9002803818478277361676) (lf 778319) (lf 778319))) (node (node (lf 110512261243017) (lf 3359007) (lf 8560090987698906873904) (lf 110512261243017)) (node (lf 57727649128457) (lf 900806791724777500) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551661581) (lf 140752454975524) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 1044923084413141012) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480967) (lf 3318163) (lf 1153051259327840312) (lf 10671480967)) (node (lf 15906250925) (lf 17046683676) (lf 15906250925) (lf 15906250925)) (node (lf 62128917192777) (lf 7674485120582419595272) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 882795697656070180) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954846693886673028) (lf 112161125400640) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7852204083) (lf 13422362688) (lf 7852204083) (lf 7852204083)) (node (lf 2023641) (lf 9002947931467330224136) (lf 2023641) (lf 2023641)) (node (lf 141303419314385) (lf 1099005863165591656) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 10000375941) (lf 141304359002337) (lf 1153018272770555942) (lf 10000375941)) (node (lf 88521290481808) (lf 112159850332176) (lf 88521290481808) (lf 88521290481808)) (node (lf 5302198343) (lf 140752454778892) (lf 5302198343) (lf 5302198343)) (node (lf 9445746397716005191888) (lf 7674728317161321299980) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11476787339) (lf 3162411) (lf 8707800048277673082928) (lf 11476787339)) (node (lf 128105521160357) (lf 1134999473395925020) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306960662733) (lf 950367285326413872) (lf 130306960662733) (lf 130306960662733)) (node (lf 13282128667113555558440) (lf 6494001592850987663380) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389090457605750796) (lf 3309929) (lf 9003074071839315427408) (lf 10035389090457605750796)) (node (lf 11476983951) (lf 109961766567966) (lf 11476983951) (lf 11476983951)) (node (lf 132505178579145) (lf 882793497022201864) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 792727003643379754) (lf 1957999) (lf 1957999))) (node (node (lf 711652314142883974) (lf 13826023502) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 466985) (lf 1080987063388209216) (lf 466985) (lf 466985)) (node (lf 6510288921) (lf 7674512144379207122956) (lf 6510288921) (lf 6510288921)) (node (lf 16846315699) (lf 6494019616045590200356) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 10134610055) (lf 3326211) (lf 7231916403891613597738) (lf 10134610055)) (node (lf 125905692598437) (lf 927825091356753944) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514274869385) (lf 116009886548010) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892547) (lf 765699907113009166) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136398098442) (lf 3440961) (lf 9002839868166017318962) (lf 81000834017453136398098442)) (node (lf 1342130965958639626) (lf 139646432968732) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100948774286038799349235726) (lf 1062965522885083192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925227) (lf 6789203541226405904404) (lf 1925227) (lf 1925227))) (node (node (lf 97317584773261) (lf 3219847) (lf 97317584773261) (lf 97317584773261)) (node (lf 26941055115281) (lf 1080956277062369320) (lf 26941055115281) (lf 26941055115281)) (node (lf 1745107) (lf 7674593206973476683784) (lf 1745107) (lf 1745107)) (node (lf 16040911055) (lf 1071953479075741744) (lf 16040911055) (lf 16040911055))) (node (node (lf 119307817394325) (lf 83572547584016) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564827) (lf 8265069198701746569292) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 6125057699778824273932) (lf 1827037) (lf 1827037)) (node (lf 8523800679) (lf 8560081973902582349860) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1106053) (lf 1711436585663037532) (lf 1153022670682914852) (lf 1106053)) (node (lf 10671579275) (lf 86871082516496) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047669808) (lf 138552693194836) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820701) (lf 7231889365801174908940) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499207) (lf 3457297) (lf 8707800044979138199594) (lf 110510650499207)) (node (lf 57727649128487) (lf 7822338305145354944536) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 1004396186398179364) (lf 13893214411) (lf 13893214411)) (node (lf 15638241477) (lf 1153049057485979662) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961593089371192508422) (lf 3490127) (lf 9002893914660080746552) (lf 9961593089371192508422)) (node (lf 11879686315) (lf 1080980466318344220) (lf 11879686315) (lf 11879686315)) (node (lf 53331750412361) (lf 140753864646772) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792233005) (lf 1153035863748902932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 548892) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 116559775957036) (lf 16174686353) (lf 16174686353)) (node (lf 729159) (lf 7674674271766769500168) (lf 729159) (lf 729159)) (node (lf 141303419363561) (lf 936856485370658884) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 2483101701) (lf 14093884494345342271550) (lf 1153052357497307172) (lf 2483101701)) (node (lf 105014166282395) (lf 1080943082922835984) (lf 105014166282395) (lf 105014166282395)) (node (lf 117111747322053) (lf 140751649439752) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827023) (lf 8707664920497642422284) (lf 1827023) (lf 1827023))) (node (node (lf 7379454317793297612932) (lf 3490079) (lf 7010591507102250238000) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 1008893184392282140) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 950360687853895722) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 140748226986004) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 3473761) (lf 8707800059272789360708) (lf 1187857)) (node (lf 15906218125) (lf 92369580261406) (lf 15906218125) (lf 15906218125)) (node (lf 101553901283135817486237712) (lf 6567707497755597504520) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104396091565) (lf 1071946882005975076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 116558434312324) (lf 131948912074816) (lf 116558434312324) (lf 116558434312324)) (node (lf 3825508373) (lf 13690830912) (lf 3825508373) (lf 3825508373)) (node (lf 1728663) (lf 1153051256106614792) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014928) (lf 140753327358060) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 13221666949) (lf 141304291885280) (lf 8560118003799113007142) (lf 13221666949)) (node (lf 123156108083344) (lf 9298086833846011674640) (lf 123156108083344) (lf 123156108083344)) (node (lf 15503777927) (lf 950350790772703252) (lf 15503777927) (lf 15503777927)) (node (lf 9445746397715736690848) (lf 8707800028486463782924) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 7453250302387237781643) (lf 3326251) (lf 8781695110963702595632) (lf 7453250302387237781643)) (node (lf 128104984289417) (lf 954857684640038940) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793800333) (lf 950360688390766642) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404841) (lf 7674611227969055965204) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 88520417992845) (lf 3244397) (lf 8781713156148537688168) (lf 88520417992845)) (node (lf 16040419471) (lf 8265069173412979130398) (lf 16040419471) (lf 16040419471)) (node (lf 132505178579089) (lf 1098966279136378888) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503584177088541573222) (lf 936842191719497770) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10330573011789929414664) (lf 15033983072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543145) (lf 16107044928) (lf 4362543145) (lf 4362543145)) (node (lf 14564368537) (lf 738678309214519308) (lf 14564368537) (lf 14564368537)) (node (lf 8389566565) (lf 7231889378995314442276) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13356032135) (lf 3211529) (lf 1153018273038991402) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 1134990677302804504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 116010423418930) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990851) (lf 936836692953399310) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 3547567) (lf 8707746006181656166450) (lf 112709673787531)) (node (lf 15772000427) (lf 13422362652) (lf 15772000427) (lf 15772000427)) (node (lf 131405666967755) (lf 140751649833016) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960491) (lf 9002812830075578630164) (lf 7449960491) (lf 7449960491))) (node (node (lf 114909770817673) (lf 3441021) (lf 114909770817673) (lf 114909770817673)) (node (lf 62125695672337) (lf 7822338313941447966760) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 6789167505832317108232) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 936846589766008882) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715631349897) (lf 79169132396560) (lf 101715631349897) (lf 101715631349897)) (node (lf 1400987) (lf 123158993305676) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 6789140486433576091660) (lf 1810587) (lf 1810587)) (node (lf 139654554599654) (lf 6789203550022498926628) (lf 139654554599654) (lf 139654554599654))))) (node (node (node (node (lf 1597573) (lf 141304224719085) (lf 8707745998485074772004) (lf 1597573)) (node (lf 1279038238836817932) (lf 8264898028930557345808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047669808) (lf 139653010145376) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 9002776796880513089548) (lf 15101305045) (lf 15101305045))) (node (node (lf 84122371432581) (lf 3408153) (lf 8781713122063677227050) (lf 84122371432581)) (node (lf 31339370061861) (lf 8855392002071987912728) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893197963) (lf 1004400584444756004) (lf 13893197963) (lf 13893197963)) (node (lf 15906676901) (lf 747685509006147604) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956871) (lf 3391829) (lf 8781587028970692018232) (lf 9731956871)) (node (lf 130303739125925) (lf 1080987063388209180) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412305) (lf 6272523563778688778248) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824881924623630434348) (lf 1153052356423565332) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1946361877) (lf 10603487262) (lf 1946361877) (lf 1946361877)) (node (lf 132503030800529) (lf 9372026947921477763116) (lf 132503030800529) (lf 132503030800529)) (node (lf 778263) (lf 1153022668803866632) (lf 778263) (lf 778263)) (node (lf 141303419363505) (lf 140750643003460) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4630618117) (lf 141304358953151) (lf 8707628905994274553894) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 7527172381168909221904) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 950352989259120652) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 7231952416195958210572) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3227941) (lf 9002839867066505691184) (lf 1006739467)) (node (lf 128104984289447) (lf 1144001175226662940) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323595) (lf 1044951123436044330) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 6567779561946705330196) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 3162467) (lf 1153051260133146692) (lf 26939175854089)) (node (lf 11879669903) (lf 927828389891932190) (lf 11879669903) (lf 11879669903)) (node (lf 114912858316945) (lf 9002677715489687502856) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307497500845) (lf 792724804620124198) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677910023) (lf 1597504) (lf 1677910023) (lf 1677910023)) (node (lf 4228325427) (lf 1008919572671742016) (lf 4228325427) (lf 4228325427)) (node (lf 1630359) (lf 1152999579327774732) (lf 1630359) (lf 1630359)) (node (lf 9445818464106941382832) (lf 6494001601647080685604) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1006706695) (lf 3162371) (lf 1153029267886997542) (lf 1006706695)) (node (lf 417827) (lf 131951059927056) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 950367283447365652) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 8781713105571002810380) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559941) (lf 3244337) (lf 9003074054247129382960) (lf 15944059559941)) (node (lf 8560118005452542083208) (lf 109955995140124) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8117504253868195217548) (lf 1062965522482430002) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108474212521) (lf 6567833605142233874452) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015049) (lf 3342703) (lf 1153055660595642472) (lf 97316511015049)) (node (lf 855780697633505422) (lf 123155906297886) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132506252353681) (lf 6789140484234552836104) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194347) (lf 1098971778305130538) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520954929301) (lf 17046683683) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416516248) (lf 7822338331533634011208) (lf 12416516248) (lf 12416516248)) (node (lf 761931) (lf 801728703997820940) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 8781415881189735350308) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 22541666230281) (lf 3178765) (lf 9002812842170206535722) (lf 22541666230281)) (node (lf 10847144904496058220550) (lf 7527028270378879615000) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668971721) (lf 116011631378500) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315726437) (lf 9002749776382260445198) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 3293509) (lf 1153035865762168882) (lf 112711552868493)) (node (lf 26941055131685) (lf 954875276826345500) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532717199) (lf 1098994320709419076) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726059) (lf 8707691946493453205524) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638247921714299016) (lf 3359103) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 62126769446929) (lf 7527172396562072010796) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632852) (lf 6567833598545164107784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 1098976176351641650) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6789122479188201341064) (lf 1008885487810871312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2064556) (lf 8265096221399022469198) (lf 2064556) (lf 2064556)) (node (lf 1728667) (lf 8707601870102859120652) (lf 1728667) (lf 1728667)) (node (lf 17114833147) (lf 8560090981101837107236) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1204363) (lf 16980549869) (lf 9002947946860493013028) (lf 1204363)) (node (lf 10478164980977407000588) (lf 8855211853688846254096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 116009215262728) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 7231916387398939181068) (lf 16980353237) (lf 16980353237))) (node (node (lf 110512261111941) (lf 3440925) (lf 1153055656434892842) (lf 110512261111941)) (node (lf 57728185999397) (lf 131951596797976) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710733) (lf 1062972118612672548) (lf 59928551710733) (lf 59928551710733)) (node (lf 9003074085041038983332) (lf 828750302298963988) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13892722831) (lf 3539285) (lf 9003056044246666379320) (lf 13892722831)) (node (lf 11879686309) (lf 16107044892) (lf 11879686309) (lf 11879686309)) (node (lf 44535388905489) (lf 7674476113383164837896) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873101) (lf 792723705108496420) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704491029) (lf 13087604776) (lf 5704491029) (lf 5704491029)) (node (lf 16308920467) (lf 927851479636181056) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038938879508502) (lf 1153029265873731592) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856689) (lf 1098992669026058320) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 9463472261) (lf 9445881521099197104318) (lf 7674638259462424887334) (lf 9463472261)) (node (lf 88521357598865) (lf 109960827043856) (lf 88521357598865) (lf 88521357598865)) (node (lf 8412634141899923931268) (lf 950373879980359692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315920) (lf 8781478918390379118604) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10403029131) (lf 3211559) (lf 8707746005082144538672) (lf 10403029131)) (node (lf 101716705222821) (lf 954855485616750620) (lf 101716705222821) (lf 101716705222821)) (node (lf 130305886871693) (lf 140751649718314) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129453998121) (lf 7674584206371291693076) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361882121) (lf 3342691) (lf 8781695128555888640080) (lf 44531361882121)) (node (lf 16040468647) (lf 1144001175226941470) (lf 16040468647) (lf 16040468647)) (node (lf 132506252353743) (lf 765699906710355976) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855504637150434525356) (lf 1044926383753330726) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671562903) (lf 927851487487967304) (lf 10671562903) (lf 10671562903)) (node (lf 11437512781245633052694) (lf 1144027563506122816) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 6510288981) (lf 6493920523659648335884) (lf 6510288981) (lf 6510288981)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9597689991) (lf 3227907) (lf 1153051258119880742) (lf 9597689991)) (node (lf 1466531) (lf 711652306021744664) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 140752454844436) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876163) (lf 1153055654421626892) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3211583) (lf 7010591508201761865778) (lf 42334217805837)) (node (lf 1342096881098178570) (lf 123151745286172) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 8707854109071898083468) (lf 140751649783858) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855486620552901755048) (lf 8560081965106489327636) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114910844559503) (lf 3506545) (lf 1153055660998295662) (lf 114910844559503)) (node (lf 1071961176731336846) (lf 94569274638376) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8855446076609906966672) (lf 8707601867903835865096) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114734831) (lf 882802294725836848) (lf 17114734831) (lf 17114734831))) (node (node (lf 101715631349911) (lf 6346364587667236257808) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416516248) (lf 8855365006862502707272) (lf 12416516248) (lf 12416516248)) (node (lf 1007691) (lf 1044923083876270092) (lf 1007691) (lf 1007691)) (node (lf 1135041812513980628) (lf 6789194542823244169252) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 79790579942186610048679940) (lf 3326221) (lf 8560118005998136262698) (lf 79790579942186610048679940)) (node (lf 1035920284480454790) (lf 94568200896536) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7969930299079227113608) (lf 129756533358700) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852630117) (lf 1153014972625010702) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046280383705464964) (lf 3375437) (lf 9003074055346641010738) (lf 7527046280383705464964)) (node (lf 59926403964965) (lf 1144026463994478620) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 140751650029648) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 1153025968144105492) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333661712) (lf 112161729380396) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 121510330671253) (lf 8707655911099364409352) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722499121) (lf 936849888300892216) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7969822190145161576584) (lf 1143993478645252112) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823350956063) (lf 9371900865823608832078) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 6272640659568023879692) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816747) (lf 1153019372147982372) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 548871) (lf 1711436586065756268) (lf 8707691955289546227748) (lf 548871)) (node (lf 2080595987) (lf 7600770206279531741200) (lf 2080595987) (lf 2080595987)) (node (lf 17114325151) (lf 139651802185806) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 6494019602851450667020) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605869320014209028) (lf 3375377) (lf 7674728333653995716650) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 7527172385566955733016) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 17181696160) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 1153022669206519822) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789811215) (lf 3408207) (lf 9002866893062316474424) (lf 43432789811215)) (node (lf 59926403915789) (lf 1135020364117164060) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 1099008066416705644) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 8560226080294565445652) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 13087473688) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 9298086849239174463532) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 8707664918298619166728) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363565) (lf 140749837697080) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1089541) (lf 14093884496544902529118) (lf 9003074047650059616292) (lf 1089541)) (node (lf 10551960982613777399822) (lf 918813493921579024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 950373879711924232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 1153018271025725452) (lf 1040479) (lf 1040479))) (node (node (lf 6198790635083801870468) (lf 3408159) (lf 8707664940288851722288) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 918821190502694940) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947140) (lf 950352991003951142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 1062937482922655764) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706439) (lf 3375457) (lf 1153052358839484472) (lf 13892706439)) (node (lf 11611185293) (lf 1144052852273938460) (lf 11611185293) (lf 11611185293)) (node (lf 53331750363153) (lf 1152999579059339272) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823949) (lf 936838893184614436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 116558434312338) (lf 112155286855744) (lf 116558434312338) (lf 116558434312338)) (node (lf 3422855189) (lf 927853678659469376) (lf 3422855189) (lf 3422855189)) (node (lf 1777815) (lf 1153035862943596552) (lf 1777815) (lf 1777815)) (node (lf 141303419314353) (lf 140753058922600) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 11074117765) (lf 141304358904033) (lf 6789203551122010554406) (lf 11074117765)) (node (lf 123156108132504) (lf 8265069165716397735952) (lf 123156108132504) (lf 123156108132504)) (node (lf 13893181639) (lf 116009215361044) (lf 13893181639) (lf 13893181639)) (node (lf 8302034753247350751392) (lf 8707745985290935238668) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624270987) (lf 3195179) (lf 8781587024572645507120) (lf 13624270987)) (node (lf 128104447385737) (lf 1144006672784883740) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301325) (lf 1098994319367241776) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282160193960348811304) (lf 6494019607249497178132) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10035389090457605750792) (lf 3342697) (lf 1153051260938453072) (lf 10035389090457605750792)) (node (lf 16040419495) (lf 8265060166213724373022) (lf 16040419495) (lf 16040419495)) (node (lf 114912724066449) (lf 936836692550746120) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826572574827) (lf 801734202898137130) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1253401) (lf 14227767331) (lf 1253401) (lf 1253401)) (node (lf 466969) (lf 15033172032) (lf 466969) (lf 466969)) (node (lf 5973286937) (lf 8707529812508821061644) (lf 5973286937) (lf 5973286937)) (node (lf 9224480056519836713138) (lf 6567806592340562624548) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 8560081977201117233194) (lf 11208351879)) (node (lf 125905424130181) (lf 954846689523630104) (lf 125905424130181) (lf 125905424130181)) (node (lf 128107132035271) (lf 122606956314666) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 792721504877281294) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017453136196747268) (lf 3473729) (lf 1153022671622438962) (lf 81000834017453136196747268)) (node (lf 1417387) (lf 927851479636181020) (lf 1417387) (lf 1417387)) (node (lf 100949364644900102929465358) (lf 1062972119954849848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976939) (lf 7010564470111323176980) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817677) (lf 3375485) (lf 114909770817677) (lf 114909770817677)) (node (lf 62125695672361) (lf 11274813480) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728707) (lf 8560036922513145774088) (lf 1728707) (lf 1728707)) (node (lf 17114718415) (lf 1098975076840013872) (lf 17114718415) (lf 17114718415))) (node (node (lf 101715094446217) (lf 711647907975233552) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 8855365009061525962828) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 6272631652368769122316) (lf 1810643) (lf 1810643)) (node (lf 1040503) (lf 8707655926492527198244) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1138821) (lf 17249050875) (lf 8707718976887310499876) (lf 1138821)) (node (lf 1302683) (lf 756683906530738192) (lf 1302683) (lf 1302683)) (node (lf 1441187619047669808) (lf 139652204838996) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369933) (lf 8560054939110678544396) (lf 8389369933) (lf 8389369933))) (node (node (lf 92919001325703) (lf 3490065) (lf 1153035865225297962) (lf 92919001325703)) (node (lf 31338833174537) (lf 112160387203096) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 950356289404665892) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 9003074035555431710734) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 3539279) (lf 1153029269094957112) (lf 87420906365067)) (node (lf 97318390292621) (lf 14227767324) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 140753864745076) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623630630988) (lf 1153049057888632852) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1946329107) (lf 1597468) (lf 1946329107) (lf 1946329107)) (node (lf 97318390276241) (lf 123156845821996) (lf 97318390276241) (lf 97318390276241)) (node (lf 974937) (lf 8560117987306438590472) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 1044942876427747396) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4630585349) (lf 115457101795695841518534718) (lf 1153055656032239652) (lf 4630585349)) (node (lf 88521357582479) (lf 9664200720) (lf 88521357582479) (lf 88521357582479)) (node (lf 112713432342661) (lf 950340894631034892) (lf 112713432342661) (lf 112713432342661)) (node (lf 2089183) (lf 9002812825677532119052) (lf 2089183) (lf 2089183))) (node (node (lf 7379454317793767399558) (lf 3522847) (lf 7674674293757002055728) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 1080950779503951900) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939107644646129676) (lf 950363986388828202) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 6125057704176870785044) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 3490145) (lf 1153035866970128452) (lf 9346855575561)) (node (lf 8707655931444491223180) (lf 94568603549726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858317001) (lf 6789068426640514777096) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057627309) (lf 1098968479770247204) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 524323) (lf 1237015) (lf 1237015)) (node (lf 7852204069) (lf 1135019264605519936) (lf 7852204069) (lf 7852204069)) (node (lf 2023647) (lf 1153052355618258952) (lf 2023647) (lf 2023647)) (node (lf 9445818464107210014896) (lf 140753461575790) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 13221798021) (lf 1157564759124345056) (lf 8707691956389057855526) (lf 13221798021)) (node (lf 303139) (lf 116557896908816) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 950352989795991572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843877) (lf 1153035863212032012) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3391789) (lf 9003056039848619868208) (lf 1155085)) (node (lf 128105521160329) (lf 1080958476085461020) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886822541) (lf 1004403883919212594) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608430249) (lf 8707628896098669903892) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316511015053) (lf 3309933) (lf 9003074085033454960744) (lf 97316511015053)) (node (lf 16040583335) (lf 8855364983772758523934) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353737) (lf 140748226887688) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503521126143666995278) (lf 1044928582776586282) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10330573028832560988180) (lf 16107462768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543129) (lf 16912449600) (lf 4362543129) (lf 4362543129)) (node (lf 15101272265) (lf 747685508469276684) (lf 15101272265) (lf 15101272265)) (node (lf 8389566549) (lf 7674611236765148987428) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 7305658333200028598407) (lf 3227913) (lf 6789203553321033809962) (lf 7305658333200028598407)) (node (lf 1026913085091496068) (lf 1143997876691763224) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107668906181) (lf 122607493185586) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990819) (lf 140748226936846) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 3178821) (lf 9002893911361545863218) (lf 112711552835723)) (node (lf 1400971) (lf 1135017065582231580) (lf 1400971) (lf 1400971)) (node (lf 114912858300559) (lf 140752455139384) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040960235) (lf 1153019371074240532) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559497) (lf 3473789) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416572945) (lf 123156577386536) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135043605) (lf 7674611221371986198536) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 1044932980823097394) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119307817394313) (lf 900799095143366672) (lf 119307817394313) (lf 119307817394313)) (node (lf 2056363) (lf 131955086458956) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 7231862344203410636812) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 7010564478907416199204) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138823) (lf 17249050869) (lf 1153029267752779812) (lf 1138823)) (node (lf 10478164980977407000588) (lf 8855193839290336739344) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222979120) (lf 138554572243056) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305037) (lf 1153014972490792972) (lf 15101305037) (lf 15101305037))) (node (node (lf 92918464454789) (lf 3424537) (lf 9003074050948594499626) (lf 92918464454789)) (node (lf 26940786647049) (lf 116558433779736) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772246155) (lf 950360687451242532) (lf 15772246155) (lf 15772246155)) (node (lf 16443547845) (lf 765699907515662356) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431687) (lf 3424597) (lf 9002947957855609290808) (lf 113809185431687)) (node (lf 11611234445) (lf 15033171996) (lf 11611234445) (lf 11611234445)) (node (lf 62127843434513) (lf 6493884492663606050824) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824868412175078228012) (lf 1153055654958497812) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46731190542357) (lf 10940039198) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961228892078224) (lf 138550008840236) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 974919) (lf 7674701293364533772296) (lf 974919) (lf 974919)) (node (lf 132507191877809) (lf 1044949473497514064) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2483200005) (lf 141304358887615) (lf 1153014974235623462) (lf 2483200005)) (node (lf 8191210140627843104910) (lf 7822320286348798918672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 950357387305697292) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 7674674273965792755724) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885787659) (lf 3309861) (lf 1153022671488221232) (lf 2885787659)) (node (lf 101716168335497) (lf 92363272028188) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 1062965521945559082) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 6789140490831622602772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898505) (lf 3195235) (lf 1153052359644790852) (lf 44531361898505)) (node (lf 16040468651) (lf 954849988058808350) (lf 16040468651) (lf 16040468651)) (node (lf 123709085573321) (lf 1153002877594271752) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127393965) (lf 801732003874881574) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 204823) (lf 138549404860480) (lf 204823) (lf 204823)) (node (lf 3825623079) (lf 1080977167783411776) (lf 3825623079) (lf 3825623079)) (node (lf 2023575) (lf 720657313635139596) (lf 2023575) (lf 2023575)) (node (lf 9445818463007429755056) (lf 6567788577942053109796) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 8560226090190170095654) (lf 2617319431)) (node (lf 1351843) (lf 9298239956233342550032) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 1062965520469164052) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 9003074034455920082956) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3309873) (lf 1153051258790969392) (lf 24740957921293)) (node (lf 8560118009301034123400) (lf 112155286831132) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8707800064226900869260) (lf 1062972119552196658) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789159081) (lf 6789194534027151147028) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059465) (lf 3408241) (lf 9003083094431732973676) (lf 114908697059465)) (node (lf 1071961176731369638) (lf 131951999451166) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8855446076609906966728) (lf 7231862342004387381256) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735783) (lf 140748898172970) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84122774184073) (lf 17046986878) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515688) (lf 8265060189303468556360) (lf 1515688) (lf 1515688)) (node (lf 1007709) (lf 828750301762093068) (lf 1007709) (lf 1007709)) (node (lf 138554908754148) (lf 9002776810074652622884) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 40133852274697) (lf 3195149) (lf 1153019372550635562) (lf 40133852274697)) (node (lf 11342766215) (lf 7822176175558769311768) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035209) (lf 116012436684880) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852597349) (lf 1153011674090078222) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 3342661) (lf 8707908135768241799218) (lf 112711552835717)) (node (lf 26941055131661) (lf 1008918473160097820) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532684431) (lf 140751649931332) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846282987) (lf 9002839851673342902292) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11215908654132547092496) (lf 7822320301741961707564) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 102762974726246480931749908) (lf 6789194527430081380360) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856716849) (lf 140749435043890) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7969714099905612644488) (lf 1080943082922541072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 8855392031758801862734) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 8781388846397831544844) (lf 2056395) (lf 2056395)) (node (lf 16980599019) (lf 8707664933691781955620) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1597579) (lf 16980549853) (lf 1153035864822644772) (lf 1597579)) (node (lf 1279072873654419468) (lf 94567664025616) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1663171) (lf 950349690455752712) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 7674638245168773726220) (lf 16980353229) (lf 16980353229))) (node (node (lf 92919001391241) (lf 3473693) (lf 6789203556619568693296) (lf 92919001391241)) (node (lf 57727112224777) (lf 138548666662936) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 1098994318561935396) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944167) (lf 855771900063236116) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480971) (lf 3424599) (lf 1153049060304551992) (lf 10671480971)) (node (lf 97318390243469) (lf 1135039055815114780) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 8707493781512778776584) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 801730904363253796) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108257235091) (lf 11543085091) (lf 117108257235091) (lf 117108257235091)) (node (lf 133052920774802) (lf 954873077803057216) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777875) (lf 8560226073697495678984) (lf 1777875) (lf 1777875)) (node (lf 141303419347153) (lf 140751448309840) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 10000343173) (lf 9445881518900173848766) (lf 8560081975002093977638) (lf 10000343173)) (node (lf 123705863954585) (lf 7600977371862391160848) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670170696942895236) (lf 1062965519932293132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345474257) (lf 9002839847275296391180) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11476770955) (lf 3227943) (lf 9002893910262034235440) (lf 11476770955)) (node (lf 97318121808009) (lf 1008898681950502940) (lf 97318121808009) (lf 97318121808009)) (node (lf 121510062301381) (lf 140752455024682) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282160193960349040712) (lf 8707601874500905631764) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44533509398541) (lf 3178857) (lf 9003056057440805912656) (lf 44533509398541)) (node (lf 12819243151) (lf 7600959365160463040542) (lf 12819243151) (lf 12819243151)) (node (lf 123709085573265) (lf 792721504474628104) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007368015970476) (lf 1062940782262845478) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268893319) (lf 13423370312) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544570589206) (lf 1008922871206674496) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 5973385289) (lf 6567707499954620760076) (lf 5973385289) (lf 5973385289)) (node (lf 16846332147) (lf 8707610890496253411364) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 6567833617236861780010) (lf 10134560903)) (node (lf 1351717) (lf 83567178907672) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 116009483894820) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876131) (lf 720657313769357326) (lf 1876131) (lf 1876131))) (node (node (lf 80999653353768227677749252) (lf 3350935) (lf 7231952437086679138354) (lf 80999653353768227677749252)) (node (lf 1342130966025822242) (lf 131948912050204) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1695823) (lf 140752455090226) (lf 1695823) (lf 1695823)) (node (lf 1049465172316979368) (lf 8707655917696434176020) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520417976457) (lf 3252619) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071961176328683662) (lf 900812289283194920) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8855446076609906933904) (lf 1153011673687425032) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194319) (lf 936845490254381104) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715094462601) (lf 684626312492679184) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416516248) (lf 116561655005256) (lf 12416516248) (lf 12416516248)) (node (lf 614427) (lf 1062937482385784844) (lf 614427) (lf 614427)) (node (lf 138554908639444) (lf 7010555471708161441828) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 79791760533807327459983364) (lf 3211535) (lf 8707691958588081111082) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 918817891968090136) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 129757338665068) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693637) (lf 1153018271159943182) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891648401546) (lf 3391821) (lf 1153051258925187122) (lf 918828891648401546)) (node (lf 59926403964941) (lf 954876376337989660) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 140752455336016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 7674728321559367811092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 11216124835161333628944) (lf 9298077842039919706156) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 134705007206549) (lf 9002803816279254106120) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129454063665) (lf 1044936279357980728) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969822190145161560200) (lf 6198817656675055681552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341855) (lf 8855446074954330406990) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 6494001588452941152268) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 7010591500505180471332) (lf 2089211) (lf 2089211)))))))
set_option maxRecDepth 524288 in
private def p35704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95c3dd8695065209aa3ddc0071272366c20c82571b421eec6d2867d10ae218c1888d6f143609bc01380470096347469880b7094a47846cbd20105c5286e00387bb1b4a218c1888d6f10ae368433e89391b3613746bc868f1b3e1dec49e83271a3924f605b84a523ba0b8a49cc257009e1a6c137487b8cfa106401a84a508561f3c38b48639b42095c8f582691b36011c9148d1c90af368426e8d7904ae1b9c3758da31ade0c448f582691b36011c68e84d7069a129450d47bb9b42137412b869904d609bc0138047009e012c68e8d9b1a62218c42b86eb0f75218e6d08d790ed61dec8b48d9f10bf1a9436d48579b4219fc25284190e2625344a7885f10c623cc43d842b033a039c05b87bb862235ba003c4dd1af209fc6d38d85000e363491292231ade0bcc19492151b42231442b88d10f76216e1e183788f7713746bc877b1b3e0abc1db8d64800f1eec18880068737252438940078f76477c1628d9f055635943508da71b0a09fc6b792150736231c42d88bd04ea001c49c8da10cea24f249cc3290f77477c1628d9f055635943508da71b0a13746bc87bb004e011c0278267009634746cd8d31083219e41d58da51b2e35bc90791e50736232424d84a510be368449c881d0caa1b943a0522989ae12945be47bba3be0b146cf82ab1aca1a846d38d8504ae09c433986950d361a646d08d9b1b4a10643dd893d1b2e35ba45fc85f117d24f690e86eb119a1954433893ca3bf13746bc825705e648a48ef8d6ea4530aac6b28da71b0a365e1f183bb1b2d488e12b83a3074a34c49118da4a44f078c6a3522584ae0e8c1d28d311b4a0c44911c04b0d3209c290ec6eb05bd369e6d38d3104ae012c90e82710cb6458290ecda71a6209fc12b83111ade48746c682ab058a35946cf92150d42458446388c90f721f0442d885f1b4a22f449c867704ea001c32a86eb06523682910cd47243f078c1ec521d862235bc179827f09ba35e4193832907c234746d08d97016e102c16e88c510ae23441bc877b1b3e0abc1dc8d64a4371bc437985fca42b0bcc26e92151af1486645d896311a1369e6d3921387ce35ba6d3c4dd1af2095c9098da723bf0bdc17c8d1d1b42011c34a82709b4f484c9068da5076236341628d9f09ba09fc6bc82571b4e196c34a869b04ce477c1cf8da11b36126c00e86eb0ef6129416f8d1d118a03f442b812d11a20dea6d3d20d1b4a19dc12b82710022009c023804f073e34746cd86690832479424d84a51b421d0440c8da6a42709fc26e8d7905e6484c6c682ab058a35946cf86a10652368437586750ef60b7c4628857127e1b0290bc7c10fad485690782df1a3a1bac1958da0a42709941d88da50f82369c908c8170fad483e05b82f705b9483612b87c10d3209c4008839ea41722f48f8c965118d137626e82a9063a47ac6cd825704d647c413451ef8f42369a26ecd65063a47bc6c684dd1b0a0ee41f08d96a413480443a52078836013c34d843ca40b20dc42852038836013c34d843ea403258c46244dd863a47bc1db8d8c89af13742f484d6a3ff124426c51fd8e2e47ee07391f9929e47de492887aa3eb21e48f9c95f11e547be15e825723d6366c8f7826b23e3012c69880471a3a009c008841904ae196c339868f0d2a1a646cf8da11b4a12942b7842b11de215c462893523e235bc12986eb016e0bfc17151f1866e0cc46d18d650dce1a7c12886550f760e7c6c251ef857a47b612b8268a3d7095c027869b04d947a64a691e792be22d28f2c0b723c2478e42b88c505b9478643a88ef01ce067421551df8ce61a546d086eb0ef60b7c8eec71323b723144b18948943734741b08d2502ea04c450d47438c2a1724323473f8e7e19643a151d984a6016c13a51d792ee22928eac6a50db1474e34686d8a3a31a4c41151cf8f821f6a8e6ca4f0f9e29628e5c0570d4209d28e4cb5d0d7a2de28aed15b0eda45728e3cba5079e2a2a8e2c2d705a21a3c36c51c3819617f28e0c0c70bf946f68de8b44a37f18ac2e785510c8d46f659686bd16ad1b8e3d286e18dc6195c37051bb8c5615942e485b8a37318ac298848d09f546de316919688df3f9c24f8fe2861f02fc18780f888c711bc23185b8a36b1bdc3b451b39006200433851b1a30608ec242c20d004911fe24285a308fd1be620d85810d2e110237bc6f90dee17f28d7c5d303f546b62e981fca35724a4364c96b12291b1e364864f0d8d46a610680cca34f18342b98217122e258444e51a59136468e4b58928a3431224254519f9e4a0af47ae490d9b9a0af46e9486990d224322cac59b0b2a20a28cec62d088e123429784faa3370b9c1c1835aa33318ac29b9197888e13fa8cac4470c5614dc27d51938ffe20f28c8c62b0a86185c322518f891a134a6b0cd611aee0a446bd518d914a25dc449518b90524626456893112f907fe37e85fc83eb07fc2d381f4a30f1bac38851858d3e1bb43a751838382082c11d51818d161b628bfc3750a4603640a2517d8c52080c8bb517b841e08d28bcc5b30b4a0294240517787f245b28bac1f703f245ce04f83d6a2e3188c2de86010c7145be1e383c3150945b60dc8224a2d7180c29084a8a2d3368c6d087711af1459e2e28634a2cb02f406085fca2c7012c1385161830a0e7a6abc24f04c5346e6ab8033005a346a6abcdef0052355a8afc04501f5) (ReplayFast.packedGroup 6 0x49ea960c8e111d225dc49888a5125e08942ec8638a4b7496c112527b87f649ec9415257a4ae25d295fc8e1081d4af6318840322f54aee31892b98806492a95bc7fd0ff619c295ac0450346007408052b38ad21fec3e352b192ee22948be52af8c5e1ffc2038840a55b159430d8586a55715942c352a9885a160a953c535091a1352952c5650b054a8e498892e8f0b1bbc3c291eea54306dc0e7529f839e4a7610c889b11294a6e10181b324a208928c6d18d039d4a661fb8412816318bc204875d107d02be057800d01614a5e4528977252b238420952318d4a1a2491852938b2218e2948c7610ec619c2930c56324c11d5e3a887570ce1499631388a512ea4992933c61324cd0836106810f046549ae2e0856324d54a3e8b8928d88224a2e497893111d14a26493928792ee25d2942c7f12507189c3f383fb10514a0631387e707fe20a2933c3fd24cd49c693888a0a4ff171431c527d905249ee4ba897711c2104293cc447090549de4b58968a4eb25b448b8574a4e7246c938c93112e2202248ac0d90e0e377a47cc91512d623e28d1c809234645c248bc961122d49be2b185bd0aea46ac8b8526d92d225ac4bc526b8aea073c934c91512d62252933c6270fe249544b4896b114e25e4932c2250b3620a2931c405107549862ba891712c2227410c51a3a34625a292fc7c9101122b649888ac913725ac44d525d87f245f492dc41124b3229492bc97711c149563f88808a4a7080c8be92518432493e452924d92ee2262925c1bd22f51d0e315874284c700ec13152498c3610b42c248bb810222ec4b1886aa45f1ad435985b8a443096435a922e9b0b01140804009800e35640048d85074236341d392211a61490617383f4a4771a5c2c087dea44f0ae41eb52138d161b6a8f7c6890e7945a61c383f49b4b053c07c4189865a0622081c255116503fe07f800f0205368e3e185b89b431a5c3eb4d6f8dda0b82004c0091b1a001c6ac83ad075e34c46d28d258f82490a170c0b905c1309e30a8586916b1064252842a83130114080916907e900260038d591a4a368400482fd242500266928da1000e35640c48d971b4a1a1412780091a3a00cc1f38d6f0dd602dc17188c90766257c69888b504c609fc91383d4801300241918c26985317f48b28da2984f06246cb8da504ba001c6ac8c2718520fa41d9839f1a621f1402281ab03460fd40f5861d0bfa45942c18da3897604026cdd201116134961f583e91a49365e12e87c1073d34960c4800904ba001c6ac824f184e30a48f7849b099613446cd8d1d0076349492083e707c20c941cf83f51ade198c33487c31042206439585fd107648ec246812d0ed2038c6d188750dda365a47ac92511e949060038d5905f6484a692c0b7016a35bc19a8d24a3df002419291eea47f1374458523b800e3564127839704fe0b2c6cf82dd0cf623248f38262a3df0624004825d073e196c33491ef0e7906260038d59184e30a400e8011031248ec17983e707d635bc17d82fd1a3a368408084d1897a13442fe523b800e35640c28d31006e0024127924107ce35bc1d98da52476368490e88c912be22d4131827f07ad48ee1929239903a0fd2916c18523c701140d15161897617f26bcc6eb0e2d35962248024918b02dc07343db883215bc21440099af2001c6ac80090502359413f825d0532367c355827d00d601b400c8c2718520e7c32d87c30b720f6c2e986de801335e412e80071ab2093c91d83e71ade0bd491f924904fa0ae492083eb1b3e458433687b9073a1f046d291e31162258c46289352472002405c922d1b45478e0038d59049e309c61482630766009c01d80331a6200946cd8d1d22ca15f40d55161800e356417a825d049e45849258d311b4600dc1a882631a4a22c405c91e2a493001c6ac86630d621aac6d18d9f0cf6492a91fcc271852003400c806d00d649243e187c10b7248fc6d2524b84ba001c6ac824f05ea1bb416f88c912be22d4131803722c234c2924c25d00320e7a923c0b9247148fe0038d59076634c40f581a280131bb434f8008a47735e412e80071ab2093c6138c292476258c458923f2482098c013803b006e00cc6cd8d311a3a106c0c281a3035607ac0ec857d2486196c3e287c322ca16e40128449087a12ec922c3e90bf9490e12e9160a483001c6ac86851b4a1f04920523f800e48fc6ac5241800e356433986811b4220743eb523d816a04c406f523b918a35e491d80071ab248f491fc2f5242548f60038d59049e0b7c909523b800e356446288bb1aca35e4127865304ea00149099239849e0bd416e52378b9616e291ac6890db548ce0268581035548c63c286dca45f01b413e46f9809a1be2916c3511a4948ae468877b06f1002617080090ca9250e4af8942a453084c1088024a44b232445f91d890ab2154005522382620dda42cc8590015485634a873aa3cb1a7c8efc7750d8147764af894ca2d3208440991648883106c2678440a2c71064341856f0855369e12b91628997132c25c85fc943701a42dc49518836110249ec06d0b7121de35286dc84d3095c023832704d1219e37582531279218e462896311dd215e1be887704ab2594469400784aa001a3ddc86712a113764b188ba84ab09546c282532425001e26e8d7904ae001c3dd82f304d609a434a80471b420c1468e47bb800e)) (q (ReplayFast.packedGroup 6 0x8d63188234846f18c411b483b8c5e20ea41fc62f107d47762e791dca5671fa495951918b9e46428c1c63123054dee0dd81f6847718c411d53798446177c2725377888e14ec24151678b8a188c0e892cb22cd4dd624684d8a6e700f40534815902a135a9b8c54708f94dbe33186da8b0715943ea8582a6db1a9c36f530d83f207f40cf9306841b18c410652638ade331a4bbc7cf24c5229645289772619477631586170a86191a479d1dd11e54d9e3e79366a6d7080c963490392e224c448152638ac6184c93152dd8c564b729b4c203043149d63f886131011498e404819d24e923e631787ff24c5116e47c845aa4ff188c93f410f821e044c01253678c2649829b2c1bd25d518e63118638a6c74a740e553618bf21bfa9afc62b047e492a4b4c96b12d220229aec629036608929adc2471ed1499612b9264a6b3063495553578a6a134a47dc96111f54d5696581ca91db1c949aa48a391da228a99bc619266d4d5638d8670a6a706f411e80a103ed4d46101916ca69f1d7c8cb534d8fea102499a534b8c561864424864892eb25dc313897510514b9e31592e6a693163c463534581b2376a99dc23d037a18c41c6811902f208cc0448095041612128cbc631232d49660798024a32f04a48cb45738ac615ca5c0c6310c32174411f8648925f06549988416912f2e0444b434186822d745b99259125d4c2e31586490c8a4bf62aa8244a4b30f4c53e492f925e49745b951c98c1a0dbe0cb926a86834cec1b7884506822e627c4c62926151b8e44d88e286834cec1b78849125e2dcc30c8341072e2d74424933907fa080c3148a1f0dc64a544bb88a51f12089c29b810717093e2631488a512ea089c1128105020e166c5c2882d0e8a46da371cb910dc22de48e485291ec2190c861434187fa174431582432682191c371853f16ba2e445c2837123921d247b08f8906823e8a1b7d33b0ba2186431586450c92090c4978b73040618a45ae836f26720f248bb83f924b10dbe281892f16e64cec30c862916ba4bf429e8549143e2de45c28b7d06de041c2228489268a4c9a9a3c44508bd4d162729343920a221a9a0c243237d4cfe1fc92d0a67b067410c5261833a498299dcb8f125e2dcc5ae933b17220dc41fc933c90c3002c4928860a67b181c101862925260f2420a533ba6762e648cac7f923294cee303892f16e6080c3148b5d07fa4a4c99d52d18c0e080c31492d0a6770f34208532b8366073a2c3c5650c3a161a991c3fd082146562029334a2db18a41ff916ca2f70a9c6af50ad87ae07d25cac5d3014205ec0bc80bb02020124022847d171316d40fb49dd91362222497c92f13ba2cba5c0c961264529ee08e9194923724c448d489191da2242511c1cb2592222a482c977120927765b98b5d07922dcc10787f92572100c8bd824113b9286637b86a50ed1277630c862b16ba0f744ee836f1432190c4228849072e330c85690af0bfa0fec5ca85170a462e242468b80943327741ee8a2314320e5a511cb5d06de42da50ccb5d0c324bf40578a7b1b2927761ee8b5d13ba0e5c50e8371216e42b442283fb144527764ee86190c562d74424932b25fa288c0578a1907f601ec6cc517b841e18643158b5d22f608dc1ee85a70c92046442483971eb64ce61b8836f143929ee03a807914f5074e01e80f88397074c2c881caa66f212497e52b98c5608fc95c492f925e2cba99ac62f26554cce2f085d704314cc60e7932fa5922392996c5150c0e188c2449327110e22344bb895b120a24b4272858d0c6d4aa62b292a8a64f03642858144a4931594924492f96e62d744978b8f079a188c9938a7c925f2dcc5ae83cd171e18c45ae86230c0e100c925823d125e287a995c8430eba20f24acc95b12b14ca630f872b10451fde2fe88230fee1cac24c5327832a06dc96653258c3e208a2c1c4310b054c8e4728416925f0dbc20b88e9126224bc31d917125ae140c29585150a422e345bc8b91170a2df430e842d0e56463a978c5c125e1358681f82a71ac14c86497893111d2105a98fc36f082d4c764758414a63714e48db5319832e086292dc62924b54c5e93b88e2a53f184c0ca929e918f189c463527d8c4e49f298ac48d0bf94c4e0cf8024a6231d74429530f8fa619c2944c6230c0a1fc4944530d9132086a8c5c8a1126225c2463d18b04490956463825506ed4c2e1129259a4b21052984d257082546b605091aca60f02540448024a60b158c211857091b725dc46d53038ec24c063f487eb0ce14bfe2f092808b0f17342c352fd8c56153c2e7864491d723b447552fb92f6242e4ad890aa2d745ac97cc5df04354bde03b81d0a5eb01dc6ca52f386ea105a978c197039d4bbe06c8de2a58f18a41ff92c6a5db03646ef528990524a2431c52eb8c62101c8bd52e9908a4b9e30c8648a5cb0ec40e646358b86149431a52e38ad217f2970d16500494b7e2a084fea5bb185c2a48644a5b7065410c52d980ee07323fbc71b0fee208a932c68f04d5493610c924d24c94b1e3f892c722d94b5e2e185270c6d4b5608e919ca50725dc4ba9282a4ff181c93f52d382320932949c8e111d225dc49888a5125e4a4c1124c278aca309a968d27f036624cc11288af91da22ba967c6170a96191a966c6070b8a49fc0e792cb92564b264b08896a58f462494052c592d625a440552c38fe2) (q (ReplayFast.packedGroup 6 0x51ce094919ca8cf1834a339170a8e316fc48c546f81b20344213800b91ee002aa36c04701f151ae0948500a8d31fc44bb52158dea4852a33c92911364da2a32c7a30c89518e29e875f0f6951862f48644a8bf4b240e641cf878e073aa2ed16d124d4dce0309372a8b7107c2fe54598eba464aa2bc6010c6d51563ad84f8a313462441654538b6e08eaa28c04704e11b3e36786d50ce1513e13b82d09243248447a8426a89b47d42135401820e5004273544b820e088aa24c297216d511e47b88b8a88b4aac9528823034210f6349843ca887067422d543b907220ec3a283f7287613a2a20c203044950fe22785b8a87b041c9e548fd91fa12b2a1dc90f115e089aa1cc89923ae2414a02d405044550de2258127237150d69938771095950ce34591812863198c3eb542f8d2e10e2a16c7071cb150ae0dc8222a8534a8c31c47bf8f7e1f5aa13c0bb01f150963ff8840a847111c27c5421811e06fc0fb53ad913649dc9d6541f8bba12b2a0ed2a30c75506e2d285b703ed5066395854d0f6d505e024843aa82b17e426c495d8c0216f428c842312b9504e21f869309b1504611d93bb823e0494012518f8a6612349dd46558a66463a1cdc6550735252e3af894a800f114c35c8457000d503e04f81f4a81b168c2da81faa81704b412454098d362542a03c5b703f924b6485892ca80b1664272540388421202a00c5df04454f662e5861d0e561514924842d27b14ffe9659338a7fb16cc28053fb921625ec41653f9809210f2484c1b3020e07349648908a72306649c893f78c1606643e78574a7eb16640e853f38bee136a9f8c04301514fbe25693ed9202227a9f5c05d01514fa605493e78032068a9f2c40927c71ffc41d53e1921622aa9efc7f1104d4f7616487b6a7b7010c01e84d6a7b3134c26b849127af011407c5269a4d2072a9eac5dd104d4f4e2f08828a5ff459407e516da3ae4a1c97f916ca43b172490e53d18a1638da9e7c20f0475472e00e81a2921322a448491ca915b0ffc4569280a6b31f249ac44f58dee13d424c53cd892213529e5c44509c9001e00382d8923f1b0448f8940a793010c21d53c78d221cea9e2c48f0bf94f0e05d8100915b25f44568228a783047427e4815a55210b440a53bf823a05e29dec1b30406088a9ddc75f09f94ee640985fca76f249c8eb8222a76b493c1114919884615cc2538901123125762b986c9125218da22dc6090846116c2b9486990d225729d9c1c100494ec63f88828a75f17e428053ada66620229d5c4231f214ea634b843c9dff108c77f47df891a13e23ecc7df0cb61f62081cd5702060e029d3c48909c94e962ef84e4a74719ec6ab53a1871205e28d5c637235615d29cfc1c103154e7633d91e71aad4e6e1fb823aa7331fd441e486190c224829cbc68d08794e563b684e2a7271b5c23f5391a4d207329c7c153012e25829c6c0bf02014e2e02793898d3609c29c3c7f510754e163fa8838a6f3122427153398c0e4e02986c4a70bba202a96fd2a525b7013421e485d90ba038a96bc48d09f54b369348572a58312d42fe529b8e92138a949c68d0871217642e8878a4df00fc0218584a4c306342c4521d8c2a1912907c4a709c623f648288fca3c310648f051cb8c4a4de28d8c5cd261924be1e7892ea34f183493051a38c0a468a311c623259925ae31192c092cb18a494d49638c464a4a4b0c6312361257e2b191a692b7180493749558c264b6a433c2ff10cd254e1b19338929718b496f49478c464b5a131c68704c50b8612882e0916b19fc45a493b8526472a49bc253241d24c6129921c844f18a4113463d8c4618f213ac25104e90b7612982dc85c7094c17142df84a60b7a172c25305c9109e20c842688531064214442b883210aa272c62509c915d62b185748ae3158c2b845778ac615da31dc6230c7520a63138828844718a411142298c5208a2415c6271055209e3138826905f189c41744eb8c4a13aa274c62509d1138e31284e289cf1894273488f9262223a450c931114121764af885c90df257c437491f92ca247a42cc96510b123c64b288f091672594459493592ca252a480c95b120122364ad888c90cb258443245e392d6178a47fc96b11fd233e4b588ce91bf237c4aa492591be251a47bc8df11ed220e492888290e32494438465592c6195242ac96310a9248e4b189528cab24d432a49219276195248fc9370ca9178e49185e28b3b24842ce4865923e1672005c8650015217642e800a8c6b188c31a52118d1648429c1c1b9044b18a411253818b8a18de3118636a6ff1f040c3839ea553172c30d92a8a6fb06f411a482d8c4e20b28bbc62922ed160e30e8582a59f18ac96753538ba64d4a9a7c539269d4cd63fa9334a49718c492552e98c5e4ba28b1c03922c535be1298d6ea39f1a648e751938c5e464a138c25704e109be12b826e8873106c21c443f883610fa3e3c5690f8d062e2b5818a84d7095c135426d84ae09b213ec25904f9192e315864a8c9318ac32446478c56191a322c62b0c89162e2b2858a8b0b15942c245898aca162224cc41f093110ee20d843a887b106c21e44fb8c5a13ea326c62b0c99113e20e844e89fb18b427e44f98c5a13e227fc62d09fd14063168500908318bc42048398c5e20e241ec62f107935660038d58873f09741cf42398c6208e2119c6310465) (ReplayFast.packedGroup 6 0x1612403c8070bae2032ae8c5d125d150ae49391d728555176a2e863a96d32da41ff8b28888301243498440ab9f14745d0544f8116513aae6c7590eaa19c249dc6ff0ce10946128893aa6e705849b9553d808e54f2ae5c68f2b93011c13655c7a64245c2ae2cc6118fe0c0c6354c45997e0bec62248b988a222e2ae1c05500fa21bc46455c19996311417b8cbeab631a3c163804104d90aee15d95b0ab7f027c123556f85ee55ba5bac4a516e956f63ce8396ab770d543588768ab731ac413e447788ee1b72adbc1e3048d09ee332827b004956d6355827cab67018402e835890cf19fc43355b18d5656be030827cab5b1bac17154798dda51e2ad5c6e70e2556a62709184ab4f015404055a58eea0de2ad1c0572b1d568605c82e2ab3f18bc3158850ab3b1bb4171559b825a0deaaccc7752b2f1a7c361559580b6563aac9c05b04e9564637588a9915222c2ac7c6a304e956363918670ab17016c3508274ab13080c3038216ab0f07ec12355858c7618f42ea858d09c9515e2de9456ab0718ac3188248ab031b0cabfc925118555b6ab68376aafb366c171557b8ba219220e2c1d7038955e601a842723ea0382abbc2f52aeb00b46ab51e9a3d21c4a45cc69f117155be05b956e917319ec45c95738066355aab8c46d240d55be376837b2adb520c171521980b61a841bd921904e9193e32786530e2555ae040956991ee21caab3c0b705c555962e88243259d558e222850d09c95586ab08ef320060e9c8705503807a052ca814bdd97ba2f642868be6aac3558477483ad1fe555861d083a31d792f4e28f8bd2aabf14242878bd697a7144c2928bd297bb141c28c8bdcaabb1bbc39c555b9d5a3cc41d68f86aab33c3480f83ad2231555e02f81d72a89555609091a89e0f0bcc76d8f0706520cb475e8dc500660a649d155538b86143431b40c38306030c01255518b8618f2aa7c92d09c54fee3a4929b0fce4fea04ac5cd012a06840fb4fa98dea1a5418a873c9f473ea47b2877b1f45553618980470201552e30e861f12a1552600880faaa8f11442135545807e02b2aa1cf1f1e6e0a1c7b75541829e05a427d553f83c2029aa9ec69504d9370e01b803b0066370a8d5c5bd235554ee4488932aa7303640a455378a621912a9ac69904d554ce02391ecaa1f1bbc34a950f04e154c68b293d6aa5f42ac85b83a507460e8486d8ee3293a3faa8e8c61d0faa4744952552d912a54ae44d8214aa533f5c81382f91fd1549e6fc9027060a3fa2a92c3a91e2d548e7f58dfb060a40a2a90c3a11e61547e15f91ecaa3b42ac7fe830321fd546ea8d951d05fa0bec716551d9fee0bfc6f5551ba0e63f1c1838e089ddb3bb4a8d90a705ea3fdaa8dc2f905fa3f6a872c01d03553bb6839905f06063f1a772d16529c603e275acee51dda3fec1d88eb49ddb0ebc1d68eec9dcb439477283b31fd95466a8c8deb05ea3862a8cc2fb05ee3f6aa8bc02100464c02a8ace0920be0c047e355138d2a09aaa88c0450355543e00980152601087e30a85c90c91085610a85d9043d543635387ecaa1711ec167847caa13187439287d5104502c62d280b0aa0f180c31b55058092540e05d80faa2d724a447f889b0c0e45aaa80c04b0b1553fe025804f0b0953f632f80130cde068c3eb92aaa9230fdc3a291929153480416f4865a92224a2314c6050c6d176e455890b115218a4083844510ca176c27254fb8ece464aa7cc5dd09c553de2e4861529de1f0492194f0a9eb1f04a79c6910fad4d469529351255553c63eb86970b0953be95592a5030a4d4602681a2a3130ffc8c49350a9db154c36b8482a9d709e435b54e98abe49242ae54e789fe13f42da85f9047549262e59248a9cb1bcc24c54e3808a01242c2410fa992043a2cec90b0b39538634482d2a9bf09dc1aa410f821e1216a648239046e070c24254dda60220faa6dc111022a0092a6cc09701160092a46c04729194ffe9ff92f0a9af4adc981c83b260620f2a6ac55d1f3d22e636189251171534e1078236a9a3169c2da8480822f112c08b84fa9f970c0c7e554cf8cd21f6aa50c0a3294153361a6823aa9971f9c94454c98416070411a54c78f9e256aa62d447084d4e7e105939ea8df06cc31140d581aa51baa61c871128953060db8622a97f13cc2ae54bd8a0e1224273526b833249aaa5dc5f710794ece3a4882ca72b070c9d9529b8a361224222929a9233146c2449395123152ce30b94b2a973065c2e094b784064632a42c617290952d62e785510c990dbe30681b706dd52ce2a5864aa9630364308821aa95f173c2a7864ca95b108c7ca54ab8cd21cf2a54c4990bf949ae305926a921311144845273a4e615d2a53d14b21ea0ea480f54a5a3ce21e2a51c70d1015528636b855308fd07160c081c4a93f198c3ed549d8096526e34c8270a6bb028c23f518d836646349ae5499809a2542484c077121111d62eb863888cf11d423385b8a92f1aa435385b8a92b2a5c2e28c08a9271a643ed549191fe12b2a47c25305ea098aa46c695065609c2a45c4230ae552263e19242a90f0bb433854858a92192aa41d1f111a55206295863aa6d3181c9b4547f87f206e44b58410a8fb0f1c94f4623832a188aa3dc7bb0e25476e38991db05c551e690082e2839f06540e754778e5619520d6c61f0e56134a0d3c1ad0022069aa3ac1970c45)))) (q (q (ReplayFast.packedGroup 6 0x462e8c5880aa5af14d496b56dd8f921622b6dc09f072a05eab6cc7012baa0bfc1829060a4e7182c93956d78f4e214ab6ac7a10e7d5b4e20986e304355b465888aef08462beaa09d41309a9505e26194169f1306e47c456cf8a961d0ab66c61101ba086a044c0892c1e05dab65c54d09ad5b2621a858aad8f15340bb56c5891a14d426c567bacf624a255ecb0d06e22af2b0cc8eb08252d761ba8412942f185c2a4864692a7254c5ae9619142d5b0e1b48412ad83035c10d56bf86d6105ab5ec0a302f55aeea7180faad7310cc93794e329fe0142b5bd2970449507e383861301b2148c10d889f114624044b9941ea7db12249f684a8aceb2134b3a56b58b5217f2b59c42d08fd5ac607a817aad5f14c432356ad8aa21d0aa7ec2c304d1008601094fcad5719c438e96a9891e0bc437f56a781460f7ab52c7d90bee17ac3df84350d22134ab51c6050c71553e222850d2a9d5a8616586e0ad3f211ca42569d8bb2496a6d0c5851b424aaa986c60f26195a6e2109676ad333da46a782971e6150e608384892872086aa01c44328055a5e173832ead2b16dc52356938aaa211c32653ef81b24fbca5856918e0e2c529d3c507274d59fe244967e886310c48bc568f837e1122b46ce271b0204bc73f53e1820e12249f0568b85e64bfa21cc6930871528e30794a2ad13212429e921cad0f22fc43c56858b9e14dc32253e184524f84b3f46fd8dfa1262b41c50b23415a064ab8782acff142c27244afacd612baa1ec51d091250f2b3ec84728b31014a2c4c278b92309a6b2c41d1ac959ee93b8806acf3221c0a35677831a2032b3ac3d91f0d49e635c807124f159ce16583deace3239420a566f8a46036c38584acacdb347469086431a2159ae21087c92bd959a629f8742a4e706649395667826e088ab32c6890db122ee12880571175598e307870d258b104492d88e30bc24b12337c0a30905197e32f866f0fad50c632b9430ac2348bc13e46618cae19823f6c6650cda1fb4b0856618cba199436c565fa92e1b62333c65f0cce1b6a29cc539025559766528c5d074e337a4f0ca7700f22782a04c04f2811596e025826eacb31c2c3c15657809658cab2ac62d0ed1594e3de87d70cae1fb2b28c7c30fd952ae2e48c272752203227ac70b06da036c7114449889213d2258c65b295512ae25585d509614e5e2359396ac9f1a4c3798738ac9b1a54137564b8d121b64330c6610e71592632c86690fad591eb1b94f2ac8b017405356439f023a9c0e48d4aac833ebc7b487751f4d58fe85b91270eea447ab1ec5a10bf958ee3e0961eac731a44349858aac6f196c3348738ac6b148c7cc55078a0e541ab19c69504e158c608e91b6ac5f1a64137562d88961402b15c2e706ad58a634d9450ac4f1f6477b55fb8a7257eab12c71f0ce1459e0389166abff14e4aff56238a0e2edaa4cc69329315886211912eac3f1a643eb561d8bfa1bdc3b38498a99f1964a674a3b8a3228eab0dd26f03ed49e62e7853724f12d764a9836916b9584eb098f5aac330dc41b58b5cac2f0da420b512d87fa496c2f0927c9e134514784856f2259507ea0f880aa227444c7c0541f8bae507ab0ac707100d584e8578643216d444e892864322254e1e4229386ac2310742b385b8ac1f03ac0788024a6f717340cf937a86730cf419c8840ac1b0b142358050ac17443c89284a51c8158262d285b722e9581e2cf85ad03ed54a6a94960706060bd484b5607a1aa0bf483556059c4a15bc6de5065a0ca0c1417b9088a0cb42f417f9064831706ec0c55603837e01ba9dfc38d0a824efab00d51304d61a644114b898b462e22988c48308fa1a344a84a47880a23e4988942490d3174c0fb81f9014a0f5a3c0c5230a3e1424523408790d21e02042c0850002021a212c51b0e0a109425355ff8ebe508aafec40329a557ee3af91b6abf31fd441d93030b4a4742afbc7e9073d55de2e785370c8d559e08e876709fd522e304948aaabf1084af65219851a4862935c7cf24d54e462e09390839f06dc0e748ad837222b28d1c7cf234509ee12c827aaaab0bdcab34bdd97a62f72aa6c5132abd54fe01f953ea35718048d55537852e55da933c20324cd4dce1599372aa3f185ca9b41c580be071224ac4952aa9519e05f954ca7ef0104a8f42638b824fda127c24f04c522d601a88b4901b172440645838b96160a95bc74929f220aa91bc19d28cd1d5e3f587e9256e1d5c41e44f58aca48da271c50d088a138a232c5fd018e13d2031c06308ca113a907c489241d25de9b385e112ed57d610786310ff2187c2fe55f3841e08ca683c17b02e604742ab4cd799ae32741d48d06abe3027c36e55ef8a9a1352939c7cf24e557b62e48615254957ae20d841d0cca19742e7855108f611f405186daabd3151caeb55e7883619b432e85cd0fae4a92af2c1d70b7144f689d90c30ee244f2760ceb51dee0e8476055e3857e09b2af0c5532bad20a641495df8b360892aeec6d70f5d576e1d095d9938241fc181906093830bd417e90b2937b16fc8d341ad8a6606b24ddc9bb0a0e14644de49bb938214344dd41ad8836107c0d655d78836107405085d308f9574e2a095d2abab386c71d82f91c15574e20f841d28a9572e16095ca92330674306925292273a6c1d48e9288b7111430885c70846065c2b9845b1226241448c480d8c2a) (ReplayFast.packedGroup 6 0x3fabefc3a707563cbabeec31d04d55f6e05b95acafb31cbc26b406ba44209f403585b8af9f11ccbe757d7859e0f5aadec3252b79573eae78a2aafab2e842888bb4afa7005c00780aaafa3005c00780a6ab5715bc81744798ede56aa057c1f308f202ba002c8c3119a09d400282e2a5430f2c95057cf8d1a1b7abe6c5510b9e1912be5c2432af54bde2e392f6af93174c6b28025012211f2be3c75f0f655f161058232a4d349a4a4557c3833249a4131572f920a475c101972ea7db184461395ed031a10849f68214822706fc11e811304654f3605085d30c3610b492485472d7211f40cf8d6501da4f32be0d7c1075a0e9c87357c19df20e8477757bf9d5a0e9c7bb57bd8d161f5abddc7750ef64562ac4c6612469180630086030c0e2bd2a15c203285618ea9dac1b904064ed4ac457b9913624a431d48658c1e1224283870710ca18eabd1c52101b65e86b71953baa76051292fd25f184d55a6bd097a2a99b101c10793e3232616dca6641f98cf2115c0429569084d030e0fe81f900ba00fc06157b78ad615940d553b990424ee2b0dd61b21a21dcc864561b8eee1dd48a055098b9a0684b0d530f8c3a54249878822af6b0154014812f01015ece33a86a108b21de436157b18cf2094421388f111795ebe28a978caf5b1194a29445f8b22166422f56b7aed233724b5c7f107fa080cb5b84130b3625aabd5c905250e139aa78c5cd0c3653c495657a980825e9e347826e9d770a64ab94def816a038a056c061055a02b26e1cdc31d7636e401c8dee9d7700c401a8ebaaf4b3f74802828d1f715e8e78e8f2105463ca275bceb70756402abd0d7a105320a547bf57a19ec20a747ad579fa45e50fabcec19512c9501648291d728095b8e30185210c754c9e9a19326a7ab3c5c89483ad205d4bee0c181a2905f15942b487dc89d704641c2823b02ea460c0e1960e89cf13a4273859727a9089e11482270b32166c2ef85e109d64bec41754358912142c083861101b2080c11196e3114e22ac47f888d286920e63ff8838af371a2ca1886de90b30044006839f0cc609f2069c419117a2304478885910e2109c0698080a3c319fc25291e0af3300a433a84a52f2f115c2135795825a5d3c5d0852917894c261fd930925095e4e1fc81b904065adabc8c37526425202bc7c3fd079e1042b16c0ff25d9049e093962c881b0f0c2065401920a475ca00578d8c0a18ea2b8c5bd0ae15b7e2a996deac9f12e4b27548b8b7e522a3fbd45b0fed3b962b28ee4a88b1874a2251e1806a47822edc5110bb551f60db947ca88716fca21445b8a12116a9fed3fd107d5e2e24786feaf130ff43a48594918f06e446356e3820e5b8c27357878ece5de2bc2c3c308215866b0c8932af0714549d255518a4e5542a3fc5c328fd5e06397854509b15dfe9d288e0aefb0f0c896577b878651fabbcc405284925d692d84110bc225a64b488e292d725d44704595a3ae4a1c415882d0bc2577a23ac3fd11c223a44b59287254611d42ca57778fe25dd61e1927aaee7249c31d4a13942601dc5b557718d1e369abb7c6910fb95b26a4d96c904e15db63f8880aa5cb4b940e8576ba4922f8abb4c56b0ad20e7abb3c7672e914ade4168597256d5d8e2e283cb28fd5ca617780ccae3b46741a19732ac5b1234b164ba3ae525c745d157298a4a5ca2a27c389289d231e3f388c6a74b24148eb81070452089c2cc93a4ade706cc11456b58b8a5a8a299c62d091a14ccb5a87de8a7714ecb7946d18da25d8abb2c5d329a207eabb1c6cb0ce15d8624880cca8b7159ca2d575f86d20512baec1e105ad5d6e295863caeb32894babc51517395d3eba78a250a562e8abaac4db09ae12342af57539fb240a417f8dfaaea3149c2868a28ae9f149c2928a2cae9b181492a574b8ad21f6aba4c11d2e8f14d4ba2c48d09f915c63008570ae871234b5a8500ae831c24405560384ee580ab9fc48d0a661362b9eca4710995cee03881faae731b5c23d53158c5a4c5221bc4370b095cde4788940a803041ca00565986da5962a00d4010b3213a2b9ac7672e6712342979422ae63101498152e38ce246cc971572f891250160839404a8ab12342999454ae5b111c4a5572b84c2408ab8ec5252e39554e49695529b3f367c80c828520ad5ca62898b9ca5c316b40df92e0ae4f013423e56238a3e588aa03c5a5280d5c963a48ad8ae47065c2ba5721a2ca04023abc7f5108654243ab571fa556162c2e592068eaf1d5c41d571d8a1a2edaa10c5cd2842161421b8024adf749f4b7d8410ae370614b8cc04b03555c5eb078172ae2b0dac209444d889a01bab89c3071ec55c46292863cae1f1a6c21f570d869a1ec2b85c8df11854ea62c293a9255550a6a1488e8ad8b187c07a87372d895c2602591ecae0f238c20b57059a9e3cc41428f42ae070e141738354ae0306e41fc8228ad73174c0d096b8adff18742b287f9102e0fa48b092a4adfb05cc0bd81050a061392b7dc8e311364ccab7cc72b0a9a1ecab7bc619109215543255387a5d216949c3518d840606548c656f58c1a4bc40cb929ca743028c9d056f3888e559ab58c5472d615bc642187f52651252e08e894a822f045c91456ef86b65bb6033827cadd74dec01256e98d261a4495256e7909a3e1ab72c04503495b8e48788af04455b861c28172adbf16cc2d286d70cdd)) (q (ReplayFast.packedGroup 6 0xc1c6e88c670e02625c17983a707663d1c7aa869707d601241fa954b07d230a26d2c0bb1b49627e12f83ad30f50216041808500aa04b4a138e64b12b126cbf0588db12a3c92c3dcf2105fa3d22436c8171e6121ae1799535293a1a64a4d945104fe009c027804110da61d4c46980b05520af4c4f8f511d4e3e44c3d96431e7e094c05b841900ae020c435885502fe48347b8589f85fe3a5c7a58f4f1e923ccc22b97990392015cc4ec8f710e6020a436c27f05e636dcc398ddf1bb23444c0582a9057a19fc6ee8dcf1bae115c35080570392020c4368873313723c449284270e161b0ac4ccf5505fa3eaac4bcc6505fa31f2c4acf9105fa3d2ac49c56f1f29623e7a782fd1f4147be3ce91ee9ecb62047b282f3311e0bf417980ff1bbe5b546f158918592079c1ef588f81fe3742c46cd4b05fe34f2af1c0412bc556f616595bcadab2064b6a58858d8a530c041588385e6369c339869531052bd6c428af4b11755fc362588990d6621e26e8250951b12942b78a8cb10b036c527588385e6602c014804b23da09fc15497ff05fe3e847c8987b1e7e1a8402b86c5128225144788871084e036c04057ff9ea23d3c7a58f332f32115c35097feb103620c06b80db15f161ee7d084571f213d96c3c88bf310261ec0208f6505ee34f409d9883948a03744fc4f65b0f222fcc4098770d2a0bcc7b2987d1bc13d96c3c88bf310261ec0208d11009e376417998770d2a369c6db856f3106293c1b4836d0282376c7b28bc0b1071f24a80882107e96206c408dd105ea3732c40c30105ee3c6ac3dc2f32c6661da7b2c79f1bc522fec3c987705e63d146e982fb1e3a61ec45f804f2c6522fe17982fb1e3a1a5441087412c921bbc7b286e51ece3d7417d8f1d05e61a546d38e99006202dcb1980411a7e1a0c34a8da71d32544c13f82e5119222fc8f995a307b63cd422b82af1ec161feb9b86c6b0f7374c17d8f1d0d2a0bccc3d987d903a1f5c3348740b0f70bcc34a8da71d3258cc7b39501009e3d742b78a4f01ae036c57a587985e603fac3bc2f330ea03fcc395875b0ea0c1417f8f44b0eb3d4417b8f62b0e7374c6ef82f91ba1117e47288fb2592117c97b5871a7762582311c3cf0c4516561fe859489cf22bc4bf88ab1216041c3a484e6a8c3173c29b9461284561be3a2882cb0db1a1c2149447a88e093aa80c04f2a0161ae1268249037a4f3aa5cc3f9079652e2c34d3950b71619e222851109d161962439562b0c74a2cb7158618c0e035c1b49848b0bf065c2b952d187fa4b42b7dd2eb080e1ffc2db96fb046d240e481880a895f227c451890112e6202c40385dd095d528eb6685e12945617610785fcae471834b91585b832a0f3cc2d8215113a226c96488e30396050420b585b827e04f4997c417265e072aa5dc76727fb52ec9fe585981a22154477842ab0af005c07d5855831a085210bc60d032e085a4eec9dd0429614e28893caad07184406c9682b0a318742fe584f841e06f411e8234abe706f411e95f2b09b06f420193ceb097080c1fe821b1132475c94394410b364ec2c24d53b0c755cee20b814707825cea94cc10502624a6411d58478ece5fb2a1cc20301b2142ca1c58458b7a469ac21c1192bf959c69649670911f223c47458418b225a8ac1fd83d24924f3497d583d8bf217b42a3842f01e6135204cc42f013211f2c1dc6992cb55e5e2dc846903f9194e33c979685c3137490091d90ca60b826cfd83b1f760a4c6cf583b84be0a7c6cf532784ea55fc360513789124c9c2724daf9b5e454c22b91369a3700bc68d58398d121ce239dc42d306e1354377832d0e7560de30d842d09a517ee2048129108217dc2fd85010b6a08eac1ac8452bf160cebb492430f8a17f29aad3550c7160c6946927eb05f1714c16d27f12564b240e7582b8aba4aa42af5829817a03eac13c3a121f955f637597f9016e55f2c11c62f0ffe608c2fe5825a4120b8ac11c4050ffe16acbb49425066e0fc2c10c25d04b60fc2c0fc6e105960b340fa581d837a08cac0dc95316e66066c0c8b6506da283ac0cc36506ce28b2bbfc3f92efd605e5ac87cf16a5605647b887300fd604e8fa80e6b023115cabc4fc585fe3f12c07cbcf0f9e2f0ab0ecc170f9e302a970c1bb25c120ce31788332c3913b637b84ed0931118e35384630dc1603607f861f22c9602e1609264b0130f0c92e533d8c1a4cf2c03c5172801601611e9364b00708fc32655b5857256d2c00c02b0cee115c2b784292fff5cdc36257fd83e207742dc57dd857a5f72bfdc31d27ed5fe634083072ae55fde0de823f2be5165e482928726f2165c41356af8c2e5ababa0c6132e815e76309979cafeb249cbf9d28725095fc61fe841322da23827c4c7491f115fbe3f893a8a78b4f1433857ed8a625d12b7dc4651081514e1e7819527a71f9c4b1c3fb2df511d6470847512c64a1c2c793d2a7530f2c93d52d3a8a62102958d2b1113148962e281ce9f130ff42ca929495130f0c7c447278e4e19c251bd26f275103de07780f70049284e11a92d30475248620c892093c34894170493bac72162c95584cf0b964fe203dc5670ad217c42f9893a80eb2784509807b00ea28da4f0c9e115115fae346843eab431bacad057e9893e115421357e7a40224c2326c5d10c995f96179873c8a5b1dbc270852cafc7169c03557e182d2) (q (ReplayFast.packedGroup 6 0x9f46e741d785263ce20bfc08505fe319c1798dcd02fe3c640eb88bf0676398419e8f2d0e1e127cbf08f268e1f19fc3878426917f00bc69c816101fd075e63380fd010a0bfc6e6817f1e320cec7308c6118be19fc24d833d1e5a1c3c2138027005e00e469c8e9302c201849b980ab03ae174cb08470f8d3e1db437588ef11ea248c4a7874d230a1c3c798882509c2201442587ab1e4d05fe633817f1a7221561498d3c82ff22fc3508c67010a0bfc6e680fd0d7219fc37582f302c200f469d8f211e66398407f80f909365f440bf81e71d2505fe02d80b904e610641298921084e1ee447784dd10aa47640be817f073e550a69dc2ff1b9a00f435082f305223d1c8ec94271cc122fe3508c67010a0bfc6e680fd0cfe0bcc013802f007234e4749816101f2509cbe88e6103ce61ec14888be81fb19fc04282ff18ce0bcc13f80fd004e00bc69d82b30d4237446e68d3902c2509c45f8e609ba334ec15986a104fe19fc17f82f9057e22fc6e84d3b84fe19fc17f82f91e3a34fc1568e651e6a1a8445fd88b23b103f604282ff05f2319c17980fd0d4222fc78e8dd31e6a011c155949b1eb63d9c1d883a528a23a6469d8f58917f03f4350808505fe0bcc45f82bd05523ce46e7804729363d041d883a528a23a5479b8d3b8cb6490a45fcc6701fa1a8434f8d3a81fb09fc33f808505fe0be463382f3117e03f478e8dd31cca011c6e8949b1ece600436298a71d3103f645f8f4504fe19fc04282ff05e6564c1548dcf1cc61b1402380bb029e250407e88f1264d564e63388bf1e8a3984ac0c33b1e3122fe13f8f470cfe021417f8c6705e64764ac08941128a23c44388427093622fc1598055010204b4ac982a901fe3732ac9c0ff1b9d22fe13f808505f2319c78e8f35117e0ab409695a71a7d560613f867f0d8934ee78c833d1e590ace1598d3b055234e2159c2b3057e3c627a3c67f117a626c4614f4584fe34f404282ff05f2319c1798dd11cca0afc6e68e611e6700f40b094269ccb0bcc78e8dd31cce0104c4f4dd185e634e469f8d111a46011c6d24d3d8d42115c017867f2f62094438595808d8f1eac1cb40858d8e3d24ac98f4b0cfe319c78d870105e621ac6e882c3057a0b1469e98751e8a3d3c04298732d9262326e8cf5523da09ac008804b0cb63d1c74b46c798ce3c6c38082f30d8e21ac7aa91ed00960ec474b46c784fe564c7a5867f1cca11446338f1b0e020bcc363886b30165fec1548f551e9e34f479986a12ffe1b14c008dd12d93250474b804731491b1e6338f1b2b263d2c33f8e6508a209fc38082f330ea3d14c39804729363d54a28868f1e9e1dec363894111e20f6c74b96c91a7a028c05298772552069a1edc03907b5564e63393891e3539966338f1b1cca3d2c9c4c04f05e64e22732d59318ce3c6cc5182c11e9e0aa479986a11cca19d415e827f0e0234f422b842105e621ac7aa970f0096620c3628dd1314f2504c52c8f12d91628e6338f1b05e65c246338f1b05e63a5c8f680112a6a09ac7aa865b1e8f0eac1cf8f46b0ff186ca80570f9d2e0ec47a4559398ce3c6c38082f330ea61cc02391ed05e6319c78d870130ea61cc0238f4529363d5433e8e651a7a09fcac98da70d1e1a6c7a78f4b08ae1decc3f96c9805e115c21486530ada126c0d5801d1b09564e1798c671e361c04c3a9873008e399469e8e97010a3d2c903970f099a5b22042c02b04fe0bcc6338f1b0e0261d4c3980471e8a526c7aa867d2b2623d447b894510e662347a481c9010a115c7a798a18d1e5142c46c27f05560b147998f4f0d42115c3bd86c2ab2700ac1798c671e361c04c3a9873008e526c7aa867d07b6115c7a7868f04e139966338f1b0e020bcc02095b11e9e19d4c4698751e8a61cc3bd989904fe0ab479986a10d8224fc26e95931cca627e0a59426b1330bccc4bc04123d962366338f1b05e64fda7a9d7d301f1319e18182fd1e8a3d4c69e8c672ad70b241eb41df80be077c05353278936109a633c25f30f61c0417e83031e8a0c1c6e88f531a7a4c9c0b0803d18ce625c17980ff01f255ac266916507ea203c7ab556b85fa0c1c6e882f306063d147a98d3d02c203fc01e80f909221c04269861f07e94c9e0b0803d18ce625c1799327313203fc07c84c722ca0e941f58f46a64f058401e8c67312e0bcc07f80f9098e628c8b24f6580b64c9a7a9c2fd060e37441818f450d021c0412f82f3005a6284c468f5330f60a6cc4f8e97008a3d947a684552ad603fc07c801d09220ebc0d584d30afe3d527b2c04502d203fc07c84c7003a06ac0d185cd254a365c1d08f469ea70c0c17e8f450e02097cc50988d060e37441798f65059662941cb8f5302d211547a64f53805a1a041cb812d029e05a4ab58e651e9a0a14bf4849f1e6647cc19e89110a5a3d4ac52c7a71ead623e479870e9ecb1c0412f98a1311a00b417e83071ba20c0c7a28681311e0a7c22b98a52ad6629c24d8f64b14f115c14f802d0d0261fc213556b825a053c0b48e651e9a0154ab597e8b14b1c0412f98a1311a115c18182fd1e8a00b41838dd105e61dac38587791e9a05a41cb82b12f623ccac50c2fd060e374438098a11d2e0124633989705e66294c4c83a91e8e06141fa81ab0c3a1fe42bc882322ca5bfc08058a580921be42c084cd097606ac0c185fd314720441fa58a185fa) (ReplayFast.packedGroup 6 0xdd4a1a8599226d139e1fe84e68b2f142438387f12eda1d242cb8966922b06f408c823289cf1d242738107044d0d061a08b78921b04a4afe4341868229f2382d7f312cd0d068bb91dd13d646fc1a0870506822b4407f8a1f0ed61cfc48a8b7c868303fc5be8ad10682287c5b980d906ea374c1e58dd7121a0b2c8c2867b1bb91c1607f876b16e61cfc5bf8ad3144203641ba92ed12a61c148c283cb1bad461613f8dd3121a0b2c15882c91bba373c6888251247e55d24f5d1770c3227ac5cb51618a464d12564d1dd16fe52d407f92ef144127ae3b591dd0c321cfc4f58fad0e0e2df24f5c9eb0ed6477430c873f159203fc5be870722c12b268ee8b7d0c7e1dac8ee86190e7e17a453dc7071f32142453d8b8493d71dac8ee86190e7e17a45698ac90e0e3eb431f963513d63e642848a7b1595254e1cb89531ba545de5b98b91295e4cdc4238a7d17325fbc5cb5161a5da287a823c7450a6e465a7c7c7071e89248e1e789229edf0f3c0cc932a9ecb171c96c4f538a7e19327a3d4ff2935229630880d9040622948bb493d927a5e7a7a2c12d2c593cf60118015034652aa79dc20326d2493c1124ea1a34a52c20ffc1ff07e1399630f9476970741447dc83a9208d182e3058b829cc717ac37f4dd19aee358c1408d549a8b00fc9f44d3b8176457a329c02f0ca51d463a886fe9a5306dc1e58c67ace24bda614d04d053240ea5c1c5bf0ae92dee9248b7c959b151c26c4a1d807e06a249fc04d0875248e0cc9268910b080c9b3487f8cc61b7a3d4c107280259e2326c2430c991cf65678a1d16f62e0c387c61128711afe10181b3253d199e10f92fd24390ed69a184e483e706640ca8acc82ff4b2c95040fd83724f82059c6ef0f161cf2005c2f300160fd2042c4c3272d002e633808505fe03f46e6800b1e4a02ccc3d82f318c2317c3fc817f03be206c79841df809230a20bfc3e907ca3c7c1da8f2282fb1a841488f6481fb02cc005808505fe0be49c48f5d1bb203f47c68f7b05e6011ca4d8f9302d205f41d88ea082fb011ca4d892281fb0bfc6ec826905e60bfc6ec82f91eba572c7c7827f057e0aa46a28f3b0cce5eca059c00b010a0bfc17c8c6705e602cc07e8dd9121a47aa07ed45104d21a6c8cf40b381663c746e68f2502fa03f479384c301fd03f60be804918c2317c07e8d390592077c0bf8f1900c24dcc0f9961082ff0b2479980490ef219d43758d29127e05fc2288f5282ff1a8435f40fd8ef219d422c80fd1cc205fc19d8f190e1e0d0c796470f8d3e1b0c333d887127d05fe149958081fb01c408280b900aa04dc07e417d8cea04b40b0814f02d234e47308f27017201543bc80fd81fa3cb4270918502fe043207ecd391cc2116407e833d1e3103f635082930d8655fc8ec40b381fa02cc6e68f2902fa3c9215ac76f0d461384086874f02ff237c442417d9e3a0b2c375817d02fe0e5a159c04922c24bfa13ac04901fe0fd407c84cd0ff245920becf1d05961ea47938c6118be04b40a78e61017201540be87911e5a13840868d3b10fd05f6b3982cb0d1a012420d83f50ff2552c33386db25c2118a059c2b31eba58a46e9400b810a0bfc17c8c6705e602cc13a800b02fa0acc6e998a11ec10ace15e980b04d237720bec02f0cfe1bac78e8dcd1e520b2c3d48f272fd223bc900817f072e053c387400b84ea02cc04282ff05f2319c17982b31e3a3734c3d8f2900163a4c0e4817d1e320ad419d8e611ba23c9c3d4c7a902d20e5a6e8c055005e19fc22a97e9026e60520bece9303920bfc6e682f91e3a00bc33f8057051e05f47938455313a5fa20bece9318c2317c1798169076e3c7c435868b01fe1f0425b84c70fae2044922400b98ce0acc04282ff1b9a0be478e827505e601146d2800b0dd606ac2b6817d11de34a6900870f9cc20b9605c82e482fb00bc33f97e908566254793400b805e19fc20c8253003a05f407c814f02d2398479380b900aa002cbf442b38166021417f82f905e60acc7b08ddd1efe1c3c6d3865b04d20aa479e9243076e3dba387c2f3008e526c7d28f7f07623a92159c08505fe1c0417982b3301661ca159c2f3314109d6059808505fe0be41798275056634fc68895cb1a910ace17995b12ff63d8213acc671a72319c0598f2905e6021417c8f1d05fe37341668161072e02cc6338f29010a0be478e817f8f4e3cc207ec2751a725f5c79440b38842021417f86eb05f2319c17980fd08a2115c22980b30e1e05fc13ac27504d247b40208d1084eb0af41618d3e82ff3c746e68d3902fe0b2401e8f52816734a478e8dcd1a7205fc02280f9284e02ccbe98e6104fe0acc02d86a104ea22f469dd1f105c934a6025949d1a52374c69f8f5f02c603fc07c84c7002e007405481ab03d24a92694d49d00965fec6888d4702fe248e07f80f9098e0074490c1ab034621b62e692a48e1f03f422b808505f2319c3878e931a525fec74c470f98ce1c3cc3d886b01fa114c6338f27010a0be478e842110da1f64798880d117f1eac429486b87623cba387c0fd08ae021417c870110d61c3c45f83b11eb522fe38797fb0762350a387cf672ff635320bfc16102d2351a07ec08505fe0be463380fd02fe3c741348dd282ff03f40bf8269010a03f40bf867f05fe1c04179886b23da5fec1358de1001a012c68886571b6e0f6c47784dd04a2))))) (q (q (q (ReplayFast.packedGroup 6 0xf744e689bb0c0618ec49988af12a6266c4da917d131d0f7600f89c30036271412192bb13360f7422d89da87bb090c1ee89bf0ba2270c20d866b0cba59f497489d113a64b6439c87072756272a22dc3dd137e090c1ff93fb13a25bdc4e9936b131d0f76af095ea803f261c4e2801b003e27344c789c30a0e489499c43d3841e26d44c389cd131e4ce449592c9125249dc2e2841b0232100c11d81b707964a842d385b727fe06344e58589296a1f244e98a4724ea276a00fc98f136a270c30889870836107400f89d10aaa516c4e585c1032e0f7428289bf0b9e3b0423e899d00e20f4c0e5889511361b2410a84a130bd0f764c3945b1396065c00a8023034a1554308841b083a0f7475189bf0482173c760847d13362674038820307a64d8a1eec9870836005401189cb034a065c77f401f930e270c3b595eb137e116c79e89ca8037271420d8015083a007c4c289a1130e4e044c789b51d6e27441ba86410036270c07d855b01b2173c6e983cb1bae0f7416482cb0901006e32089c513424e044da8985130e005400f801b0c2e47744df80a900ee19944cd812b2a85199620f85672bea4bb44e987ff2fde276a320c9c513424e0475b89d10836005420f866b0ace199400d82450c8257d430b92ed0ffe51dc4ed8769109626fc05496610e9236ba320c9a1048a26144da89c527023adc4e883750a2e263c00a866b003e19744e180fb01b2156c2e78d1d0c82190c97f89d30e7250b268ec41b002a107400d8e1f08fa11ec16680a68ab7263c4c289c301b2005400f80fb138a26849c08eb713a2145c4c3801b137e02a42ad8d1c9d6f26144c3898f002a007c00d8eb7270e270c07d89bf0152036428580772cd94e069db899b130a26844c389cd138a145420f85672702274cafa92ff131e270c30e933901b2272c49481972a554e064c2898f139a14544c386052702489649592c924494ede4c289a1130e27344e28515020e06cc4c78203276e4ce24d0c9c51342508c4cd89cd131e181c4c28515020e50aaa11c9851342266c4e289b5131e508c4e88eb70e1e270aa11c3752f2526864d092b9139926864da81bd041e26144e285152846276c203823b131e0414a6598611341532e3ff8407041e19b401182e7073e0fc2a11c9c5130a14544da81bd0c62107c2b388250fda0fec2dd85d30b9a18f4a6589bf139624a44e988ff2bea263ca1189c2aa9706345105543820e348a98cc607263149b6936880a9a3b01dc68e553b8836107c30d95eea96b187420d80150046068c2c254af86a605e29c3c41b002a107400d85cf1d82153c9c354ab847a06f48d654778836005420f801f0c2e150c26a84d3065a03e2a2dc41b002a008c0d1880ca87340a472c82fb213150d612094b2a847108cb414eb78836005420f801f1d6d500617e8cbea7d3153407a97d8a72f186caf35387814e11f29b9c5450e5e60da9a2c80d293a57b275bc6170a92134c75b84d49d83106c20e85cf0a9e5ce275bc72f01f13ad67608eb5074a0ea475b5343827655ba997c3ad1ed54c9e90495aca53b080c94e932aa5ff1fe497652738b8249ca97ec19725414bbe2e68584a5db18c4107945aa5b31854af34ec19d6a3b041d183a720154b2e16397a8a57f16fc9b349bb8a06575c4dd52b79bda382c17e8e3aa53f54ec31b5269863a54d2927c61d254948fe30b8644a3b31ca4b12407980f2363a8dfc6190c89469646f88cc856b1b9c15a4001a3ee220c07180010215467e33b845707b5463e3759554a30b130c07d4e1b9c3637b417a8e0aa2c30a548224c67a1f2447c1db905a96fb187c98a4963a2c207cc1a0c241308507ce8b08b9715a207cc5b98963143e4aec1a04963880e4e1a1a0c3411732319c1fd884908063e2a223d2c91ec907ce2238b73047e463c53e81f30ff2186431585650b9247445be9185173206544b14b7d841e516c20393e5107a608437b9300888f2dcc11f8849108a190c50f8b99230a463c1fd8b9118ce0dd48bb8b79082a2e1447088e7088e4a1c446986f16f9319e8c78a7d17222e640db837507f6319a8c7c3cb14f946163f38b989d430fecbc24b7d8fbe13fc7508b7ca2ff1014c1a41f3838e0f640f9517786ea0fec39e92bea2c32cbc5b9980915a144de0ca932e9acb120c23f842f1ac907ce0f981a71df13e3e094918e9d4304148bf4b9390924b72491c07712452e1e14190b096ff17e42694ad3880e083cb4a8a12959f0f2cc184acb8aaa1d0a564cea12dc529ee1e1979094430364b7191a5042927ae026939692a706f411e92bc89cf145c273473da50e24143a48517256d0d065bc91dd068217445b9895313d62b445658a210c324d2cabb86470a06287c5c284e70e79288610185d1258e477407f8a21159229ecabb8647170e140c2a784e7172529ee51091dd16fe03642f4863f14f6376c28595ff170d2b2e56889eb16e647749a08551172a18641b0896b172d29ee5c98a2122c22dfa4a9cb790682254c4f5d2bb165d254e8ee8b7d16e627ac2f4861915a6254c50f8b910aa2477439f8a7b172d254e5b989eb0c322b4c2f491dd025a03fc4a98537088e13eca1183431596148c5c84acb9bb63d7c06c8375159d254e096873f0e7a254c5658f8f170d2b4ea5788471731254e285895293d71744abb93410c8e140c2a78b91170a287c4a9cad1020e) (ReplayFast.packedGroup 6 0x29d2548ccaf194d29de65e8c8b0f231a3c023832704e11ae62b2856b0b5a167c0d581fa8a030b14bd343398aca16a42cf84810906130ca0440838aca15acb8c4075997a322c18e8cbd191601d4a9a8cbd191601d415482bd194e32b41db920d195501d69fb8cbd191632ec03a833904fe0aa415e82c1194e32b465a867701061a6c6d34083996a1a846108057196200bc22b86c5128a21c41e38082867332f4b848c8a80eb32f46458339195a01d465a868f2fb901d66278cbd19160ce465682bd23d632c42b793f7184216a42d6859f0d72115c240807503ee1404a998c348a0315945bb85f10bce033c2808bd509aa136c0b887a3072d140606e8ae880eb16a42cf93f70d7212046108cb108ae17c42b285e700ea31940b28171186a32cc26a84a117a90ce69fb8c21189e00ac65e8c8b0aca16b42cf83c1039207ec19c827f05520b046538cb500ae1a8433b98011962480c228988486734fdc61081c9197a322c12b85f30be215942d485ab23d632c42b78a77051e0a9c6538cb50d1e0cec355833d06721e4465c850115322a543a48a90aaef12945f453f7997a322c9fb8cbd063a322aaaac39f1955550e2b7916307b61464585553d82de058c19747918f3a1e4403d553b8f1e52faa95c68d08f9505e2b29416943b15942b581e71439372622b8dc8a8cb179c2cf87a128c9549620183f0a9db15a42b28910a99705941265471b10e329a65ec56528e232f465d5471875251c2a0bc45108ae116465894171965531602a8135010151de32786c0997b1f6440b8cbca8270114bdb53fd903a4ff2657ccaf076e0f84655443b8be215942f39413087532be1dc8caea8e35da4655545f8b3e58f2296c1370a591d3e099805a8a5b127c29646a38d465654b85874ea8b711542508a110dae28d2a22d6d92baa0bdc83f542dadb242ca7e9d42d06020c1417b8fd2a85b379c6fa82f51c21379e17c83031bcd50ae18083051935508e903983b254950861d79826a7ff1eac2b04cf1894a33c29fec691105d4fbe2518cf297b3149c2958bd8a76f0f8475a53058b7e4c125ebcbd70a46147c51c4bd7946a14ac5eb53af88462c3a9d5c51d2c41495e92b8e49225e128c89a5257a4ae451c2508e58a4af127c2528e4e882b105492b882aa417173c12449118d161f6a15ac6ed2b46482c171405b80b60ad2296d27508aa47cc488852c856b02d415a5387ac0a387270dce1b270e3f7417b8fc8a70f0c0417d9060a70b3c8c78e840b1e41159e1b68566a703115c21447978f2e52fa23ac3fd08e94dbe2db97e2a6731ffcb984dc9805e5ec20fcc02f03f100ee01d8dc8a65f184cbb646038b8e180a3a8c7fd0ea14c660479602a5db00ecc3652b18b82617a93ac67f2fd13aee1808eba9dff1a1c77f521585f2568218ac3152429489619296d49a3701c468d518b8b825c8a057c2cf015d0f6e34183da815b010405650578f7a5ef2826c32b2a791bf606586fca07f574c00a41ad835a005220cc61b2841035620c80d4a07b0b3cb06503b8b9a51127dec62d2e853eee29196589f6b1824a384fa38b865c4279ec0a329d93cee02581a29dff00ec2154ec18a425e824b7c61112de177c2ee918b296125be30880d9095a4fbc48085e112de202a75bc0d90c1e226c93b94b1042a17840c6925e9c3f06e479d4dd1807a509a6e4c687298a093a12ac6ed04aa0b7a6dfc6811aad36be6d794a52ff136be01984a30266038a6c7c3e90ded35ee1308d55200a0a4c7dc4d7786060c146e64d6785160a246e8442f886610bc3104d63874e0eac81744378c3610da6b0cd611ac63f8c14690189ac70a1c14090c29ac3415c81e82991f7530a66148d631ac20a8c1508d669ac730a46b1903b054a4132614cc291aee0a2c1468d8e9aef30a46bb8293216130a61448291051e35ea5c3cc29170e5e9414482911fc930a66d78c29052a0a7481f4daf9f723ed41518fbc970f0a041438b869a3b3654142900c93a7549476149cb8a0e29224e2d0f31e160e8c88b49c39b2634d41d18d88937f37046e483a51b7d26ee3409574934319fcc47842a933b3e8c4c3c9870ee21dd47d049879ec61db47b0495fa192393c182914692130e9c997485d8cb64dba418d2eb0b6e4aba2fdc4090ece04a49fe85fb10624b4a335c767037a102409485fb047616cc9d74109816a042442e466584861744b494641835600940df91b08c07144448445cf8c32192c8df85d10489165e2d293848acf035c0a2455b8c3a4bfa22dc3cb112e4a821eec60f0b2d0f4ebd59772842f02848d7417f8806008ec3595fc803f09f41ab401b8b8a05fa00ac41b083e159c00d801f002a266cafa89d3131e184c0118241047a27344c3927f1252226c93b82170a9a156c2f0880b0e025b2c26980cf0c3608540cb89ca842f006c00a899b004609044e6823d138a274428983d2804700544cd9843003500564c7845b07ba261c0d9801f0036106c00a841f0046080c2e789cd0a964b3c30b96cf23ba16ec26a89cb034a26fc067819712be085c751889d08aa517a2e7c3dd130e4cfc4da455b8c0e4c6410d89cb019e54ea22dc3dd130e088400f801b131e091c101841b083e152c30b84d5136a033c958841b042e272cb3b821487bb006c00f9565139a2714af489bf0a1a170c4c786070c6e249c8eb917d1369007e00d89c3003e)) (q (ReplayFast.packedGroup 6 0x4eec24249c193823f72b02c045008e3ad2b01c65b28a13f7e2e695ee9f973f2c7ef55ff8a36108c2554dd380163d446e98f629ea3002c7a84dd385ea3caa6bbcdd31aee3cac1808dde9ba73c74b898dd29c0f3f4c70355ef8c3a4e2c7a3924e8b1718742c54ed1860a417a764cec91d9642041d5906e9d933b2476883a320e93b261d883a51d9157a61d2906aabbf3b1c1828dbaa0d741ac70a8305212d51161d88e409b7b36f417b82ff1dbd36f66de82f91b8d50b6a22942ca0c70bd417c90289fcf0bd41808e169f8b577c7f54e079fce37a66f483071f8937a66f482fd1c0d3f7e8318fdeabb35764af455eb9bf20bdc7eb55e99f920be480355e7a65e0be475f4cf1af8233c476155e3a92e1b7aaf0c01d002203e2aefd06d05f6389a85cd0d7060e389a831d0b905fa418a872c00f21c9575e05f8d84abab0e9464955d39bf63fac17b8fd8aa93078401f81a299870c1466153d5860a401a842d3d5201f403c1d783b11d85403e77c83b320193f2e7e5900f05ea42127e5c2f91f951a6634c9450a0c30bf476f49c193824182997cecf1d8e0c0c75850b180925faa802c3612a460c0c1808e58984332dc97d94a88ec71d8c3f597788b2f165c97347fb8ff61ef4420496b9b2e1ba600e95488c4f3c9c7be83a11ed9178e2f1829b05423f922f1d0b1052e40122c9c84b0c950e6e33e839a893b0ff49d887e30fca164c3f886270c26080c933896b1842612c45392770bc64cbc374867d060a12741cd4c21840630829bbc5d326ed572e291870709594d5e2469356a737181cb6096c330c208049cd55a7a55249243e4818d27594e6e082939aa0d31ffc1f84fe79fa63f9c83482fb1c455696309852301b21c1c25694b091e719fc69188f30e2d568e3bd8866ab430e841d2902eab2761d4c394daf860e36ba791cf191e460eec78f558b830606aaac0d2b705fe0c1c7e4557fa2ca3612aaac5ab2f595386a70955521520e847f45555875e0e947ed552b9c320e9471254e1a16a3f741d4909ea7eb214c8c953ad8c264eb2733d5ed25b6309a22ec5c711f64b249fa845c9a4719fc01a84268273399c09c81411a45399e69f81371ccd53767af8d470276376aa6bca7907962d9a160c6950642578c2608321240647ac1608482917719ec14f8d56856b0a4c45d4285816e0a1417d82b4a92b187c26c48bb805222eaa49c00b1bbe3d4417d8f2aa907186c98a547d802a535c3b454718d2a0ca46d3541785f204d490a93f7a9060dea481c6072f720852256c5df0bc2240c25653c18a7e4f029f7d4950b7a170454d53e7a6a2069a3fec7fb0ffa4a44a6e53c7a0260e84875535988ae4bb28efc5c926a1472ea9586e099f7096412d83568bb7176ca254cf3801a4f9a678d00d07463ff265ec5bd26cd32ee3838bc4997306740ca8a80996f003c8e54cb5974a171ca3e4cb383322b6a658c68d0d164a92055c011015532be3038946995b08fcabd4cab981208fc5a94a69833229a2654c5c91b41329e2e68da099171144976496992d24bca632c6130fde17ac44d927704324d644044c4f8d2a5382626c8e3082530d604f838905b130861fe95df27612f56201941094eb29d46788cfa96ef10244284b7584622db60ad824896d71dac4254a99903a4f1a54acc571a0a15bc6794a918cfe1dc437384a50e252a362f885650bce5024901846b09b129de146958a94eb12849f748df8d3e19dc15191de8e9b1bb4ace87750d3e233446f874c943b206442549e39162480416e494f85465692327d20901c50ede1db8c4c80eb32f464580750ad215ac0d48cbb0c9e287462783ab2aa9193e65e8c8b035232ec6569769074a32aa0d4c5690aca524a03ac075195232f464585f10aca179c61081a9038e193c65a8a91054a29dc1948c35196e04ec3bd894f1962502490184d90a8a151c52a494f894a07e2327ccbd191629d46568c2100ea32a42f885650bce1a3ca7682c50a0232ec13492651272596c0068c35065232c426d8c4f196e12942b78b6d051656d465341a9997a322c53a8cad184201d465485f10aca179c0d4868f29da0b142808cbb04d2499449c965b004e30d417983291962136c627813b196e1294546916311ee065443e80e8835332f46458c2100ea32a465a82a514ee30d409d8a9105e60ca465b86750ef606a465884572f32129447a894f128a193c36141a9997a322c2f885650ad6179ca049203009e13640d485450a8e313c4f18199149d2a4665a8a77197a322c61085a90b3e4e2c658848108ae2a549fe965719762a446274a95996230d403a8ca90be2179c65b84db060a2dd2548cc21197a322c53a8cad271632c422b807519520a942b2856f233e2dac47782ab28e129de03a8ca918420a9465e8c8b14ea32b40238327282e09a4a46941304e2526c9c582ab196e313c3398cbb1962329c3bd919f0d425cdc3614a75997a322c0418c4f14ea30d4023832729360ec465d4a7594ea32d46108cbd19160f040418c4f0392167c2d681fb00ea32a42b285a9027629dca0492032716120c19485450a8e32dc3bd89e294ef01d46548c21027629d465a8cbd1916020c62781c9054232c40fc84a5196e0ec49fe8cba94eb308465e8c8b0782020c62781c90b3e16b40fd807519520a8453b8a91055e30d465e8c8b0be2179c9328939065232c426d8cb7094a) (q (ReplayFast.packedGroup 6 0x217204cc6a5081215b40d3820f15a60fcc50981af038245bc1ec8a7d013221749099265073e3ad204cc409041e284c2db88f907b207042d687ff30422b4c1f98767002a1a94ba382af25961a3c8e2945104e2003cbd2834d2f42026440d8832af4b5c3ca165747841e1024c108767002a5d1c1a6834705de5e84a6c82d0ae8f5c3c4e05731906250fcb8ac15904995c3e40c8852a87f50fc957483f907e5e9442054c7880e464aa20d3e5287f101c2db93cea7df101c10783f094fb2e3ca3a8a7ca73712dc26385fca61700640dd943ea5af09347c352918ece005494852518bda08ca91fc19d298d4636928944a88b70dd422d4c0b8e6e4c9208dc11b2e8d2a5e08d92d69393152c91f49c7900a25fe1f98962893b1b8cb98967d17865cc4371876b18162a5c4e489c716a6303c0d983fd288222bc4bf849d181a1864424930b0b760f3c8c64c0b981e2a5c5e197310dc60d045278c0b266e4fbc5ef83691a530fec6944c0b952e2f0cbf78c0c971b126ca8148658e5e1ec2371cc0b0dc62194b8792b916a521965e186e318121c9c303851f0c76249c8eb917d16a624cc475928710ca303c1fd92852e2a2e32432c1bd0c0e147c31d893311d624a444d98050cd6293c5fc80d9273621945c6cb8d07e63032bd2c7f510a55e8620380228dc7302c3718a96aee7175cb6046e3aee62f0c37197a107964fbc1a096bf149e238c06b889b032a0852bd0cbc316a65e7e1e5925ca5ff083c3fc84033042186497f884526ee4ce43988822aee7302c54b8bc30dc60f2c604927f126623acb5f93ee8133151c1078a1317ee169c2da80992729165e42287450b2d569609491b88dc72f0c6068c0b152e0f2c92e8b532b4a1b8c5f48a97079649745a989c9138e083cbf78c0f068217ec5278bf92e82145c5ef8543034e0f640ca8ef2ab4b0f2c606925d16a65fbc607885318121c9c24d97728dc71b8c1a08a4e8dc74bcc37195a4aee718840da54298c2650a2ab3c4050a7e1d9cab385b328495d0e77f912eae8314a40c9449389261bfab9dc6112d82177cb375739837e07f2b9bc00d30ad3b0606c8ec0920703744815731952e60bc60457298e0e148c4b754a3a4ee226ca51543b820e1114288943aae474dac60751cba396120a858c7b709a642c426c5619827e18eaaf8c5150c75520606b83692da51d2e05095f087371d2c373839a8e4f1c9c58752eb86ea5864a404bfb8e960e6a5fbc0ed0922084c08897288e4f4bacb87872697170db4c244727ae46181c3198b53041e06f495d8953080661ac527810502522f0c5c5863b30c224cc47588910e4e0fcc1738bfb148e41a42d287e924865cec1ba8c0a8e4f181c3934b8b8a5614545fb472794f62e2a38ec71d0e4d5c8e5f48bc32e4618cc3ec8b53041e4aec4a9840330d6293c08f8129002a2fec52383f51d430e1c3f487ff30421d743b182e70e5e58ac83496a92dda57dc338801104ca1b4c34e832f230a1ec25fdc60717f6145431d8ea1181d5c8e5e1863316a64aec4a9840330d6293c082812927de618428a8bf897fb0f0c20b4bfb97fa5ddc5fd4ea1926623ac750571f85fa435ab89c7c927595c4690091e0a83b144ca0e88e8ae1f60245e1570b8a265eaa92cc0ed24b155562da93cea8535b042f09740a80704a41ad46bb87961aea9f7c3f317191aee1fd85c508221aec9d452eb8c664fbc54b982d161d239e06b82148d77175ca14445fa5d616dc9f241b58ffe4dda0c9d2f311ce223447292c906ea01dc22f92f70396052422e86bb036206d40c99858a6ef083c318840727ca55548c9532b86ea4c82972c0a126ed1f360d983fd0fe25e3c3e587cd079e238447188e524fa496c8eb859524ee4b242c787e5040e0824b79976d25ca4cac3738055005621828d0d67f2806468222fc07708be105a940c6150b9250cc6588e66a4db1fc49369280adef0fbc1f686fd0bf9508ea7f94232c5e5c7ab74c1a10c815b662e496472dd2399ab6ac5d1047e06f40fb4a2380ee0f3c5118148a88f185c98a4effa88e3bfab26c631073e5da43e2985c99732e1c61480412c9932ce65c8cb314bd5766aec839529b205e2b64c11b0a825a52b61c2ff1b2118063008638ad2b100c3af94e6ad073b5c85a83ab213d56062e29354a56f560483f92b705f6401ab2dd6592a2157ae86d902f052e36c2ad0c56529c65c82a93d5272a320c0ca10552787420e94a934e1d9c3a439c7fe83af2209324e1d990a89897312c64983ab193d54666f58fdb060a3fdaa8ad5b906a921fe32d887e9c433ec41d98eac9c3b568480683a9225137fea8c95149a7b386ca7083a1074a57aa68bcd171bfe3874710965b1a7959e672b83ab1c5959de7d68de31eae219c7ca4101801a005c08055d9883e576215ac45705694586b30835685130a24a2482bb22c242dc1409052a2c30a0c8b04289a01a3fac15082891abe0aec7e15671a89240347f582a11abd5126a248d95052a3602a24c29b28914c163049304abb31074aec8014acdb141c58256618ebe0054ae6565b9a2e37fc1498e20acb300740088100abcf579c759563d8aca6142b1ac26923da01040b9562da0da0c0c84c56299fb2418c7f548ed903a204c47655d98a8213ea476c7c711d92706aec89c0abcb07a4bdb95e4ac4b006400681aaac43427c7f6830321c558360058f80890b) (ReplayFast.packedGroup 6 0x249cb0c9792a5bf184c92946ff8dfe5e2c2f492df25554bfe17392fea7a706cc1e7925aa78b14149e552618c0e49829afc1a1086d0bae914802505d641a299ec5c70d7d4cce948977889f7100c094955509f54bf6107840325f94cc6b718a21159245ac404c929031a178421092772dba20228b5c0d922d65b8a98fd2b325214a3694696e2a5fb6084a084a4da3664f12524c19f03424eea4bfc611125a25fc524492d8a0e24b4a5e497f8c22147c31d89271252241444d88ff24ee52f44bf8a4c98cb15942ef848718ca17f2219c4330b114ac606c95cb283d4a9e1fd93faa4fb49f4208859b0b1e4cc248ac23d122924b6496863aa533067c0c55273809e11fa930c51f0c7624a444d88ff24ee25feb0a87c90e0e25fc405513789f600524bfd30d26661084930492f84b2096c1aa401b803649fa48cc5b900da0b423e8c5550c9915ce1e78a7089cb20141b4897e836345bc96140598ae6016206ac7f124e501ce00a94da80b30164039891916b501ce02c929914b61394039823f0ba20674306935f2fee0fdc082978511c2238c482889b254d01ce0ce805913aa13942b68aa1034e17044bb8c1b01aa296cc2d80731832212499b8f0d17c615244918bf281ab016455083cf0ada069c0ce92fd09c901ce1e785c1033a18341ba92f3226e24bc471807700e606c444d86c9042a462c95887d101a94bf612083d91d394a9e10c82150bbe03645f996af23ba301cc298be2a5330d0427245338c3e14ca272c57300b23054272923716b5139602c8c15247e306c0ce83f3173245c42018059125224ac44d92c9042a035c52d984f09ca2a825fdd661083e51ac00a448b8a2211149e598672cfe122c5fd4b9787f65b4c5cb841287930f2498f46658fe21992941d24107e147262d38098a31312dc07f4f178fce4622093c3cf082d048e3fc861f024e48a401281231f793a8630f92a697fb14c43ef4bed8b5246e25cbc8e10bc24a0a5c2c1292e8927760ce8f16933f04a4c26488386ea4c2241ed3bb309919961e4927a8217220c085457584b2095c1684573833a0812272c5c125f908161e193d28133083c2018a1280b30164b3e891900b2139430c8845033a081404c94750c1a2d5c50685731696036410a8899113e475c480960307e647222b9c09900b251d41028a0d06ea266c4cb88450c3206743ff860d07e646445978b4501ae16fc10a889d1136245c4718575081a1f241fb88230e624c0a272c9190ada0674102809900b251d4c0b8b5916ae28349d6837511c62ff2102c09900b251d448c856d0132016412195d10fb25594332981716b22d5c5a58fb112ee1c1c1fa85bf1f562d141969225014215440bd4059907a46541028059107a48dc8b88b57124e24cc8eb88eb07e62e5c8e4420580b224645aa4059833a026441e860d2e6a2fb44ee85bd22e2256c493892912661f44482889b0d9223ac448933d042a15cc10085df040a06f494c80d7269a19ac1f98b911f322e144cf852b028e558c272805901a927765f69735033a20f404c934d0cd630446008517269a3044bd083f3020a2e3c06b89dd0acd2fb6b9a883d14a645c449988eb269a0fcc52a8a1f172f0f0cb5f483dae2a06743ff883d0eba102442080990cd65d1cb42856d0fb261340828bed247e28846028bf10a2a3a84c308b9697db0264c2681052e8e5a141e1819d0ffe20f43ae8409108219ac2b687d9182630043e78977275a163447189072cfe585c5f68b8f1d4319ac00a8409309a083c08f8ea09e2f1f3c9d6483d90a61ffc204883b0fd220f404c97472d0a06f42b687d9279e083c1a6834307e2490c0ce8ee31e2e0dd4b0e5747ae2a5cd6c028098ae631f3c609571592322d5491f8b58ad0b294c91f8a58ac4f211c96e531b8eb64c6ab01c70b2cde57fc2448b452d0a2d42ac6c3c924b952e639a958ca8eb08fc9b24f9986d60dd450f473f8a52145c5a2973516a11c2639f8b2f16b22d5c5a58b510e120dac06e85091ec6377c0b48f98a5ff5bbcb1551c9a2fa2cba22dc3630792105a04cc45b033a0f648b7856d034e02648e494b9153d47262b688050f9e589a22dc09908b615b40d383d922de065c4238ef888b745bc2b681a707b2065c04c845b036e472497f94752973211477c52ff832e18342b6880524a6605a950c8452971116e2b681a722de0f640cb8e9d0132090422d85c106de4a843e492c911ca4bfc60b92f314b1116e0cb85c10ada20143ec8ef7239a116cb0e5429913649dca1453758a624dd2a5cd4c70686510204cc09929722a6c91f8919153e4d3453854b9832e02642b681a707b245bc74e8c29048d51d6a5c8b58a6435c543ca9730a55f1a4c23f4c29a69a2b4a53ecb550c7217ee1e7932081330264123856d034e45bc1ec819d1d39026604c916f07b25cc4b8a8853041e101c3ff83f314260cdc1a181af03824fbcbd094d314fa5c3c1cf838902ca4adc32d826a813302648b783d9041e101c3ff982115a60fcc50985fb035e16dc0e08015255e23e453e97472c060bbc1a3939500820b5c6149474ac071ffc9f797a52c060e7aba3c20f080e284c0d78ad307e616dc47c8a7d255e07040e187ff2e8e56e45c3947594f251d45b75715a8825c5422f57a9a3060e7a04cc409013220fc2db820f1425026604c8337068610248c187ff27de5e841cf88338712)))) (q (q (ReplayFast.packedGroup 6 0x180460a8a5b095a18743fc85fd090e05121dac491249210b42a2819f2f91051630383f3309a267c5cc8105180e035c1b48515253e05142c683b4895b306c4268c150c0e275c4ed820f0c62006c1de85cd024661344cf8a49020a301c2b997af0a2a2e64493892912660e1c48288eb07922dc432e8bf301b22b244968599095a1d145f187012bb9197630d924918ca558c5f14623841e1ffc20398210ab61d5a300c20f0ffe101cc1097a1077a006c091875d0cd64d343b18a47023e00543f48a49194e53c42f483f5070e0b9c97f91d927de1d441cf93010022099407d969686c7006c1de86010c4629ec091801b077a17343ae91950ec6291c202865d3012181c5ac83c31696199459794a306c65c1a332c38d05ce4bfc1ad96df020a04745a28b512aa616621b1c60706c6528c59689292dbe59a431c465d871a1d742028cfb0fd21d8c81f87ff0c36153438e96a90f6232c498046238b9a18c40de820f047a601410689030fda044c04a89d72625180600d8c15300a58722ccc48927890ef602c8601149e302439383c3077a303c1fd928c877b016460487270c02293c4528b532f42041420387ff041e18c41e1849b0036048c3ae866b269a291c5fc8c0d0c4216ac3f097af265a17f449383610dfa236c482835727de59fc13983990b320ef2300c0591812181c393801b0246188c607860112a62d4a311c0590786006cc02925d16a518068b689270936180431d96e30b86141c5278bdf2e5a2fe22fdca1f16f25b8c5bd457380b2303c1b498612f46149cbb58bf2803717ecb3585fb048e048c00d865d0c0e1714968927f14fa15cc493892906c20654311890511364d542cc8215043201c409d80cf0bbe2834b7e93bf16a1006e2fd801b16b64cfc60a45fb8bf6006c5508059093a026420185a70b6a07043f383fb0cca18748b783d926a2205c884466580362a841fd8a9b02462a7c426866525123e2c53c85c3049a3cf454545fb8bf6197600d95d08bf702640d78622886f19743368bfa8037048c3fe801b086e091c4e785fb159d273e2fd838d139d17ee56985fb24fd273e52a8ace80371ff44e7801b16aa2b3e5678a7127f6279200dc7fd1802006c5694c01939e2d5602c96190939273e1b087fd139e10dc1238a558c0e2b3c538958d040645f453c88a723ae226c493821b0c7218ec2e180cf0a065af454549cf8246016424e83f7139e572c99a83f916b1273e4e78a5515a70fe45384a5580361ff24e8cb51088a2d124e7c80515a51ff654d8b55086f30a4091c123086e304460c86070ffa2d5c23a83fd2f091ff6091843718322144b0180590dc60fec4e889cf1822254cc26899f0806295452487fc886f10dc091961d0c0e29ec1fd92eb1802300ec048a0c980310dc0918a7b07f658743038c011e2e51743bb979298031f9c303978511c223a494392a3276620b431d8fa316a21d142819631168929eec048b5a94974c24bc98b58886f10dcb0181231802016437185cd037a18c43f68851041e254cc26899f08061fe4c108a4929d2181c53d8a5b14960fec289912a886f580c0918c0100b21b8c2e681bd0c621fb44288953133e300ca748c030806267c4a9820f0c0e06f42e6843703160e74a788a7b2d09300ec2692bb1492078c12e82570cbe3872600cc1507f61f9cbc288e1133e4a1c9d98c00886f181c21b83fb25d644ac4e6c513149510de4eb8c1b2822498421b8bf292ff1024afc4903837a08f48ba47fda9d2300c28a912a88371ff4981412392fe507402c86e3139a25fcb01861d0b9a048c9558585083610145c888172bf1048eb0e819f034206341f98b910c0e4c643b3925313362cbc091890316954c66c04931906d62cba4e6c97f139a5076c048b56939b016437196030b9a25fcb0e941d0c36291c4e687e9194d5076c048b5924c22d2a4e6c853080a464c3b38a470fd216ccb0180590dc606840cf9243002a25fcb0e86072c062e44c0483c326325e444e694db14194c66303980907862d44a0e8416939b0dc41b589cc972360244cb49cd86c210144979809080a2cb4597931905d525feb01980512fe29544e889cd0c0e101c0de93cf020a1ffc107982100b21b8c4cf8a4918061454c308b9107e6214c52394c70fd21d14a78892d17dd5a1652c9261148925fe20387ff041e6084b0181bd279e016437185cd133e0054524897f0c3a5b4cafc497fac06601402c86e3133e101c3ff820f304206f49e78015149253a44e681050b9a214c52394c70fd21d14a78897f0a560dd4b42497f80b21b8c4bf8a44939b3044b01980514a60dd402c86e3300a294c60889cd080e1ffc1079821037a4f3c2e6899f14923004a7485172d0a214c30e96d3902e4aaab42d4c706864322b34c5c316892d56bcf8b54ac07580cb34966bb01229c2b34c01b2c065876c048b54ac330934bd087ff15a6026422f8831069a18742d393ef102e53bab01d6032c32214404c840322de0f640d7910907f6188c550561980b2572c371401b832a006ab01ca9b00b21b8cae595d1a8a63052ae5c099038216dc2d38ad311f2187440b9350894f1c1c47f9277094e5556b359614a97b0e3cb8b4a8987f22a22a1bd4372452511a883c3a51eb1437612196689fff441c7ff83a921b951ae7ac8f6707523c72481c51f12054fee303820322fa229c44d821b23ae) (q (ReplayFast.packedGroup 6 0xe2c1eb83c31c8101e6054807900be2014010812d0036064c95c83f3080613940f980ff01ae45bc1ec84171c66238c1fd889b11fe2fccb9d8c18832702a403c805f0042006c4818a7b0c2203642728b968153006c02f85c9172601e43fc80210aca02a49af92b914f650741fd801b06ea5e4c209899b132e2384a1b873d16a102a603c805f0ff22014010812d003618542e4862b01520fcc20181f31dca035c0c944a7a72a4bf20c9c05f004245bc1ec860107f638ca054c01b00be17245c989cf00f3017c3fc8021003618542e4884523a201e49bb801b0ec61014b3e91930ece1d845c8947c80f3006c42287f9100a04b430a85c90c56547c1f9801503e63b941b480d71c4e4a845c8917e80bf01e400d92b9094e02a400d807900be129c95c802103262a3c55080d90fe24a1432e89788327006c03c840300be129c95c8021032616643368613041e5fbc5f98c0701b2142c4b793ed0e1a1f245cc82e729ee0fc40ca87ef24e208520c9c61306ea4ac49848bf280bf01e400d92b9094e017c054cc1b28a62a7a02fc01b00f2129c95c81930b3206c47c7801b0a924ae401086150b922a8460383cb00be492421692a9031a1f249d688e3112a0f240e58b7100e24e4a02fcaa1080604b45f180770a22002493780a900ba017c9e74599953a5fbc60c41938936008400d80590ed60dd44259309243a46444ea89d91542140c5f183cb032512b603b85110291129e95c863880f3008403c84a7003612b44528bef17e259f49b58bf2895b006c5ab967d0959129e1ba97930cce2d6203cc079003617242539809095b12b45ad44a78036589ca0e407980420dd4bc98a4b16b61ffc5ac8613132e006c2e484a726be4b6430a85650c561cfc202943716a201e41e1874323ba4bcc4e888e111c6241444d85fb031a08649d682010f9217f425995ec80f3006c2b284a725b200841ba979314962d6c3ff85c926be265ca1b873f16b20f0c97988e111c62414a148b2f2b4e2d442028b59132e1dac00d92d90b9218ac5a289d10bf6078c0f08599165a46f437080788bf7184c00d8615184e329c3e487fb12d21d14a7c4599870610143b18565033e07840ea91c504ee24f4afb82ea894f008400d812d048a1d0c2fd8709043e129c42385988e130dd43ab97930ccf184c9588b4a8bf7006c2a4859906ea006c096824523ba126c02c87ed2f2626544cc8a7107965d02010c6670042006c2fd92b913c917ee33385fb28a6296a2fdc667130a260c2fd8021003621144bf466780360d0401045fb8042006c95c85fa8ccb083cb7d45fb804217ec52c89e52fde296c00d8639841e53dc40445fb8682006a010c01b004218e42fd8667180518e6010801b0c7219943338a0d14b24dac52d466784862b2a332c0212cfa006a31cc0210036199c42384a7803619943ab40218042129c31c89033012006c30a85c9141a2d5c86e824326822d449748b45254e29ea31cc4a722de497400d85c9296a265c4968b5b0ffe21148e89338894f008431c8c03094e60245ac44a7b012184c00d82430e86140c30a934121ba2d2c5ab8b5113a21c242448385094e241c9bc87452db24a044ce46398042205400d87570c72199653d8665125918e648187570b32006ca7b83d922de1854ab388090ffa084431c964723bd240ec048b4a8c731c1c28491128043006c48180210036172431c89cf87e6201400d89630b320dac53d9793125b514c538402180360084481d565180500860108815941a5e7c4f2475796b25e7c54f459996ae5e7c54e4021803617244e4884b2ece1854010916f07b253dc3ab87fd101260fc3f6850f0b32305a404c405248241a23fecb512f3e2a4a3f6c7ed151516665ab859925bd1fb6bcf8b448eaf10142a5849b07ea0bcc1c282e701ea42bc834907b1c6e17e449b80b709b2232c19491f7200600cc0714601803617245c98c190c022a823a9cd9f001119b6094875f0a7a539a332c61304060ff493387f10f92309c0c6924c810f1d24043929a8897511c22592288cbb184c44d927730aa497a31cd2e9108a27241224601879e065497988e311ca226c96482150396033c03b8be32322150c40a45fb9092199a2ccc195153915ce1c38da4877b1cac1b1c545076a60da102c54d23fd05163a982ed0925048ea7194ff065d006e0a2801b06c60ef4b0e83fb18060f0cc0482052f0a4a340c688e916964a8c9248caf1689006e2b98607028a0fec412801b077a173431881bd0fda083c1b18123080661344cf85990ff20fccc108a492f0a5dd447188e90bc2226c951821b0c72170c2fd948131024f6451e45998c0e0fecbc2977711d2296460292a32be115ce0a283fb06c6294c1e192c324f6304c2f085d729020fcc5c7436386c658740a283fb3012181c1de801b0246265cbc288e9254618ec31c85c3168a5cb49e68b510a0e2d2a256d77716b10d8e0a2801b077a1734481818d040905160a28a7b06c60514124801b077a1734091862f0ffe12b4421861d07e63b946f18c0301ae602459744ad895a05141b1801b077a17342b9860718062294b718ac922d628844048b588ae712b40a28363148e1fa42d981230ec61d743ff83bd0036300c9fd899b132e2d645a5861b29e21c74a2a818d2d522d4498097af086a24a4b89886c895b58740a2c36300360ef42b28631041e) (ReplayFast.packedGroup 6 0x28ea5aac45316a92d5e0b7856096ab128433c957896a719d42529810946b290c2928a3496a31a4c9fc47398e7260e49574b4ba412037a3e6c7cd24aa4c5cbc74b45882216544704b2f87f20ffc5e54b2d807a5912569d72515c92b3e3a48b24872f0bcc1cb4985837a2612549d54d17b6146c5f24a8f8a362902541cb1d0e922c1253fc9ed020e2b624efc9df179129ee1ee8b0494e3183cbb64a5b96325a4457b4a55a41256724efccbb175126661828e988c23006c3088613175d2596af3932f05ea418247ec00b1d4d037600d80dd175912ae06b8a2e87370c146eb4021873612ac5388a5b078e00840ca801b11fa0d0459d48fd87fe25920e7c30127a9008617983f5032a071c00d83c707b2073c01081a71df23b5c517884906da2f32010c62b05e60fd43fc85c90042275447e8e41201a0c0485b48fd85e600841fa87f90b9218ac4ea8e1b07da159430c83e707c607fc47e81c7102e206495592a523be01340c08999048a35da4ccc565047604a41a28c2105a225669548d44839f071c1ec83c70c560bcc1fa87f9032a006c51780d7036e085444e92c9039e4bc42dd849d13aa390417983f50b921fe431589d5004218640e3881710324aac95291df256e06040c1833507c658f49e7824513be12cc32348fd838e0f5417983f50ff2065400d83c711fa24061308b6691fb186417988fd109260641cb8ed72e123f7247ed6012019227ec4b91ed009607d2446c5cd27163d1c43641178a6a123408b9314895712ac53847ed8e163962255ca5b073629544448619003629ec54784ab13321b8c52985d10fda4d041218bcd174a2eb4323819d0e16146c7da853f09122ee23f6ca9f0406006c0ce821d1132227c446890112b22f345178bad06da1c2caff87ed1f76148ca9c8ba524f22ee2255ca8f0c32006c2558a7f21ba4d045e68bad174a2ee4385861101ba146c24488fd253529fe25582f30042172454786190c56006c5418a7f0e1603743fc95a10b92186454997cd23a2396440e8e669527205c40c94ef1cae199e6fa83a91c5912ae2e48a8f0cce12ac4efc5c925ce2a7c17980ff0042205c40c88c79b9a3784a4983a907ce3752255ca9f05e603fc01082030036231c5138a2d0e165b3444f890113be487472c8503103a557c25549df902e20646138e571bea078c1d78e3a8ccf0bcc110801b150609144ef8a7f25ce1c2c40c8666951f186400d8849151e5f2c5424a8f8442212430c899714a655ec00d8a8f15252b2e00d8bc294f7006c53d801b118e28ba564c6192a3e20649ba48c7840645b446388992ee52a860c29510953f006c06b80dd144d222617983f486c71a8c1b145d58406041c2b388871112501444d85d52d81030e061823892cb06cc1018965296e175c9a442e985d254541ad45fb8b9a17ec955439b873629c254dc39301ea5b1a1cdc9c70735231e1ff88c68b3315942cc4a93848629f2449d43717710e6e449839a951f2eb4387c70f17712a2e9b58bae94f755945424a798c7207f2449c89314b525de3a281f29127080c00d92c7179d0e6e53d839a904f01dc5d247ef891a60da2fbc5c112ed0e6e53c801b08120e6c5e3440980362cea1cdc1c700360f641cd849d034e603c3ec819722de3bda1cdc615038e53dc10784032506200465485f70fde296c1ec81c7196e06341a0801b078e0e6c4258bcf145e2f3430992b1175a46445d28d4525e90e6e1e387e7036e0d042e4861500362dcc3b58409179e26bc4d98a2f17720e6c7b28ba50a9e4dcc5d696bb01b24f421cdc613112622549439277275a3adc413880b0f960e6a53ec01b145d29ee00d83f316e529e652a8a7180362f1a52dc01b17a12956529801b25722cea529c01b1509292e5e68707175928860e0820b1425287e1c48248942f53d46784a0d871205340b38359055e1ec24edc09f26f65ba4a0749d9a1560e9c7f549d7841e2f5204ac0952dd5275607f861b1dc927460f1975c939f153439587b088bf117c0ac944093371d24b85446788ce1b624ccc60d0c222fa24cbc8490a7a173a49fd3c9127e5b52044c08902f12656120845e813b0274a68471d8e3a134a4c2d2511959260eb4d845c92df01248c244ed8be213b221bc43726750816076820492d3200cb54492d8cae527a483c1292d29240e17e957c917722ec6f4452d805e14b245dc3051bcd22960a69426902b19e49c04809816a36ba3cbc15d0f2d1ff63b995a88ff716b49b747ed8a165cba21bc41d086d1d5e3ff93ee8e7f0c5caeb402d805a22ea39ec4a51a451cee0a58dd08e1b00bc93a47098cf63aea351c5cd26bd021602480848cdb186c39d40d38052034a333c49b1e8912be30784ae8cbb174cbcb46398b624b82276c5e909d90626a0981888c031a44c3e45fb8f82329a2ccd1652d7513968d995cd2d55138691791608813100c33641f3870e58aa0c9c4e10d4502a6109849125c501660988d2680434e2c9a2401b80b2006c01086e3093a17440c98c0d01524d2a0c9c0a90042016400d807917d212740c98a4f114a5ddc5a99365181d064e02c80210152006c24e85d10dc65a4cbbb8c0e8153008402c801b00f22fa424e86331956090c4528a4e80f312742e886e30c662e4cb138a17181a5c8c655405f8812106a010c0a900be2014010812d003601e442483f303e603fc1b480d71c4e))) (q (ReplayFast.packedGroup 6 0x475c4b993bd020a10645d68a4b095e201c06787c902ea4d44a77830d04220fc220cc0f5085a135c1928174843b18542b2862b2d9e5ab43328ba5267a2cea0eeca85032a0f6441340d1848618cc0109475179e559430883f5161a2eb45258b3b0406034430a96ad21ba1d0c5d292812db22ee428184451a963e8435e845716ce483c1c7898681a32f0cc0787d9033a201c4b888a1123608743058577019e2e942508551228a0c940bd40538bee0f643198021108a08045e78201145e18cc01085f70402212402940a99b8a0e9c7154069874e43c2029c61328ea17443ff88450c562c344da89af136626c459d82032e522eb430b80a90c8607740f184190aca1a8c4498c271952492444c89670f9250c4a1987b90fd22e9410c821b24be201cbfe85290336063c06887f30e06112c2278bb9127a014c034810710c23a243508e788833080c5e1980f0fb227748d3819d1e16229c2c896671a6902a630b94751676080c4d889b50c2618ac8ee8ba5257e1b8c449937b113208640c68c27101a42b4b249431086a02a420c4827b01e1f640d38ef68bef22143198021108a0fd41008849145e2f3c5868a8519f617dc37188270c8609147098ba5105a4aa490887c11bcd209e6a191dd104d2216319802104022124a3a87ff108a28bc5e78b0d1676184c1019729175a06bc32181bb1786603c3ec888513ba364c88b8591114e599a0ddc61728ea2cec1018bcf0c2626c44da85d10c561a8c449889904320634613880d03f65924a188697037e06ec054802491271a8c2b294751676475c10189b1136a06e4a258892835f080c2e881f503fa5abc0c681af231a2ee2242d4c9090938de0d982032de938ce9b58a329c2714a403b8d8c9763065ca9692f095172b5c5458bb099f72eb45709729145d163e3b1840519f65de497f87e9297225a4a5c867104ca5a5a100ce371c26163c40288491096006c5588e332aca29ac0d983f50ffe0f3c9358b0f080a0b9ca7b83f907e208049e94e339c6e38cc6fa858e9c6f0d04709c58f100a21244258e131c96105c549482d8a865aca20bc01b13f22ac41ba83c307f2105c47091d7105a38dcb804e4b9092163c402884b1c262a4c131c805041e51d43ff83f5003627e45358375079e105c47186c904c62c3c2b29447160a145c1ec94f72c260c343ab4e37820a611c5824e3390922a4a709c58f109237a66f48a931beb006c57c8ab10c1e1c1c1fc81b907864b126f4c805109651d48b783d91526006c4fc8af906ea148c3839613244a444a6f3c2e70ead374600d8a6a9b5f006c1b8837513d12c4e93b8d2316251c164f887051325367e00d8afd110627c2589c01b132658543e78b129a5349b44fe4d238e0e49dcaaa8ab296bb1084559c8ff24ee4c3244bc1b7112e4bda4c9c70714e126465ae870711c649dc53847e582325b822c7c58f25721f92416c51727491f960e8884500362ac400d8b250fc706e43f3977c8e8f4ae45594595880a41a22c7c01b109229ac0e88817108a2c941038ab107e60d04104cb0d00362b441b583cf13f2585c4709287041110960948b048413006c3f383fb1a5245dc4168aed208e2c12103c01b07fa0f3c68c93d3161e17846918c2683a3006c591402b87fa06cc00d8993132244b492d84110b1e1f8c3f285d90bbe1784103820911c2238c472927d23ae5e242ca88ff25925bcc58387450e8e0744082805500564664bf6886115de109457d48498c66211c4248d449adb18cc6a2c02115c12126423801b164a2124bbb8b229a4f006c5918ad106d24c2268cc3fd079e06649e985e124f9344e6898d1883af350c0eb8f7e9a47063493e4d13ad8635b265dc49d15b532c66898d1f05fa3452657c01b158e4c245624caba03244ec1838e4a98cb319417e82fb1ca9329e84a8e13060e3f52632d02505fe37da5eec51f144d235e46b837e97a7272c5284b9d98ca14642838b9c902b00bc40a4b978d6209643b38b96961b2f34549c01b163914165ee8be117d614145ff46dd8dc62c32239cbc700362c5a231cbd3152510ee0e097c4883b107420f9136808711cc02186dd0876555c2314c65974214145da4c298b5a07ea610c01b17991ff63de961e8e3346943fe47158e2a194438c4c1b885a474a189c0bf062651b260cc31f28d9305e4fb801b145930563de950c98270bcc07c4b7f8bda2dfa5f7c05717dd303ebfe824c981b17ac9f94c0780362eaa602c5ed28292d960de823a95832d9400d8ac0962b2f1400d8b149807551c2af4bd78a522f5a600c5c928452d4e05a812f16a52ff635086c097f714bc36c4bf98d1e217a5f9c63130d12fc69ca823a87b747cc1ed4a1b893e3bfa074cbfd0b46547a072c0e5000603a2032c12b00ca286a5f7c0290101261611f898497c71b9c0c9406580ca04aa5efc68123d226ea5bdc45716f5231617d88c497b31c4c8fc8bd893c31bac17f89e097b302dc17f80e6826f00a40978bd8821b015409b810c97b72314a529572918b00cc4624bd9ab2a5a1c0704a55816e29540734bd5826248625e5d1f32a852ebe3758b99a8f600125cbc34f28f92e460f6824c971f11ac9034b7b805e19e4a6294c32b3128d651a8a438a422f624e5c9cb14852de635086c3124a00125b8c76d2b2d2d6e3c494be96b300d409f84a1289a03a251dc0353026109a51aca350a3e) (q (ReplayFast.packedGroup 6 0x2c3c07492a1079e06641ec8ed681d3082459240af8162185c015919117261cac2a494850b46172490580af091a3994b9f91b921620124090832301f102be01580b1172617240578ae119761cac1f987f916e64c943e48a85032e462c48e88a309560852057c02b2322006c57689f914d62c1428883cb003627e4535802b23222bb403b80b11726172458785490e56069c0cc8ef31a620f7c05793dc816300ac0a380e9016106c60cb8a2f174a2ee43018b3a8163051c30b802b0162091432485a511f102c60a387ff005602c430b91910c564f941079441298e16942d587e10bfa0414322834d090e140c3ab94f719762a142b185c1174a2ee43128445279606dc2ce40e98ece03a2058c0b1003600ac8c88aed161a27e453583750796225a058c14700565a7c96e80b1048905265698ade828f051c6b640d581aa2c3a0a3c01b03a206c459240878e0e15d2031d5bb06b500ae100802b15c1014e1fb835c805718cc0158021108e2c32015c06300a6006c01583411561018e029801b0056018c3b5808716d629ac558809b964a0fcc104408780a6006c015876b10922ac41318de880a72b8402986330135014e57088050056018c029863300422a1459d8087048245bc10e81dc810f2a140ca861300e233ec2c893632f86072c2f0849d112a49dc9d6925f0f922562015c1470366021c015884500360884031805300e221241fa9391161e05246fa86150b9249bc3ff801b131e262c9678153080a0b9cb818061245253dc1f84149810e006c015884904421dac20b8de88057021c00d80631ba205240158817040e2c92015c01b164e0f3c01541498ed620144254147810e006c0318a6a810f18cc0ed806300a62b840a3822100e2080c3098a85036606544aa9363113a0f449648b67039a171c8e380a3048a06ea031c08705d6018a043c2b3010e211440d880500c6006c2e8876b00a601c45928af907fa0fcc4b1836b029227e404f80a104862b0c370989715da191c13086bd02de3f920a4c36b0a46036c209888f02910ace03182b305d7006c95c8ab08567559404388451036203c40c8063003617440298b2513f2139c582853107e60aca043c0630036014c03882eb013e0284ab2808710922be45618aed0e0e0dc428d86bd0f06255c69193af1565021eab2801b082a2c9c57d863f158a2bbc1fe83cd06e2146c35e840f010e239458388fb21ba2c44b6885bf08c11056ab2801b0682164c20a8aa3154a112c553459380362bf45638af108971c1c1b8851b0d7a2c4cb4044158ed6090cab287f107fa105429f90dd0b2617a42ff844b1326259c943860b1055112e00d8ab917d20f341b887cf081e4c5c92a44158fe2006c20a83dd13262aec4b983cd06e24c7220ac01b15e62ae43a483cd06e21052175c06300361dac175844b1bd22122225c01b0bf618fc225870513f918fe00d87468897006c22592b91569112e6cf9285089625e22fdc01b0bf627ec4f887070c1e34a22fdc01b088e23842fd916d164d17ee22388e30036112c4418afc8897148c589444786ea0fe420942eb80c62daca3a841680c718cc0ed806300a60fd457082432aca028404f85d10ed61b845b38ba5175a146c35e82eb0c2a18fcc0787d9227d0bae5b38ba50d7a2eb428d876b0c8e05bc0b1853f17721114a218bc318025b64b4b40638c66018c0edc8451a89018e0a38cfb028e4ae403141478c662b8c04dc4470041018e1fa805315c2185c2e8863300421ffc4da89b1145e2cec10181470c86076c0f0809b0aca49bca78880d0cc61fa48dd844b00c5026e4d889b5301e1f645e189bd033a2e9462c8f0b0136024428b9229262a2ee20a3c203136226d430986170ba201c4b5791dd0c8e2ee45d28503020e4afc5e1926f1126221c44c814704320dcc0c6840505ce2d9c2fd9069011e084417542b3a7b618ac2468ac909a61cec07c80bd17da0aca424c845164520b61ba97f085d324bc174802481130e14a6d80889017134c19684d48fe72cdc00d8aaa8f73280400d89e68e872cc400d8aa48d7f289400d89ee8c171d149e045758c1e522c7da89170bba25b440540538402014c57040d581aa2c8a0d7d25909ad014e0d783c700a506be0d780530402212433288450c160f0454283f5136a1c0c3ff81f50ba207f40c081bf0b5a18ac1c786bf0aea18540d089db297a48a48e046bf871e07d42e881fd0302501c0d5951100961afcbbc4703878a2d9a35fc17302f60d442a882d12d2e1b8465c8b668ccb18cc010460b84862a120d7c1af04022b820d7c1af00a618cc0108591a8ea45ba223c845179d06be1008ae1040218cc0108845179e014c1008849035e071c1228bcd167606ee51781b30406071c67d8955032a477444e8447238d06be10081bb035e2cea0ddc201145d06be1008849179a18cc01088450ffe014c1008849035e09141e086330042080ca0f8bad03761b8c9b392bf13ba16445d288a70446512c082919d177106be1e08613150a2c3459d8a2f2e5206bc5d640d594d6035459245f798ca329a2bbd7df1eea0ecc78f44af9a7e3d8414f8f1c886b02dc99344199a86375c0978e6a81a30cec16a405384022b841008633004221145e78849040218cc010884500a603441fa87ff150a07742e48615043a190c1208b3b0d7e080cbce85c712aa0fdc5d288991146) (ReplayFast.packedGroup 6 0xace80290b92a45098e7e28fe72ba5091670b83071fb1090e59c801b155908fe0158472844f238423a91d7250e17642eb8828843f1aec536421d94c6298496a8a64843309347b44215950a267c5dc4207803608060158b1683b73b7c85e856f21a9074612e825b0ead06ee0158bc6836b149c2908b9a83631d7441840ff8a262c1206ac5cb086502be0058fac810f0474a5d40799c8242dc1829124805703540d880870c3200acbe580af00f24ae4103840881ab021c0d880af040200ac06a80ff22de0f640ed40ff8dc6265410c40d5810e18640d880af00f200ac4e383f3036a45bc1ec8a9f01fe09146eb4087836202bc1008079005606ec00d80d52f96074432686150a061b8c5e68bad028e2e940ce808681ab265400d916f07b20354371921d0aa210241018147196a2a1206ac01b0ada0354413420780362eb41038214837706c400d8a2f043a06ec0a3807903621844958421d84022c3210cc01b16762a148b78e36842b006c3878a2e837706c400d8079175906ce1ec916f256d06c6570802b037606c430c97cd015e2654be583d9156201e41e18af903b62c3c53581b315d9076e1f989c70c3202bc3ff8079005618ac2b2921d043e1724af795a10a7e05c4b7b8e1a837706c40dd89c6836300ac03c80af036208045708b231bea2c720d8d475036a45bc5358b230c2a06dc93581b0837727e401582f307ea01e40578619036a173c28181db042a081c5828ae107f206ea10ac619036a2ac207ece2701fa435a104c5b30b4a472a103c40529f50806b3e80ae83bb12947d641db80f22be20e8c5510c99073613987e1077d072e67b8d09094a310a0ddc107274a221c06d975e8367171c0d9405980b2348207ec4a5218102be3198021015d03562b6801b196502be0158079015e27e459280fd01a906ce304819908464b347b740fd8c325f2c53597cd01fa487410f85550a7e09045418ab115c20f3c1fe8b4481fb2bb45358af9161e069c0cc84231e0a50bc21c87f91045035657c8b230c1e2c944c6898915c203f453580d50f9a087c1208ab081fb1f447a98a7b161903a675698931f6102be3198d4501d21744015812d00f218ac00d8b2515f202bc30c8b81237e2ac40d98b0f01fa2c342738b050ff20fcc29b859920762b4440e98810fd903f601580e900362c9405781b3161e2e0455883fd00f22be499b968901f906ce015801b17022ac41fe85d1237e04b403c8af903662c341ba84e708262c1447183f30a6e233c3648ad115da4c14a4598810e160ecc18441b3956204b499b899701fb2bb4582844501f902be01580e900f2006c57c8b25028e02bc90e821f0a0608fc55883fd03662c341ba8d23189906ce2a7853d15da2c14222943d27c2242c2cd897b276102be0a3807900362be40d98ab107fa349c0578991161902be00d802b161e01e457c8387015e2c1429e875f28c6518494993ab15d906ce015814700f2006c57c898503662c341ee8424836700ac11f9803161e01e457c854f15da24fca5640e99ada006c59297770366006c535876b025a01e4015814707e603a407f8963048a62046f141b38366006c5868b05003629ac015853d243a06c406a807900362be499b892315d906ce00d812d00f200ac0d9876b037620141f9896301fe29acc4080e9048a378a0ddc1b3003601e457c8b2507ba051a0d9c01b025a01e40d98511037620141f9896306d229ac57c988100ee0f3c49184ad14462c3c4c1888a8377006c5929777028d06ce03c802b1526026c2a781970a160f648b79118832f006c57c409b80362bb203cc1b3003600ac04d86172f9628bc01581b30036026c2e8951f177200ac8c8809b0c2e32b42e892dd036606ec3ff8c21003619142818ba51676080c2ea8197037250ec5b988990fc21fa41f985db179e16fc309807904320634a7841bb8cca06ce57086170056026cbe589f90056026c2e8951f160a00ac0dd81b30c2e026c2e886450a064b74586819711c2111a0ddc1b30c2e00ac04d85d10c8a140ca8f92dd2f9646440dd8ad515b229fc5728149088a13a448788af07fe089a0ddc1b30c2e00ac04d85d10c8a140ca8f92dd2f9606ec40283f312c6072c60b89f313fa3e647c441cb86d2072c0e6882d1611073608383f9252e5c020e5c36916422c0c1fe93a5252906ee015809b0c2e5f2c0dd89fd2eee27ea0ddc1b30c2e00ac04d85d10c8a140ca8f92dd03760dd40e58b0726122c220e5c1bb2efe111a0ddcb21160602bc58f41b38056026c30b8cad1561065e9d29491300d026e04d8a5314d5026e015809b139216eca5982410a9648740d881b3003618340cb8b3b22de4a720d9c9c90b4a52cc1208ae11562346447c8b248363127458741479646006c5e74121960e006c5dd40f9816e6092058ce43225604fc85d40af8fe2041c456409b8c2e00ac058809b0a62547c325920b0b46569204dc09b00362a1404d801b005602bc122821f197646440d840af8136006c542809b003628bc04d801b002a02c401589b10cca1fd407c916f015d03e64bf8cba815f06dc00d836f17621f2406b8c0b16e5026e5708a6b0056026c05780b1232227e401585cf0a0609145768b0d160a2ac403b837509ce1ea42cb8b24813729ac01580f9002a02c44c5897f015e026c05840f994d627e405880af100a0fcc4b181a706d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c2314c2d72ee20b42312c2492925188e4c7801b13690e161c2860c8c33259477683ab2a51185e7ed8fe907563aca18dc31b271918561fc8974839b1d745238405039a0d72113c2272645184e40b8611af7e3cc2306cad100362dca305c3c728dd0f469ed8d6480ef01dcaa8852707a1182617784a68c0f23844748905254656122e7c3610b9e1742301c84f1fb1180658a870b0bc117fe1488bfc8bf7006c4c545e19752006c57b45df80362bca2edc25b290d124607684912929175e59485d580362a8a282c5052186432c3b790cc8a0b14143bc877321a5141628290c48ba344f43bb877d2299173e3ba877f228517260b8864327fd171e1ca82d08b8b0f3456145c1988a329204ac0951d3916fe1d48f20883b05b40a9841d29b116ee4cc8db68b470ebc7d8459d80e60d6a2cdc2ff20d90d8e9cb836329e64aa22cbc68f23a9164e7988fad060e378a2c8c5c50b8629822bac54d10c9159e0108b168ac7414485a828105160a348058d93259644722b0c61b10d9156e2e2862880e70474039447388e628d451c8a8f14a115560c597c88aa327c400a8a408a9714bc3f74473948611cc5f0851d17d50166b468059026a04ec6da44e7a0a635a414d8fc2895f412c88882931b1912a6b988c088917343467b856f18b5023e047973889130a0c6af442da046447c14d8da8816314840584423802a0082200c85d12210ff67618ee305323c3a0d6c4af035a34e41528f2887a742ec6cc813b1c850ed66d88d9d0ade34da1b2d30127c5085632d839e841b2dbc00a8ac283a32c7428f8af8835b12bc14c82971a91050e289852b13e5036640387c9031a2d742c440d79e3e0e8c79040ab803202aa058c52b169102561d78e92802b139c4cf8607002a122c28a863b124e2414319812d02265e8408280d70162188c3ff801b03a2083c27385cd0aca18c45e783fd175a186c0d685fd30ca2e9200ac01509ce035c06c801b012a601451740959372025206bc0b101ae4d3408940d780362f0c91f8bce8163139c21681130c666014bd081050036181c05883f316e6035c5e6852b171502c608984e70cd6044c319885327ca1fa4a638143085a139cc0297a1080e083c06c822100360d34834839f2486007400894f129d20d0c07d80b1080223748f8820d0a4214ac5d5420da11e432449b8e4e8287006c5e6801b022618cc27398052f420414216852b0dc616f43038637126622442b38b7307e61b8c216852b0036603c0ce91aa8227006c5e880d989ce06f43188607041e152c2e98113085a08343fc855b0c3a58f4b5c848702865b8c29080d9125223fc25484210b0a067c97e41438a96044c0a1842d041a156c00d84e7041e04b410a89a50c6218743fc85d30b3258f430383f3309a4d3c5b995ef020a292437e8ba701ae4aac28a86011fa6612210ac3f327b10836216811309ce152c2e98825003608344db821507fa269210ac65f2551050e08984e70a96174c1078631028608543fc963d090e0d9430e86072dc6148406c892911fe12a4210954b0b090d96273854b0226085430e96b90ab61fe40a1812d037a18cc00d899f25fa067c92494e9175615241e9421582862094273801b041a26ac295899f0769050e08984e70a96209400d8215041a1874b5c855b0286067c9a98a2e8287085441e411389ce267c089842d09ce152c2e98607003615445d987270a2a1224b7180d907e66134493892912662dcc082890511fe2244b378ec102862f041b2807108462d822a8c42d22e224a444d85510225108e36b84228aa3006c1f98b73033a239a2a5c4e7133e152a2a7c19d12b9152e216801b025a152c1da83f316e6181c31d80d709ce61340828927120a24a444d848b0a9e4be4ab1454f80362e92245c01b17710f4e27385cd076a1fe409688250c6218cc00d83f316e6275406b88511c9d0ed6303863b124e2094273801b041a09644d4984d080604144cd97ab07ea25dc4d5421592a62602106c01b17a210b4089814709ce61344cf8015149204142e681c70c0e006c10a851507a61d241da83fd24922eb2089c14700362f0c2de9468812b28cc10781bd047a08348d8811322e60252216c4e70036254c51743fd8c0e4cc21dac12d0c0e006c2a5863b124e24a4482889b24ee5db4ba687c90f961624956842122d62e9c4d189a71736558c24585df07f906b62e981ad0a8a186c21692a9076a1354b52937313a9152eba897588a9314ac5ee453f8a2a2eda29ed5211eed14de19d97048a63003400c81088a0b1db486344ed8ac23e7a273d16f2982294a266c6eb23b512b62b294828957046424ec40306b511d630f8a970b524c5220fc75d172d0ef617b8a54876b107c1da41ad835a0ef2231c4630a0911ce0968bd688c30a945bd445d8cea2dc20a2c8030289112e015970e888f0c14548427386c209ca222c5ef09d910e60a58b2c886716c43fd4425899e2d42211c50b2341042632081a2820f041c08444178cb21bfa20ac3612a4d022e045938e882704f4a2d43b58d460ed21dec6a30779103e2b5930a881300fcaf241ff900607fa000c0b500010b06160940887ff129447943fd8c265b02139c2731acd0f76094801527750f4622e892a877f1464512436f8712537a113c3fd044d0d0639780f50a9a3012061c1bd01864df2184cab500362cf2175c4cd03bd) (ReplayFast.packedGroup 6 0x188cbe448f38c464c3a368c6230da1239e31192e291cb188cb0748e38c4648a2087c623021d1b3e31186ce91bb188c98348cf8c464c02457c623236522b631189608ce3188c33840258c460092122d4392ea60bf4122442daa5227041d28eec853f4dec03941fd8b3e16b40fe429d885a22b414e829f1b2922b68bd900c913b188c0b080f314f122566069600835f188c0d748938346069c026924e911f16d42d3937085cf0b9c306488b878a535a435cb3300362a9a2a7ca5b0036277a1facba317422ed42878bc4800f153c00383f50652112c50b486588e65562405c6230b722fcc11791a8812b025440583ad10d5202e7c283b31e41035e405890901ad202e74d8e9d07423a4a2a7c00707ea0ca4225908487a7091c04a8cb3270a0ecc1d68f84812b025475542558056006c4238b6316c2153c5af4007800e0fd4194802b07a6095442787d92912387212ac7e9089609521e9c00707ea0ca401583d310a6202a423c02b003622545b1480ba7c61f641f08e1c87a700ac1fa8329109e0c9400383d30fb238740c281ab007e59c416c888506320cb417988472c6e126c41c83c310162d8c2118894908f0ca412ac7d904a9001e1fa83290896001cb1b964704a920e688f900d210639043848535816e278a256c88b19dd001e22583f50652001ca798255a4863872003c62307ea1cd422585fb26720fd4196832908961cd43918801095a198c30d83d306320c943b48255000e1f042c08603112213542fc8535161a586c42383a1220514d6b1f911f201a420c720912722320a6409f956e800f095433183f50e460cb4194844b0e6a200425687690c36126c1e98319064a0bcc2fd8e1d07c20fa40c288650a6a593c2b0889d034658fc88f910f007600fc0038ac08a6b188c400866325c6223c67742558cc60fd4391832d065200ac2258735100212b43b4861b07a60c6419284b50982095470e8561113a0614b2682472dcd095640086630aca1f0444885fd041e180c1fa82f300560f944328254895b188c30d85fb0056123425683e507d208441078365114248cc26a85350a5f09244518f8687a70fd4196868907a61a94377955d10721da424688930c36306c26a852f2cc9224e31183d30d4a1bbc41c87690056213c2fd86890ce255741fa8329064a1f6470e8185035600fc42e966505a20d448ce48398c460f4c35285fb0d121bbc338802b0fd2291a405c3c3078a2ada23bd74f2f2a28aa1e9c02b07a6415c23b8853107111de44983d30f8258dc40086630d120fd41948319064a0cb423b840307ea0c9419488932c6e0f4c015884f10161f0424d866305e617ec456918124761f64228803b1146028cb5893cd048d202e331827f246911de015884f0c060fd417983f10bda17e4108820f2466202c12a827f08ee59c2301cfeb216e0e848554255909e095480690831c82443c05b82dd1b36523a12ac84f114604b430183a121d6440c12a90769147092429e43d3912658dc24d866307ea0ca418c8325065a0bcc01588ad04fe228c42788a1110a0f840c2966508a25ccc9549625034e43940d580a5009a466c01d88af025a0f4c095840b08462b8201dd00d0076443a457c84f0c060ebc01d91388c07213c301901304aa40b2451c8010fd2228c95948ad8cc648d2451c3e11081225600d8727246e2ca2449d24307ea0ca4015889527ea224a450c84f1c392276436916e912b490c1fa8329080a225244cc897192e33a41d48ccc912f225caea8c9e912f0e841d78cd8912b00ac449c84f29e63872448ccef194a0e8466f488f911617f468683af1945222e65283af1a1d221e80f83af229522167f590b7075e436a12ac40b04a9168e7c385a31e6112a601584a891071f3cb3d486584fe5bbc5c3486190c238fc1d48e2890c30e841d78e2e909733149318c50909317f498a862f0ed1211e6518feb204617f43bf84b5203d211603a8cc905ee310a41ed02f05f63972418ce5320460bec849482d905a42041d09074905b0ebc1d4906e90531e848064827863e47aa273c31f05525722244c4e71a3a0a3c244480da85a1fec17c82ff2a550e6e1cd8f5a900f0eac7c24803900641ac37e856f2bbd200e17c82ff270d1fee7688e088feb34841828d808fdf1fbca1647cd8f9a1fd487183ab22451fd63e683b1074643f23f7c7ed074a435472b82f7212d1fb68538e2d05ee41ca3f0c34502e51f4678983a321fd1f367888eeb074a3bd23d4c3a71ee11e0e2bf86208f030ec4a944775875e0ecc77a47738ee63ac23a3c7471fad1dce75f82ff1b711d1e81382ff1bf11cb66468c9d05f23242333cc8f285630ca180c301060e43541d490a6882b105433383a90606386220ace57060638920e7d4e1082a58840e78e3f075237b2387cff3203a0e94801470b9a7a37fa382c70b0e0a1c3c285851517d51c3e5e9870b8f021c2c289851714811c2e3c08a3f0a562f92382cbff139614845f346ffa0620c146fe46fda0ca383237bd041217a372486546bba106449417f8e408ccb00fcb93465f85f64032326c72d0c19192e7ab8f3105f6378a324cf311eee0ea47d8464590323872321d32b2eb519061498d508bf717ec4d843838706183231fcd6313a518de3eb8e1c87e70fcc306422991c223a48eb92a3308208a2319c6f7082d18ae85b908305f24492298c623002e)) (q (ReplayFast.packedGroup 6 0x2b743028ae5002e2c3412b87e727be25f495186350ab6515c56a8a5f279a2b6a056cb252eee03e2038c21d2fea5ad2000c385023204b411090c91c9e05d40bb800100e208f44609347015a29dc82c40f9868250d40708a511632046457195f3043d03861a09435002e2c34089861f100a0d0409686310936049c00d80e10e6e03d44ee831d01f224e426d83bd090e0dc4072906d21ae430443e87bb04d903e6070834102260c744ee80f50e6e049c00d8017161a187c402812d093609fc1de84e301f2389c86b843501c903e613f801b025a03e472c80e5016e21d490082e32b3a1b948ac84750ed103e609687710dd61dec2c88e5b01f203922c8c12d023216447298e8d01ca482490a4591823218c454682af25961a941aa87e5045a46d2271c01720da42643be877b0ee2423c849909b0a8e165a1dec0f50c62126c26d85f10bf2121c1de906d21321dec3b890931432426a1dec01b025a039443a9201016e0ef4ad69134890f17e42f88e271cb21dec3b88e531432396a1dec5f90be204b431880e5006a21d443e87bb04da435c1de9159236a11d6358811920ba0b84748426d8cfe35e2070c1270036005c58681130c3e0d04096849b06d64e2444a87f904da0e248368e271992430417f8035016e57d486b80e1091e12d44cd89a313ae21e48648ee321b654045e54127824e2f1a136c699291a4c92093c01515c1044e30f811906220d0444a83890056254c1078403142616b4afa848717ee095c4ac85a729fe288479d8a5b0a064e24487888f002e2c343fc84750846044c2c881271dc629a45854127884609b449988eb0c7a138c0938a6089c7108c4938933120a23ac27187490ba1044e0898add15b22b540a4954f28ad18f60938a648ba3049c53745cf95e21d24573459186d60fca2bac5051602143c57545058a4a144c573449196361d245804341802e00ac428426d8b2218f2120d06b21aa0bfc7124205a0be1fb417f8e1883b7200c0ed411395b6044c5df40ed8a0a173c3bd85d0802f095c2a6811901da0e4c3978341146a03d452d824102ea08141368017058e25642ba87b7106e2132136c0ed1272271a102c3f301db1534444872b023203b452d825709222424136823d00560262076c72b0a9a0e544c0826909ad005e2a68257002e00740768205035e05d430d8a5284db153408c8a5b04ae2954119898104da2dfa52ac54d02ee03b452a421f843e2c9a52dc047008205d252ac43b2bb1294e051920294a3006c00a8bc884db1a54136872e949b38c46e583ab1cb9292e77190ab0756436a4bcc1772b7e05d2441c88322e10bce17989788d8f0bcc363497185e625c244ac2f3112918a617995328c1b0bcc31445db8bb618322bac5750c192926bc0860c81ef03dc306489f85e6227a175c2f305d50d061a0860c83a70bcc0e947e58fca18322c7c58f0c190ba6174860c94870bcc8c4478585e61e12520c2f31b4d2236179888c947f0bcc7ef4a3985e64f5a0a2c1450c1928d654d860c94674bfc30641f383e61832512d6970c19048e091860c9247248c3064a2385e65c8250bc2f327852856179965a93f70bccb2c410185e604024f8c2f32c6927be179980c93d30bccabf49e785e654c24f1c2f32ee11a66179869893bf0bcca36473b85e61cea4eed6c50c19276e17995e093af0bcc54c48a585e622924ead53d0c19274e179981a9223244430649cb85e65c224e4c2f324c9271e9f4860c937b0bcca9a49b985e647ba4dbc2f3247126d61798da481670bcc05949b185e63cca0efc2f303bd09d6179827493570bccc0549a985e651424d3d62b0c1913ae275860c934b0bcca4d49a385e658ca4cdc2f32cad12c617984b091cb2394306499785e658024cac2f32b61264e179950e93233c1c306498f85e654ba4c6c2f3284d262e179951293130bcca4e498785e62e524c2c2f32569260e1798d8493030bcc8f5497f85e64832391c7230c190ca6194860c86570cac306432186421832138c2f304e10c96192860c863b0c74306432d865a1832193c3270c190c5e18b860c863f0c7c30643238646183218cc3190c190c46188860c86170c2c30642ed85da1832186c30d0c1903be077860c84d70bcc135426d85e609b24bdc2f323d91c7e38f860c87270e4c3064391872218321c3c3870c191cbe397860c8e830bcc3a0432f865e183239ac7350c191cce399860c84cb099430647298e5218321c7c38f0c1903ae075860c81e303c430647378e6e1832044c0890c1903d607a860c92f34f5ca0990e50c3645924bbc14f29a525d605090ac92e71b8c587497182c2074a44ad1eb2a2654cc44a496d80163caa4b1c0f3021d20b64168fc71fae0e947e44961942a00544f440bd817a607220ac01b16c60ddc00a940a86030c0420a46fb99e65512311c6fb0ce1182631186088aab188c2aa44a78c46129a2edc6230bb503de31180f686cb188c1b240c38c46030a2c7c6230b1d121631184848113188c04442e98c460ba208bc623022d25663118bf092af188c526405f8c46017a38ec6230e39139631184e4927f188c524492f8c4661c2491c6232971247631192588117188c04548ed8c4623b248dc6232821245e31189d68837188c20d41098c460422488c62323b1243e31194d89213188c9ca46398c4618e247fc623267113ae31184ea91f3) (q (ReplayFast.packedGroup 6 0x2ab20ddc1b50036048401581bb077e147457543bf824206d401581bb003627d20ddc5210a321afa0dac121005606d40dd95cf0a420efa0ddc1b5005600ec09084710e521c7c32684750bf600ac0dd4475805611c42fd85210a0e28c4514934f140227b42068e32836b00ac01d812108e21cbc3268ba9144e06d428a8ba7269e10ea238c47508e211da23ac4751456148c60844758a42147c516447188e211d4b998549175511d6282853f145911c66088ba92e6614120ddcadd081a0082090c1bb01c2048401d8319064a00ac2558242837704840dd417780561034426412182422c3428f817682430c9418c803b07e612ac281832d0bf600ac38f8729087610342838121023a252c06c897924410486090847100362ef49b58b3488e32b640708aa888771cbc2fd871f0e52103443580e115151036467977882ef0fcc01d8503065a0c94015876b000e05dcba48491087604642c7802b0ed6124428981210a061c042fd8a1d081a05ec1238883279a1c9a206c1531f5e1ddc7b4417787e61dac003803b0a060cb419284750cc204740ba80d9056e56ba01dc3f3081a11c401d875f0a060c6419683250bf600ac58680070a56149427d811d02ee05d40f68247080612548c1841d07a913ee3af802b0d7e13ec3dc80e113da289c2718735091a19b227dd4730aa1121e243852b0a4e2d0a243ca030a4a282a206c471081a00ec28180210056178456e848d01c213ec121447180761d7c2068503005611c460885230a360fcc010849b0ebe1bbc0159839000e27d4575873925ca5a9a238c03b0ebe065e28f8b0c8077103401d8471090e1d14380802b161a065c2f0802116362b7458c8a710fe2259c94383fb1055065e2848507032e2eb2284c1210a12177c5d345098a0617ec2908bb90036038458489f315521fc421b93a914c9121e3268b0c88e311c423ac76b0a3e144c2ef848688e300ac2f080210a122c02051c0e115b900ee3978b0d0e5e1cdc281832d064a00ec1a980a302ea11d401584908147100c031403b881a00ac01d8505003615d4377872f0ed200ac282801b0e6e1cbc427832d064a50c495480a30952397486d813f13e9028e29589cc80c700ac28280e107f214ac2898a0680771cbc18c840d0dde0c9403187690d621abc352802b0e6e213c24d850306520cb408c84110a1e174c01d824702f500ee2e98451014611c41ef916f170e00ea287c475090510363ae844b081914360158b2b01c22d8a282c505176a145c51545058a56144c51443f987f2145c1de44e3a46e1c9a248c3f5003615d2243d6230a262e9a206c75d0ece1bbc281802b08b61cd4399840d08c61c1423ac0a301420f7c003445b8bf623fa21dc17501425a9a208c02b07ea03842088c11168614345a74411805610441fc850f168110462928513167d103639a87330e72118a1fcc02b169a03845da437180562d1c0708ba884db0c8c1b8816104da002c199833706c609a41c6800b07ce0d721b8c3230327002c05f833706c609a41cb876b066a0cc44449879182625c41f683ef07ce187c0248371079617f452183f904c2064c1d38e951d52397c5f18ea287f33cb47928e611a7214b4793419384c2002c1988335072e1dac7348f731e6e1b9c0c98f6d0d8e5efa1e5cc5f188e0e9c636426d86c609a413643bd805628240708a2a86e3318462483a718dd0d76015835d107e506c1ec435d80560d721b1c389064600ac44487f900160c4c19b80bf07c60f9c136897107b2506c420838b06bb21443084341955e038456f42c79f823abc1d58fb684db0c8c00583e701ad08a61148fd1060e383a114c2fd05fe37ca113d07d22360bfc71c421f87120f5a10ec3d71c3907463ae838706b5073600d85c4836f1e6450e4149805627d208dc829256d03fe8b8928b08b503e690d86930e8103861e180f901fe03e40704113833e009207cc01b00562c5c07c83f3078606e41fc801b028e1814208977b251e185447482290b862c3c3e492a3020a2bb431d92a903a22be498d966c81f30f0c10380f901ff006c1138b2481f303e41e181b907f200ac07f838d232a104447091d711b65c0408281cc81ff03fc1e181b907f25a7207fc11300362c7410383c300365afc47492a301fe18ea089c0f9040e0f0c29d947f013503e610383f901f2103454488e111d217648eb92a32e02041408992eb2f06251c00d8b0d15da57ec5824113803627e207cc20706d203e4bb189e481f303e41b482070786006c11389fc81f30dac1b48c1706d203e48ca8a5881f3081c1e181b907f217ec01588050c0a291cbbd86152cc61fa42e191cd148a0d8c51e40e18fc6006c0158b1a81b30d641f1835c815b49dc28f870701b101c61238f26802f083c4ac4001884603e400b8b0d068250d405687450236052424886050002151c2e78635124e4a1c56792851611000607c8017161a0d04a1a80ad0e8a046c248860502320524070849b00e214142e78e8b1112170c31a80f5070a24ac0ba90c92c3623ec1b882c700022aea038c0f9002e2c341a09435015a1d1408d84910c0a04640a480e10936114408980710a261d244448a6f01ea0e140db83cb22ce05d2038c0711611044e08c8257047a24549e69353087660f40d540ad802e2c341a09435015a2b7408985250a262b5496a8ad8822703e41a09435015a) (ReplayFast.packedGroup 6 0xc641928ecd126e23248f389910f323c321a9d0a3074e3b6a0e1c12d0276092c0f6800880d30c9438480691321014600e803b06520144194803b029200743b5805f06320cb4192802b06a6070c123824903c604b4a70882d0e1e21849fb893686a70ca401d814900be0c9401583531fc6406438782a51ab2079c038435386520c9401d8d61003a0d4c32683dd04fe00acad7884d07ae51221eec01d06a61934192802b0eb221343da43538e521c7c2fd92b3119e4cca14fc0b70e9901463cc94a6803b0ca401d801d07e60144b23844b294d087650e94a680a30fcc003805107ba087418c8325053e0d6415c83d4853f0fccb23844b00a2007402f832900560d4c324405187e6007402f83290056014422582492c8e1922028c3f3000e0f741f9964b07ba1a241f986610e96087400e831906520cb419285fb08d610bc028829f06b20ae4ac4429f82b60a7a028c1a100a110be22596372ede0ba40f196372ede19221eec3f3003a0ca401583dd10a6591c00382e907f3078c32443dd843a017c192844b0056091cb208b0c86a7056c1254237943a590210ec3f3003a0c6419483250056557434883dd06a20d4c5ad8157046e00ac429821c87bb0fccaae8691003a017c194832d064a00ac1df87670aae15742258e1d05d20f5c1ec80a503c605ca1dfc3290056287445082e92b6e1922174c63f1ffa0fe488242dd8d4a1aac1ab422f845e40441d58fee845f0ecc1d390e883773b9c75c83a91df5048615285e2803b017c01d8319065a0c9401583f307d20f841f59637000e06ec124824703da07c40f19769073e0074429964707ae08dc15c822f161a0d6c0ad8120845f1984377955d06a21a4c4bc8589088a188411785fc846f0d5c627955c83770fcc003963700760cb4192802b24860e7c0c381bb10a621a41eb84ed013e341a117c62f2ca906ee1ec80068163287404ece211e61017e01583f30162017c04e963708064aec0dd409d845e1e6c3c4805f01620fcc2fd802b080657f495d92bd308624340f98a21090a047ca72855910b25934217809c845f02c401d8f9f0f0e1e643b5805f016200ec194832d0bf600ac95d84032bfa07cc510848510b2365c7cb8f9b1bb63c9c13f88b905b9017e05892bb00bd0526117901d1fe60eac75e405f80be0524094811f29ca02c4318803b06320ca419285fb0806083c83483f1143a17ac37888010e521e7c47391610c4e09e41ea422f877e43cc1d38f0a83873c9c7b683a91f3906d61d4911680bf052405883f3007617ec01581b50e52017c95d916f2ce906d60948119005653520a4c0b12bf903568b796e681630fcc05880d508ea001a06ac0b101aa0fcc01d8319065200ac08c8129046208ac2ae8007049a41a40f18a1d024b407c78683a721e902c60da8231036a08ac11781290232049406a863100760c6419483250bf600ac12683f10bd617cc40080b1029215640f29560836b04941f9803b06320c94201843b279d0496201872901aa0c6419286310bf600ac10783f10be62004457966122c21ad425586b3181d03561f9803b06320c94015840301aa58dc921839f003a28844cf83dd0c420ba40da8b0c81ab0c9418c83f3089e0fac10784032ed218c42fd802b08e211dc2fe862101aa070c0de984d03e2049411b4477880611c438f8499018e11d6c2683d888e31d7ca01444faed20fcc318803b06320c942fd802b0806083c1f580070e3e10ec04c93cf133e049408f84990bfa18842e680d5046f08dc0a4443b800e06f4117916f06b61e1c3c49118883b407c8a583b31e190fe61d98eee87bb083c318856b273e486c1f594a8877f0ea41d98ee885d31734008843d2c8e162211bc6631002113c6d183f0838700ac201820f1426070c5108319065a0c942fd85e90bd60fc46cb82dd06b60d5411b8023019a1e24adc841d02e90b7601584031442083c509803b06320ca419685fb023204a411783dd0ab2009c7ce8f4d1bb63c9c34280b705ba0ebc4648f7d23ce0f5413f8d56837728841cf41b58056001c201984f257661344cf855d1722049439c86ef06ae4fd4ada8a1d0243586c8a440d58b96159410784030c620c6419285fb024261340de893f016217ac1f88149073a03520a4c72909c2244206ac5fb122e365c06a41218e521c7c2e58565041e100c3188319065a0c942fd802b142628842da85b7038604840a485eb07e2365c0da80d5101612120dac5cb034619942be803f0f3612020a4c5cb041e18c42fd93512862239a090d34f0806126400780c705d23cf401140b1a69e1ca438f820f080618c418c83250bf661340de85d3023e1264473866322c248bc031c5f32ed20fc201dc02b0376018c2f080b100c606d407081210076140c015872f182214a428b814907f25ccc5a04149803600ac5c28b008163018c0da801b02420522031c1bb036a038409080b108760efc0318a050e5e282a21dc01b0a56145421d872f160510ee28a85de877f06ec090802b0aa202c40da801b0242050c090872f036a006c4fb40b180760c6419280b102521272058c1bb036a0384090803b077e121cb9980b114090efe0dd803b0c9a10ea0ddc1b501c2048401d850303760efc2908471232e1ee2238c3bf0a0e14840da801b024227ca1dfc1b5003604840a481bb036a038400d802b0a46142c6088b01269e)))) (q (q (ReplayFast.packedGroup 6 0x1c47d38f691e623e5414c8efe83cb029c0048069003a1c8c39a872f064a17ec10e81e503c62c342068236843b087411c4279994a3bfc67c423987ae01a210ec0a7007601a400e80090e461cd439b872f06520c942fd802b05a60d3c3588351124615a40f281eb03c607644298239083e51f431684f10b721f0c3de83be83cb0f6403441ad816e231443c887523ce48046ab865105c502c62118846814f002439787370e6a1c8c00e80690896116c01d8319064a02c40d680a707c207161eb82b906ad06b622593fd20ae50c41ec81e303b2321c23340a780d2029c1ec417799be32941d48d0e81631a945fd8768814f01a419480090e5e112c1fc801c8077002439187350e6e1cbc01d831906520cb419285fb0056029c058801d00121cd439b872f093600ec19485fb089623fc10e901f0fae1f6442e923b0ada09fcba140b180121c8c39a87370e5e126c01d831906520cb419285fb07d20f841f580b108960b744918b0d0ad233fc80f8e4f211e43242658033016e24dc89788c91196479c8fb824f06e6038a058c5fb0056029e05388cf148d029e50e901f1c9e423c86491410e12366c49b406980121cdc397800680bf09cc5c1401d80121cbc225801c805b1314960401d80121c8c39b872f0652007426284b5005a017c03486630ad21f141f4884880d3002400e84c509821cdc39a832506520c64397802d00be485c84284b50bf6248c1f092910d621a943b286af06aa0e7c1ec83e907d6061ca2f802b00d207b40584069890207dc0ad855e80bf1314260805e805b002400e84c509821cdc194802d00bf33c417487d90b0a17341ec402d8012007425a84c506320ca4192802d0cc615a43e287c1210a0f841ab835b2dda0f6415b9245005618c45b680a8805b002439a873706320ca419285fb12461f5c84283e1014e0d5a00ec0090e6a1cdc01d8329203e3c341d983a72296485c87a400980760ca42fd801d0e52002401687872cc21e243e0841d003a00b43c4878700d2017c01d8f9f00e300acadb402d80120f8403483d704fe00240bb87c30f8a0074326876b00be0c64194832d064a00ac1ab835b10820ae415b884d0f6a00b40d6815b00e106b6124807082ef01a4004801d0e520c6419285fb12220f848b080a784f20f5a034c01d0012029c00e80690f0e17ec394871f0c9a05da06ac0d51d7a40741d8900281ab035478583af1de503561d683b3222d01a6194800900d242140c295490b4501a6004801d00760ca4034879b0f32029c4439118814f1ca4326921680d30074326802b00d2213400e87870e521c7c2fd840c80d3002400e87290c9a485c194832505b259c41948325110a0c641968839039a2d9a028c9d91dc5002606a80a700d20074004805f0f3e1e6c3c4876b06320ca4196832500560924096855300a1031e06394e481ab01a400e80090f3e0ca4308405180a2009c21e8dc280a300b406a81ad06f6235446891e7240201441d38d570cf63c3a028c0511fb106b61fe83a720460a946af40d59c6241dc6c5910321f20a94ab740a98b4216c40fb40a780d20074004879f00be0ca40158cf10c2207b40b6824a80d30074004879f06520c9403480a70152079c30140a9803a1e7c02f832500564d6a053c79f0f360c64194832d064a00b68688feb1c4e41b46c08535005901a600e80090f3e1e6c3c487290c9a017c18c8329064a00ac034824901aa56cc0d68359014e0adc18c8329065a00ac0e240a7807e029c13e81e7015106b600e80090f120c64192802b00be01a412480d52b661e7c3cd8329065a06b40f381c5914620e20e1c8af07e106b601f8cb70a724faa06ac7890f3e1e6c3b5831906520cb419281ad00e3353c7d78f572686378a034c01d0e5200242a992db0a8204b4034879f0f361e243b5805f06320ca41968325005601c40e1824702b603520e1c1ad06f6235446891e72402093c7a589371bb103562fd87290c9a0c64194832d064a0d640b981e303ca075405489110ad2387444887bd127902a6331863680e300742a985fb0f121ca438f840d0f3e017c18c8325007e56cc0ab816d2f6e0d640e28071013e07a4643961080e319340159545056e0352034c01d0f3e017c194802b00d201c40b6879f06523cc2038c2491e6101a63cd87890e521dac18c8329065a0c9401580710aa64b6c0344071849234e47968f1b1b9a06b49a140698f3e1e6c3c4876b06320ca4196812d0aa63f64028920111a20df40708743202e408c22b8d5e80a324dc16f86ed1bed002600e876b00be00ec18c8329065a0c94015805100d21be405480710386091c12481e1025a002414b8df11f9e400c49b82a127ed0a5e14b837b11aa23448f39201049e421c49b8e44838701440348325065200ec02f80a90c4e01c637c801d0c9a017c01d831906520cb401595b70386079c03881a71e9a376c7c6856d126e00cc34388c923ce47cc384824f08523e5c13f84512f35070e00e876b00be00ec194832d064a00240bd8d1b1e4e3e34a6e82970d0e1ee40708102815300ac7f190a3074242bcadb8f5e80d300ec194832500d20d4c7f14069865200ecab0801d0ed6017c18c832d005601a46f88fcf1d7a02dc49b8031119648048fb88d11e4e070c06f801b06f901a601d8319065a02a41ee83a720e224dc46491e700d21e6487a43dd8076) (ReplayFast.packedGroup 6 0x247fb80f5019e0cbc33e810302660d0c738413382fa0cf47db41038066010c7fa83c101ea20b405b8009019e0cbc7fb802b0ef21c3c7fe8103093612943cb8ff11ce256b4464886f0266172478f413388a211b46a982a72f69040e0158033001203d41e0882d00863fd47fb87790e1e04cc05b80cf065e3ad499381028267033c1978ff7005200d46a98ff113aa0cf42368fb70abe0a4435084f313c239c2081c0b70505010e00480cf01ea0cbc1e0882d00663fdc7fd802b1d6a04fc081876b00860a6c7fc813d02650a6e05b86eb0cfa56747fe88cd0f761c5c40288be826702dc0998ff1006a0a0e071812d068639c4097831a84670dcc78f41338d1a11ac43b838f059a157c6a984f3005239c409780e28087040c3b583c1006600247fb813f01ea20b405b80cf065e3ad43878133027a038c01480351aa63fc4166868d008504f61e0803300123fdc07a8435105904ce096813d0266354c78f8e71059a0174a9f4103878200cc0048ff701ea20b405b86eb02060b8a09fceb50936129414141039ff619f475a88c9119a47cc3dd871310f60a6a07ac03300123fdc7fd802b07823ad418694e1020603d47fc82331fea04fc16d87bb11b20df4096813b06373c7c1b98d5285b71b9c7fd867d1d6a1c4c223829b89360a0e2518ff113d61c3a09fc3c1061a538400d80e1079e3c7c7fe8a930f4a1c3c09f8ab114d608f44fc423391be249446c894f08160f8c7f7416f894604fc0b783810036039443c887d12861eeca3b416f91aa234c4a1893528ed03d601980f482070f0418694e1006600247fb87711ff203d61a583471fde0ee47db403387820ebc1d081d10012508434080f5033600cc081816f20ea0c34a7082950ee255cc88088b711660d348fb88d31d0648f400d922282df0f040cd800928420e841d7802b1d6a0b6c19782331b120a6c741831b02de43cc404876f0506440419e904886370dcc7ba429b87420ebc481828306764122119c00905365082081c3c101ea066c0e8800928420e841d78eb5020642a4186823310590a6e14d890284670024a1083c51205040e0198681052a55cc45b91f704660ff4081831b003648f474143fd805604ec7ba83731b110c6e34082952ae622dc8fb80330056040c00d840b01ca3dd487484a316ea43ca119c681052a55cc45b91f7006604b4081801b01ca48f47ba84a31d06056c87940f583a20024a1083a1075e00ac1e08eb506460c5cb0294e1105a0a5407a83fd08b608cc096831b1d0605347ba431ba7ee491a119cd3b22be60a418d8e83196e06f4a0b823303c2362222dc3c11d6a0c8ca709605062e00ac2fd876b0efa1dc4450910521e644043ff8757106e0c6c1f880eb02ce060c08443fd875e0e840e8800928420f0419194e1062e20b414a80f507fa1bacb028681112e2014388877d220a43cc407881b22ca03ec0b38f7487fb1a044a4894d2402479c90a95751d06540c6c440f583a200ac1d783a1078203d418d849b0012508418b882d0dd60c8ca7082950d020fcc3ab88a10ed6000e38984cd129a000c8f38dbe863709247ba41d187420ebc1e0889703a258141fe94e106060bd487e907506360fb41f784d087fb0ebc1d083c11d6a0744b0289b51d06225c44487f90436508417e822520ea206c05f83ed0e7e0cdc0ef89710bfa12dc88090ef1b1214b4879422590464c94111c61d1429086e1e0819683a30e841d783c103360c1c0cb90fc837306e41d783a119b506e665083a51929066e43083fc832f19144448008831f33ac1d48c98820f1a2caf140ad900a00ac0c78ae1002a02b40838b3b1772041410181b9258e2f44b51892723ae08941fb876705ce07449fa418f831e249c8eb85c3174a20140158ae1002a02b40838b3b1772041410192c727062f441fb931b0ece4fd20c7c6050c76140c2e18ba50b7a2f0c0048ae1002a02b40838b3b1772041410192c70a9646dc5e88bad0eb6065a083c0ad002a2cec1018cbd03724b1c1118bd117722f0c45391d71136249c9b4818d2d46170c5d29249175a52c429d8a2e815b02b400a8b3b040632f4402802b03724b1c1118bd11786229c45591d7148e226c48589270fd24da44aa818d150a53c45d695070b1a4e9a056c015167620141738105040632f4302802b258e2f444d789b31786101452381d10b4a2c34289863b1252226c9b4821b031e066c0568106889f4f1c884444582d6057c1974341953a06541a0443d8a7a3e1a21dc43b0eee1df48ac443ba28e1dc48a4442f80562c64bbb8b1a8853173443692db2555107e0f6809c87fb37ac1d28df887bb3fe41d2902a877f356c1518d5486e70784126435387ae0f640f382d2865b22c4ab9432983ce078c0bd43258af61f6218cc4530cf22d6216fcbe9149e14842858bf4835b06b44ff42dd8a32141c59f422f8c2e08bc76a83a91dc108be1d38c92837708bc0dd4297903a206417442559fb23b4c1d9909c846b4dfc1f483e1046908e67f58ee30766436a11bc25503c908762bb89131d55079655180e1156d06060c096b6835b0384507418199460ea468640e79f0a16fc7b540a78822189a034c033035900ee01a91630ade23dc43e80e7003600763938bbe801301a400e81e503ce00fc053800900761304397849b06320ca4192802b034e068c97d856d030206142ca8099143a)) (q (ReplayFast.packedGroup 6 0x11d48b7819688eb3ea4225884488e3065c62b83b11a09119e3808305032e31441d88cc688b730bc62083ab186d111e62b8d050756335221accf518aa0eac66844258f1e1b2c03d44158b52167cbfd848113560c72209cc3118fa31d42528414865716a42cf832b0f221202195c3150b52167c965847b02c661e419343158b52167c19585470a86104c18a862913521a3c24080a5049a0c4a18ac4130656150c2a282570be215a42d485e70b3e136c4d1898b008212044d586cf0e420c544298844882b15946188c751902311c05b803a882717c42f383270012136a195c5f10b52179c2cf84d309aa11f423d899506550ff6540801b14cd0f2e2b2974a877f013c02383bf1862307463a83cb057a0aac1628c6918c631e41fdc13b05690f462038000879745bc63843bf8106581a189c3bf291a0c4a1dfcc5f282622241e58c4707ce0ecc0058c81103a31f2189c313001631f20cdc19b10c237b21decca3194a17f210acfed192a001a0a1c2150286145c58043b98016590a10ac14313e901be2d685a90ad601ba04bc97b04d6004410a408b812e022c087412182420efa034c2fb00d10e0617d8bda86ff096c304412186c204821b7c11506dd09664db800880cf0964033410384b6040a0a2c71f02890df6703832e86e7275c004425d84ba1f04338434b85f22eba146c28d16f104262fd81088027003c009801107a1026e04d8ba486372bfc2888ae880df01bc012430da2ca277a184c9390c52262c26b413982723d7c73681351a8d0bae53e89f885cb244433886d30f61005600a8ab685b71bb417240678176019c01242a7a1ee361c87690a721f61184740420399aa0e8c62b4079911201e401587c9078645bc5e3812715c22cec51f8203308a2f0a14dc015178d0a3e71883a31b9501e603c8888850709444618925118221c435080570cf2115c6e486c309ea0202111cd7d217a410486586f701b60ad203cc817136e1a644d28041137a01e415582c50506435c1478699134a01044de89b700f20aac162881705064e24868822321810a4676c8ec510aa3b72147c699134a01044de89b700f20aac16288171b020a0e14187f51b590a0e9c482831cb204ec82e9151056a44d2141c3051ca63924182823390aa3812111c8552089086e70b82f91cb1071e4ce8b0c80f301e440b888880f31a644db8078832f30e46618ce482fb167c614417586d60db4021415da2421184742413f85f21bfc37e8e0f10aa345209ec2492b2504de18483fb167504ce239895e82071a9431140f98586626207ac84d1d8502d611189e8810b0bccc3c4043945600544f64007a2de0f0401980071d6a078478f402d80560dca003c085000e0f04019802d0e1e010c75a88890ff202d410d82f31fee546c0cd833506620cdc7388fb70e9e3fe205ac3c130f262040cd4085800e00cc02180850436546c0b28f1e810b001c1e08033005a1c3c6a9838d07120cdc0cb808515823fe43b78ff6800f0f04019802d0e1e354c0218ffb1d6a225ca7082a10282001c05a960501f23fdc776877d0e7e22243fc83e307da0bac7f78ff1081603d438640f983120a8424d84cf1fe21a0c0178455084e23dc43994c51ce2229478f40b587821c3c6a994e102820a843858175068a0d347db8ff900ae563c1f1877709ba3fbc468840b06fd001e00383c1006600b43878d5329c2050415080431d6a225c05a819b0e1654641f6810302663fc4a4c857d0c8a03e2099c4a108260b6450841038e56222207ac8f511ad001e1e080431d6a001c05aca3930f2439465b80bf255215842128eec800f0f0402180332a3219140034085851e0cc47db402d8782225c75a804301ea066c081988102060f0444b8eb5008603d40428033016a1c2ca8c83ed07de00b205ac3c1027a222424d8d531ce20f040cd812f016a00ac30f8197072e546c1f783e307da0cc419b827f1f7a008c7db8ff930561ee41de84e3026d040e1e088971d6a010c07a80330206546402183c10c8a2222081c1711e3d03d62fd80f502d2059c29881030e7e0624776410382d2131c25b84c9123a3bb40c183ef0bf903d651c987921ca32dc2618560810b00cc0218085068a3edc1f183b91fdd02161e0808502ba03d4b02898c81eb0f040cb951a810b0f043858eed2c0a132450b404380663fec01583c11d6a00247fb867d0086066c191831729c220b407a876b0efa1dc43bd870f1ff23fd40428ff10206354c017813311aa23448f99201242a39c40a8953b09e6126c60141338ef63fd40428ff11aa600bc15087711ff20f0478f8167049a071c09983511ce2485409a95c282670b446d78415156d040e4ea823281eb0f04021819b062e20b419194e11d6a00cc7fd80091fee19f401580f5079a0a846a9810306fa04b411941038dd623444699201126a48543898b8d1ce103d61e08317105a0c8ca708ffb00123fdc33e8eb501ea1eec46c885a81eb00247fb80f5025a0decbf388d081eb00247fb86eb00561c4c24d8d3b1ce2505c18d404380663fec0048ff70782033c07a882d065e010c7fa81031ff21db434f8133078a00247fb86eb04a619f43608941126a461c3e5891f152626b2099c0091fee3fec1e081330e1e04f63d58e1c826702dc33e84a308f251e44a441038012033c07a832f0782040c3ca8e1c820700cc7fd80431fea) (q (ReplayFast.packedGroup 6 0x350a08dd19522d1036e06792b72012400c80383310e9e3ee203fc0db00fe06540be838704c200ac1c681cb02361e543d58249292637347958f2d1e4e0cd41988e610e9e3c6208dc387071a05f40ca807f04c2046a0e5c2610f42046e798802b0491036e03f8195070e05f4130838d0056222412498790ff2318439582f304da3caa03fc195040e05f41e6838704c2006c2fd802b071a083c44487f90806008c19a833b068604a408f83f100fe26c4c3c89db0ae61cac08d81cb01b6002c12681f10d4607f43d580ff0ea6359418d8a4e83fb09843d681692e56307c1498c8883971cac3d393252ce61f0434586a30fb5046e1308d7b0f4e403203fc387071a00ac2018023066a06540be83cd04c2046c1c3838d005605f413083cd032a100c0118335067604a403f8889041e047c1c581cb07aa1fe49be81ed01b61e84395871b104212641de41cbab7a072a03fc70100164adc12681ed00fe072e3d3824480ff1c0403f419781b601fe03f822905fe19047d9419587160e1c8b48191130226f44e5858b040e05f41c680ff149e2fa4c3183c88323187c44a87ab061105fe1c583d682fb006c015838b157e006c015838d070e0e2c0be810502fe04a44b08abb0a2a181c0e6961682ff0e2c07085d482fb006c1c6838b005605fc0f24169805661e44448249148657d206dcfbf20420a4c6ae407f9be637941498cb080ab4adc113942d00aa5fec689405581a6036ca1692b7005e115c0b4817d05fe1cf481988f7055221cc4e58ecb067639ec097805516a6065403f417d9c02382c15489bd139638fc6e0919f067623bc19e8db324020b6c71e416981a6215406dd42d256e036c17f81a520f1036ea1692b7034a38d2069d42d256e41fc71d82532ff60694689910b08ae19e406d912324d2262413f82a91dea413c02b8251117a034c47881911029036e0d2910b0cf21f2406d89cb012e1f3206dc45704fe0aa482780918d421b1422b8941128a23c4438865301b62fba046c6790cee19d4899404f902e164a00ec01d02fa013c15f81612fa63062027c17d008e013c046816500561ae4126408d82fa504c048838d011902460be80910aca007490185f10b52179c2cf816909a6191c0cb808d2a82118c63b4197a82605f20b4c04f03fa05f42b2856b02d25b94046c04f02fa0c7c0238091011a07f42b283fd061e0ee20bec091011a159400e920302fa15942f885e709b62fa40cb87ab0395065e53a8c3b187e127c61e4091811a159400e92030be216a42f38321032e1e2ca3287a309f2024426a838d0aca2fa452782df01b630f2048c1970f3a16ac3d085a90be21e8c3c584f928ca1a540468565003a480c12b85690bce413427383950d6e1c7404841a9871209320cbc08d02fb15944b9413599da316c1d88d0c811b159400e9203011a04d49fe817d011a04d49fe8565003a480c225848a82fb1e842454135a8e20236bb4808c81271a6418f408d809e02346728cd5063a080c1d289891a090236046809305520cc403a831d139649a417f845a812715942b597192ff617c42f38565003a480c04684db063a013c0be8565003a480c4d5809319c230e46128c5319c6129422b8199150d024e1e38135012630da09ac3a3076d024e2b2801d240633446118cd3094a115c543408da8260c7c0238565003a480c04689a515290236027802b04d25fec1b1817d2995013e02782bd04d1013e15e8565003a480c2fa85f10b5a179c02784db063a49a44e5806f00f60bfc03a83e707c60cd421a823b094a2fa4435837101c248dc56b407b8ad215ac1cf845a80df15a42b5839f088d013e4c58320803b01ec00e82bd00dd0076049808d009e1a6c03d8197100a1594a04849b0be215a42d485e70b3e4e2449c87dd0a020b0c09a8339090629242608543019a00743e78d05188230ac680813b0ef6305a00eca4f0dba0dd400e40cd8ad215ac6288cc707560e7c6604093811a013cbdb407b811a024c49c406f811a2604027856528121a6c12b85f50ad616a42cf82c1104e06a41858a8d08da01bc19e833b00f65d8413d406f8bea03341a1976100dd03362d485ab0199024e0468093034b4e2418e4093834a1594046940904ae4e24193800901262a3416b40938be215ac2f3846d012603dc26c41a5811a0ab402786b90aca0234a0485a90b3e0abc15684830a8604d4154824d0aca0234a0485a90b3e120c2a284c1009e15ac0d28c6918e2307463c8c4718fa07243bd8a9c832f02349c483f3011a1594a049389064e17c42f3800909b211b45468acd14920c74015819683531594a0485f10b52179c2cf82c1063e13620cbc8531a0634246648c2d18861dec09d8a56826b16a42cf85470cdd042e90a813500aa042c46540cd8d6e01ea048c2df19f90236195841501060c54020808d134a268c07c819708e2119c61783b11881023612b832b062a01042d4859f259611ec188808d00ea00240d4802b010617d42f8856b0b5a11d40488025019a104c5ba892f0491104e0158009082502362fa85f10ad602340ab80cd004911d61268412884b1b8c55e8ada87ff0b141eb43158b3e16a4240868f08fa020c20a832b062a114412b8565005611d4004831100ea1094a7683f32ed210d4223845b0cfe1294375854f016e2fa41ff923f147511d634785ad04e2272481e86d7235e) (ReplayFast.packedGroup 6 0x81e16289c884070aac04b413f80f2034c9c48e1120d636ec1d583b11c1250b407c8097058a0aac09f40d385ee0c1406941db8056213c17441918bfa0ef41d98c5a82eb0f849fa41438822049209ec203039504ce01582070dc5024622b809081a7425c09e8ecf1482196c4e589e3212204cc06983a5248641ca099d389211203e40998d70827b4e2484483b1075641fc83980f91ae2025c099c03504fe0b1415582bd21220a0c81a41299c2a0bf472b4069809222243fc802b30f24c940068850809322243fc802b0c5e012413a82bd026601a4c3c89db010a5bc408f824906c60cfc7d5411f880a00acbd08757068657dc41f40698266012413a827f05960af416488890bf600ac31297a1041e1d5c20383d9232a4d941a181e303e204a408f8339107e17dc2c3881b161a16ccafb830f30460044587814300d2157424c93111956196421f876d1e1101a62fb849b03221a742598cab0eda423480d80691c9904ce0248275057a222401588170266189419c97a0826722240248275057a18bc3fc802b13b602146cb875704920d8c47e87a912d9012631788890ff200ac024807906fa276c0428d9712ca3bb43ab83a7049225b2024c62f11121fe40158133009209246e9831313de277a024c8890ff204ccc3c96f10c3e18bc042802b2f42083c05d898d07b2277c024936510da2c34a94896502ea0ecc6478fe102d22df42b7825d1fc504ce44487f900560df409e93892f42101c1ec919526ca076c0f8919327c64c94a5f85b30452542c09941db9112210c015813d06fa4e2451f9365161a078c0ba81db12e50cfe005896d29260ecc0428ea6867309d416487f906860cfc006802b048a26d4c3c89db008a4c946cb83f1041e09241ae40c5818a02ec1be40ed81da2c32142d0931b52454c82d828520450cce1c48c130705032606491c286570d649028354864b0d241a6883e864300ac093430f8056006c09342779676081e91b8bc682572ac40708ae0816347cc45a406584ee43941ec81e32576068c03283f31312205c40e830f2826011450a8a392b1604ac057849b102e20741f9881107c60c7c19b833107124e6420082070162079218fc315273605e41a68b0d0876435c86c876f21910c566858ccb06063292095c065102e003409596f90a9a0d340bc430f902e20742c983f284ef0f640f1806507e6262440b881d0b26019440b881d07ae17ec3ea83d90342067c3e981e303b2068c1f980af017e0bc40128a390ce209dc08a844c8347079c1ec40679442068a032c3d90fb248ecb24802b03ce078c032837300ce22244298323064e0c2e3ec856d1f2a09e47989699191650ca033c56d0056222442982e71eae3eb47ca8de31262218c45a40658fb2067c187800d24761f640f181e70aca15b4015888900120c9c17380650eba019c185430f801a1dac0f192330056222400482e7065e1ff4523884d2ced0c2e42682799e623e54b4c8d4f26b23e9a033c75d109a00343c787d9247615b403391e303c6079c7cf8f311f5a3e54b4c8a1a80cf067c1ec4065808a17ec0068d2500ce0194039815103061ecc108c5951099019e006835b080a213418a87ae80cb00346928045017634ec03287af109a16541a9821100cd01964b4849b064a17ec006868b20ae1f6491d840d0ada15fc32a884d0f661514bcd827f057209e41ab840300c904ae0068811103a205c18587af0f6604ac18a8151061d0c569138358861f17ec1eb800d0f5e1b3415c88f306b25e2c69d412b902e2074006830b0f5e1a2c3d9881128264394b129511125a060c187915f0a664e6c2a286310dbe04ac15c80d8861f0544ada80d88617205c40e88110bf61d643aa88f3034e079c0f183f32a22060c8728aa1001a285451c83f10a9a52ba16fc6f5001220843a080090e4a222216dc88904f64492160cb6300362afa13dc7f919ce339480388171036448c3ba83a921c60f9c0c283e9256e077c05a95110ac2478a13ac00d072d09b61b6836b145d098641e909c84bb1b7452786e30a2e2bfa12dc95b0e4d095e42381e484a70104939420784c2081a128ccaf0029092e12d82f10819089e2d285b308fa4db20c8c969081905fe0be804281eb03d4ad590168237006c5839777161101fe2f48e62809f0734381400d871601fc381800c804f0e3403f802b0716009c1e2800c804f0054124400d80fe00ac1c6838707161dac0278631041e003444488050ff2100c011833506760d0c08f83f1002a09840bf9009192e3f2441486ed256e401c4da897104ea61e40138d7b2002126cbc5861f0f4e2684411856d0d1624b412e4015802a2d8a006c387009e0e2c1c6807f1356262c1348227001a041408d82eb00560d84444819108462b74bd18ad68453083c04b88890ff20fc2006c26b0cae25ec006802b04fa08a419980228453100c1af4227870e0e2c19b83d700a9081e8118fc30526357a0bed7d50a4e5d5a027c17d071a01fc08d802b070e0e2c0bf804f040e0924b068f491e421cac17d98791bad081e015884d12024032027c02b1112092417783e701ae039c51c881d009d05f60bf817c8407293417f915b03fb43fc1d58f12839741dc76983ab21390656b3c8dc682fb0e1c1c58269131626f44e59899130226ac015838d00aa0cc41f387cd02fa092444f417d84963dfc7bd8f3910aa))))) (q (q (q (ReplayFast.packedGroup 6 0xabe00c85fb00562224429884d0f1a1ffc15782ed07c6233c42042af8056213442987ff1112002400c85fb0502291a0cec02b03390a862e985cb034d0a0641a88cf07e217e43a841b5836a270204ac02b049a025211fc02b0492320c63083af18e507060e081bd27cd07ce2ed83e7256505d61cf9243030e085c0c7403183e624e4018823f2596006401581750f4a1e3411383f307c250944264175805621445fc817483e707cc11f802b07e6213213bc7b901c228ba0f9c1f30f1a08fc1ae41f3847e00c40f9817580560fcc0ba41f3855e00c411f83e103e500c611f802b0062012cbd3827710a621343d2878d0d9a0a0482b8a4685030c442fd831d00124acc17287510bf2165213ec07f04fa105c249840f035509f6bdb92fb0c66069a13bc23f07e509ce1e18ae080630ffc0184271806a19fc25291fc84bb443477883ab21bd07260938727004100c611f802b07e600c482b973c815b00ac56e80ad15c501f60158bc7015a051a018c31d064e002418892cb035e1f3476480b70dd656b446488cb119a48048f9886f23ee1eec018807d1a5e3bdc76b8029027621ec0718ef10936128c5c78ef280fb00243e683111d921bac19381af016e0c74965833f00fa0e9469682a1005204ec12e407d938600a409d80e30936128c25289c5171e3c0a018c3111d920c9c0d780b700121f3418e92cb23c200c4138833f07620e8c6c490ef054204ec0e4893900fa0abc02b904884e30c9c0d7803100121f341888ec90dd602dc18e92cb04e2270c85a910d0276038c24d84a3171e2712138c031016e0c7496583ab213e437c6c18939027609fc12ec0df003655b211fc019040e26ac44489e3135201e440c821584120f9c108c7cd035e0c1419f9682841301e4a168039067106d63c08964835f09744df401f8372007a0cec247000d04ce00d820901cf04cc59d400781ce0d2479783a10372001a0c7c02b048e0252093c02b0036049c13b40d595962c3a00cc68d0d1600ac00c83c107ae0f6436986d510a6206c4368973015700ac428823f0b7a02ac06a8b0c829f038455840ab833a02aa06acae101c2190c558980513f102ae015801b061e2e9459d8bc712ba138a00fc18f199d006600c814f0d1e1a2c32d801f24861a3434480ab0daa00ac429881b10a21ffcacf889907e6073c05a808526ae03541a483c303a254a41fa83ed27361c3a06ac81b26ae1ffc44c83f3039e53842fd802b138209ec1f683e30606513c9cd870f035e1044c028a20815700ac00c8853029e1a3c345865b003e490ca7086570dc2013c2c181a72c4a109413e8b830156274c1f940ab80560284a5582730582175c91b81e48033053c347868b0cb6007c92194e10d1a1a2432c86570bf61b44369804f01aa006413e8b83036a08540558273030609c41089299046d08560278b83030653840c6802b07e621341389299300a08dc1408563042a12a4c0b812b0776387a138c04f00561bec1398211048e039a108c02b041906d64e0962107c60eec7ff40d58cb6490c06a8889039e206c8f1886d2a21035632d9243005628948f19511062e1734436924f0bda084200fc14f0d161a3c32d86571d6a4edc1cf83e7003203543c686d3003d0356347868b1d6a196c1f3814f0d1219642fd802b10a603541f986cf009e270206ac68f0d16196c75a839f07ce4edc0da868d0412053c344837d030e00ac37080d501320f4a104c02b0b16214a06ac02b309e027ca07885103f6059c2d29787082203520dac14f0d1e1a243458eb507ce0df401589db06d9053e346868b0d121a3c32d802b0f4e053c1ba88512dae0e1c10486d5059a06d4c0f8eb5073e061c0fd85a5107e0e2412483432f5106d640d886d24860e24872802b036a5d5451c8322836b00ac9ff84730e1e09c419083c3036a4382138c02b0492189a104c3870d16053c346802b2dae206c43687a710a21ffc1ba86890d1e196c370804f0ba60e2c9218271071a08240ea80e6871b0e5c1f94209814246b40b88209107e0cdc95b838487173ad41cf83f3030e085c13a438785960f5a138d0e50bf60c8c50a827114710dd63d3802b080a2142138c1651139053e3d3802b04e22ddc8b7967304e21a3434586890d1e196c01583751112053c75a81a72392493a0a7c3e72f524adc0a789db073d0dd63d3835d80560db2138c68b0d1e196c015824706ba09c404a916f2486039a1b6c3f310a50d7601582470d161a3c32d86590bf61b3cb6b83df0b06069c04a42718f4e5a82119c3c1138a0ec41d28ee884370d8480283730436396403c93891cba0db41ae8e4904e21a3c1f38e531c620e9472080f9055608cc690437386c20c1417b909900f2456c1b9804b07ce07f21b9c305271244d41b0807922b60bdc84c827112f61a3c1f3915121fe0e9489280f9055636b41fd905c86bb012c1ae436d93960d761f38a4c86b70034429435785f23f3a08dc11b15b10d561b5850486a7242448d4349875e0e9410a433f867e0ec41d190a8867f3b841d28ed4867309041d882919b7a3b1a145d42d0fde54ac17c95e90ff5097612e8e2f074638fa12ec3b1075638a2114d39f094d04fe09f83ab052234aa09fd0a1207235d442a90a481a7435476f83ab214d00e69c4807901a604fc6de82f92cf2391c72b8039076250b407c8d1f0406380c14582831ca2) (ReplayFast.packedGroup 6 0x197405081652ce2095a036c011007e222440e806b1022207c34585fb00560fa41f387c1048a1f6c2b281df00a6222c123960c80a7159497785cd033e068431c805280d722446858ca507ce500201fc3f3007d014ea4b81072426154c47c403f80a6002400880ab00d638740c283e700da2a840d5832f007e01341c28009002238741f3832f07c200ac064842300460cec2448273225240348418e412c161a141c0406d802200ac055806b1c3a0f841f483e7095a014c004856d2486198c03680c90846008c139900d224a420c062832306763904bed88c9120647cc13f8489116a5f3c88740c5802238740c280090bf60cbc062804506a501b63e1865b0aca06142fd80d9065e48b407588e50b9a23740df84490b72597c43f806d0b8d0366331865b07260e3c36d40c98492168a035c0ab00a61a2c91d882f0f7e1f64a189057242e1f5c2bf857b00d603c2044c1a1022501ae00888910ada014c00485fb005601ac43f827f07220324301808904e645bc21181a1033e228c01288dd037e2462044c76b00120044806910f1dfe093c24d960b1166457c469959a80d7014c008802b08a21b5c027806b01b21224144846908120222078c0110d16485c44880530fb215ec2bf856d20ae50c43df882f247600242fd94332426114413f80d907060b9c064812322de067cb47802481b34034976910e8157014c00885fb0ffe022c70e868b11fd0256123843c811706141f095f71075014e0088053210902261c9916f25ad014e029868b07e6485a029c01119e100c68fc80e480431d1c09482fb060e425a00ccfe1202a0be47e6401180420f8400c87a700420f9c3c681c500210066015885307e600ac429881b10a21ffcacf844b0042004401880190bf60f9c1f483e100925da402986a510be363c16582b90ce20cac1b7837d073a247423240538bf650941c387e90fd657dc1be895713f5008600880190056014c04480210896214416080490206092a010c799004200642fd808b0ffe210c444876303e60362045c0950f4e1e643d2808b01120084008803100562134175802b049208740f38139018a0fcc51c8d76812b014c0108011003200ac04a884d101e02ac36683d6815717ec338820f05e2549204ac84311121d8c0f9875681170f64008408980220f64015808b2b3e214422580110062006404a81e703c607ac0ec83d70596022436c965f0d4e504c1be832502e50226008808b0056214c04a83d7059607640f1881b004217ec05580f72a12067c43692a908d6261c04440ab8056214400d80e1300a2ac204ac02b0116214c010858700220f0406a812701564d4c0a780f68117014c0108011006200642fd802b0f4a1e343cc87a7011618bc3ff884311120f5c1ec86d70d9a601433881f300fe0514197978b050203c421480950292044400d80e1154e0b741214111911200ac0568b3b173a138c1b8409583d609f2045c01107b2004401087a50f4e00ac426808b0222079c19481e3008a05e40ce85fb012a03da088c58701f7067407bcae1024e2f0a045c3d90bf610da029c021002200c401585690cd24acc0db884d10a2206c40787a50f1a1e9c3e383d707b20ae416786d70116254c1f9808b07b216cc2d785a500a603dc19480b5093603ec92781df07da0f947e540fb839204aa07bc5fb03760f941f185fd03160df41ac81111296045448e849880a70f641eb802b01ee56dc029814d060254641dd82c681ef00aca0d81792db6063408280cf026e038459793b515c102560cf807281170f642d985af0b6e169401583f301160df41f18095049235da04ac02b2496241c0f182eb045e05241b4817c811700ac0429879045e05240fb87df049205fc1b482ea804300ac90888170f7a5cf2008c02100221f049084011804200c400c85fb00560254b6b888910a621341f583e707d20f8400487a50f1a18bc19788412ed216942db87e9119e57dc921875100fe123c24b80111b42254407d80f70116578c1138175042e10e4a1f408b8bf60b4404f808b031d03de2fd82bb03f613ac0c74095804200c42fd88192ed2025407b818507c2490c1f3811f0f1a1e9c1be80450b39047e1f383f30cc6203c40c80310032567c36c82a110660df455096ff016903de04a8819004200c401583f307ce0f840da87a710a203dc0c78587023e059495b818784e60f0c073411fb03e503c4ba40f7b00a06cc0b28976812b00c411f880f10362064010801900560fcc1f3825b0f4e0e5c42882cd0ec61b641168095073a047c07b82490c4a02140fa4095873e490c0c3809484b706d4042837c812b07ec04a40c9a2ca032211fc631047d03de07b8094845b0a842e9809481ef0a849f340c981920cba010c2af00420fca047c5fb030608b497d808f01ed067600d814e80430abc40b80310042203c40c80190bf600ac21687a710a203669598763263e16549b0867080430abc40b80190bf6008402fd31f0495008601882af102e3ad440c82c1005621443d381cf0e7e0fb444c881b101e007c0ef83e3010a5814172819d0ac2126ca70878d0f4a0bc40c6801900be1f1c17680d905760c3c139834904b60082187c81904f60c0c8008e731aaa4024296900285db229439d940680bf067400f8eb50bf6543427286d10d9a1aa43558237009e102402f42e5b09e28841bf42c187e6)) (q (ReplayFast.packedGroup 6 0x8602a820f005600841d7834907620f843b981852a9202840ac823d047602ae2d38892814309d4068802280f718c4015816504ea021403d93b700461cec068407b803a0c32039c04d041e001c407802b07c60cd4013833725a6214202dc5a70381013603480071032205c008802b049205c40b2815900e60284026807b005609240b2805507ce05640b58171048e4e2419889cb061211fca06825d035e1f340138337046e129430084ff095e2fa407f8ba2809b02840398007005609240b5816502e201a440c88170022016c026938908fe08dc1e680f6809b00841d7834907621dcc0c281ab009a11fc11b8859032d016e0398007005609240ac816b02e2091c034881700220f9c02d9389139611fca068233004e0cdc27f841080b70f9c003815902ca05c40968069102e00cc0cd83490372074419b83311cea40741ee805b1f810286008881710362064034802b000e09240b8816502b201cc123888d009e01ee02a82db07ce066c1838e73066e036a034c06907ae01ce003802b143d01a60038819005601a411e8027309a214419a804880d30f5c003802b035100be15e89ca802f203402a828b074a0c14120400780e601a401788191036205c003800b003a317a005c5f10aca199c9c484db010601ec182884b2aee3312003c073002e00bc40c8007001602846bb89cb022a02ac07c916f073502ae05583d90c19045640c8073000e04546bb8a3f01f5028640b802f00e6001c00583e700d20284117830501e1028608a800700e600bc40b93890b1604dc2dd8cb30036028209bd389103200bc03980070016005c40d8011026e05cc054834d023a5bdcb6581c6826f027cc4c41298072090410283ab05210456c218016800f005cc21811507ce005c40b8011000e087409493892ff60cc4006838902660f7c8b781d703c9001e08a83e7002e205c1c489cb07ae001a094c115002e0f8c015800d066e2144b049424823f1d0c0708ad4821f504c022939b0986020206cc49f06ae11ba039c81b101e00bc03480d90016005c40c88170bf600441f183ed00e63ca462f8c61043a001c4f481df27364d5c4b18f251e4e114c1eb8011021e4d74208410fa942026a039c02f00160fb41f180bf1036203c06c80171032205c2fd8011271218a40239467021e4d5c19980732826047c09489cf068e0d340bc82c3013e45bc7b58f7907763ce2094c02f0016005c40c8011038e0d340bc93a10586027c208916f1ef9047e9cd854d18d631ec3bd8b0c80e7011c31480bf0666519c9c483ed00e604a408f81792736320463683ab188d047e04f811e825331bc62483ab1905047e161916f02233dac4038e9c80e717ec1f1810f07da1cec1a6815100e626744e7847f03160d042088ea2802f00bc40b80170222002c05f8a3913be0872088c02f01b30f9c0054017805e205c00880d9022209d415e97fb0016005c089c1f500560cd41f1802304ee45bc20c4017801609d415482bd2ff60cd4025800b07ce4e242fd83e30192005c13b841902260e946a68f411f4a21547c941139baa35040978e688223036413a8069005e205c00583e7000e0ac41f18f2281b320646bb81130022205c40c802f02224e244e5827f022a0f9c6ee8de11baa37641d2839b01f20aac68880d91b9d0456005802e8227004440b8819005e0444089800b139609fc9c4830507ce3d647b38f611eba0e9401a839b01f20aac69f82831e69044e40c8d7682230444182800b07ce26647b383ab1eb1044600583e71bc237541d58db681e337e445d8db907560f9c6f54069902e20640178307022601a412f88c680d30bf4078830304be01a405f8a39032608ba034c2fd04be20b4034825f0221044e017830305fa097c40c881701e251ac10f800682233bb41d4952881e30f9c7a840ab86621f82046c08d015643f41d38f1081570ecc1d48eea811b409c75f83ab1fed00ce40c881719ae09ec0198349204d020697d886d2b1500be0178819101e206c40b8fab18fe31f479583b307523a9c7b883e7292645945508057130615e4b7f4057954221b4916402f9032203c40d881700224e24055827f1f4231fc63e8f91011a03c47c082c30556352c79f8111008e00bc096968b09363722017c05708ae00bcc4480808223352c0488dde81e33eac9c483b1074a3a9c7b8804b030a248206cc02f0505032665b8a3f21c902ae40c8011019202ac7d040c98c52626409682751ec6377c09d8d4a8157025c13586570c5262644e593891032205c0ca80ab01920ad479f8433257a03640698039054a0d144f881ac81b3206479f83311032205c06c89cb103223f206ccfab07563dc2064d1331e020eac87640ab9b5634cc1d58d868143038452e81990fe501b63d996f90a825bda029c03f1112204440f881d0d160f2c008806b00da014c0508095015603160b280ae81572074b1489c12bb60eb4a8e8d2512c9025603580a100da00ac1f383ed19e202541c485fd1306027c30182d1096e0d1c21d87b3161902861c482b280db084c8b285fd01960912029c02b002201b404a8cf1007e222440e806b1022207c05080532466060c0ef40a18d1600442fd82b3048a0f8c1f681ff06ca003460a84010dc25a3c044405380560044036809519e200fc444881d00d6204440f868b0bf6260c022863900a6126c3ed87bd10fe) (q (ReplayFast.packedGroup 6 0x1dec729405fa26a1dec8984055a1ae389c860805520d9016e00181fc80ab00d405b97db094a193a018c00301390086134800307e60f841f1898b139604f200fc8212435004e03c959307ce004a003c0790429000e015801f0042091c00388890005004608880111d560e8c7ba4011874a0ec474d400380060c44193803100b6007c00380110056214c426875d104a45bc7ad8dd71efe3d2414f8f82808f2224188401380ce004c182839b1baa0e946f040139ee23eac1d28f808007001c015884d0006011c004805b003e01a2001c04705ce01cc023801f00de002400f80031d4e0eb4009400380ee004434080030ef63a947a786eb00fd000e003807700aa09fc038800300be1f043eb87d90d2e15b477f8f4a80071a04375800280ef016c00f8e99075a0f647ad407187c200440388f4f00f601da038c68107c2015413f8021003e1bac03f8e9f12622324466920123ce1eec46895750e220de4307801b01c2102c038958114b901fe02a827f006e22a46ab407b8042007c003805f1d2e1f041a087d70f261a5c7a6849f1e9501de02a827f0042007c03b8e97075a0f647a440778d0201dc74f80372b22355a03bc931119248048f3894311a236fc127837b06f200dc00d80e108163aa40388a5d00ee1172039c0470012015413f805b0042007c0088f1d1e523a4c795877b0cea01cc1f383411e361bac49888c9119a48044a187bb11a21c4c1bd8379003601c42908f270f2647947964073803e01be1ec80d680d322240348045144901a644482e7144a4bec916859480ab001c4448055127201a202ac01f00420154015824700b60044037406985ce007c01080550056091c008800900b601a4193806f87aa55a2034c02b00de007c010824700b600441ea806880e300ac051824280df007c44540699eb63dfc7c08dd71e92568c7bd40679ece441c7ad40558a1a079402a85d680bf3d541d98e9680b7001c015835a80ab03843058a7280971de43b69114809318a434c82bd06c61f32023c007111100c600f83d88043001c015884d0062007c00380110056011c12680210f26056ca1f402180564c8444480090041011e0d88030807300acbd040318056001c429401f803e001c444801b00f9007e00f80e1156208040038889001200440158853109a101cc028023020a2c8c01880d50f9e45c48d189271252177448286c9001a19ac523875d0ec615c43d88b051466108428193cb22f2026a018d805080e008c2e68407300a17ec006866b148e1d743b182e7127e1ec43f48a330eae3684a78839f00fe1564218951680431d743d8401f800e222405640198036039a00bc0310e29004e1ec8f80800f001c1f9400b83da0b0c1ea4007801600840038819101e206c40b801f002e011c009921f0c31004e40b881b101e2064010800b0022001c00f8017008e54a41be83e907c2012c4b283b300aa161c01c81ed07660df401580190ade004c12487f302ce038423f8adb177e2e7c271851901b2406a009c1f1078200ac5b2823d020a2634024816930f20bac0098423262a2b6c585831b15fe181cb0b40558016008440b8819002e206c407801f07b2011a025c1e32459011ea94837d036a10b44e083e900ae0ebc01cc72d03bd005e0058021000e206440b80110072011c00b81e30095005e79d818507b2005a025ca3f2e36005e00b87ee808f00e440b881b2712012c06480811396004440c80070042002c00f880f1472015c452816702be0fc402a807105ae0d3c50680ec80734e2400888171036206400380210016007c4078033008e229401c8055808e17ec318820f22ca288c4ef83d112b100e640b858b01f500ce9c481290072082412080f9040600cc68b867d05fe419481890671ad60a4c04840338446388a00fc075003e020c01982f900dd00ce04180cc803f01d41be9529282625941d98c9b05f2323a005c0211032205c00583e7003e504c04183010ccd007e003800b07da0f8c0108819101e206c40b80110066007c4e5804d03aa28fc4e88345047603ea00fc3ed07c60f9c015804d03c2078c0e7801f2c0a0b64a7080b5021e279c0ef8303024211fc172886d046d01360158247144202ac04c4033800e002c1f380211032206c40b801100560134019807103c6016c04c404d87c60f9c9c489cb009601540f089d1068a0d1c153805f03c60e94026405fa1aa453c8998e8f1b5611848ab404d809a442a02ac02b00ce091a026d11b216607844e88d91068a0d1c0ae400b809a0f9c12f80211032206c40b806900aa002c2234055809a205c40c802107ce01a410883ed2712203c40d85fb00e618bc42185fd0196017c1eb826704520152039c04d102e206401083e700d208449c4858b000e00441f683e307ce4e2407c80fb08462b841ec823d16ca0bac1a2836901a604fc86790bf1afe2154821406987da0f8c40b804d2712162c00385fb017e011c452895901f5015640b81330255013601080071032205c00883e7045e3ad40468303060a312c078804d161a09b43bd877d02ce4062026c3ed07c600840038819002200ac026824902ce057c3d8834705a60f5a026c3d9047a2d940b4970c804301a40038819101e206c40b8011009a01cc03d8055004208f48b740218022205c40c800700d20134039881b101e01ec01080550056093451f83c301ed) (ReplayFast.packedGroup 6 0x473c30d858480ff55c423684bf09664fc490185fd102253c203dc00d0006033cbfd80410126002484c849b0946129484795712115012ebfd80cf058601b4156827f0082024c00492cb000601ec02590d1208a435c35086eb00fe19d40438b988127268c028404b8ed60ab4bfd800300f6411496590d10d4209fc015800921ae012c4f087791cfe43240ab84f30abe029410c407baff6033c161806d04fe4b2c00182f70012024c03d876b00960f0c04a877b0efe451c04d837711a20b847488157145d026e0048003005604b40988fad1d2213cc2af80a5049902563b582f7001202dc001802b22a21bac8c7877d2ada48048a0812d02623e9c746802d09e63c3c2af91e108da017a03dc09305ee002405b97fb019e0b0c036827f2596000c04d9151012a0b8c32883c306f201ec46a409b85ee5fec06782c300da09fc8c78095a402234442d409385ee002405b97fb019e0b0c03682ad2596000c82d905d0ef619d4375807f23b6021e37582ff0936128c903957108a2450482c828d219101fe9658003055a219c860913120aa19d48c788c900f7250c2ff4073808245bcb17809103c201c401a84a523f61c4a038c00322720ec4782406d801a000c85b908305ee002419791252596447c3bd806d1272219c887406da24a19d43bd86eb04fe0ab482986a1051a0d2c228849b240e582a032c003288a372a029c00d000658a4831971e80a30034001821b21ae166c713404f8396293417b8a4a809b187451b400d801a0b9a025c0a122a645443b890d0808f00d445a91f501bd008e0018d0f077a0ecc62e400d801a0f8c1f3804700060cc419a804b11120134678821f0056008c1248612809b000c015806500e601341c480230a5d0136001804f20a60eec873404b808e49a415e8389057e262404983e3066a00ac01182490225011e00689b7001a01e403d800d017e0fbc2fd800300f2011c0258889008a260ca098a39034e589440e881f11c60f8c08b984f00ca01340b3815f00a2077c0368053186a11fc208804f223101b602580bf008e222403c89831472069c03283e3309e000c029941880a3000c18a404d9112207403c8003062a012c02285fb008e58944718889103e207405f8a392826260c03c83ef00064e6c026831f02f20d34036404d817e012c4c19413008a17ec023962511c60fbc9cd81a71112207c31c8a3900ca46b41f1984f022e20741f380790006027c0f481070f6e029a025c07907ce026c02383e3000601e402587d9103a533c18a881f07da0f9c05f83ef03be17f40269315096e014430883ed07ce02fc2fd80030056092412380f30aaa050a028c3e7017e0fbc2fd8003005608a458680f300a20d54092404d800661e424c8087161a01441b58ae1084603ea025c889103e207403c800307ce01c434587b701360134025407180f2011c40e83e700fe207c05f83ef0bf6000c1e5804b009a5f1cb7b80f3045203ea026c1670a9a1504ae296f680970fb405f83ef30f20bac0e9804b02d257149cd404b87c6000c01587b3069a008c1248138808f222402380790006207440f83150aca0fbc1f3800307da077c97783d919e1011e2b28079017e0fbc001802b111201144c18a3907ce15fc40e87d50fa60f8c1f68047062a07fc1728b0d00ca1f541f180030bf60d9440e856500f2263c039809506d60d9c5b44047adf2040ca0c40138bf6000c1b2400d87de000c038831100260034a38932511110036025800d07ce011a025c013001a01c4188938907c6158492580fa80270034038831107ce17ec44480131336262c4d18fa9104201041df8011040e012c054941b17125bdc476875f29d5012e1f38071001a004c188899b008f0f640084013801a0f9c0268011009a012c038831128ce00349c489cb00260e2454f8046809b012c0388311001a0134017800306e63da2026c07106220f9c001837314960af41eb404b80e2519c001800d1bc5004e0098310801b01c4188938907de0f8c001800d28e222249928823044a187402681e301aa049c023c00304e6582c57c400d8156011c067807106224e241f783ed07ce0f8c00182ef05e2012c056800d28b2292c10d869513460b7c3a0950101f618c4c278423133e1fdc2458af4815b012c055804700e20c449c483ed07ce0f8c00188891f52162c1b98a4b066a2d9407d404b87ce01c41888047015602b4001802b01923ea41b9824714960f64a66842313560cdc0b883310f9a2c74633916f009503261f380710622011c06780ab05e202b417783ef07da000c015800d1496086c34a82df0e82091c31883d92d9204d43fb40ad80560932055c07106222224038831127120fbc1f185fb000600ac2c5932526521a5420d8b0d015603ec18883ed07ce0f8c001800116ca09b419a8a4a8157091c000824c808f01c41f783e70006011c0559325291a2932023c04700e102ae03883e70006519c526407185ce000c1f382e907c62224038804d0c9101c600183e700e20ba2051d0290eda40b2050d7bb21ae1db43bd90d88137000c66e8ca3074e316a04cc2851ca5024600d8702811b3c4c78a876d1e1d00861eb8385000622241f080211c39020e7d3877b1ed101fe001965c80f7000c1594077816e5c4417140738006113a038c3f91c3901be001802b04920272034c00300560924b3b40679cb2)))) (q (q (ReplayFast.packedGroup 6 0x14ba012c005006e00b401280bb017900960028037005a17ec0f48017018600ec005803f00960c8c01e802b22be014c105808f004a01845c3820c80a7001401b802d0bf600ecc0e805d011201361f987d88097001401b802d0076002c01e8017000603ac0848185087900de001800b002e012c8068ef9006e00ec0048017000644940028323216e002c806800d210600fc498911f11920a649ce404b807600240058003009640a41d68f128097000c005801719e2001401d8323001a012c7ec8feb07c2404c205803f1262408c90082a32455012e001800500760c8c1d68ee3052a0034769800b002e33c41f08efd081600fc4988f0f240248aa01dc00b000a005c001804d007600d40b0888912e261e403582130ff203044f7861f05e60ef41d68c5a8077002c002804b02c2057c01d404b8016001400b804b1112010440e823e8097002c00b8003009501360058005002e00340018cef2106403417e82f5224a42dc0b080410097096484240419112204c042400b800a005c0068003064e5feca46862b000a0c9ca4697fb0d32011c965800d00060ec4025804100160be48494041800a5234bfd83270d32005c0018ee30082263a025c005064e5234bfd8699008e0ec41d280031e2643fc020c88907d60892005c005064e5234bfd8699008e0ec41d289a90cb2195c00685fb00060be43bd8ed320ee22241f5971b11e62c32002c017001600340018e171c82012cbfd80412596389c0498e530012396403380051c0a0ab4b178e5d00ca45bc0f08de2800b19d437582a30d42001449285fe8097002c00b80031c8237ec1d683a11b9638c40c295491bc5011e0068003213a456c17c90da806b0034001962900a658b200bc03522e6005a01dc00d00063d5c01d8f30802f005c01a815f02c2052c0b1812d29fa00340018f571e623e7c7378f6907be0bd415b82cf1e863e9c3bf921880770bd47b4403587ae005c01a94fd03460034001827f05920b3c7ab8f691f4e3ab4798803705ea4e8c00488b12fce3eb201ac02b1721005e0058003002e0f7c0f68de2802b00340018014805b057c0164017801a000c16482c3002b098c01d400b801a033c00b800900160cbcab580150016000c01a8cf1005a10f201ac01707e6005c00a802b008e00d412687c1005a0034067800900160cbc00187d70fb21a5ca78804d00960e440528b5710c90136004800d00064494841910f1df21bac03b404b839a01f2023c0350016010e0018d252ab500d600680cf002e0024005832f000600d41649891083e0f7a01ac0150016000c842802d0b450086006800304c1005e001800b001a033c1228263002a09d41648259002e421417d802d1e610056010800900060054005800d088a3eb2010c0350016033c00685fb0006098c1228155059a1a243ce825900420aec1af86ef0f0a1a94918971d28f900d601a800b019e0034001804304c60bec0b58f30808700d400a800b019e00340018009065e2754814915102aa451c33d8e910086456419e905d050e0b8419640438e3235ba01dc009065d00d600a800b019e003400190990012098c0b5864a802f00340018fd9213a09541d7989121050056005800d019e1c041be8003048a0e12005c0cf00065fec02092cb01260024025826f2c5e24e43398017016e0054005812d008e1bac01d8043006a495a023c12d016e454489a8b55228e00d60b680348077000c86d90c104e21f3c023400b802e02dc0258939008258bc06797fb01264b2c001802b009a00b402a800b00be01b48b781ef00d201c42c4877b094a436c01d8ee280d3000c8aa83b11e1d017e00b80550dd6013405b8041009609bc3398939019e5fec049800b00e601b202ac0cf2ff60104049804d005a012cb1780090006456c78983b1001601b2026c01700065fec96580cf0082024c004804b127209bc33980150069010e37580090006039443c887d23e61eec389805500bd00d67b48fad1f4e3e54375877b006a12945ec40158082012c49c80cf2ff6024c00492cb000600540268fad0106010a026c0150096033cbfd802b17220244036404380360024006802b053601a200ac0170082012c1378673127258bc06797fb012600249658003025a010c00a80fd24ae017c0b681dc802b006c05b8009000600ac026805f006a038c43c887d23e61eec213842b0ada01548a886bd002a211a02ac0030dd61dec43d9154809b0024067800d00060152021c003019e5fec9658041012600240258939003601340b68f6900863e52026c7b709ae495c5d54043825a006c00b8041009624e406797fb0126002400180350086129492b816d1f59010e05b885701c5005e020804b127258bc06797fb01260024965800d0006424c84c906d00f64274845877b006a013403a80170036010c0ab8e7d10ae37ba021c00d000600ac02182491ead01d600680030082012cb17909d2ff641b4067812d02623d5c73e9645005a07b476983b100d9005e072801710f21f3c058404d800600348369093001242643bd908b019e423c3db84d7180e0c62025c0cf2ff60104049800925960034001827f05860ab4036804b2126426403a906d206e32fc3bd867517aa39f402e8f5702a600b476983b10746427483b87c107d2013403f816f211d0136016802b049a07bc0528087239e0134b1d408783de) (q (ReplayFast.packedGroup 6 0x523440e8023031218c425695b7190d008e444881d1042523400087f9000e00340018297007a095449d83e90882005406094e509be008c013814d02ce059420e823905ea39dc80b8ec30172043422a83db1101009e444948d103a00c2011c889291a2074006800304aa001c81782f50472059404e40158006008c01985fc800322243fc80030c3e000400a948d097a2074013829707d2008c268803383223432013c001002a133c444881d291a001c079861f0ff2000ca098057010205dc2684015800e000444487f9001a000c99286990027031401a4001801a000c0008015002645bc720865f2105004e4448003001a0004122881d0026005470e861f0b820fa400380270ac2245407d4027897260ca00ac001002a087c003401380022224001800d048a2074010872b0b82005430f87f9000a00ac807829707d2064424684b509722c3420e8491070e11fa000c889000e003400193891d42009c000881d09ae05c405740018006001c00088890c3e225415e839513564e243fc88230e621c844cd858b00660f84009400188be0002019c007000a000c0158011048e05c4bb28411005b08cc88c40138006001c2fd8012804f001c44480030bf6014403c80930e621c844cd987f00160f84009c365000203ea005c00d0006013a003c01300560924003842315c2004c0158249000e108c139800705d6009c1b4802d1112004c015824908460934005800d0006585cae388e901aa4a8c51f96e32aa2091457c8aed103a4aa2016c02b000e159a013c3f3002600ac124800708460bac0058005000600b402c82730066004c0158249000e108c1758ae1028e1814bc88027161900b6009802b049208c4003842305d6002c002800304e600b401c8015006e0d841c1825107ae48842444039800a000c18e803b07ae0aac4d34037802600ac124820f001a018c003842304e600240058005000600dc01f900d1c82420c892829d120500de00580150012001c009802b049a560c002800d0006078c1eb82cb2ffa0e441589653161a0264046915d0766028a016c013000e00ac1248423006608c4107800d00c6093413982eb2b06002c1a880370072005402081e307ae5ff41c89653005a076a020c00b002a0d840038013005609240028003007e122416a825080730014001831d007200ee7208d95027642da01cc00d00c617ec1eb82652ffa1ab401681c2806f1d14082844309ee046c28a84e9120a249cbc68b22806700ac2178adc805b1ab4b284007802600ac1268249037a002c002800d0bf6000c3ff802d000e1d5c9f294c7011616940fd83d70ec20994467400780061ffc00694410eae4f94a63897f0116025c4c9834300660b14003402d80160054009802b0492000c01c8343298d00960d2800d00060c7417f908b1356424cbcc88f710e6115c13f82a917de40da00bc005001a000c6b982ff1b59004e0058005001a000c6f18f571a9e0bac097813b1cde3da4009864b1e6200247d697db1192479c29b97f88027000c0058de3000a353c175813b1ed20c740068003111202bc9c4881d1336162c07480d4801700b424d8017004a004c005800500063214643803728362e24308823526fe16e42e680fa806f000c79880051a9e00347ab8037064600241f996991f5a48ec3758bdf0ed60c2a01bc003190e003402080ae805b005c0128013000a000cc3c832307e61f642b6802d0c2200dc37c87bf0d1609e201bc00b0fb217340128013000600ac64386110f061662016c96b002f00940098005001a000c016832300123d5c79896991f5a564400b402d804a004c00580031112276cc3c83130ff24c9425e84cf2bea1584a88806e804b000c1938699291a2224c3c87f92649004e0128323005609240058005000600b4012803701de004c005802b0492560c02685650c364bbc4b784bb07e6083cb5285fc806f004c012804d0dd2004c0158249001a00dc6cb8756806f002c0158249006e1734374973700260094191800d05d600ec05d822b04625aec2f58d9707e100ee2118005037a17340fd83c1005600ec1fb8af915c24a3458b403b8b9a00240de800d0bf622b45b285ed024500de0128323001600ac1248005000600b60f1803680270094191800b0056092400981e30075004e021800b000642140f882e9005a1ba4012802b049206f41f4839f07e60f8432d86690476004ca82858901ea0352021c043007a000c01283230472003412a800907661a1478995912a6d010e01e8003004a0c8c006825500120014817915b2bd61bac45489ba805b00940048323001600ac1249583001a000c24d802d041e00ec0f181f105d2095411c92ad07d60f5c13f81812736107401e8141239a40bc8ad86eb0efa2f7a01ec0050006357c69b83b31b6100ee0028003005600de01f967105b20832016c3f3004b560c015824900062224c3c820f0ff2187c179802505d2208c1cc84bd2d6e4ee2012c8890ff200ac124820f13b600346cb952480170034001802b049a002c0128327291a02ba012c00307b2556a00bc0050006353c00489bb1f59002e015824d000a000c65b81a7245a28e48af856d06460c9c24d96991e62192477f85811f2900160018017000a002c01b802d004a48b421e4025800a00dc016800b002e000c2d1800b002e012c0028037005a000c01580250086) (ReplayFast.packedGroup 4 0x4c0008889000e00340018011002e2114ae08263003e4ee40498695001e5f94a728541023a296a00bc889002220740058001000e00140018017210a00641ca83d680332224008881d000a001c000800b002e00f40b88003083a003400987f910420fa400a86f3137220c422c815907c25f9425886932c725ea423f8019023d005e0ac888910420f841f487f90056262c34a801d072a0af4bf284b10de6486cbd4945f0b62561a008c00b002600044448007025a00140068003048a01449c4817124ae25fc2c58be9076a025c001800d048a01444d5938904fe0af435d807100d207e41e78bac8017004c00088890ff2001c096800d00060044005824500a2009c93482bd0d760a3c00b80250fa1009e00680030279002e001802b1042207414b89970016268c34a8395057a26ac0ac817101665f9412986f309fa118c0164011802622243fc80030046208440e8297132e002c15e80108047000c00680ae8027001c011802700261a640188033006a059402440358006292c02382f900b500ce00980011352196c4fd839e8063009c0098699000226a432d800313f600341cf81ca8027008c003800d0006004a013c0230002040444487f9001a17ec0019413008a02d450a898511c617942f78cbf1a16223417e83bc8047000444480030056))) (q (ReplayFast.packedGroup 3 0x600188890002004c00580150022003c00b881d133600841d78dfb01ba04aa00bc8890ff2000c0058013001a09144c488230c3a01444e58007072a00440078015030d00460058013001a000c008802b00160054adb8013001a000c4cd864a802b002c0098007002a08f48b783d9001d0056c218006802309140178050801f003400186bb1c82420c4cd865e8017003c011800711120004009800b07d2003c008881d10421fe400b80150712262a00bc00711120004009800b07d2003c00886f3002e262c34a83952fc9005e0078013001a000c3254011800a003400188452b8205ec0b993b909de031a007c00b07d2) (q (ReplayFast.packedGroup 2 0x4139820f0012001c00180130032004400b91248033003c139820f000e001400180171b29004e007800b04e6083c003800d0006005c8414011801e083c11080070022004c00bc91507b1004e139800300263a1a00ac0b700522d2cbed4013801e046400340118172042a007c12b0017006c00083f300f9) (ReplayFast.packedGroup 1 0xb001a000c1398011000a0f640009082800b003c1078915000d00060008009000e04b40028003224a365485b801506463902008c00f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35704 : (runProg 6 (evenMask 217) (s35704,get4 s35704 0) p35704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h60 h64 h78 h87 h90 h91 h93 h94 h96 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3150 93) 109),Z7446,(R u1 Z3 1)⟩,⟨Z618,(R Z4774 u96 96),Z618,Z618⟩,⟨(R (R Z1596 u23 23) u29 29),(R (R Z5844 u60 60) u124 124),(R (R Z1596 u23 23) u29 29),(R (R Z1596 u23 23) u29 29)⟩,⟨(R u45 Z2330 45),Z6949,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z164,Z3385,Z7595,Z164⟩,⟨Z990,(R Z5015 u96 96),Z990,Z990⟩,⟨Z1887,(R Z6286 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2529 49),Z7124,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3675,Z7730,(R Z298 u78 78)⟩,⟨Z1107,(R Z5173 u78 78),Z1107,Z1107⟩,⟨Z2048,Z6682,Z2048,Z2048⟩,⟨Z2734,Z7274,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R Z4010 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1227,Z5487,Z1227,Z1227⟩,⟨Z2201,(R Z6828 u64 64),Z2201,Z2201⟩,⟨(R Z2865 u64 64),(R Z7358 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z3204 94),Z7479,(R u65 Z31 65)⟩,⟨Z724,Z4811,Z724,Z724⟩,⟨Z1731,Z5978,Z1731,Z1731⟩,⟨(R Z2381 u78 78),Z6977,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z185,Z3456,Z7636,Z185⟩,⟨Z1006,(R (R Z5055 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1956,Z6344,Z1956,Z1956⟩,⟨(R u49 Z2579 49),(R Z7181 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z341,Z3721,Z7763,Z341⟩,⟨Z1134,(R Z5189 u78 78),Z1134,Z1134⟩,⟨Z2064,(R Z6730 u64 64),Z2064,Z2064⟩,⟨Z2768,(R Z7297 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z500,(R (R Z4360 u60 60) u124 124),Z500,Z500⟩,⟨(R u26 Z1309 26),(R Z5756 u96 96),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2227 107),Z6870,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2881,(R Z7388 u16 16),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3263,Z7508,(R u65 Z64 65)⟩,⟨Z812,Z4878,Z812,Z812⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨Z2476,(R Z7000 u64 64),Z2476,Z2476⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R Z7672 u64 64),(R u65 Z227 65)⟩,⟨Z1028,(R Z5084 u78 78),Z1028,Z1028⟩,⟨Z1981,Z6450,Z1981,Z1981⟩,⟨(R Z2650 u60 60),Z7200,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z372,Z3794,(R Z7836 u64 64),Z372⟩,⟨(R u87 Z1183 87),Z5280,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2085,(R Z6768 u16 16),Z2085,Z2085⟩,⟨Z2785,(R Z7318 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u107 Z551 107),Z4624,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1413,(R Z5775 u96 96),Z1413,Z1413⟩,⟨(R u43 Z2246 43),Z6907,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2928 113),Z7409,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3325,Z7568,(R u65 Z117 65)⟩,⟨(R u26 Z894 26),(R Z4912 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1863,(R Z6236 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2511 113),(R Z7053 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z269,Z3614,Z7691,Z269⟩,⟨(R Z1065 u23 23),(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2006,Z6542,Z2006,Z2006⟩,⟨(R Z2679 u124 124),Z7236,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,⟨Z1201,(R Z5376 u96 96),Z1201,Z1201⟩,⟨Z2101,Z6794,Z2101,Z2101⟩,⟨(R u87 Z2828 87),(R Z7338 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z602,Z4745,Z602,Z602⟩,⟨(R u94 (R u93 Z1493 93) 94),Z5807,(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,⟨(R u45 Z2311 45),(R Z6930 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,Z7427,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3181 u30 30) u64 64),Z7450,(R u1 Z14 1)⟩,⟨(R u45 Z633 45),Z4779,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1618 87),(R (R Z5854 u60 60) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2334 45),Z6960,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z172,Z3393,Z7614,Z172⟩,⟨Z994,Z5023,Z994,Z994⟩,⟨(R u45 Z1892 45),Z6294,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2549 113),Z7158,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z318,Z3683,(R Z7747 u64 64),Z318⟩,⟨(R Z1121 u30 30),(R Z5177 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2052,(R Z6698 u64 64),Z2052,Z2052⟩,⟨Z2749,Z7279,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4177 u60 60) u78 78) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1233 87),Z5493,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2205,Z6837,Z2205,Z2205⟩,⟨Z2869,(R Z7372 u16 16),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3234 u64 64),(R Z7485 u64 64),(R u1 Z36 1)⟩,⟨(R Z749 u16 16),(R Z4861 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,Z6008,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6982,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z189,Z3463,Z7641,Z189⟩,⟨Z1016,(R Z5066 u78 78),Z1016,Z1016⟩,⟨Z1965,Z6402,Z1965,Z1965⟩,⟨(R u113 Z2604 113),(R Z7185 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3759,(R Z7768 u64 64),(R u87 Z346 87)⟩,⟨(R u94 Z1139 94),(R Z5198 u96 96),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2068,(R Z6748 u16 16),Z2068,Z2068⟩,⟨Z2773,(R Z7302 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R Z509 u90 90),(R Z4562 u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1316 26),(R Z5763 u96 96),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2232 107),(R Z6877 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2885,(R Z7392 u16 16),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3304,Z7520,(R u65 Z68 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4885,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u107 Z1819 107),(R Z6172 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2484,(R Z7021 u64 64),Z2484,Z2484⟩⟩,⟨⟨(R u65 Z237 65),Z3521,(R Z7677 u64 64),(R u65 Z237 65)⟩,⟨Z1032,(R Z5094 u78 78),Z1032,Z1032⟩,⟨Z1985,(R Z6490 u64 64),Z1985,Z1985⟩,⟨(R Z2654 u60 60),Z7216,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z379 u16 16),Z3810,(R Z7841 u64 64),(R Z379 u16 16)⟩,⟨(R u87 Z1188 87),Z5288,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2089,(R Z6774 u16 16),Z2089,Z2089⟩,⟨Z2795,(R Z7322 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z579,(R (R Z4683 u60 60) u124 124),Z579,Z579⟩,⟨(R u27 Z1418 27),(R Z5781 u96 96),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2269 107),Z6915,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2946,Z7413,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3337,Z7574,(R u65 Z127 65)⟩,⟨(R Z930 u90 90),(R Z4916 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1873,(R Z6246 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2515 113),(R Z7057 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z273,Z3618,Z7710,Z273⟩,⟨(R u87 Z1071 87),(R Z5159 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2021,Z6562,Z2021,Z2021⟩,⟨(R u49 Z2687 49),Z7242,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z395,Z3874,Z395,Z395⟩,⟨Z1215,(R Z5381 u96 96),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2834,(R (R Z7342 u16 16) u64 64),Z2834,Z2834⟩⟩,⟨⟨Z606,(R Z4752 u78 78),Z606,Z606⟩,⟨(R u94 (R u93 Z1498 93) 94),(R (R Z5825 u60 60) u124 124),(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,⟨(R u109 Z2315 109),Z6934,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3037 107),Z7432,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u94 Z3191 94),Z7466,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4791,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5863 u60 60) u124 124),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),Z6967,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z176,Z3399,Z7623,Z176⟩,⟨Z998,Z5036,Z998,Z998⟩,⟨(R u109 Z1925 109),Z6304,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2553 113),(R Z7169 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3691,Z7754,(R u87 Z329 87)⟩,⟨(R u94 Z1126 94),(R Z5181 u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2056,(R Z6715 u16 16),Z2056,Z2056⟩,⟨Z2756,Z7288,Z2756,Z2756⟩⟩,⟨⟨(R u26 Z469 26),(R Z4181 u78 78),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1240,(R (R Z5503 u60 60) u124 124),Z1240,Z1240⟩,⟨(R u43 Z2214 43),Z6844,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2873,(R Z7379 u16 16),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3238,Z7489,(R u1 Z40 1)⟩,⟨Z758,(R Z4866 u96 96),Z758,Z758⟩,⟨Z1771,(R Z6038 u16 16),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6991 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z193,Z3488,Z7647,Z193⟩,⟨Z1020,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1020,Z1020⟩,⟨Z1969,Z6422,Z1969,Z1969⟩,⟨(R u113 Z2614 113),Z7189,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z356,Z3763,(R Z7826 u64 64),Z356⟩,⟨(R u87 Z1175 87),(R Z5268 u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2077,Z6758,Z2077,Z2077⟩,⟨Z2777,(R (R Z7306 u16 16) u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4578 u60 60) u96 96) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u26 Z1323 26),(R Z5767 u96 96),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2237 107),(R Z6883 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2889,(R (R Z7397 u16 16) u64 64),Z2889,Z2889⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3315 u96 96) u124 124),Z7529,Z87⟩,⟨(R u49 (R u1 Z846 1) 49),Z4894,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,Z6186,Z1837,Z1837⟩,⟨(R u49 Z2491 49),Z7027,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z249,Z3545,(R Z7681 u64 64),Z249⟩,⟨Z1036,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1036,Z1036⟩,⟨Z1989,Z6506,Z1989,Z1989⟩,⟨Z2666,Z7225,Z2666,Z2666⟩⟩,⟨⟨Z383,Z3817,(R Z7845 u64 64),Z383⟩,⟨(R u87 Z1193 87),(R (R Z5295 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2093,Z6780,Z2093,Z2093⟩,⟨Z2815,(R Z7328 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4712 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1427 26),(R (R (R Z5787 u60 60) u96 96) u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2275 107),(R Z6919 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u26 Z2966 26),Z7418,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩⟩,⟨⟨⟨Z141,Z3357,Z7582,Z141⟩,⟨(R Z934 u90 90),(R (R Z4934 u60 60) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1878,(R Z6254 u16 16),Z1878,Z1878⟩,⟨(R u113 Z2521 113),Z7071,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3633,Z7718,Z285⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5164 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2028,Z6630,Z2028,Z2028⟩,⟨(R u113 Z2712 113),Z7250,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z399,Z3878,Z399,Z399⟩,⟨Z1219,(R (R Z5416 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2176,Z6814,Z2176,Z2176⟩,⟨Z2844,(R Z7349 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z610,(R Z4760 u78 78),Z610,Z610⟩,⟨(R u93 Z1518 93),(R (R Z5835 u60 60) u124 124),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2322 109),Z6940,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3108 45),Z7437,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 Z3199 94),Z7474,(R u65 Z25 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4804,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5870 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2358 109),Z6971,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z180,Z3451,(R Z7629 u64 64),Z180⟩,⟨Z1002,Z5046,Z1002,Z1002⟩,⟨Z1939,Z6312,Z1939,Z1939⟩,⟨(R u113 Z2557 113),(R Z7176 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3712,(R Z7758 u64 64),(R u87 Z334 87)⟩,⟨(R u94 Z1130 94),(R Z5185 u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2060,Z6721,Z2060,Z2060⟩,⟨Z2760,(R Z7293 u16 16),Z2760,Z2760⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4243 u60 60) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1254,(R (R Z5507 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u43 Z2223 43),(R Z6862 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2877,(R Z7384 u16 16),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3258,Z7501,(R u1 Z44 1)⟩,⟨Z775,Z4871,Z775,Z775⟩,⟨Z1778,Z6062,Z1778,Z1778⟩,⟨(R (R Z2458 u16 16) u64 64),Z6996,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3496,Z7663,(R u1 Z206 1)⟩,⟨Z1024,(R Z5080 u78 78),Z1024,Z1024⟩,⟨Z1975,Z6438,Z1975,Z1975⟩,⟨Z2628,Z7194,Z2628,Z2628⟩⟩,⟨⟨Z363,Z3769,(R Z7832 u64 64),Z363⟩,⟨(R u87 Z1179 87),(R Z5272 u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2081,(R Z6764 u16 16),Z2081,Z2081⟩,⟨Z2781,(R Z7310 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4586 u96 96),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1365 27),(R (R (R Z5771 u60 60) u96 96) u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2241 107),Z6902,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2893,Z7401,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,(R Z7556 u64 64),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4901 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,Z6226,Z1856,Z1856⟩,⟨(R u113 Z2507 113),(R Z7033 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3551,(R Z7686 u64 64),Z262⟩,⟨Z1041,(R (R Z5150 u78 78) u96 96),Z1041,Z1041⟩,⟨Z1993,Z6526,Z1993,Z1993⟩,⟨(R Z2675 u124 124),Z7231,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z387,Z3829,(R Z7850 u64 64),Z387⟩,⟨(R u87 Z1197 87),(R (R Z5310 u60 60) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2097,Z6787,Z2097,Z2097⟩,⟨(R u87 Z2820 87),(R Z7332 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z594,(R (R Z4727 u60 60) u124 124),Z594,Z594⟩,⟨(R (R (R (R Z1462 u90 90) u91 91) u96 96) u124 124),Z5792,(R (R (R (R Z1462 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1462 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2301 45),(R Z6925 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7422 u64 64),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z160,Z3375,Z7590,Z160⟩,⟨(R u87 Z969 87),(R (R Z4949 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1883,(R Z6274 u16 16),Z1883,Z1883⟩,⟨(R u49 Z2525 49),Z7089,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3653,(R Z7726 u64 64),(R Z294 u78 78)⟩,⟨Z1099,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1099,Z1099⟩,⟨Z2043,(R Z6652 u64 64),Z2043,Z2043⟩,⟨(R u113 Z2719 113),(R Z7256 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z404,Z3882,Z404,Z404⟩,⟨(R Z1223 u23 23),(R (R Z5478 u60 60) u124 124),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2196,Z6823,Z2196,Z2196⟩,⟨Z2852,(R Z7354 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z614,(R (R (R Z4765 u60 60) u78 78) u124 124),Z614,Z614⟩,⟨(R u27 Z1578 27),(R (R Z5840 u60 60) u124 124),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2326 109),Z6944,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7441,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 (R u93 Z3151 93) 109),Z7447,(R u1 Z4 1)⟩,⟨(R u45 Z622 45),Z4775,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z5847 u60 60) u124 124),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u45 Z2331 45),Z6955,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z165,Z3388,(R Z7596 u64 64),Z165⟩,⟨Z991,(R Z5017 u96 96),Z991,Z991⟩,⟨Z1888,(R Z6288 u16 16),Z1888,Z1888⟩,⟨(R u49 Z2530 49),Z7126,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3677,(R Z7731 u64 64),(R Z299 u78 78)⟩,⟨Z1108,(R Z5174 u78 78),Z1108,Z1108⟩,⟨Z2049,(R Z6686 u64 64),Z2049,Z2049⟩,⟨Z2745,Z7276,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4038 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1228 87),Z5490,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2202,Z6829,Z2202,Z2202⟩,⟨(R Z2866 u64 64),(R Z7359 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3205,(R Z7482 u64 64),(R u65 Z32 65)⟩,⟨(R Z746 u16 16),Z4812,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1742,Z5986,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6978,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z186,Z3458,Z7637,Z186⟩,⟨Z1007,(R Z5057 u78 78),Z1007,Z1007⟩,⟨Z1959,(R Z6346 u64 64),Z1959,Z1959⟩,⟨(R u49 Z2588 49),(R Z7182 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3735,Z7764,(R u87 Z342 87)⟩,⟨(R u94 Z1135 94),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2065,(R Z6732 u16 16),Z2065,Z2065⟩,⟨Z2770,(R Z7299 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4557 u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1310 26),(R Z5757 u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2228 107),Z6871,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2882,(R Z7389 u16 16),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3292,Z7510,(R u65 Z65 65)⟩,⟨Z821,Z4879,Z821,Z821⟩,⟨Z1784,(R Z6098 u64 64),Z1784,Z1784⟩,⟨Z2481,(R Z7015 u64 64),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z231 65),Z3506,Z7673,(R u65 Z231 65)⟩,⟨Z1029,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1029,Z1029⟩,⟨Z1982,Z6454,Z1982,Z1982⟩,⟨Z2651,(R Z7201 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R Z375 u16 16),Z3795,Z7837,(R Z375 u16 16)⟩,⟨(R u87 Z1184 87),Z5281,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2086,(R Z6769 u16 16),Z2086,Z2086⟩,⟨Z2786,(R (R Z7319 u16 16) u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4640 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 (R u26 Z1414 26) 27),(R (R (R Z5776 u60 60) u96 96) u124 124),(R u27 (R u26 Z1414 26) 27),(R u27 (R u26 Z1414 26) 27)⟩,⟨(R u43 Z2247 43),Z6910,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2934 113),(R Z7410 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3326,Z7570,(R u65 Z118 65)⟩,⟨Z906,(R Z4913 u78 78),Z906,Z906⟩,⟨Z1866,(R Z6238 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2512 113),(R Z7054 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3615,Z7693,Z270⟩,⟨(R Z1067 u29 29),(R (R Z5155 u78 78) u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2017,Z6550,Z2017,Z2017⟩,⟨(R Z2680 u124 124),(R Z7237 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z392,Z3866,Z392,Z392⟩,⟨Z1212,(R Z5377 u96 96),Z1212,Z1212⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6796,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2831 87),(R Z7339 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z603,Z4747,Z603,Z603⟩,⟨(R u94 (R u93 Z1494 93) 94),(R (R Z5815 u60 60) u124 124),(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,⟨(R u45 Z2312 45),(R (R Z6931 u16 16) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3011 43),Z7428,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3182 u30 30) u64 64),Z7451,(R u1 Z18 1)⟩,⟨(R u109 Z657 109),Z4780,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1630,(R (R Z5857 u60 60) u124 124),Z1630,Z1630⟩,⟨(R u45 Z2335 45),Z6961,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z173,Z3394,(R Z7617 u64 64),Z173⟩,⟨Z995,(R (R Z5026 u60 60) u124 124),Z995,Z995⟩,⟨(R u45 Z1904 45),Z6298,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2550 113),(R Z7162 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3684,Z7750,(R Z321 u23 23)⟩,⟨Z1122,(R Z5178 u78 78),Z1122,Z1122⟩,⟨Z2053,(R Z6700 u64 64),Z2053,Z2053⟩,⟨Z2750,Z7281,Z2750,Z2750⟩⟩,⟨⟨Z455,(R (R (R Z4178 u60 60) u78 78) u124 124),Z455,Z455⟩,⟨(R u87 Z1234 87),Z5495,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2206,(R Z6838 u64 64),Z2206,Z2206⟩,⟨Z2870,(R (R Z7376 u16 16) u64 64),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3235 u64 64),Z7486,(R u1 Z37 1)⟩,⟨Z752,(R Z4863 u96 96),Z752,Z752⟩,⟨Z1756,Z6022,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6986,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z190,Z3464,(R Z7642 u64 64),Z190⟩,⟨Z1017,(R Z5067 u78 78),Z1017,Z1017⟩,⟨Z1966,Z6406,Z1966,Z1966⟩,⟨(R u113 Z2605 113),(R Z7186 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z348,Z3760,(R Z7807 u64 64),Z348⟩,⟨Z1140,Z5203,Z1140,Z1140⟩,⟨Z2069,Z6752,Z2069,Z2069⟩,⟨Z2774,(R Z7303 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4574 u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1317 26),(R Z5764 u96 96),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2233 107),Z6879,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2886,(R Z7393 u16 16),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3312 u96 96) u124 124),Z7525,(R u65 Z69 65)⟩,⟨(R Z828 u96 96),(R (R Z4886 u60 60) u124 124),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u107 Z1828 107),Z6174,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2485,Z7022,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z239 65),Z3524,Z7678,(R u65 Z239 65)⟩,⟨Z1033,(R Z5095 u78 78),Z1033,Z1033⟩,⟨Z1986,(R Z6492 u64 64),Z1986,Z1986⟩,⟨Z2660,Z7217,Z2660,Z2660⟩⟩,⟨⟨Z380,Z3811,(R Z7842 u64 64),Z380⟩,⟨(R u87 Z1189 87),(R (R Z5289 u60 60) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2090,(R Z6775 u16 16),Z2090,Z2090⟩,⟨Z2804,(R Z7325 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4684 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1419 27),(R Z5782 u96 96),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2270 107),(R Z6916 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u26 Z2953 26),Z7415,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3351,Z7576,(R u65 Z128 65)⟩,⟨(R Z931 u90 90),(R (R (R Z4918 u60 60) u78 78) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1875,(R Z6248 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2516 113),(R Z7058 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z276,Z3619,(R Z7711 u64 64),Z276⟩,⟨(R u93 Z1076 93),(R Z5160 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2022,Z6564,Z2022,Z2022⟩,⟨(R u49 Z2688 49),Z7244,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z396,Z3875,Z396,Z396⟩,⟨Z1216,Z5384,Z1216,Z1216⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6806,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,(R Z7343 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z607,(R Z4753 u78 78),Z607,Z607⟩,⟨(R u94 (R u93 Z1499 93) 94),Z5828,(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,⟨(R u109 Z2316 109),Z6935,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3042 107),(R Z7433 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u94 Z3193 94),(R Z7467 u64 64),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4793,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5866 u60 60) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2339 45),Z6968,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z177,Z3432,(R Z7626 u64 64),Z177⟩,⟨Z999,(R (R Z5039 u60 60) u124 124),Z999,Z999⟩,⟨(R u109 Z1930 109),Z6306,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2554 113),(R Z7173 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,Z3707,Z7755,Z331⟩,⟨Z1127,(R Z5182 u78 78),Z1127,Z1127⟩,⟨Z2057,Z6716,Z2057,Z2057⟩,⟨Z2757,(R Z7289 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z470,(R Z4183 u78 78),Z470,Z470⟩,⟨Z1243,Z5504,Z1243,Z1243⟩,⟨(R u43 Z2217 43),Z6846,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2874,(R Z7381 u16 16),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3239,Z7491,(R u1 Z41 1)⟩,⟨Z772,(R Z4867 u96 96),Z772,Z772⟩,⟨Z1772,Z6042,Z1772,Z1772⟩,⟨Z2435,Z6993,Z2435,Z2435⟩⟩,⟨⟨Z194,Z3489,Z7648,Z194⟩,⟨Z1021,(R Z5071 u78 78),Z1021,Z1021⟩,⟨Z1970,Z6426,Z1970,Z1970⟩,⟨(R u113 Z2616 113),Z7190,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,Z3764,Z7828,Z357⟩,⟨(R u87 Z1176 87),(R Z5269 u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2078,Z6760,Z2078,Z2078⟩,⟨Z2778,(R Z7307 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4579 u60 60) u96 96) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1327 26),(R Z5768 u96 96),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2238 107),Z6891,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2890,Z7398,Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3316 u96 96) u124 124),(R Z7530 u64 64),Z88⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4895 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1849,Z6194,Z1849,Z1849⟩,⟨(R u49 Z2495 49),(R Z7030 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z251,Z3546,Z7682,Z251⟩,⟨Z1038,(R Z5100 u78 78),Z1038,Z1038⟩,⟨Z1990,Z6514,Z1990,Z1990⟩,⟨Z2667,(R Z7226 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z384,Z3818,(R Z7847 u64 64),Z384⟩,⟨(R u87 Z1194 87),(R (R Z5300 u60 60) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2094,Z6782,Z2094,Z2094⟩,⟨Z2816,(R Z7329 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4724 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,Z5789,Z1430,Z1430⟩,⟨(R u107 Z2277 107),(R Z6920 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2978,Z7419,Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z146,Z3359,Z7584,Z146⟩,⟨Z936,(R Z4942 u96 96),Z936,Z936⟩,⟨Z1879,(R Z6256 u16 16),Z1879,Z1879⟩,⟨Z2522,Z7072,Z2522,Z2522⟩⟩,⟨⟨Z286,Z3635,Z7721,Z286⟩,⟨Z1095,(R Z5165 u78 78),Z1095,Z1095⟩,⟨Z2032,Z6638,Z2032,Z2032⟩,⟨(R u113 Z2713 113),Z7251,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z400,Z3879,Z400,Z400⟩,⟨Z1220,(R (R (R Z5470 u60 60) u96 96) u124 124),Z1220,Z1220⟩,⟨Z2177,(R Z6817 u64 64),Z2177,Z2177⟩,⟨Z2846,(R Z7350 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z611,(R Z4761 u78 78),Z611,Z611⟩,⟨(R u94 (R u93 Z1554 93) 94),(R (R Z5836 u60 60) u124 124),(R u94 (R u93 Z1554 93) 94),(R u94 (R u93 Z1554 93) 94)⟩,⟨(R u109 Z2323 109),Z6941,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3113 45),Z7438,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u94 Z3200 94),Z7475,(R u65 Z27 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4805,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5872 u60 60) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),Z6972,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z182,Z3452,(R Z7631 u64 64),Z182⟩,⟨Z1003,(R (R Z5048 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1943,Z6334,Z1943,Z1943⟩,⟨(R u113 Z2558 113),(R Z7177 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z335,Z3713,Z7759,Z335⟩,⟨Z1131,(R Z5186 u78 78),Z1131,Z1131⟩,⟨Z2061,Z6724,Z2061,Z2061⟩,⟨Z2762,(R Z7294 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4244 u60 60) u124 124),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u27 (R u26 Z1258 26) 27),(R Z5753 u96 96),(R u27 (R u26 Z1258 26) 27),(R u27 (R u26 Z1258 26) 27)⟩,⟨(R u43 Z2224 43),Z6863,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R Z7385 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3260,Z7502,(R u1 Z45 1)⟩,⟨Z776,Z4872,Z776,Z776⟩,⟨Z1779,Z6074,Z1779,Z1779⟩,⟨(R (R Z2459 u16 16) u64 64),Z6997,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,(R Z7666 u64 64),(R u65 Z221 65)⟩,⟨Z1025,(R Z5081 u78 78),Z1025,Z1025⟩,⟨Z1976,Z6442,Z1976,Z1976⟩,⟨Z2640,Z7195,Z2640,Z2640⟩⟩,⟨⟨Z365,Z3773,Z7833,Z365⟩,⟨(R u87 Z1180 87),(R (R (R Z5274 u60 60) u96 96) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2082,(R Z6765 u16 16),Z2082,Z2082⟩,⟨Z2782,(R Z7313 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u107 Z542 107),Z4592,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1371 27),(R Z5772 u96 96),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2242,Z6904,Z2242,Z2242⟩,⟨(R u49 Z2902 49),Z7405,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,(R Z7560 u64 64),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4902 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,(R Z6230 u64 64),Z1858,Z1858⟩,⟨(R u113 Z2508 113),(R Z7035 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3572,(R Z7687 u64 64),Z263⟩,⟨Z1042,(R (R Z5151 u78 78) u96 96),Z1042,Z1042⟩,⟨Z1994,Z6528,Z1994,Z1994⟩,⟨(R Z2676 u124 124),Z7232,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z388,Z3830,(R Z7851 u64 64),Z388⟩,⟨(R u87 Z1198 87),(R (R Z5311 u60 60) u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2098,Z6788,Z2098,Z2098⟩,⟨Z2821,(R Z7333 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z596,(R (R Z4728 u60 60) u124 124),Z596,Z596⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),Z5797,(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6926 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7423,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z161,Z3378,Z7591,Z161⟩,⟨(R u87 Z981 87),Z4957,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1884,(R Z6276 u16 16),Z1884,Z1884⟩,⟨(R u49 Z2526 49),Z7097,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3654,Z7727,(R Z295 u78 78)⟩,⟨Z1101,(R Z5170 u78 78),Z1101,Z1101⟩,⟨Z2044,Z6658,Z2044,Z2044⟩,⟨(R u113 Z2720 113),Z7270,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z405,Z3884,Z405,Z405⟩,⟨(R Z1224 u23 23),Z5484,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2197,Z6824,Z2197,Z2197⟩,⟨Z2853,(R Z7355 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z615,(R Z4766 u78 78),Z615,Z615⟩,⟨(R u27 Z1579 27),Z5841,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2327 109),(R Z6945 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3143 109),Z7442,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3158,Z7448,(R u1 Z8 1)⟩,⟨(R u45 Z625 45),Z4776,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R (R Z5850 u60 60) u124 124),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u45 Z2332 45),(R Z6958 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z166,Z3390,Z7608,Z166⟩,⟨Z992,(R (R (R Z5018 u60 60) u96 96) u124 124),Z992,Z992⟩,⟨Z1889,(R (R Z6290 u16 16) u64 64),Z1889,Z1889⟩,⟨(R u49 Z2531 49),Z7133,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3680,(R Z7732 u64 64),Z300⟩,⟨Z1111,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1111,Z1111⟩,⟨Z2050,Z6694,Z2050,Z2050⟩,⟨Z2746,(R Z7277 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4040 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1230 87),(R (R Z5491 u60 60) u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2203,Z6833,Z2203,Z2203⟩,⟨Z2867,(R Z7360 u16 16),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3211,Z7483,(R u65 Z34 65)⟩,⟨(R Z747 u16 16),(R Z4859 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1743,Z5990,Z1743,Z1743⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6980,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z187,Z3460,Z7638,Z187⟩,⟨Z1008,(R Z5064 u78 78),Z1008,Z1008⟩,⟨Z1962,(R Z6348 u64 64),Z1962,Z1962⟩,⟨(R u113 Z2602 113),(R Z7183 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3756,(R Z7765 u64 64),(R u87 Z343 87)⟩,⟨(R u94 Z1136 94),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2066,Z6742,Z2066,Z2066⟩,⟨Z2771,(R Z7300 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R Z507 u78 78),(R Z4558 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1311 26),(R (R (R Z5758 u60 60) u96 96) u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2229 107),Z6872,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2883,(R Z7390 u16 16),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3293,(R Z7511 u64 64),(R u65 Z66 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4880 u60 60) u124 124),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u43 Z1789 43),(R Z6100 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2482,Z7016,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z232 65),Z3517,Z7674,(R u65 Z232 65)⟩,⟨Z1030,(R Z5086 u78 78),Z1030,Z1030⟩,⟨Z1983,Z6466,Z1983,Z1983⟩,⟨(R Z2652 u60 60),Z7203,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z3799,Z7838,(R Z377 u16 16)⟩,⟨(R u87 Z1186 87),(R (R Z5282 u60 60) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2087,(R Z6772 u16 16),Z2087,Z2087⟩,⟨Z2787,(R Z7320 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4664 u60 60) u124 124),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 (R u26 Z1415 26) 27),(R Z5779 u96 96),(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R u43 Z2249 43),Z6911,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2937 113),Z7411,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3327,Z7571,(R u65 Z125 65)⟩,⟨Z922,(R Z4914 u78 78),Z922,Z922⟩,⟨Z1867,(R Z6242 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2513 113),(R Z7055 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z271,Z3616,Z7695,Z271⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z5156 u78 78) u96 96),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2018,Z6554,Z2018,Z2018⟩,⟨Z2681,Z7238,Z2681,Z2681⟩⟩,⟨⟨Z393,Z3868,Z393,Z393⟩,⟨Z1213,(R Z5378 u96 96),Z1213,Z1213⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6800,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2832 87),(R Z7340 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z604,(R (R Z4748 u60 60) u124 124),Z604,Z604⟩,⟨(R u94 (R u93 Z1495 93) 94),Z5818,(R u94 (R u93 Z1495 93) 94),(R u94 (R u93 Z1495 93) 94)⟩,⟨(R u109 Z2313 109),Z6932,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3016 43),Z7429,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3184 u30 30) u64 64),(R Z7452 u64 64),(R u65 Z19 65)⟩,⟨(R u109 Z659 109),(R (R Z4781 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5860 u60 60) u124 124),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2336 45),Z6964,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z174,Z3395,Z7619,Z174⟩,⟨Z996,Z5030,Z996,Z996⟩,⟨(R u109 Z1918 109),Z6300,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2551 113),(R Z7166 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3686,Z7752,(R Z323 u23 23)⟩,⟨(R u94 Z1123 94),(R Z5179 u78 78),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2054,(R Z6710 u64 64),Z2054,Z2054⟩,⟨Z2754,(R Z7282 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z459,(R (R (R Z4179 u60 60) u78 78) u124 124),Z459,Z459⟩,⟨(R u87 Z1237 87),(R (R Z5496 u60 60) u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2212 43),Z6842,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2871,(R Z7377 u16 16),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3236 u64 64),(R Z7487 u64 64),(R u1 Z38 1)⟩,⟨Z753,(R Z4864 u96 96),Z753,Z753⟩,⟨Z1768,(R Z6026 u64 64),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6988,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z191,Z3465,Z7644,Z191⟩,⟨Z1018,(R Z5068 u78 78),Z1018,Z1018⟩,⟨Z1967,Z6410,Z1967,Z1967⟩,⟨(R u113 Z2612 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z3761,Z7819,Z353⟩,⟨(R u94 Z1141 94),(R (R Z5205 u60 60) u124 124),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2072,Z6753,Z2072,Z2072⟩,⟨Z2775,(R Z7304 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4575 u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1321 26),(R (R (R Z5765 u60 60) u96 96) u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2234 107),(R Z6880 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2887,(R (R Z7394 u16 16) u64 64),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3313 u96 96) u124 124),Z7526,(R u65 Z70 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4887,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u107 Z1830 107),Z6178,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2486,Z7023,Z2486,Z2486⟩⟩,⟨⟨Z244,Z3525,Z7679,Z244⟩,⟨Z1034,(R Z5096 u78 78),Z1034,Z1034⟩,⟨Z1987,Z6494,Z1987,Z1987⟩,⟨Z2661,Z7221,Z2661,Z2661⟩⟩,⟨⟨Z381,Z3813,Z7843,Z381⟩,⟨(R u87 Z1190 87),Z5293,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2091,(R Z6777 u16 16),Z2091,Z2091⟩,⟨(R Z2809 u23 23),(R Z7326 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4700 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1424 26),(R (R (R Z5783 u60 60) u96 96) u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2272 107),(R Z6917 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u26 Z2964 26),Z7416,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,(R Z7577 u64 64),(R u65 Z130 65)⟩,⟨Z932,(R Z4919 u78 78),Z932,Z932⟩,⟨Z1876,(R Z6250 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2518 113),(R Z7062 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z277,Z3620,Z7714,Z277⟩,⟨(R u93 Z1077 93),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2025,(R Z6566 u64 64),Z2025,Z2025⟩,⟨(R u49 Z2694 49),Z7246,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z397,Z3876,Z397,Z397⟩,⟨Z1217,Z5391,Z1217,Z1217⟩,⟨Z2155,Z6808,Z2155,Z2155⟩,⟨Z2841,(R Z7347 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z608,(R (R Z4758 u78 78) u96 96),Z608,Z608⟩,⟨(R u94 (R u93 Z1500 93) 94),(R (R Z5829 u60 60) u124 124),(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,⟨(R u109 Z2317 109),Z6936,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7434,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3195,Z7470,(R u65 Z23 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4794,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5867 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z6969,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z178,Z3433,Z7627,Z178⟩,⟨Z1000,Z5043,Z1000,Z1000⟩,⟨(R u109 Z1931 109),Z6308,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2555 113),(R Z7174 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3708,Z7756,(R u87 Z332 87)⟩,⟨Z1128,(R Z5183 u78 78),Z1128,Z1128⟩,⟨Z2058,Z6718,Z2058,Z2058⟩,⟨Z2758,(R Z7291 u64 64),Z2758,Z2758⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4241 u60 60) u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1246,Z5505,Z1246,Z1246⟩,⟨(R u43 Z2221 43),(R Z6847 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2875,(R (R Z7382 u16 16) u64 64),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3244,Z7497,(R u1 Z42 1)⟩,⟨Z773,Z4868,Z773,Z773⟩,⟨Z1774,Z6050,Z1774,Z1774⟩,⟨(R Z2456 u64 64),Z6994,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3491,Z7650,(R u1 Z195 1)⟩,⟨Z1022,(R Z5072 u78 78),Z1022,Z1022⟩,⟨Z1972,Z6430,Z1972,Z1972⟩,⟨(R u113 Z2617 113),Z7191,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z3765,(R Z7829 u64 64),Z359⟩,⟨(R u87 Z1177 87),(R Z5270 u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2079,Z6762,Z2079,Z2079⟩,⟨Z2779,(R Z7308 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4580 u60 60) u96 96) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u27 Z1361 27),(R Z5769 u96 96),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2239 107),(R Z6900 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2891,Z7399,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,(R Z7551 u64 64),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4898 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1850,Z6206,Z1850,Z1850⟩,⟨(R u49 Z2505 49),Z7031,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z258,Z3547,Z7683,Z258⟩,⟨Z1039,(R (R Z5148 u78 78) u96 96),Z1039,Z1039⟩,⟨Z1991,Z6518,Z1991,Z1991⟩,⟨Z2670,Z7227,Z2670,Z2670⟩⟩,⟨⟨Z385,Z3825,(R Z7848 u64 64),Z385⟩,⟨(R u87 Z1195 87),(R (R Z5304 u60 60) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2095,Z6783,Z2095,Z2095⟩,⟨(R u87 Z2817 87),(R Z7330 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z592,(R (R Z4725 u60 60) u124 124),Z592,Z592⟩,⟨(R (R (R Z1460 u90 90) u91 91) u96 96),Z5790,(R (R (R Z1460 u90 90) u91 91) u96 96),(R (R (R Z1460 u90 90) u91 91) u96 96)⟩,⟨(R u45 Z2299 45),(R Z6921 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,Z7420,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z158,Z3372,Z7586,Z158⟩,⟨(R Z959 u23 23),Z4944,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1880,(R Z6266 u16 16),Z1880,Z1880⟩,⟨(R u49 Z2523 49),Z7080,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,Z3639,(R Z7722 u64 64),Z289⟩,⟨Z1096,(R Z5166 u78 78),Z1096,Z1096⟩,⟨Z2038,Z6646,Z2038,Z2038⟩,⟨(R u113 Z2714 113),Z7253,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z402,Z3880,Z402,Z402⟩,⟨Z1221,Z5473,Z1221,Z1221⟩,⟨Z2178,Z6818,Z2178,Z2178⟩,⟨Z2847,(R Z7351 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z612,(R Z4763 u78 78),Z612,Z612⟩,⟨(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),Z5838,(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96)⟩,⟨(R u109 Z2324 109),Z6942,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3134 109),Z7439,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u94 Z3202 94),Z7477,(R u65 Z28 65)⟩,⟨(R Z696 u30 30),Z4809,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5966 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2361 109),Z6975,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z183,Z3454,(R Z7632 u64 64),Z183⟩,⟨Z1004,(R (R Z5051 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1953,Z6336,Z1953,Z1953⟩,⟨Z2574,(R Z7178 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u87 Z336 87),Z3715,Z7761,(R u87 Z336 87)⟩,⟨(R u94 Z1132 94),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2062,Z6725,Z2062,Z2062⟩,⟨Z2763,(R Z7295 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4304 u60 60) u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1299 93),(R Z5754 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2225 43),(R Z6868 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2879,(R Z7386 u16 16),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3261,Z7506,(R u65 Z62 65)⟩,⟨Z808,(R (R Z4873 u60 60) u124 124),Z808,Z808⟩,⟨Z1780,Z6078,Z1780,Z1780⟩,⟨(R (R Z2460 u16 16) u64 64),Z6998,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3500,Z7669,(R u65 Z225 65)⟩,⟨Z1026,(R Z5082 u78 78),Z1026,Z1026⟩,⟨Z1979,(R Z6446 u64 64),Z1979,Z1979⟩,⟨Z2647,Z7196,Z2647,Z2647⟩⟩,⟨⟨Z366,Z3774,Z7834,Z366⟩,⟨(R u87 Z1181 87),(R Z5276 u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2083,(R Z6766 u16 16),Z2083,Z2083⟩,⟨Z2783,(R Z7315 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z545 107),Z4596,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1384 27),(R Z5773 u96 96),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2243 43),Z6905,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2921 113),Z7406,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3321,(R Z7563 u64 64),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4904 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,(R Z6232 u64 64),Z1859,Z1859⟩,⟨(R u113 Z2509 113),(R Z7036 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3608,Z7689,Z267⟩,⟨(R (R Z1063 u23 23) u29 29),(R (R Z5152 u78 78) u96 96),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1995,(R Z6530 u64 64),Z1995,Z1995⟩,⟨Z2677,Z7233,Z2677,Z2677⟩⟩,⟨⟨Z389,Z3831,(R Z7852 u64 64),Z389⟩,⟨(R u87 Z1199 87),(R (R Z5324 u60 60) u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2099,Z6789,Z2099,Z2099⟩,⟨(R u87 Z2822 87),(R Z7336 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z597,Z4736,Z597,Z597⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),Z5798,(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2309 45),(R Z6927 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2997 u90 90),Z7424,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨Z162,Z3380,Z7592,Z162⟩,⟨(R Z986 u91 91),(R (R Z4963 u60 60) u124 124),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1885,(R Z6278 u16 16),Z1885,Z1885⟩,⟨(R u49 Z2527 49),(R Z7106 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z296,Z3671,Z7728,Z296⟩,⟨Z1102,(R Z5171 u78 78),Z1102,Z1102⟩,⟨Z2046,(R Z6670 u64 64),Z2046,Z2046⟩,⟨(R u113 Z2726 113),(R Z7271 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨(R Z1225 u23 23),(R (R Z5485 u60 60) u124 124),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2199,Z6825,Z2199,Z2199⟩,⟨Z2856,(R Z7356 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z616,(R Z4767 u78 78),Z616,Z616⟩,⟨Z1582,Z5842,Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z6946,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3145 109),(R Z7443 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3180 u30 30) u64 64),Z7449,(R u1 Z11 1)⟩,⟨(R u45 Z631 45),Z4777,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1614 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2333 45),Z6959,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z167,Z3392,Z7612,Z167⟩,⟨Z993,Z5021,Z993,Z993⟩,⟨Z1890,(R (R Z6292 u16 16) u64 64),Z1890,Z1890⟩,⟨(R u49 Z2532 49),(R Z7136 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z309,Z3682,Z7746,Z309⟩,⟨Z1114,(R Z5176 u78 78),Z1114,Z1114⟩,⟨Z2051,Z6696,Z2051,Z2051⟩,⟨Z2748,Z7278,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4112 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1231 87),Z5492,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2204,Z6835,Z2204,Z2204⟩,⟨Z2868,(R (R Z7361 u16 16) u64 64),Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z35,(R Z3232 u64 64),Z7484,Z35⟩,⟨(R Z748 u16 16),(R Z4860 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,Z6006,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6981 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z188,Z3462,Z7639,Z188⟩,⟨Z1009,(R Z5065 u78 78),Z1009,Z1009⟩,⟨Z1964,Z6350,Z1964,Z1964⟩,⟨(R u113 Z2603 113),(R Z7184 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3758,(R Z7767 u64 64),(R u87 Z345 87)⟩,⟨(R u94 Z1138 94),(R Z5192 u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2067,(R Z6747 u64 64),Z2067,Z2067⟩,⟨Z2772,(R Z7301 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4559 u96 96),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1315 26),(R Z5761 u96 96),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2230 107),(R Z6873 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2884,(R (R Z7391 u16 16) u64 64),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3298,Z7512,(R u65 Z67 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4884,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u107 Z1815 107),(R Z6170 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2483,Z7018,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z233 65),Z3519,Z7675,(R u65 Z233 65)⟩,⟨Z1031,(R Z5087 u78 78),Z1031,Z1031⟩,⟨Z1984,Z6486,Z1984,Z1984⟩,⟨(R Z2653 u60 60),Z7215,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z3800,(R Z7839 u64 64),(R Z378 u16 16)⟩,⟨(R u87 Z1187 87),Z5287,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2088,(R Z6773 u16 16),Z2088,Z2088⟩,⟨Z2789,(R Z7321 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z565,(R (R Z4681 u60 60) u124 124),Z565,Z565⟩,⟨(R u27 (R u26 Z1416 26) 27),(R (R (R Z5780 u60 60) u96 96) u124 124),(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R u43 Z2251 43),Z6913,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2942,Z7412,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,Z7573,(R u65 Z126 65)⟩,⟨Z925,(R Z4915 u78 78),Z925,Z925⟩,⟨Z1869,(R Z6244 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2514 113),(R Z7056 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z272,Z3617,(R Z7696 u64 64),Z272⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5158 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2020,Z6556,Z2020,Z2020⟩,⟨(R u49 Z2682 49),Z7240,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z394,Z3873,Z394,Z394⟩,⟨Z1214,(R (R (R Z5379 u60 60) u96 96) u124 124),Z1214,Z1214⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6801,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2833 87),(R Z7341 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z605,(R Z4751 u78 78),Z605,Z605⟩,⟨(R u94 (R u93 Z1497 93) 94),Z5819,(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,⟨(R u109 Z2314 109),Z6933,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7430,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u94 Z3188 94),Z7464,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4789 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5861 u60 60) u124 124),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2337 45),Z6966,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z175,Z3397,(R Z7622 u64 64),Z175⟩,⟨Z997,(R (R Z5033 u60 60) u124 124),Z997,Z997⟩,⟨(R u109 Z1924 109),Z6302,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2552 113),Z7168,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,Z3688,(R Z7753 u64 64),Z328⟩,⟨Z1124,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1124,Z1124⟩,⟨Z2055,(R Z6712 u64 64),Z2055,Z2055⟩,⟨Z2755,(R Z7286 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R u26 Z465 26),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1239,(R (R Z5500 u60 60) u124 124),Z1239,Z1239⟩,⟨(R u43 Z2213 43),Z6843,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,(R Z7378 u16 16),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3237,(R Z7488 u64 64),(R u1 Z39 1)⟩,⟨Z755,(R (R (R Z4865 u60 60) u96 96) u124 124),Z755,Z755⟩,⟨Z1770,Z6034,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6990,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z192,Z3467,Z7646,Z192⟩,⟨Z1019,(R Z5069 u78 78),Z1019,Z1019⟩,⟨Z1968,Z6418,Z1968,Z1968⟩,⟨(R u113 Z2613 113),Z7188,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z3762,(R Z7822 u64 64),Z354⟩,⟨Z1144,(R (R Z5219 u60 60) u124 124),Z1144,Z1144⟩,⟨Z2076,Z6754,Z2076,Z2076⟩,⟨Z2776,(R Z7305 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z512,(R (R (R Z4577 u60 60) u96 96) u124 124),Z512,Z512⟩,⟨(R u26 Z1322 26),(R Z5766 u96 96),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2236 107),(R Z6882 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2888,(R (R Z7396 u16 16) u64 64),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3314 u96 96),Z7527,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4891 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z6182,Z1833,Z1833⟩,⟨(R u49 Z2490 49),(R Z7026 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3528,Z7680,Z247⟩,⟨Z1035,(R Z5098 u78 78),Z1035,Z1035⟩,⟨Z1988,Z6496,Z1988,Z1988⟩,⟨Z2664,Z7223,Z2664,Z2664⟩⟩,⟨⟨Z382,Z3816,Z7844,Z382⟩,⟨(R u87 Z1192 87),Z5294,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2092,(R (R Z6778 u16 16) u64 64),Z2092,Z2092⟩,⟨(R Z2810 u23 23),(R Z7327 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4710 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1425 26),(R (R (R Z5786 u60 60) u96 96) u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2273 107),(R Z6918 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u26 Z2965 26),Z7417,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩⟩,⟨⟨⟨Z139,Z3353,Z7578,Z139⟩,⟨(R Z933 u90 90),(R Z4920 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1877,(R Z6252 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2519 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z3632,Z7716,Z283⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5163 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2026,(R Z6568 u64 64),Z2026,Z2026⟩,⟨(R u113 Z2708 113),(R Z7247 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z398,Z3877,Z398,Z398⟩,⟨Z1218,(R (R Z5409 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2175,Z6812,Z2175,Z2175⟩,⟨Z2843,(R Z7348 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z609,(R Z4759 u78 78),Z609,Z609⟩,⟨(R u94 (R u93 Z1501 93) 94),(R (R Z5832 u60 60) u124 124),(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,⟨(R u109 Z2319 109),Z6939,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,Z7436,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 Z3197 94),(R Z7473 u64 64),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),Z4795,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5869 u60 60) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6970 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z179,Z3434,Z7628,Z179⟩,⟨Z1001,(R (R Z5044 u60 60) u124 124),Z1001,Z1001⟩,⟨(R u109 Z1936 109),Z6310,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2556 113),(R Z7175 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z333,Z3710,Z7757,Z333⟩,⟨(R u94 Z1129 94),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2059,Z6719,Z2059,Z2059⟩,⟨Z2759,(R Z7292 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z472,(R (R Z4242 u60 60) u124 124),Z472,Z472⟩,⟨(R Z1253 u96 96),(R (R Z5506 u60 60) u124 124),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u43 Z2222 43),Z6857,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2876,(R Z7383 u16 16),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3246,(R Z7500 u64 64),(R u1 Z43 1)⟩,⟨Z774,Z4870,Z774,Z774⟩,⟨Z1775,Z6058,Z1775,Z1775⟩,⟨(R Z2457 u16 16),Z6995,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z200 1),Z3495,(R Z7651 u64 64),(R u1 Z200 1)⟩,⟨Z1023,(R (R Z5078 u78 78) u96 96),Z1023,Z1023⟩,⟨Z1973,Z6434,Z1973,Z1973⟩,⟨Z2626,Z7192,Z2626,Z2626⟩⟩,⟨⟨Z360,Z3767,(R Z7831 u64 64),Z360⟩,⟨(R u87 Z1178 87),(R Z5271 u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2080,(R Z6763 u64 64),Z2080,Z2080⟩,⟨Z2780,(R Z7309 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4582 u96 96),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1362 27),(R Z5770 u96 96),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2240 107),(R Z6901 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2892,Z7400,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,Z7552,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4899,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,Z6218,Z1853,Z1853⟩,⟨(R u113 Z2506 113),Z7032,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3550,(R Z7684 u64 64),Z261⟩,⟨Z1040,(R (R Z5149 u78 78) u96 96),Z1040,Z1040⟩,⟨Z1992,Z6520,Z1992,Z1992⟩,⟨Z2673,Z7228,Z2673,Z2673⟩⟩,⟨⟨Z386,Z3827,Z7849,Z386⟩,⟨(R u87 Z1196 87),(R (R Z5307 u60 60) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2096,Z6786,Z2096,Z2096⟩,⟨Z2818,(R (R Z7331 u16 16) u64 64),Z2818,Z2818⟩⟩,⟨⟨Z593,(R (R Z4726 u60 60) u124 124),Z593,Z593⟩,⟨(R (R (R (R Z1461 u90 90) u91 91) u96 96) u124 124),Z5791,(R (R (R (R Z1461 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1461 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2300 45),(R Z6922 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z2994 u90 90) u124 124),Z7421,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z159,Z3373,(R Z7587 u64 64),Z159⟩,⟨(R u87 Z968 87),Z4946,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1882,(R Z6270 u16 16),Z1882,Z1882⟩,⟨(R u49 Z2524 49),(R Z7081 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,Z3641,Z7723,Z292⟩,⟨Z1098,(R Z5167 u78 78),Z1098,Z1098⟩,⟨Z2041,(R Z6650 u64 64),Z2041,Z2041⟩,⟨(R u113 Z2718 113),Z7255,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z403,Z3881,Z403,Z403⟩,⟨(R Z1222 u23 23),Z5475,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2180,Z6819,Z2180,Z2180⟩,⟨Z2850,(R (R Z7352 u16 16) u64 64),Z2850,Z2850⟩⟩,⟨⟨Z613,(R Z4764 u78 78),Z613,Z613⟩,⟨Z1572,Z5839,Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z6943,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3139 109),Z7440,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u94 Z3203 94),(R Z7478 u64 64),(R u65 Z30 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4810 u60 60) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5970,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2363 109),Z6976,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z184,Z3455,Z7633,Z184⟩,⟨Z1005,(R (R Z5054 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1955,Z6342,Z1955,Z1955⟩,⟨(R u49 Z2576 49),(R Z7180 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3719,(R Z7762 u64 64),(R u87 Z340 87)⟩,⟨Z1133,(R Z5188 u78 78),Z1133,Z1133⟩,⟨Z2063,Z6727,Z2063,Z2063⟩,⟨Z2764,(R Z7296 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z489,(R (R Z4357 u60 60) u124 124),Z489,Z489⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5755 u96 96),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2226 107),Z6869,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2880,(R (R Z7387 u16 16) u64 64),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3262,Z7507,(R u65 Z63 65)⟩,⟨Z810,Z4876,Z810,Z810⟩,⟨Z1781,Z6086,Z1781,Z1781⟩,⟨Z2475,Z6999,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z226 65),Z3501,Z7671,(R u65 Z226 65)⟩,⟨Z1027,(R Z5083 u78 78),Z1027,Z1027⟩,⟨Z1980,(R Z6448 u64 64),Z1980,Z1980⟩,⟨(R Z2649 u60 60),Z7198,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z369,Z3793,Z7835,Z369⟩,⟨(R u87 Z1182 87),Z5278,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2084,(R Z6767 u16 16),Z2084,Z2084⟩,⟨Z2784,(R Z7316 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4612 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1385 27),(R Z5774 u96 96),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2244 43),Z6906,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2924 113),Z7407,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3322,Z7567,(R u65 Z116 65)⟩,⟨Z883,(R (R Z4911 u78 78) u96 96),Z883,Z883⟩,⟨Z1862,(R Z6234 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2510 113),(R Z7037 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z268,Z3613,Z7690,Z268⟩,⟨(R (R Z1064 u23 23) u29 29),(R (R Z5153 u78 78) u96 96),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1996,(R Z6532 u64 64),Z1996,Z1996⟩,⟨(R Z2678 u124 124),Z7234,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z390,Z3854,Z390,Z390⟩,⟨(R u87 Z1200 87),(R Z5373 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2100,(R Z6792 u64 64),Z2100,Z2100⟩,⟨(R u87 Z2823 87),(R Z7337 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z599,(R Z4741 u96 96),Z599,Z599⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R Z5804 u60 60) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u45 Z2310 45),(R Z6928 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z2998 u90 90) u124 124),Z7426,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z163,Z3384,Z7593,Z163⟩,⟨Z989,(R Z5013 u96 96),Z989,Z989⟩,⟨Z1886,(R Z6280 u16 16),Z1886,Z1886⟩,⟨(R u49 Z2528 49),(R Z7117 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3672,(R Z7729 u64 64),(R Z297 u78 78)⟩,⟨Z1105,(R Z5172 u78 78),Z1105,Z1105⟩,⟨Z2047,(R Z6672 u64 64),Z2047,Z2047⟩,⟨Z2731,Z7272,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1226 u23 23),Z5486,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2200,Z6827,Z2200,Z2200⟩,⟨Z2859,(R Z7357 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z617,Z4768,Z617,Z617⟩,⟨(R u27 Z1591 27),Z5843,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2329,Z6947,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7445,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35704 ok35704)
