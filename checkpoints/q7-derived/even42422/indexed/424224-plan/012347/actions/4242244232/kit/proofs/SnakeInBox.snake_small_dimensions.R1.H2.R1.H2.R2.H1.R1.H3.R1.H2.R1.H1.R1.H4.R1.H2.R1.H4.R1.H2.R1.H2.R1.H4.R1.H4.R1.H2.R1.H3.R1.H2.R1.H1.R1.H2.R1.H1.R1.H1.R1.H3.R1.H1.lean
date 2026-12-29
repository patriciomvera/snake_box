import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31321 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 215387) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 87715) (lf 7470652178059288) (lf 87715) (lf 87715)) (node (lf 8036082504795268) (lf 7895892061366324) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62770887) (lf 13076581085204) (lf 62770887) (lf 62770887))) (node (node (lf 27022135943) (lf 26217568284) (lf 27022135943) (lf 27022135943)) (node (lf 88621) (lf 17477328719900) (lf 88621) (lf 88621)) (node (lf 6020121941324106766) (lf 30118821966) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 122092) (lf 6626916047021092) (lf 122092) (lf 122092))) (node (node (lf 14177456430730) (lf 26220199990) (lf 14177456430730) (lf 14177456430730)) (node (lf 7664323093) (lf 12528167971870) (lf 7664323093) (lf 7664323093)) (node (lf 111193) (lf 29977243698) (lf 111193) (lf 111193)) (node (lf 33355371) (lf 12943168139314) (lf 33355371) (lf 33355371))) (node (node (lf 9855475836790792) (lf 14175560022032) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 49637035) (lf 28498241576) (lf 49637035) (lf 49637035)) (node (lf 115423) (lf 36741132) (lf 115423) (lf 115423)) (lf 197927))) (node (node (node (lf 68101) (lf 199021) (lf 68101) (lf 68101)) (node (lf 8034429471640226) (lf 8738114216421400) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 14114132549) (lf 8739767510407222) (lf 14114132549) (lf 14114132549)) (node (lf 33481412265) (lf 16789606033444) (lf 33481412265) (lf 33481412265))) (node (node (lf 7048439728771716) (lf 34142485532) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 31855040141) (lf 12531118139420) (lf 31855040141) (lf 31855040141)) (node (lf 10892382737) (lf 14519709476872) (lf 10892382737) (lf 10892382737)) (node (lf 13096848487663668) (lf 31182082086) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 21647137417) (lf 83520) (lf 21647137417) (lf 21647137417)) (node (lf 32932981397) (lf 7895339352758302) (lf 32932981397) (lf 32932981397)) (node (lf 65389273) (lf 6625950216243208) (lf 65389273) (lf 65389273)) (node (lf 17556546632894) (lf 15968178839612) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 79387) (lf 19344153616) (lf 79387) (lf 79387)) (node (lf 8740170269) (lf 34136456236) (lf 8740170269) (lf 8740170269)) (node (lf 58987) (lf 15961736388620) (lf 58987) (lf 58987)) (lf 214325))) (node (node (node (lf 43330181) (lf 215423) (lf 43330181) (lf 43330181)) (node (lf 8104935117636742) (lf 7895063669542936) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 104011) (lf 17069305270336) (lf 104011) (lf 104011)) (node (lf 65919723) (lf 62472302) (lf 65919723) (lf 65919723))) (node (node (lf 10342375949) (lf 42810398) (lf 10342375949) (lf 10342375949)) (node (lf 14914706959) (lf 33317486620) (lf 14914706959) (lf 14914706959)) (node (lf 6128983214411523092) (lf 14526155098132) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16868812368052) (lf 22838013994) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 4973805503337735172) (lf 15420854419534) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 5588619561984085014) (lf 44063784) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6237280849675981850) (lf 6909074462504968) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 206093)) (node (node (lf 81439) (lf 15412515340304) (lf 81439) (lf 81439)) (node (lf 17062190623) (lf 55617582) (lf 17062190623) (lf 17062190623)) (node (lf 8530729332999330) (lf 37253134) (lf 8530729332999330) (lf 8530729332999330)) (lf 198981))) (node (node (node (lf 43855495) (lf 21917368344) (lf 43855495) (lf 43855495)) (node (lf 31317118629) (lf 21223193628) (lf 31317118629) (lf 31317118629)) (node (lf 5984586550283113484) (lf 66649152) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62245549) (lf 22323153956) (lf 62245549) (lf 62245549))) (node (node (lf 14041896524420) (lf 17477875334188) (lf 14041896524420) (lf 14041896524420)) (node (lf 63792787) (lf 66649116) (lf 63792787) (lf 63792787)) (node (lf 6165082517612825622) (lf 58549298) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 127609) (lf 62446648) (lf 127609) (lf 127609))) (node (node (lf 77335) (lf 65111672) (lf 77335) (lf 77335)) (node (lf 16255315497) (lf 13766462832680) (lf 16255315497) (lf 16255315497)) (node (lf 113245) (lf 42014732) (lf 113245) (lf 113245)) (lf 212253)) (node (node (lf 21650813585) (lf 12527360030744) (lf 21650813585) (lf 21650813585)) (node (lf 100933) (lf 14592710311988) (lf 100933) (lf 100933)) (node (lf 62245573) (lf 22050523156) (lf 62245573) (lf 62245573)) (lf 215375)))) (node (node (node (node (lf 83589) (lf 215393) (lf 83589) (lf 83589)) (node (lf 5263726381306497570) (lf 8948395816800280) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 20746823) (lf 8952247865622580) (lf 20746823) (lf 20746823)) (node (lf 8671741968485542) (lf 13076585806868) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 22722974341) (lf 51150876) (lf 22722974341) (lf 22722974341)) (node (lf 8199099917) (lf 45111324) (lf 8199099917) (lf 8199099917)) (node (lf 27836386959) (lf 8741145926484052) (lf 27836386959) (lf 27836386959)) (node (lf 30729779) (lf 13078728568868) (lf 30729779) (lf 30729779))) (node (node (lf 2285640201) (lf 14594749278262) (lf 2285640201) (lf 2285640201)) (node (lf 15719492133) (lf 7893827524258846) (lf 15719492133) (lf 15719492133)) (node (lf 23374361) (lf 9638995040264) (lf 23374361) (lf 23374361)) (node (lf 128755) (lf 8597929972496434) (lf 128755) (lf 128755))) (node (node (lf 9857679021582344) (lf 17474107488272) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 50161307) (lf 33330098216) (lf 50161307) (lf 50161307)) (node (lf 115297) (lf 32785885196) (lf 115297) (lf 115297)) (lf 216361))) (node (node (node (lf 9705989) (lf 199029) (lf 9705989) (lf 9705989)) (node (lf 85543) (lf 7471614250740760) (lf 85543) (lf 85543)) (node (lf 5912387943877872708) (lf 27696602166) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61196969) (lf 12941583743014) (lf 61196969) (lf 61196969))) (node (node (lf 37558923) (lf 12391424747550) (lf 37558923) (lf 37558923)) (node (lf 31859235469) (lf 17066620905500) (lf 31859235469) (lf 31859235469)) (node (lf 13040392721) (lf 55384076) (lf 13040392721) (lf 13040392721)) (node (lf 13096848483985460) (lf 12941557526566) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 21512920200) (lf 14045667956808) (lf 21512920200) (lf 21512920200)) (node (lf 16792832795796) (lf 8739901728136222) (lf 16792832795796) (lf 16792832795796)) (node (lf 65385113) (lf 8174200038640648) (lf 65385113) (lf 65385113)) (node (lf 33342017) (lf 8176268870715454) (lf 33342017) (lf 33342017))) (node (node (lf 41760403) (lf 12388849969168) (lf 41760403) (lf 41760403)) (node (lf 49638061) (lf 15417615608878) (lf 49638061) (lf 49638061)) (node (lf 124645) (lf 42015758) (lf 124645) (lf 124645)) (lf 214327))) (node (node (node (lf 69127) (lf 26210220048) (lf 69127) (lf 69127)) (node (lf 5513169417) (lf 27688737816) (lf 5513169417) (lf 5513169417)) (node (lf 53843595) (lf 17069842143296) (lf 53843595) (lf 53843595)) (node (lf 62772939) (lf 25274906680) (lf 62772939) (lf 62772939))) (node (node (lf 4830535838627795972) (lf 26216529960) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 10633247847107598) (lf 14183076237340) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 32941386389) (lf 114336) (lf 32941386389) (lf 32941386389)) (node (lf 31780407) (lf 25279625266) (lf 31780407) (lf 31780407))) (node (node (lf 28628560531) (lf 17483252431956) (lf 28628560531) (lf 28628560531)) (node (lf 16930540709014) (lf 7190003980462120) (lf 16930540709014) (lf 16930540709014)) (node (lf 128733) (lf 13074975194120) (lf 128733) (lf 128733)) (lf 218385)) (node (node (lf 10069198377856014) (lf 7472850127589392) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 34275683999) (lf 17484844941358) (lf 34275683999) (lf 34275683999)) (node (lf 27576869) (lf 37265422) (lf 27576869) (lf 27576869)) (lf 206149))) (node (node (node (lf 5509489161) (lf 14040690628632) (lf 5509489161) (lf 5509489161)) (node (lf 31182900388) (lf 14589757504540) (lf 31182900388) (lf 31182900388)) (node (lf 31867640517) (lf 30117249096) (lf 31867640517) (lf 31867640517)) (node (lf 17074804303) (lf 6696735035905060) (lf 17074804303) (lf 17074804303))) (node (node (lf 10615529999) (lf 27431573550) (lf 10615529999) (lf 10615529999)) (node (lf 7664330277) (lf 7892865451577374) (lf 7664330277) (lf 7664330277)) (node (lf 126681) (lf 58554428) (lf 126681) (lf 126681)) (node (lf 16271069753) (lf 49324092) (lf 16271069753) (lf 16271069753))) (node (node (lf 40185491) (lf 66649155) (lf 40185491) (lf 40185491)) (node (lf 16257413685) (lf 15415736565800) (lf 16257413685) (lf 16257413685)) (node (lf 24422989) (lf 16789063919628) (lf 24422989) (lf 24422989)) (lf 210207)) (node (node (lf 21650550928) (lf 14588952197144) (lf 21650550928) (lf 21650550928)) (node (lf 5840189336398889988) (lf 17478939344948) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 60132005) (lf 11289879398420) (lf 60132005) (lf 60132005)) (lf 201041)))) (node (node (node (node (lf 83591) (lf 221537) (lf 83591) (lf 83591)) (node (lf 24338846373) (lf 14588952206360) (lf 24338846373) (lf 24338846373)) (node (lf 52792967) (lf 13768341880886) (lf 52792967) (lf 52792967)) (node (lf 12673603213496360) (lf 11429486808100) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 27017945737) (lf 27691621404) (lf 27017945737) (lf 27017945737)) (node (lf 14645746213) (lf 16800796) (lf 14645746213) (lf 14645746213)) (node (lf 15283559959694) (lf 34146942036) (lf 15283559959694) (lf 15283559959694)) (node (lf 64349875) (lf 8175715625236516) (lf 64349875) (lf 64349875))) (node (node (lf 18693983049736) (lf 17480967322678) (lf 18693983049736) (lf 18693983049736)) (node (lf 5552520258781464596) (lf 14039999610910) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 31765065) (lf 19094576136) (lf 31765065) (lf 31765065)) (node (lf 33353279) (lf 16793084132408) (lf 33353279) (lf 33353279))) (node (node (lf 21649238665) (lf 11564211523600) (lf 21649238665) (lf 21649238665)) (node (lf 13081980261530) (lf 24472742956) (lf 13081980261530) (lf 13081980261530)) (node (lf 15491736383648) (lf 16236615331852) (lf 15491736383648) (lf 15491736383648)) (lf 215343))) (node (node (node (lf 18106885) (lf 203659) (lf 18106885) (lf 18106885)) (node (lf 5299825683971458054) (lf 13764315349016) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 31325523593) (lf 8952248134058038) (lf 31325523593) (lf 31325523593)) (node (lf 61182633) (lf 46743602) (lf 61182633) (lf 61182633))) (node (node (lf 40705675) (lf 26213908510) (lf 40705675) (lf 40705675)) (node (lf 16243074880652) (lf 14592978742300) (lf 16243074880652) (lf 16243074880652)) (node (lf 109267) (lf 16385202773004) (lf 109267) (lf 109267)) (node (lf 33484557013) (lf 44593194) (lf 33484557013) (lf 33484557013))) (node (node (lf 13383187) (lf 52512328) (lf 13383187) (lf 13383187)) (node (lf 93751) (lf 8952244912832542) (lf 93751) (lf 93751)) (node (lf 63069) (lf 25537051656) (lf 63069) (lf 63069)) (lf 206083)) (node (node (lf 79499) (lf 7049400708787216) (lf 79499) (lf 79499)) (node (lf 8740695583) (lf 28476211246) (lf 8740695583) (lf 8740695583)) (node (lf 124647) (lf 21512101902) (lf 124647) (lf 124647)) (lf 209815))) (node (node (node (lf 18632199) (lf 14044983498768) (lf 18632199) (lf 18632199)) (node (lf 14103629321) (lf 8952244107526168) (lf 14103629321) (lf 14103629321)) (node (lf 105037) (lf 17070110579776) (lf 105037) (lf 105037)) (node (lf 8812479994762410) (lf 31180509240) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27552717445) (lf 51204136) (lf 27552717445) (lf 27552717445)) (node (lf 5516420680164066322) (lf 53516316) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8600134121530516) (lf 55396388) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65400551) (lf 31185227826) (lf 65400551) (lf 65400551))) (node (node (lf 28635902613) (lf 58803808) (lf 28635902613) (lf 28635902613)) (node (lf 8739122741) (lf 24203257896) (lf 8739122741) (lf 8739122741)) (node (lf 114331) (lf 6624438924614668) (lf 114331) (lf 114331)) (lf 206101)) (node (node (lf 21650812559) (lf 28491950096) (lf 21650812559) (lf 21650812559)) (node (lf 17071673) (lf 7190143030029364) (lf 17071673) (lf 17071673)) (node (lf 30722629) (lf 13075780500494) (lf 30722629) (lf 30722629)) (lf 213321))) (node (node (node (lf 4758336132710927364) (lf 14594741413912) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 31182899336) (lf 17475986537500) (lf 31182899336) (lf 31182899336)) (node (lf 16247378252996) (lf 27702369356) (lf 16247378252996) (lf 16247378252996)) (node (lf 66969319) (lf 25544391716) (lf 66969319) (lf 66969319))) (node (node (lf 21378702983) (lf 99886) (lf 21378702983) (lf 21378702983)) (node (lf 8201201173) (lf 21223201822) (lf 8201201173) (lf 8201201173)) (node (lf 108183) (lf 114256) (lf 108183) (lf 108183)) (node (lf 33484559065) (lf 32798468156) (lf 33484559065) (lf 33484559065))) (node (node (lf 41758355) (lf 20438855696) (lf 41758355) (lf 41758355)) (node (lf 8739115545) (lf 7472853348814888) (lf 8739115545) (lf 8739115545)) (node (lf 59095757) (lf 6626088192068620) (lf 59095757) (lf 59095757)) (lf 218399)) (node (node (lf 15414813339792) (lf 10878095211544) (lf 15414813339792) (lf 15414813339792)) (node (lf 27567426181) (lf 7473129837336628) (lf 27567426181) (lf 27567426181)) (node (lf 27577895) (lf 38826004) (lf 27577895) (lf 27577895)) (lf 217429)))) (node (node (node (node (lf 99979) (lf 199017) (lf 99979) (lf 99979)) (node (lf 30783394469) (lf 7049264343574552) (lf 30783394469) (lf 30783394469)) (node (lf 102985) (lf 15417615614006) (lf 102985) (lf 102985)) (node (lf 65393383) (lf 22053679140) (lf 65393383) (lf 65393383))) (node (node (lf 7047339141565572) (lf 17948) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 23264578189) (lf 28476202012) (lf 23264578189) (lf 23264578189)) (node (lf 10892384841) (lf 34156379256) (lf 10892384841) (lf 10892384841)) (node (lf 125557) (lf 43544614) (lf 125557) (lf 125557))) (node (node (lf 18702439553032) (lf 28505319488) (lf 18702439553032) (lf 18702439553032)) (node (lf 32930883237) (lf 17063668121630) (lf 32930883237) (lf 32930883237)) (node (lf 56994505) (lf 11428943645704) (lf 56994505) (lf 56994505)) (node (lf 34290392767) (lf 8598068753628220) (lf 34290392767) (lf 34290392767))) (node (node (lf 14864921996436) (lf 7470651104317456) (lf 14864921996436) (lf 14864921996436)) (node (lf 17205148865690) (lf 27693980716) (lf 17205148865690) (lf 17205148865690)) (node (lf 52837) (lf 6909212438330380) (lf 52837) (lf 52837)) (lf 197939))) (node (node (node (lf 51712645) (lf 201607) (lf 51712645) (lf 51712645)) (node (lf 31052353159) (lf 15413589082136) (lf 31052353159) (lf 31052353159)) (node (lf 15969948371080) (lf 14045636759616) (lf 15969948371080) (lf 15969948371080)) (node (lf 28628523) (lf 51462212) (lf 28628523) (lf 28628523))) (node (node (lf 53302923) (lf 14044987168798) (lf 53302923) (lf 53302923)) (node (lf 14910510631) (lf 27400372252) (lf 14910510631) (lf 14910510631)) (node (lf 109141) (lf 15349713500174) (lf 109141) (lf 109141)) (node (lf 17075377129684) (lf 44605482) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 7121154581) (lf 14595960645708) (lf 7121154581) (lf 7121154581)) (node (lf 5586648824694721558) (lf 22565379112) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 42523) (lf 12937530994696) (lf 42523) (lf 42523)) (lf 222127)) (node (node (lf 9998691925767188) (lf 24465402896) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 17062723103) (lf 52465710) (lf 17062723103) (lf 17062723103)) (node (lf 120515) (lf 22317386766) (lf 120515) (lf 120515)) (lf 217409))) (node (node (node (lf 52236935) (lf 26212317208) (lf 52236935) (lf 52236935)) (node (lf 14107824649) (lf 11566088993820) (lf 14107824649) (lf 14107824649)) (node (lf 14651005453) (lf 55617600) (lf 14651005453) (lf 14651005453)) (node (lf 25028545517612) (lf 16243071440956) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 14038137640068) (lf 14594746656812) (lf 14038137640068) (lf 14038137640068)) (node (lf 47539859) (lf 55617564) (lf 47539859) (lf 47539859)) (node (lf 61017) (lf 58543142) (lf 61017) (lf 61017)) (node (lf 66973415) (lf 51415096) (lf 66973415) (lf 66973415))) (node (node (lf 14592728181394) (lf 17484863044704) (lf 14592728181394) (lf 14592728181394)) (node (lf 8739122729) (lf 7893828866436136) (lf 8739122729) (lf 8739122729)) (node (lf 128715) (lf 6906326220285964) (lf 128715) (lf 128715)) (lf 217369)) (node (node (lf 7824008820896918) (lf 34129116176) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 36419) (lf 24474840116) (lf 36419) (lf 36419)) (node (lf 64344805) (lf 12253580518420) (lf 64344805) (lf 64344805)) (lf 212301))) (node (node (node (lf 22720877191) (lf 21918923804) (lf 22720877191) (lf 22720877191)) (node (lf 45438603) (lf 13766462820380) (lf 45438603) (lf 45438603)) (node (lf 8318657665534092) (lf 33339535436) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62773993) (lf 31718430756) (lf 62773993) (lf 62773993))) (node (node (lf 27824823943) (lf 17066632212532) (lf 27824823943) (lf 27824823943)) (node (lf 15717393941) (lf 6415946446563358) (lf 15717393941) (lf 15717393941)) (node (lf 126663) (lf 61980268) (lf 126663) (lf 126663)) (node (lf 17144231350488) (lf 31993683006) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 48049799) (lf 12388846811152) (lf 48049799) (lf 48049799)) (node (lf 50166451) (lf 8950871865464872) (lf 50166451) (lf 50166451)) (node (lf 49759) (lf 36728844) (lf 49759) (lf 49759)) (lf 202021)) (node (node (lf 22051) (lf 21246262296) (lf 22051) (lf 22051)) (node (lf 28642216581) (lf 7473267276291124) (lf 28642216581) (lf 28642216581)) (node (lf 64869095) (lf 6626913899537428) (lf 64869095) (lf 64869095)) (lf 214359))))) (node (node (node (node (node (lf 69253) (lf 207763) (lf 69253) (lf 69253)) (node (lf 91811) (lf 7892864646271000) (lf 91811) (lf 91811)) (node (lf 8036632260609156) (lf 28501387316) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62770855) (lf 19885223956) (lf 62770855) (lf 62770855))) (node (node (lf 20573393541) (lf 51141660) (lf 20573393541) (lf 20573393541)) (node (lf 8199099941) (lf 13766999693340) (lf 8199099941) (lf 8199099941)) (node (lf 6020685853485732878) (lf 8952251355283534) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 122088) (lf 12254099563556) (lf 122088) (lf 122088))) (node (node (lf 14177456430726) (lf 13770115551286) (lf 14177456430726) (lf 14177456430726)) (node (lf 15718443557) (lf 7049402587835422) (lf 15718443557) (lf 15718443557)) (node (lf 25473621) (lf 15349722937394) (lf 25473621) (lf 25473621)) (node (lf 66975475) (lf 13080607617074) (lf 66975475) (lf 66975475))) (node (node (lf 9857674860046344) (lf 15412515321872) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 49637019) (lf 8951421621282856) (lf 49637019) (lf 49637019)) (node (lf 114383) (lf 31175266316) (lf 114383) (lf 114383)) (lf 200999))) (node (node (node (lf 5509637) (lf 203117) (lf 5509637) (lf 5509637)) (node (lf 8033879178167428) (lf 24199063576) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 10890807817) (lf 27428165686) (lf 10890807817) (lf 10890807817)) (node (lf 31333388969) (lf 43597862) (lf 31333388969) (lf 31333388969))) (node (node (lf 3938827) (lf 11566791020574) (lf 3938827) (lf 3938827)) (node (lf 25412586125) (lf 24175994908) (lf 25412586125) (lf 25412586125)) (node (lf 13040393745) (lf 55382024) (lf 13040393745) (lf 13040393745)) (node (lf 13096848487655476) (lf 31718955046) (lf 13096848487655476) (lf 13096848487655476))) (node (node (lf 11014615144584) (lf 99904) (lf 11014615144584) (lf 11014615144584)) (node (lf 32930876053) (lf 8739764289181726) (lf 32930876053) (lf 32930876053)) (node (lf 59093657) (lf 8174062599686152) (lf 59093657) (lf 59093657)) (node (lf 8989227831901374) (lf 16243057795132) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 8141339) (lf 15412515331088) (lf 8141339) (lf 8141339)) (node (lf 8740166173) (lf 15417347172398) (lf 8740166173) (lf 8740166173)) (node (lf 6381115388755739682) (lf 19901458446) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 219445))) (node (node (node (lf 51718789) (lf 217471) (lf 51718789) (lf 51718789)) (node (lf 15829951136902) (lf 26883428376) (lf 15829951136902) (lf 15829951136902)) (node (lf 20748875) (lf 52465728) (lf 20748875) (lf 20748875)) (node (lf 62248651) (lf 64045172) (lf 62248651) (lf 62248651))) (node (node (lf 10346570253) (lf 51199006) (lf 10346570253) (lf 10346570253)) (node (lf 10633247847109670) (lf 32796) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 32941388501) (lf 29973626916) (lf 32941388501) (lf 32941388501)) (node (lf 17075373451444) (lf 16790399774762) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 4974933052512019460) (lf 54101582) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25683650215) (lf 6415947788740648) (lf 25683650215) (lf 25683650215)) (node (lf 114397) (lf 12937536239624) (lf 114397) (lf 114397)) (lf 211217)) (node (node (lf 10069194215795726) (lf 17061789073424) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 50163359) (lf 17483234322478) (lf 50163359) (lf 50163359)) (node (lf 28627557) (lf 25270188046) (lf 28627557) (lf 28627557)) (lf 200005))) (node (node (node (lf 52252295) (lf 26212335640) (lf 52252295) (lf 52252295)) (node (lf 31317118601) (lf 13765120637980) (lf 31317118601) (lf 31317118601)) (node (lf 31863445189) (lf 27432884296) (lf 31863445189) (lf 31863445189)) (node (lf 62233261) (lf 11429459545124) (lf 62233261) (lf 62233261))) (node (node (lf 73231) (lf 26220194862) (lf 73231) (lf 73231)) (node (lf 8527149196461202) (lf 6344753068134430) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 111315) (lf 108088) (lf 111315) (lf 111315)) (node (lf 31780469) (lf 64022584) (lf 31780469) (lf 31780469))) (node (node (lf 8139287) (lf 17488075881592) (lf 8139287) (lf 8139287)) (node (lf 16255315481) (lf 14041341788200) (lf 16255315481) (lf 16255315481)) (node (lf 25475669) (lf 21511565324) (lf 25475669) (lf 25475669)) (lf 215325)) (node (node (lf 30241275545) (lf 20417886232) (lf 30241275545) (lf 30241275545)) (node (lf 11428729413) (lf 15417347178548) (lf 11428729413) (lf 11428729413)) (node (lf 62245541) (lf 6274108103346196) (lf 62245541) (lf 62245541)) (lf 216399)))) (node (node (node (node (lf 99973) (lf 217441) (lf 99973) (lf 99973)) (node (lf 5263725831013024772) (lf 23125317656) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5876288089845695494) (lf 33333243956) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 119401) (lf 8598063384919060) (lf 119401) (lf 119401))) (node (node (lf 27017941637) (lf 26886311964) (lf 27017941637) (lf 27017941637)) (node (lf 14645746219) (lf 17477865592860) (lf 14645746219) (lf 14645746219)) (node (lf 32132404879) (lf 30120394836) (lf 32132404879) (lf 32132404879)) (node (lf 32302643) (lf 22032707620) (lf 32302643) (lf 32302643))) (node (node (lf 10876100109) (lf 15417633194038) (lf 10876100109) (lf 10876100109)) (node (lf 15719492117) (lf 8738252460682270) (lf 15719492117) (lf 15719492117)) (node (lf 25473609) (lf 6624300948789256) (lf 25473609) (lf 25473609)) (node (lf 128747) (lf 15968178829368) (lf 128747) (lf 128747))) (node (node (lf 21649239701) (lf 10877021469712) (lf 21649239701) (lf 21649239701)) (node (lf 50157211) (lf 34135407656) (lf 50157211) (lf 50157211)) (node (lf 12391577405141072) (lf 12938067865612) (lf 12391577405141072) (lf 12391577405141072)) (lf 197931))) (node (node (node (lf 18094597) (lf 200053) (lf 18094597) (lf 18094597)) (node (lf 7394316839) (lf 7893826718952472) (lf 7394316839) (lf 7394316839)) (node (lf 5911824443228325896) (lf 28501911606) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33481411241) (lf 13079022697510) (lf 33481411241) (lf 33481411241))) (node (node (lf 40704651) (lf 12528863702046) (lf 40704651) (lf 40704651)) (node (lf 12942525941900) (lf 47212572) (lf 12942525941900) (lf 12942525941900)) (node (lf 13040390673) (lf 58529804) (lf 13040390673) (lf 13040390673)) (node (lf 33484564181) (lf 13078997004326) (lf 33484564181) (lf 33484564181))) (node (node (lf 21512919176) (lf 14183106911304) (lf 21512919176) (lf 21512919176)) (node (lf 16791892478100) (lf 27690310686) (lf 16791892478100) (lf 16791892478100)) (node (lf 8741146621743256) (lf 22852686856) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 31769153) (lf 15968447275070) (lf 31769153) (lf 31769153))) (node (node (lf 41760395) (lf 8738113142679568) (lf 41760395) (lf 41760395)) (node (lf 49637548) (lf 17066889341998) (lf 49637548) (lf 49637548)) (node (lf 117443) (lf 12253578945550) (lf 117443) (lf 117443)) (lf 217399))) (node (node (node (lf 3936775) (lf 13424763366416) (lf 3936775) (lf 3936775)) (node (lf 14103629349) (lf 28494047256) (lf 14103629349) (lf 14103629349)) (node (lf 61710027) (lf 53516352) (lf 61710027) (lf 61710027)) (node (lf 62772907) (lf 25543343160) (lf 62772907) (lf 62772907))) (node (node (lf 23257750155) (lf 13770111881256) (lf 23257750155) (lf 23257750155)) (node (lf 91699) (lf 52465692) (lf 91699) (lf 91699)) (node (lf 32939281045) (lf 29977296946) (lf 32939281045) (lf 32939281045)) (node (lf 33353271) (lf 25548061746) (lf 33353271) (lf 33353271))) (node (node (lf 28635900563) (lf 17072537792608) (lf 28635900563) (lf 28635900563)) (node (lf 16929599868054) (lf 7260372725164072) (lf 16929599868054) (lf 16929599868054)) (node (lf 113307) (lf 8175849306094600) (lf 113307) (lf 113307)) (lf 220433)) (node (node (lf 5155429569463331854) (lf 26881331216) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34141465758) (lf 65073198) (lf 34141465758) (lf 34141465758)) (node (lf 30726757) (lf 31175790606) (lf 30726757) (lf 30726757)) (lf 209221))) (node (node (node (lf 9804456457) (lf 14044985595928) (lf 9804456457) (lf 9804456457)) (node (lf 15965644998792) (lf 15414394371100) (lf 15965644998792) (lf 15965644998792)) (node (lf 29715958413) (lf 33338486856) (lf 29715958413) (lf 29715958413)) (node (lf 17074789935) (lf 23933772836) (lf 17074789935) (lf 17074789935))) (node (node (lf 10615537167) (lf 28496930862) (lf 10615537167) (lf 10615537167)) (node (lf 7664330261) (lf 22590017566) (lf 7664330261) (lf 7664330261)) (node (lf 111255) (lf 58555454) (lf 111255) (lf 111255)) (node (lf 31773241) (lf 31187849276) (lf 31773241) (lf 31773241))) (node (node (lf 41759383) (lf 66684542) (lf 41759383) (lf 41759383)) (node (lf 7664325145) (lf 17065010298920) (lf 7664325145) (lf 7664325145)) (node (lf 24422941) (lf 22048425996) (lf 24422941) (lf 24422941)) (lf 213279)) (node (node (lf 15414813339792) (lf 39860248) (lf 15414813339792) (lf 15414813339792)) (node (lf 5840189336935760900) (lf 7472854959427636) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8601235784829092) (lf 8596276678510612) (lf 8601235784829092) (lf 8601235784829092)) (lf 211285)))) (node (node (node (node (lf 99975) (lf 197987) (lf 99975) (lf 99975)) (node (lf 23264053893) (lf 39869464) (lf 23264053893) (lf 23264053893)) (node (lf 60661447) (lf 14043220836406) (lf 60661447) (lf 60661447)) (node (lf 6489412817325690920) (lf 11704364717092) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 27022140041) (lf 28496930844) (lf 27022140041) (lf 27022140041)) (node (lf 14641547789) (lf 26862443548) (lf 14641547789) (lf 14641547789)) (node (lf 16385086166158) (lf 33344778336) (lf 16385086166158) (lf 16385086166158)) (node (lf 64874163) (lf 8597928093448228) (lf 64874163) (lf 64874163))) (node (node (lf 9575649051678728) (lf 26894700608) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 25414690469) (lf 14177439088670) (lf 25414690469) (lf 25414690469)) (node (lf 23368217) (lf 11015016163336) (lf 23368217) (lf 23368217)) (node (lf 33349183) (lf 26327681080) (lf 33349183) (lf 33349183))) (node (node (lf 29167530633) (lf 6344751189086224) (lf 29167530633) (lf 29167530633)) (node (lf 17205419926698) (lf 45121580) (lf 17205419926698) (lf 17205419926698)) (node (lf 15491736383648) (lf 6909074999375884) (lf 15491736383648) (lf 15491736383648)) (lf 216367))) (node (node (node (lf 37032581) (lf 214393) (lf 37032581) (lf 37032581)) (node (lf 24606232199) (lf 14039194304536) (lf 24606232199) (lf 24606232199)) (node (lf 31325522569) (lf 33333768246) (lf 31325522569) (lf 31325522569)) (node (lf 33481396905) (lf 81976) (lf 33481396905) (lf 33481396905))) (node (node (lf 44899979) (lf 13765814292510) (lf 44899979) (lf 44899979)) (node (lf 16243074877580) (lf 15417615608860) (lf 16243074877580) (lf 16243074877580)) (node (lf 108227) (lf 29972569102) (lf 108227) (lf 108227)) (node (lf 33484556981) (lf 25277528106) (lf 33484556981) (lf 33484556981))) (node (node (lf 47000211) (lf 52528712) (lf 47000211) (lf 47000211)) (node (lf 7664854567) (lf 33327476766) (lf 7664854567) (lf 7664854567)) (node (lf 47643) (lf 26342361096) (lf 47643) (lf 47643)) (lf 207763)) (node (node (lf 8194894349) (lf 7190138198191120) (lf 8194894349) (lf 8194894349)) (node (lf 17062723127) (lf 30089969710) (lf 17062723127) (lf 17062723127)) (node (lf 118467) (lf 16239308625934) (lf 118467) (lf 118467)) (lf 211265))) (node (node (node (lf 37556871) (lf 42803216) (lf 37556871) (lf 37556871)) (node (lf 7661177353) (lf 33325903896) (lf 7661177353) (lf 7661177353)) (node (lf 10354461197) (lf 54041664) (lf 10354461197) (lf 10354461197)) (node (lf 121453) (lf 32791128120) (lf 121453) (lf 121453))) (node (node (lf 27560059533) (lf 17480963652648) (lf 27560059533) (lf 27560059533)) (node (lf 10774258872239122) (lf 14596199980060) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 8599858840176788) (lf 58542116) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65400503) (lf 32795846706) (lf 65400503) (lf 65400503))) (node (node (lf 28635900549) (lf 58769475) (lf 28635900549) (lf 28635900549)) (node (lf 7664855593) (lf 12529510149160) (lf 7664855593) (lf 7664855593)) (node (lf 108235) (lf 9776977157132) (lf 108235) (lf 108235)) (lf 211225)) (node (node (lf 25677872791) (lf 8741136799678480) (lf 25677872791) (lf 25677872791)) (node (lf 17070649) (lf 7260511774731316) (lf 17070649) (lf 17070649)) (node (lf 30722597) (lf 16374323257358) (lf 30722597) (lf 30722597)) (lf 214345))) (node (node (node (lf 4758337232222555140) (lf 42807320) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 87595) (lf 12392068042780) (lf 87595) (lf 87595)) (node (lf 15145852569740) (lf 28507678796) (lf 15145852569740) (lf 15145852569740)) (node (lf 62770895) (lf 26349701156) (lf 62770895) (lf 62770895))) (node (node (lf 27821153927) (lf 34142485550) (lf 27821153927) (lf 27821153927)) (node (lf 15719492147) (lf 15414394379294) (lf 15719492147) (lf 15719492147)) (node (lf 114375) (lf 60925544) (lf 114375) (lf 114375)) (node (lf 17144231350488) (lf 49848382) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 48049811) (lf 10877012555792) (lf 48049811) (lf 48049811)) (node (lf 16257413673) (lf 7895065817026600) (lf 16257413673) (lf 16257413673)) (node (lf 58043085) (lf 11426244611084) (lf 58043085) (lf 58043085)) (lf 220447)) (node (node (lf 30107054224) (lf 7047752515075096) (lf 30107054224) (lf 30107054224)) (node (lf 30791799493) (lf 7895342305548340) (lf 30791799493) (lf 30791799493)) (node (lf 29150759) (lf 25271760916) (lf 29150759) (lf 29150759)) (lf 218453)))) (node (node (node (node (lf 83603) (lf 201065) (lf 83603) (lf 83603)) (node (lf 24338844293) (lf 7190001832978456) (lf 24338844293) (lf 24338844293)) (node (lf 10890808901) (lf 17066889347126) (lf 10890808901) (lf 10890808901)) (node (lf 61198025) (lf 12941315307556) (lf 61198025) (lf 61198025))) (node (node (lf 7048438653193348) (lf 83484) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31855040165) (lf 33317477404) (lf 31855040165) (lf 31855040165)) (node (lf 13040393805) (lf 29979878972) (lf 13040393805) (lf 13040393805)) (node (lf 16271074901) (lf 25276479526) (lf 16271074901) (lf 16271074901))) (node (node (lf 19499129481) (lf 30107549760) (lf 19499129481) (lf 19499129481)) (node (lf 32930883221) (lf 41451550) (lf 32930883221) (lf 32930883221)) (node (lf 65385173) (lf 42012680) (lf 65385173) (lf 65385173)) (node (lf 17557085609182) (lf 13494271379516) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 14863981684872) (lf 22586347536) (lf 14863981684872) (lf 14863981684872)) (node (lf 17205417301146) (lf 28499290156) (lf 17205417301146) (lf 17205417301146)) (node (lf 54885) (lf 13075512065036) (lf 54885) (lf 54885)) (lf 199987))) (node (node (node (lf 39131781) (lf 213919) (lf 39131781) (lf 39131781)) (node (lf 12529537205382) (lf 17062862815256) (lf 12529537205382) (lf 12529537205382)) (node (lf 8177644761352328) (lf 14183076237376) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29152843) (lf 82000) (lf 29152843) (lf 29152843))) (node (node (lf 7118946179815563) (lf 14178131155998) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14910510607) (lf 27669331996) (lf 14910510607) (lf 14910510607)) (node (lf 15725791765) (lf 16385203297294) (lf 15725791765) (lf 15725791765)) (node (lf 17075377129652) (lf 31183130666) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 11416121877) (lf 53577292) (lf 11416121877) (lf 11416121877)) (node (lf 5588619561984091174) (lf 14178781256744) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 63051) (lf 18274611208) (lf 63051) (lf 63051)) (lf 198921)) (node (node (lf 9998691925767180) (lf 13763241607184) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8470158879) (lf 53516334) (lf 8470158879) (lf 8470158879)) (node (lf 120483) (lf 11426506755086) (lf 120483) (lf 120483)) (lf 219457))) (node (node (node (lf 39657095) (lf 11841667356696) (lf 39657095) (lf 39657095)) (node (lf 10418427941898248) (lf 21218475036) (lf 10418427941898248) (lf 10418427941898248)) (node (lf 14649952781) (lf 58769472) (lf 14649952781) (lf 14649952781)) (node (lf 62248653) (lf 16792827258940) (lf 62248653) (lf 62248653))) (node (node (lf 7189451020506244) (lf 15416291016748) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 63793843) (lf 58769436) (lf 63793843) (lf 63793843)) (node (lf 45591) (lf 55399466) (lf 45591) (lf 45591)) (node (lf 66973367) (lf 41016) (lf 66973367) (lf 66973367))) (node (node (lf 7471476828873860) (lf 65073187) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8739122713) (lf 8738253802859560) (lf 8739122713) (lf 8739122713)) (node (lf 104091) (lf 11291505739788) (lf 104091) (lf 104091)) (lf 218393)) (node (node (lf 7824008820896910) (lf 11565283686424) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 101059) (lf 13768073445428) (lf 101059) (lf 101059)) (node (lf 61196997) (lf 21513662484) (lf 61196997) (lf 61196997)) (lf 215373))) (node (node (node (lf 27015844487) (lf 26213891100) (lf 27015844487) (lf 27015844487)) (node (lf 61692587) (lf 14041341775900) (lf 61692587) (lf 61692587)) (node (lf 16247378249868) (lf 34144844876) (lf 16247378249868) (lf 16247378249868)) (node (lf 62511336) (lf 31986867236) (lf 62511336) (lf 62511336))) (node (node (lf 10877042234502) (lf 47269428) (lf 10877042234502) (lf 10877042234502)) (node (lf 8202250789) (lf 12390729017374) (lf 8202250789) (lf 8202250789)) (node (lf 102039) (lf 62504558) (lf 102039) (lf 102039)) (node (lf 33484820696) (lf 51421252) (lf 33484820696) (lf 33484820696))) (node (node (lf 6414433838244998) (lf 12526286288912) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 50166443) (lf 7895478133890088) (lf 50166443) (lf 50166443)) (node (lf 48719) (lf 25269663756) (lf 48719) (lf 48719)) (lf 204069)) (node (node (lf 26147) (lf 6344752262828056) (lf 26147) (lf 26147)) (node (lf 30791797381) (lf 7895479744502836) (lf 30791797381) (lf 30791797381)) (node (lf 61198023) (lf 12251952079892) (lf 61198023) (lf 61198023)) (lf 217431))))) (node (node (node (node (node (lf 71301) (lf 211297) (lf 71301) (lf 71301)) (node (lf 84517) (lf 8737289582694424) (lf 84517) (lf 84517)) (node (lf 8036632797480068) (lf 8741141631516724) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64868007) (lf 16787446984724) (lf 64868007) (lf 64868007))) (node (node (lf 22720877189) (lf 24470383644) (lf 22720877189) (lf 22720877189)) (node (lf 6051088909) (lf 14041878648860) (lf 6051088909) (lf 6051088909)) (node (lf 6020685853485730830) (lf 33340059726) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 121064) (lf 8597240898675748) (lf 121064) (lf 121064))) (node (node (lf 14177456166022) (lf 14044993460278) (lf 14177456166022) (lf 14177456166022)) (node (lf 15718443541) (lf 7190140077239326) (lf 15718443541) (lf 15718443541)) (node (lf 23374409) (lf 15350799304764) (lf 23374409) (lf 23374409)) (node (lf 66975467) (lf 23911755826) (lf 66975467) (lf 66975467))) (node (node (lf 9857679021583380) (lf 17061789054992) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 65895091) (lf 30108860456) (lf 65895091) (lf 65895091)) (node (lf 130783) (lf 31712139276) (lf 130783) (lf 130783)) (lf 208167))) (node (node (node (lf 18092549) (lf 205711) (lf 18092549) (lf 18092549)) (node (lf 8034428933981316) (lf 8949220450527256) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 14112033289) (lf 7895480012938294) (lf 14112033289) (lf 14112033289)) (node (lf 65393381) (lf 12254388970534) (lf 65393381) (lf 65393381))) (node (node (lf 11278859) (lf 13422887981086) (lf 11278859) (lf 11278859)) (node (lf 31859235493) (lf 14042952394780) (lf 31859235493) (lf 31859235493)) (node (lf 13040392777) (lf 58527752) (lf 13040392777) (lf 13040392777)) (node (lf 6705586425683814452) (lf 31987391526) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 19498866824) (lf 34134096960) (lf 19498866824) (lf 19498866824)) (node (lf 12943601780884) (lf 27421874206) (lf 12943601780884) (lf 12943601780884)) (node (lf 65385161) (lf 22315813896) (lf 65385161) (lf 65385161)) (node (lf 33354337) (lf 8600954971672636) (lf 33354337) (lf 33354337))) (node (node (lf 7616019) (lf 37772304) (lf 7616019) (lf 7616019)) (node (lf 8201198109) (lf 47212590) (lf 8201198109) (lf 8201198109)) (node (lf 118501) (lf 11291506264078) (lf 118501) (lf 118501)) (lf 220469))) (node (node (node (lf 51726981) (lf 219519) (lf 51726981) (lf 51726981)) (node (lf 86569) (lf 27420301336) (lf 86569) (lf 86569)) (node (lf 54368971) (lf 14183613110336) (lf 54368971) (lf 54368971)) (node (lf 62248619) (lf 23932727346) (lf 62248619) (lf 62248619))) (node (node (lf 10346576397) (lf 17480961031198) (lf 10346576397) (lf 10346576397)) (node (lf 10633245832530958) (lf 34124365852) (lf 10633245832530958) (lf 10633245832530958)) (node (lf 32940337861) (lf 28363538470) (lf 32940337861) (lf 32940337861)) (node (lf 126583) (lf 8316591358901290) (lf 126583) (lf 126583))) (node (node (lf 4974933053048890372) (lf 55658068) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 24608853655) (lf 12392071194664) (lf 24608853655) (lf 24608853655)) (node (lf 113363) (lf 8175711867140104) (lf 113363) (lf 113363)) (lf 213265)) (node (node (lf 10069198377858070) (lf 37781520) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 66944695) (lf 17072526508078) (lf 66944695) (lf 66944695)) (node (lf 30724709) (lf 25538624526) (lf 30724709) (lf 30724709)) (lf 202053))) (node (node (node (lf 6977933276680327) (lf 13765812719640) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31317117577) (lf 14039999593500) (lf 31317117577) (lf 31317117577)) (node (lf 27567950477) (lf 27701320776) (lf 27567950477) (lf 27567950477)) (node (lf 16317982808236) (lf 8174203796737060) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 6316368399) (lf 51150894) (lf 6316368399) (lf 6316368399)) (node (lf 92725) (lf 6415121812836382) (lf 92725) (lf 92725)) (node (lf 114393) (lf 114232) (lf 114393) (lf 114393)) (node (lf 31779433) (lf 25550683196) (lf 31779433) (lf 31779433))) (node (node (lf 14430743) (lf 66649123) (lf 14430743) (lf 14430743)) (node (lf 8739121705) (lf 14178781265960) (lf 8739121705) (lf 8739121705)) (node (lf 25475661) (lf 12940773193740) (lf 25475661) (lf 25475661)) (lf 217373)) (node (node (lf 30241275537) (lf 13764315330584) (lf 30241275537) (lf 30241275537)) (node (lf 11428727301) (lf 17066620911668) (lf 11428727301) (lf 11428727301)) (node (lf 64342725) (lf 11289873106964) (lf 64342725) (lf 64342725)) (lf 218447)))) (node (node (node (node (lf 71303) (lf 218465) (lf 71303) (lf 71303)) (node (lf 5263726380768838660) (lf 12389920562200) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 54366919) (lf 8953897133076532) (lf 54366919) (lf 54366919)) (node (lf 12674634408839240) (lf 13488902670356) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 27022135941) (lf 26894700572) (lf 27022135941) (lf 27022135941)) (node (lf 14641550861) (lf 24172846108) (lf 14641550861) (lf 14641550861)) (node (lf 32132402831) (lf 8952252160589908) (lf 32132402831) (lf 32132402831)) (node (lf 64875251) (lf 15964957601828) (lf 64875251) (lf 64875251))) (node (node (lf 10876100105) (lf 15419383005238) (lf 10876100105) (lf 10876100105)) (node (lf 15717386773) (lf 24469072926) (lf 15717386773) (lf 15717386773)) (node (lf 31769177) (lf 6905775927597064) (lf 31769177) (lf 31769177)) (node (lf 130687) (lf 16792815695928) (lf 130687) (lf 130687))) (node (node (lf 20574972553) (lf 8736601314180112) (lf 20574972553) (lf 20574972553)) (node (lf 65896107) (lf 45112364) (lf 65896107) (lf 65896107)) (node (lf 30257033889) (lf 13487825776652) (lf 30257033889) (lf 30257033889)) (lf 199979))) (node (node (node (lf 9710085) (lf 205173) (lf 9710085) (lf 9710085)) (node (lf 13838868007) (lf 8738251655375896) (lf 13838868007) (lf 13838868007)) (node (lf 5912387943877872648) (lf 8741141899952182) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65393353) (lf 44646442) (lf 65393353) (lf 65393353))) (node (node (lf 44898955) (lf 13424767036446) (lf 44898955) (lf 44898955)) (node (lf 16243074880676) (lf 17478939338780) (lf 16243074880676) (lf 16243074880676)) (node (lf 11828556983210000) (lf 29967294476) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 33484564149) (lf 22301143078) (lf 33484564149) (lf 33484564149))) (node (node (lf 75283) (lf 14595415386184) (lf 75283) (lf 75283)) (node (lf 8597930391455892) (lf 28495620126) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 47699) (lf 35680264) (lf 47699) (lf 47699)) (lf 199555)) (node (node (lf 81563) (lf 24196966416) (lf 81563) (lf 81563)) (node (lf 97855) (lf 47737902) (lf 97855) (lf 97855)) (node (lf 117411) (lf 21512089614) (lf 117411) (lf 117411)) (lf 219447))) (node (node (node (lf 10228231) (lf 26210238480) (lf 10228231) (lf 10228231)) (node (lf 7661178377) (lf 8951419473799192) (lf 7661178377) (lf 7661178377)) (node (lf 54367883) (lf 14596199980096) (lf 54367883) (lf 54367883)) (node (lf 65918635) (lf 26348652600) (lf 65918635) (lf 65918635))) (node (node (lf 27552717451) (lf 14591120418856) (lf 27552717451) (lf 27552717451)) (node (lf 10770135703634962) (lf 14183613110300) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 8600134121530564) (lf 58540088) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65400563) (lf 26353371186) (lf 65400563) (lf 65400563))) (node (node (lf 24333593221) (lf 17072546181216) (lf 24333593221) (lf 24333593221)) (node (lf 16930540702870) (lf 7893691427481640) (lf 16930540702870) (lf 16930540702870)) (node (lf 114379) (lf 13487292057608) (lf 114379) (lf 114379)) (lf 198933)) (node (node (lf 21650814607) (lf 27418204176) (lf 21650814607) (lf 21650814607)) (node (lf 8740698681) (lf 66649134) (lf 8740698681) (lf 8740698681)) (node (lf 28625477) (lf 32786409486) (lf 28625477) (lf 28625477)) (lf 209223))) (node (node (node (lf 9808650761) (lf 14178129583128) (lf 9808650761) (lf 9808650761)) (node (lf 15965644998792) (lf 17063668104220) (lf 15965644998792) (lf 15965644998792)) (node (lf 31863442061) (lf 8953899817431112) (lf 31863442061) (lf 31863442061)) (node (lf 66969323) (lf 43020324) (lf 66969323) (lf 66969323))) (node (node (lf 21378702987) (lf 30107549742) (lf 21378702987) (lf 21378702987)) (node (lf 15718443571) (lf 23126890526) (lf 15718443571) (lf 15718443571)) (node (lf 108231) (lf 55412804) (lf 108231) (lf 108231)) (node (lf 6777679273082794040) (lf 31724722236) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 40185479) (lf 10464704606224) (lf 40185479) (lf 40185479)) (node (lf 16255314473) (lf 44073000) (lf 16255314473) (lf 16255314473)) (node (lf 24418845) (lf 6696319497816076) (lf 24418845) (lf 24418845)) (lf 215327)) (node (node (lf 30107057304) (lf 6344065068055576) (lf 30107057304) (lf 30107057304)) (node (lf 28642218693) (lf 7895067427639348) (lf 28642218693) (lf 28642218693)) (node (lf 118375) (lf 22855832596) (lf 118375) (lf 118375)) (lf 212309)))) (node (node (node (node (lf 75403) (lf 200035) (lf 75403) (lf 75403)) (node (lf 30781297317) (lf 6415945641256984) (lf 30781297317) (lf 30781297317)) (node (lf 54365831) (lf 14180660314166) (lf 54365831) (lf 54365831)) (node (lf 12674634408824872) (lf 43073572) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 27022144137) (lf 28505319452) (lf 27022144137) (lf 27022144137)) (node (lf 14645746189) (lf 27400363036) (lf 14645746189) (lf 14645746189)) (node (lf 16385086164110) (lf 8953903038656608) (lf 16385086164110) (lf 16385086164110)) (node (lf 65922739) (lf 8316590553594916) (lf 65922739) (lf 65922739))) (node (node (lf 18702439554060) (lf 27431573568) (lf 18702439554060) (lf 18702439554060)) (node (lf 32932981427) (lf 14589757521950) (lf 32932981427) (lf 32932981427)) (node (lf 31765017) (lf 19899885576) (lf 31765017) (lf 31765017)) (node (lf 6885977045520137278) (lf 31165816888) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 11015690987656) (lf 6415119933788176) (lf 11015690987656) (lf 11015690987656)) (node (lf 17205419926682) (lf 26888671276) (lf 17205419926682) (lf 17205419926682)) (node (lf 30257297568) (lf 12938073110540) (lf 30257297568) (lf 30257297568)) (lf 219439))) (node (node (node (lf 39129733) (lf 215971) (lf 39129733) (lf 39129733)) (node (lf 31052354215) (lf 14176633782296) (lf 31052354215) (lf 31052354215)) (node (lf 15971962424516) (lf 8953897401511990) (lf 15971962424516) (lf 15971962424516)) (node (lf 8741766846058664) (lf 49365052) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 53288587) (lf 13770109259806) (lf 53288587) (lf 53288587)) (node (lf 8468059687) (lf 17066889341980) (lf 8468059687) (lf 8468059687)) (node (lf 124627) (lf 58530830) (lf 124627) (lf 124627)) (node (lf 33484548789) (lf 25545964586) (lf 33484548789) (lf 33484548789))) (node (node (lf 7400970914441363) (lf 17481641819208) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8470687271) (lf 34132786206) (lf 8470687271) (lf 8470687271)) (node (lf 48667) (lf 35692552) (lf 48667) (lf 48667)) (lf 208131)) (node (node (lf 9996488740972556) (lf 7893825645210640) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8740691487) (lf 33317486638) (lf 8740691487) (lf 8740691487)) (node (lf 118435) (lf 16376747580430) (lf 118435) (lf 118435)) (lf 213313))) (node (node (node (lf 39654023) (lf 51191824) (lf 39654023) (lf 39654023)) (node (lf 14107824677) (lf 8953893374980120) (lf 14107824677) (lf 14107824677)) (node (lf 14651005509) (lf 15421642156096) (lf 14651005509) (lf 14651005509)) (node (lf 25028547102764) (lf 13494292351036) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 27560057477) (lf 12392634017836) (lf 27560057477) (lf 27560057477)) (node (lf 48065203) (lf 54041628) (lf 48065203) (lf 48065203)) (node (lf 8600133718083732) (lf 15349719267364) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66973427) (lf 49313848) (lf 66973427) (lf 66973427))) (node (node (lf 12389946041476) (lf 58820192) (lf 12389946041476) (lf 12389946041476)) (node (lf 7664855577) (lf 7049403930012712) (lf 7664855577) (lf 7664855577)) (node (lf 128723) (lf 19900934156) (lf 128723) (lf 128723)) (lf 213273)) (node (node (lf 25677872783) (lf 30102568976) (lf 25677872783) (lf 25677872783)) (node (lf 21998972991544) (lf 7893830477048884) (lf 21998972991544) (lf 21998972991544)) (node (lf 26511909) (lf 11291507836948) (lf 26511909) (lf 26511909)) (lf 216393))) (node (node (node (lf 4758337233296296964) (lf 51195928) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 5372023466279846922) (lf 12529507520540) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 16245364197516) (lf 8741144852742220) (lf 16245364197516) (lf 16245364197516)) (node (lf 66969295) (lf 43032612) (lf 66969295) (lf 66969295))) (node (node (lf 27824824975) (lf 24201953332) (lf 27824824975) (lf 27824824975)) (node (lf 7126927893) (lf 17063668112414) (lf 7126927893) (lf 7126927893)) (node (lf 126687) (lf 60931688) (lf 126687) (lf 126687)) (node (lf 33484826856) (lf 31188373566) (lf 33484826856) (lf 33484826856))) (node (node (lf 41758343) (lf 11564209944592) (lf 41758343) (lf 41758343)) (node (lf 16257413657) (lf 26887622696) (lf 16257413657) (lf 16257413657)) (node (lf 30122813644) (lf 22853735436) (lf 30122813644) (lf 30122813644)) (lf 198949)) (node (node (lf 18979) (lf 7188490004479000) (lf 18979) (lf 18979)) (node (lf 28641168005) (lf 8739767241971764) (lf 28641168005) (lf 28641168005)) (node (lf 27037223) (lf 26345506836) (lf 27037223) (lf 27037223)) (lf 221525)))) (node (node (node (node (lf 99987) (lf 207209) (lf 99987) (lf 99987)) (node (lf 30783396517) (lf 7260370577680408) (lf 30783396517) (lf 30783396517)) (node (lf 9816541705) (lf 47743030) (lf 9816541705) (lf 9816541705)) (node (lf 61197993) (lf 22053691428) (lf 61197993) (lf 61197993))) (node (node (lf 7048439726935172) (lf 34332) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 25412589197) (lf 23580) (lf 25412589197) (lf 25412589197)) (node (lf 10892384785) (lf 9639002118152) (lf 10892384785) (lf 10892384785)) (node (lf 15733664309) (lf 25544916006) (lf 15733664309) (lf 15733664309))) (node (node (lf 21647138445) (lf 30115938368) (lf 21647138445) (lf 21647138445)) (node (lf 25414683285) (lf 17475986554910) (lf 25414683285) (lf 25414683285)) (node (lf 56994457) (lf 16789062871048) (lf 56994457) (lf 56994457)) (node (lf 17557085600958) (lf 8176268602279996) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 14864921996424) (lf 8948394743058448) (lf 14864921996424) (lf 14864921996424)) (node (lf 96829) (lf 30109909036) (lf 96829) (lf 96829)) (node (lf 54887) (lf 8316587332369420) (lf 54887) (lf 54887)) (lf 202035))) (node (node (node (lf 43326085) (lf 210303) (lf 43326085) (lf 43326085)) (node (lf 15829951401634) (lf 39878680) (lf 15829951401634) (lf 15829951401634)) (node (lf 15971962424456) (lf 14595394670656) (lf 15971962424456) (lf 15971962424456)) (node (lf 29152811) (lf 60899432) (lf 29152811) (lf 29152811))) (node (node (lf 72205) (lf 14594742986782) (lf 72205) (lf 72205)) (node (lf 14914706983) (lf 28476211228) (lf 14914706983) (lf 14914706983)) (node (lf 6128983214411523140) (lf 55388180) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17075377121460) (lf 31720003626) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 11422413333) (lf 17482178690124) (lf 11422413333) (lf 11422413333)) (node (lf 5588619561984091158) (lf 15415736556584) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 38427) (lf 15961199505416) (lf 38427) (lf 38427)) (lf 206089)) (node (node (lf 5119330265992800268) (lf 14038120562704) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17062194735) (lf 17070110579758) (lf 17062194735) (lf 17062194735)) (node (lf 124611) (lf 11426513046542) (lf 124611) (lf 124611)) (lf 220481))) (node (node (node (lf 43851399) (lf 12528862129176) (lf 43851399) (lf 43851399)) (node (lf 10421728490834952) (lf 12390725860380) (lf 10421728490834952) (lf 10421728490834952)) (node (lf 5984586550283113540) (lf 65073216) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62248621) (lf 26348658756) (lf 62248621) (lf 62248621))) (node (node (lf 14041896524426) (lf 45172268) (lf 14041896524426) (lf 14041896524426)) (node (lf 48064147) (lf 17484844941340) (lf 48064147) (lf 48064147)) (node (lf 36375) (lf 58545194) (lf 36375) (lf 36375)) (node (lf 64868023) (lf 60870712) (lf 64868023) (lf 64868023))) (node (node (lf 14592727393412) (lf 65095288) (lf 14592727393412) (lf 14592727393412)) (node (lf 16257413687) (lf 24471694376) (lf 16257413687) (lf 16257413687)) (node (lf 128667) (lf 11428944694284) (lf 128667) (lf 128667)) (lf 220441)) (node (node (lf 7824008820894862) (lf 20413167640) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 102083) (lf 14042952400948) (lf 102083) (lf 102083)) (node (lf 61196965) (lf 12940775290900) (lf 61196965) (lf 61196965)) (lf 216397))) (node (node (node (lf 22722974343) (lf 22591328284) (lf 22722974343) (lf 22722974343)) (node (lf 61691531) (lf 17065010286620) (lf 61691531) (lf 61691531)) (node (lf 106063) (lf 28508203086) (lf 106063) (lf 106063)) (node (lf 62511336) (lf 32792176676) (lf 62511336) (lf 62511336))) (node (node (lf 7258857692533894) (lf 51210292) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8202250773) (lf 8738115021727774) (lf 8202250773) (lf 8202250773)) (node (lf 126615) (lf 64071284) (lf 126615) (lf 126615)) (node (lf 33484296408) (lf 32800565316) (lf 33484296408) (lf 33484296408))) (node (node (lf 78361) (lf 19344144400) (lf 78361) (lf 78361)) (node (lf 50166427) (lf 27692932136) (lf 50166427) (lf 50166427)) (node (lf 65119) (lf 25538100236) (lf 65119) (lf 65119)) (lf 207141)) (node (node (lf 84643) (lf 6415121007530008) (lf 84643) (lf 84643)) (node (lf 8036632798268098) (lf 8739904680926260) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61197991) (lf 8597238751192084) (lf 61197991) (lf 61197991)) (lf 221527))))) (node (node (node (node (node (lf 75397) (lf 213345) (lf 75397) (lf 75397)) (node (lf 5262036981152760836) (lf 22588444696) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 101959) (lf 30112006196) (lf 101959) (lf 101959)) (node (lf 60657319) (lf 8597925945964564) (lf 60657319) (lf 60657319))) (node (node (lf 27015844485) (lf 26220194844) (lf 27015844485) (lf 27015844485)) (node (lf 14641550885) (lf 14179318126620) (lf 14641550885) (lf 14641550885)) (node (lf 6020685853350202382) (lf 34145369166) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 124531) (lf 12941289091108) (lf 124531) (lf 124531))) (node (node (lf 74257) (lf 14592999467062) (lf 74257) (lf 74257)) (node (lf 8201194005) (lf 7471615056047134) (lf 8201194005) (lf 8201194005)) (node (lf 31765077) (lf 18826139656) (lf 31765077) (lf 31765077)) (node (lf 130811) (lf 16791473516594) (lf 130811) (lf 130811))) (node (node (lf 9857679021583368) (lf 37763088) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 50161323) (lf 8952246255009832) (lf 50161323) (lf 50161323)) (node (lf 114335) (lf 31980575756) (lf 114335) (lf 114335)) (lf 214313))) (node (node (node (lf 5511685) (lf 218023) (lf 5511685) (lf 5511685)) (node (lf 8034429470852228) (lf 12527362665496) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 14114132489) (lf 8739904949361718) (lf 14114132489) (lf 14114132489)) (node (lf 61197001) (lf 22322114598) (lf 61197001) (lf 61197001))) (node (node (lf 11279883) (lf 26213899294) (lf 11279883) (lf 11279883)) (node (lf 31855037069) (lf 14180391872540) (lf 31855037069) (lf 31855037069)) (node (lf 10891858449) (lf 15343538936844) (lf 10891858449) (lf 10891858449)) (node (lf 13096641922902068) (lf 32792700966) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 21512920204) (lf 34142485568) (lf 21512920204) (lf 21512920204)) (node (lf 16792832795812) (lf 7895476791712798) (lf 16792832795812) (lf 16792832795812)) (node (lf 56988313) (lf 11425701448712) (lf 56988313) (lf 56988313)) (node (lf 33354305) (lf 13494539814974) (lf 33354305) (lf 33354305))) (node (node (lf 7616011) (lf 6415944567515152) (lf 7616011) (lf 7616011)) (node (lf 21723960600620) (lf 24444431406) (lf 21723960600620) (lf 21723960600620)) (node (lf 120549) (lf 11428945218574) (lf 120549) (lf 120549)) (lf 210231))) (node (node (node (lf 6907426824589445) (lf 13420736819216) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 7661178405) (lf 7473263518194712) (lf 7661178405) (lf 7661178405)) (node (lf 61709003) (lf 15420568410176) (lf 61709003) (lf 61709003)) (node (lf 65920747) (lf 23932739634) (lf 65920747) (lf 65920747))) (node (node (lf 4829408839209325572) (lf 12392097146920) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 10633247847109646) (lf 14045636759580) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 32940337813) (lf 108192) (lf 32940337813) (lf 32940337813)) (node (lf 33354359) (lf 46690354) (lf 33354359) (lf 33354359))) (node (node (lf 24333593235) (lf 55674452) (lf 24333593235) (lf 24333593235)) (node (lf 25683644055) (lf 7049266491058216) (lf 25683644055) (lf 25683644055)) (node (lf 113355) (lf 6909211901459464) (lf 113355) (lf 113355)) (lf 216337)) (node (node (lf 10069198377858062) (lf 17474107506704) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 66944671) (lf 58769454) (lf 66944671) (lf 66944671)) (node (lf 27576901) (lf 26343933966) (lf 27576901) (lf 27576901)) (lf 204101))) (node (node (node (lf 70153) (lf 13770107686936) (lf 70153) (lf 70153)) (node (lf 22726396040) (lf 14177439071260) (lf 22726396040) (lf 22726396040)) (node (lf 31863445133) (lf 28506630216) (lf 31863445133) (lf 31863445133)) (node (lf 122479) (lf 22860026916) (lf 122479) (lf 122479))) (node (node (lf 10611335695) (lf 26894700590) (lf 10611335695) (lf 10611335695)) (node (lf 8202250803) (lf 11566095290398) (lf 8202250803) (lf 8202250803)) (node (lf 111303) (lf 55408700) (lf 111303) (lf 111303)) (node (lf 31779385) (lf 26355992636) (lf 31779385) (lf 31779385))) (node (node (lf 14433815) (lf 66668158) (lf 14433815) (lf 14433815)) (node (lf 8739121689) (lf 14591099699240) (lf 8739121689) (lf 8739121689)) (node (lf 25475613) (lf 13490529011724) (lf 25475613) (lf 25475613)) (lf 220445)) (node (node (lf 30241272465) (lf 14176633763864) (lf 30241272465) (lf 30241272465)) (node (lf 5840188786643076100) (lf 47218740) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342693) (lf 6625951826855956) (lf 64342693) (lf 64342693)) (lf 221519)))) (node (node (node (node (lf 75399) (lf 220075) (lf 75399) (lf 75399)) (node (lf 5263726381305709572) (lf 20417895448) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 60658375) (lf 34138553396) (lf 60658375) (lf 60658375)) (node (lf 12674634408839208) (lf 16787446997012) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 22722978441) (lf 27431573532) (lf 22722978441) (lf 22722978441)) (node (lf 8199096845) (lf 24441805852) (lf 8199096845) (lf 8199096845)) (node (lf 16385086166214) (lf 33341632596) (lf 16385086166214) (lf 16385086166214)) (node (lf 65923827) (lf 16789594468388) (lf 65923827) (lf 65923827))) (node (node (lf 10876099081) (lf 51211318) (lf 10876099081) (lf 10876099081)) (node (lf 5552520258781471764) (lf 13765120655390) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 25473561) (lf 9639001331720) (lf 25473561) (lf 25473561)) (node (lf 33355375) (lf 25522371640) (lf 33355375) (lf 33355375))) (node (node (lf 21649239689) (lf 21244165136) (lf 21649239689) (lf 21649239689)) (node (lf 47011483) (lf 24204306476) (lf 47011483) (lf 47011483)) (node (lf 30257297624) (lf 18811482124) (lf 30257297624) (lf 30257297624)) (lf 210223))) (node (node (node (lf 18098693) (lf 207221) (lf 18098693) (lf 18098693)) (node (lf 5299825134215644166) (lf 24467500056) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5912387943877871624) (lf 30112530486) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65393321) (lf 12942120613930) (lf 65393321) (lf 65393321))) (node (node (lf 53287563) (lf 21918941214) (lf 53287563) (lf 53287563)) (node (lf 16241060825228) (lf 24444431388) (lf 16241060825228) (lf 16241060825228)) (node (lf 43603) (lf 15972885909516) (lf 43603) (lf 43603)) (node (lf 32947153589) (lf 15965226037286) (lf 32947153589) (lf 32947153589))) (node (node (lf 13380115) (lf 14595423774792) (lf 13380115) (lf 13380115)) (node (lf 16792832788628) (lf 30106239006) (lf 16792832788628) (lf 16792832788628)) (node (lf 47691) (lf 25268615176) (lf 47691) (lf 47691)) (lf 205711)) (node (node (lf 79507) (lf 12526288923664) (lf 79507) (lf 79507)) (node (lf 8740695599) (lf 27669332014) (lf 8740695599) (lf 8740695599)) (node (lf 120551) (lf 12940773718030) (lf 120551) (lf 120551)) (lf 205117))) (node (node (node (lf 10231303) (lf 13770105589776) (lf 10231303) (lf 10231303)) (node (lf 14107824679) (lf 30104666136) (lf 14107824679) (lf 14107824679)) (node (lf 8247326714725514) (lf 15420836846656) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 61707947) (lf 41984056) (lf 61707947) (lf 61707947))) (node (node (lf 23257750149) (lf 15415754145832) (lf 23257750149) (lf 23257750149)) (node (lf 10774259140945442) (lf 15420568410140) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 7755433910044820) (lf 28369305660) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66974455) (lf 46702642) (lf 66974455) (lf 66974455))) (node (node (lf 28628560517) (lf 58769443) (lf 28628560517) (lf 28628560517)) (node (lf 8668436843023510) (lf 8738116363905064) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 128735) (lf 19095624716) (lf 128735) (lf 128735)) (lf 205077)) (node (node (lf 25677872795) (lf 27686640656) (lf 25677872795) (lf 25677872795)) (node (lf 17071677) (lf 12531120761908) (lf 17071677) (lf 17071677)) (node (lf 28625445) (lf 19079917582) (lf 28625445) (lf 28625445)) (lf 211273))) (node (node (node (lf 9808654857) (lf 14590446446616) (lf 9808654857) (lf 9808654857)) (node (lf 31182900360) (lf 41434140) (lf 31182900360) (lf 31182900360)) (node (lf 31867640461) (lf 34143796296) (lf 31867640461) (lf 31867640461)) (node (lf 62772943) (lf 25275955236) (lf 62772943) (lf 62772943))) (node (node (lf 27821153931) (lf 83502) (lf 27821153931) (lf 27821153931)) (node (lf 8201201189) (lf 12528165346334) (lf 8201201189) (lf 8201201189)) (node (lf 126675) (lf 58558532) (lf 126675) (lf 126675)) (node (lf 33485089513) (lf 31993158716) (lf 33485089513) (lf 33485089513))) (node (node (lf 48050839) (lf 7469551592681488) (lf 48050839) (lf 48050839)) (node (lf 16255314457) (lf 17477328732200) (lf 16255314457) (lf 16255314457)) (node (lf 59095765) (lf 22316862476) (lf 59095765) (lf 59095765)) (lf 217375)) (node (node (lf 30107057296) (lf 6414433812757528) (lf 30107057296) (lf 30107057296)) (node (lf 30789702341) (lf 26890768436) (lf 30789702341) (lf 30789702341)) (node (lf 29151847) (lf 23929578516) (lf 29151847) (lf 29151847)) (lf 214357)))) (node (node (node (node (lf 83595) (lf 207203) (lf 83595) (lf 83595)) (node (lf 24337795717) (lf 12389923711000) (lf 24337795717) (lf 24337795717)) (node (lf 8106588688450694) (lf 14592978747446) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12674634408300584) (lf 12254120535076) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 5921439234722948) (lf 30107549724) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 25412589221) (lf 27669322780) (lf 25412589221) (lf 25412589221)) (node (lf 8389164117101710) (lf 34150087776) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8813030826419378) (lf 22860551206) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 18702439554056) (lf 28496930880) (lf 18702439554056) (lf 18702439554056)) (node (lf 24340417173) (lf 15414394388510) (lf 24340417173) (lf 24340417173)) (node (lf 59093717) (lf 6695219449309192) (lf 59093717) (lf 59093717)) (node (lf 34291441343) (lf 31972696120) (lf 34291441343) (lf 34291441343))) (node (node (lf 7610840062175368) (lf 11564216242192) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 17205419922586) (lf 27425544236) (lf 17205419922586) (lf 17205419922586)) (node (lf 30257295520) (lf 8316449893414924) (lf 30257295520) (lf 30257295520)) (lf 220463))) (node (node (node (lf 43324037) (lf 199555) (lf 43324037) (lf 43324037)) (node (lf 31048683143) (lf 14588952215576) (lf 31048683143) (lf 31048683143)) (node (lf 14870436743304) (lf 34139077686) (lf 14870436743304) (lf 14870436743304)) (node (lf 29153899) (lf 49889342) (lf 29153899) (lf 29153899))) (node (node (lf 44906123) (lf 14040692201502) (lf 44906123) (lf 44906123)) (node (lf 6319525391) (lf 47737884) (lf 6319525391) (lf 6319525391)) (node (lf 108179) (lf 28357193742) (lf 108179) (lf 108179)) (node (lf 32943483573) (lf 26351274026) (lf 32943483573) (lf 32943483573))) (node (node (lf 76309) (lf 14183643782220) (lf 76309) (lf 76309)) (node (lf 7664848407) (lf 23129511976) (lf 7664848407) (lf 7664848407)) (node (lf 42571) (lf 31174217736) (lf 42571) (lf 42571)) (lf 220075)) (node (node (lf 9998687764228108) (lf 8738250581634064) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17062723119) (lf 32814) (lf 17062723119) (lf 17062723119)) (node (lf 124651) (lf 22048950286) (lf 124651) (lf 124651)) (lf 215361))) (node (node (node (lf 43848327) (lf 21917349912) (lf 43848327) (lf 43848327)) (node (lf 14103628297) (lf 34131213336) (lf 14103628297) (lf 14103628297)) (node (lf 10891856397) (lf 17070915889216) (lf 10891856397) (lf 10891856397)) (node (lf 12814616116631596) (lf 25274916924) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 11839114384516) (lf 14591657289772) (lf 11839114384516) (lf 11839114384516)) (node (lf 32662973107) (lf 17070915889180) (lf 32662973107) (lf 32662973107)) (node (lf 45639) (lf 55397414) (lf 45639) (lf 45639)) (node (lf 64874167) (lf 49839160) (lf 64874167) (lf 64874167))) (node (node (lf 14588969297028) (lf 17484854656096) (lf 14588969297028) (lf 14588969297028)) (node (lf 16255315509) (lf 7190141419416616) (lf 16255315509) (lf 16255315509)) (node (lf 108187) (lf 6695219986180108) (lf 108187) (lf 108187)) (lf 214297)) (node (node (lf 7821947101064334) (lf 33323806736) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 35395) (lf 8738255413472308) (lf 35395) (lf 35395)) (node (lf 62247653) (lf 42018836) (lf 62247653) (lf 62247653)) (lf 211277))) (node (node (node (lf 20573393543) (lf 17480959458328) (lf 20573393543) (lf 20573393543)) (node (lf 10492233063875594) (lf 22565376028) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 16247378252940) (lf 30118297676) (lf 16247378252940) (lf 16247378252940)) (node (lf 17486886587598) (lf 31181557796) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 27824823947) (lf 15417364758580) (lf 27824823947) (lf 27824823947)) (node (lf 15717393957) (lf 41442334) (lf 15717393957) (lf 15717393957)) (node (lf 114327) (lf 61974124) (lf 114327) (lf 114327)) (node (lf 33484826840) (lf 31725246526) (lf 33484826840) (lf 33484826840))) (node (node (lf 48053911) (lf 19339425808) (lf 48053911) (lf 48053911)) (node (lf 16255308313) (lf 27424495656) (lf 16255308313) (lf 16255308313)) (node (lf 114271) (lf 6696731814679564) (lf 114271) (lf 114271)) (lf 199973)) (node (node (lf 20003) (lf 7258858749180952) (lf 20003) (lf 20003)) (node (lf 30791801541) (lf 27427641396) (lf 30791801541) (lf 30791801541)) (node (lf 62771943) (lf 12251945788436) (lf 62771943) (lf 62771943)) (lf 210263)))) (node (node (node (node (lf 6836920372497540) (lf 209257) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6345029317903492) (lf 7893689279997976) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 10890808841) (lf 26891292726) (lf 10890808841) (lf 10890808841)) (node (lf 33481412297) (lf 15964972306468) (lf 33481412297) (lf 33481412297))) (node (node (lf 7048439728771718) (lf 99868) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31859235499) (lf 34124356636) (lf 31859235499) (lf 31859235499)) (node (lf 13040393801) (lf 15343269451784) (lf 13040393801) (lf 13040393801)) (node (lf 16271059509) (lf 43556902) (lf 16271059509) (lf 16271059509))) (node (node (lf 21647138441) (lf 33337176128) (lf 21647138441) (lf 21647138441)) (node (lf 32932981413) (lf 26885001246) (lf 32932981413) (lf 32932981413)) (node (lf 59093705) (lf 22047377416) (lf 59093705) (lf 59093705)) (node (lf 17557083503806) (lf 8317006091683900) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 14864921995400) (lf 23123220496) (lf 14864921995400) (lf 14864921995400)) (node (lf 8740170285) (lf 33331146796) (lf 8740170285) (lf 8740170285)) (node (lf 58983) (lf 13487828928524) (lf 58983) (lf 58983)) (lf 207155))) (node (node (node (lf 51714693) (lf 211867) (lf 51714693) (lf 51714693)) (node (lf 15828072088710) (lf 7472851201331224) (lf 15828072088710) (lf 15828072088710)) (node (lf 15971962423432) (lf 15420031537216) (lf 15971962423432) (lf 15971962423432)) (node (lf 62773995) (lf 61948012) (lf 62773995) (lf 62773995))) (node (node (lf 6047408653) (lf 15415081746462) (lf 6047408653) (lf 6047408653)) (node (lf 14910508559) (lf 30089969692) (lf 14910508559) (lf 14910508559)) (node (lf 6128138514200037396) (lf 58533908) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8742593090398388) (lf 32793749546) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 11422415381) (lf 14596220692558) (lf 11422415381) (lf 11422415381)) (node (lf 5588619149531696150) (lf 17065010289704) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 63003) (lf 16785836371976) (lf 63003) (lf 63003)) (lf 208137)) (node (node (lf 9998691925764108) (lf 14175560040464) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 17062194719) (lf 54041646) (lf 17062194719) (lf 17062194719)) (node (lf 124579) (lf 22854259726) (lf 124579) (lf 124579)) (lf 222127))) (node (node (node (lf 52240007) (lf 13424765463576) (lf 52240007) (lf 52240007)) (node (lf 22726658697) (lf 12528165338140) (lf 22726658697) (lf 22726658697)) (node (lf 5984022775292528652) (lf 17488066179136) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62245581) (lf 16798732839016) (lf 62245581) (lf 62245581))) (node (node (lf 14041895736452) (lf 51206188) (lf 14041895736452) (lf 14041895736452)) (node (lf 63794867) (lf 65073180) (lf 63794867) (lf 63794867)) (node (lf 60951) (lf 55403570) (lf 60951) (lf 60951)) (node (lf 8953906156129462) (lf 61921336) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 14592728181380) (lf 65073219) (lf 14592728181380) (lf 14592728181380)) (node (lf 7664849433) (lf 8949360036965416) (lf 7664849433) (lf 7664849433)) (node (lf 8811378329097370) (lf 11703822603276) (lf 8811378329097370) (lf 8811378329097370)) (lf 211229)) (node (node (lf 7824008685366414) (lf 12389920552984) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 104131) (lf 14180391878708) (lf 104131) (lf 104131)) (node (lf 64346853) (lf 16789066016788) (lf 64346853) (lf 64346853)) (lf 210255))) (node (node (node (lf 27017941639) (lf 23128201244) (lf 27017941639) (lf 27017941639)) (node (lf 16103487915146) (lf 44060700) (lf 16103487915146) (lf 16103487915146)) (node (lf 6020685853485732934) (lf 8741145121177678) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62511336) (lf 12254093272100) (lf 62511336) (lf 62511336))) (node (node (lf 14175577117830) (lf 17480966798388) (lf 14175577117830) (lf 14175577117830)) (node (lf 15719494197) (lf 24200636446) (lf 15719494197) (lf 15719494197)) (node (lf 8670640303869078) (lf 64077428) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33355379) (lf 60870736) (lf 33355379) (lf 33355379))) (node (node (lf 7656974857) (lf 13763241588752) (lf 7656974857) (lf 7656974857)) (node (lf 65896125) (lf 8951009304419368) (lf 65896125) (lf 65896125)) (node (lf 48671) (lf 26343409676) (lf 48671) (lf 48671)) (lf 208165)) (node (node (lf 85667) (lf 11565289984024) (lf 85667) (lf 85667)) (node (lf 7473132551373956) (lf 27696077876) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64872167) (lf 12939141607444) (lf 64872167) (lf 64872167)) (lf 210267))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76a0d579ddd4212c9e75835c28e82b4f2f3df8f2d7c3c4561a04f274138f257a7c2760dc4eaf383878a0d6a0d27c3872d0a9cada0608eae7a7836d0a5c2a60a5803d834cb0e0bb835a0ef60cf27d89f21a460cb060836d831c88a2af60c30a4803d82fc27e2b58d3e7fb60bb2a48a961ca60072c3a00582dcb022c9600b1e2a0097acc1227ac60b32c08b2982bc10603b803d82ac95e1f189793d3d07e3d34b272918b253fbd07e3fb89c1829cdaa36c8b81828cb0228f8b1d3decf7e3de50874218fc74138fc5827c0d60c35a1306080d6684609b09d8309799cb0e1e39e65825c96a2af60933698ded823c9ba0c1608b0358305821cbba110608328589562c55f872589f853b9cf7e3b9607f3b6867a3d4d06a3d4607b404a07741a8ead81ccda23668b8164ec18228980d6204993a0c3a06f2708ea641f8fed81accea24760278098ed1819ce0a3818b81818c96a3818d2d3a8c9623a8605f15d9ddd816cb0a383878e391605707a8921268c9622b989a1814c962268499b1f68999813cf763b8838d812c962266501b4079019811c372810cec23aa5fcb0d182c67f28389422d08a0c241430ba882227f413f04f80060505fe33129fe180fcd5a3598b8180ec2767fbc95e7fb603716a872180cccda80bcce22e0602b2948331809d07e4025fdf2949fdd0d5c35607683ad3f6c6ce3f65ffb284895e7fe6023406901e3dd4fdb2578a120b1827a0c28ea63aa907e41d8ed23f6838a2998981807cda6806ca4a805cc5a37d507b41f9079804cc5a342600f36982ee802c5aa1a460071e182ee7995fa31e29fa1800c81a21e5fff3f68fa341d8fa13f7d06a3f75ffb260830a7fdcfda41d8ea97fccfda41d8ed57fbc9827facfde41a8ec60dc5fe72fb8e357f8cd9e2c28c322e08e0a3368e357f7c2de0cc5fdb2588d623238b813b8d01e3b84ec341d8ec17f5ced241f8f657f4c2de36d86917f3c34679a9fcb0dc9fc73b4907e3af5fc30b59e657c0cb027c05fbf3679fbb35a9fb728d8ded7ecca1e2c55faf0d583b1105c0621055fab2b987da2675fa72269e857c2c15a7c24c0f3038c0a27f5fa33839f9f36d8e397aec3fe3039eb97e6cbae3325f8301d81bd3add01e3ad5f5f05681ad3c6cf323ba49972f289963614f032928ded070cbfa7d741bb06e800a0704b3b294833513acc7a15d814e13a4b33027856e0fa8f021178b322ce84127e09f8d3c0c3ea3c08f0641b90723ba8f1a1048b367e35f9707d9f9302d89fd7b4c9ce2749ed13d7d04a3d75f8f053856e13a5f8b0f98ae206c5f872b789a17e0cf163ba5f7f00181f53e4d0063e45f7b7c18ee97ddc8ce2378abd7dccbf22e05f6f208803d32ac7ae25d87d12e9c3ea2e986121044c6f31b8ca97daca3227f5f6732e8b817aec0c61204dfb0219eb937acdea2748df97d8c3620d7803d7d7c0ba1215f5b0d787297d5c3ee199859d7d4cc8a13f5f4f415907240d480b1ed88da20247d71eb8ba225d87d57d2c3fa020863a11348c723488c62af4f3341b8f313aec30e39cce723ae505f2ac88ed399ce664175f4731b8bde32a8b46410906e4095f431ed88097cfc0c627f505b3e3904a4164f832ee8bc63424e5f3228cc9396c25e34483f63e08f8e3968e5e3cc8e9e41685a235286c60a15f3b0fe807a151843d7cdc0ba11f5f0741b8f01052c14a22d9f0613b5f330fe808a2f484497cbc7ba02f891a300882d7cacc823218abd7c9cd2235d5f231ed808a2f488017c7c7b60228bd22014ea328d89a5399ce663a84f374148f1741b8f1523dd0723cd48eb23d8a8e23a5f1b22488ed3a0d0063a04f8b4188f897c5c3fa0228bd21114ef341190623bc5f132e7805a1075f0f0599f0b32584fd7c1ccae3c5906e4105f032b78a2e2c85eff0fc809e15b845d7bece867bdd07e3b442072708eda41a8ff1080c20200682057bccd2218c8d7d7bbc6e61ae86ea4fe5eeb1b086ee5135ee70268be21175ee305c8abd7b7cd222ec8d717b6c16a2af5ed73018c7e33b5ed32c08e362ac891d3ead04e3ea5ecf2c08a422c95e8f2c09e8d7b2c1b22b883dd7a2cb067a259df67799da27f5ec732684fd7b0c7327afce163848b8121fde6e0ef835600f487321f89ce21c5ebb1ed89962f28809323cc923238abd7adca4e0cd5eb329383397abd00e30bd0763f64c2b30b8b3230a5eab2b5897e7a9c36e7a8cfde7a7d06a3b14fcb22188bd136c3fa0ff84d939bce6e3f25e9b28f8b027a18a8e2c75e970a883357a4cb062069e8f22289217a2c81a24a5e872068b022485e833838e3d79fcb022b88b1d79ec88a2385e776929a5a1279a6d79cc30e422ced241f8ea53f4ca520ce495b3b8901e422433f3278abd0cac33e27583291c9c8461f3895a3e190723f447231c98aba1c85e6f0b883520ef5e6b2bf83465eb5e670d683b15ebc762057545b51697ae60d86aa5f2545b51d945a1a894415ebc6ce1ad97ad057c2ce0e24157055815e2af5e6309985c5797c3ea1055e5b01d81b1) (ReplayFast.packedGroup 6 0x3b68fc241d62738298e3589bc9ba215626b1f088e9245cc8e245889d899c81a248626322488e5897c2ca1b1830d896c8122404ff73078ff640d625701c87fd894cbbe37c624f2238abd892c9f6248624705481bd0b9c2f20b962432908b1d88fc9ce2c7623b0b183460e162374029ef60e162330498a4a319a001874ca4a319a1d123fd08623f622f1f1897e22ea22b3ee8fe1864cad21f1a19225f62270b8803d888c35a0eb621f2f28801361c88a2474d7b3618b5235e621b2908b2d885c886240621329e8901883c2e209a620b7ff8855881cc061214ffb2b6827682687c68424e633988ff9880cc6221c61ff7fd830587ecade28b8b1d87dc08a2f4844d87cc88623f61d72b3a1e9874c87a86ec9f237d61af021880184bc88a248610b7fd897d820c87680ec9f237c5fdb3298cf97f2cbb61fe5f8f20688697c4c6be8745eeb01a80722675ee70bc9eab02c89fd7a5c7ee81242e70b9803d41fcd567f650772bda1d541cca3a86b414b2e681491c9c7ae1c9506f294a19541acad684b50672bf9fc9415cad680e4e5b1768e5921fcb0e21f504f2579ea9412cd968424fdb2bf8fd940fc61686e502f2bca081105cbaa10541432c3814131bcb8631b502b0fb9f8d409c6e67ba501f1289ee5401c3ea7c44f7f28e9e950e3cafe0e345a30fd85a1167c3f616745a70fd85a5166c3f6166445f0fb845d13bc3f213b47cf1eb87cd1f4c7ae1f444130fa8411107c3ea10749032bd8901260c95e260497b25789790e5cafe0e543872bf83850e4cafe0e44e2b2be8e29243caf6243490b2bd890923fcaf623f49072bd8905106c3ea106440f0fa840d3d2cf7e3d24e934078e913fdd0723fd500341c90553e1d0723e14eef41c8eed3eed04e3ee4e8f4138e8d3c4d04e3c44e6b41a8e693c3d06a3c34ff341a90653d0d06a3d04fb341d8fb13d8d07e3fc4f1f41f8f1d205cf622054fff3d8903d3e5cf623e54e7b4018e793a7d04a3a74b4741b90262d14ffb40b8b453fdd02a2d14a834008a813fccffe2a049c33fd89c13e6cffa2704e6b3fc89c1205cf9a205400339a8001118c3ee11861ef0b3838b2bf838987aca1e2c5caf22c5499b28c8ae626657af2bf97ad7f9cb0a7f9616b294a1697ebcb0e7eb5fc32c39fc11f5c05e1f541c30ff81c113ac3f213a5f370ff9f357c2c4027c25ef32f39ef17b1c4027b15e832c29e81113c3fa113444b0fe84491fec7b61fe48071ed880534bc96a34b426b25b8269110c3fa11044470fe844510fc3fa10f44830ff8481121c3fe1214b232c08b2111fc3fe11f447b0ff847911dc3fe11d49ab25889a9267c96226749a725889a5227c7be22747ff1ed87fd200c7b620049232c189212cbcb022cb482f1ee882d13fc40213f49272c18925247cb06247492b2c1892924bcb0624b4e472c28e4538dcb0a38d4e3f2c28e3d171c4061715e631019e61879c2de3f443bb2c383b90ebcb0e0eb43b32c383b10edcb0e0ed4e3b2c28e39390cb0a39060d31e1a0d1818cdaa81861e328f9e7d79bcb0e79b61df80f8de90efcb0e0ef61db20789fd875c38629e8901874c2ca7ecca1e2bc830e81e9fb1873c88a23b61cb3168de5871c06604b5fe736c9fe5870cade82861bf2c1881a27f61bb182861a74361b7367a1b337b8df63559fe186bc3320ce829282b43572c38355218c86227f61ab1e182ee1a461a725d99f9868cd9e37d619f34c8de93e8c8123f288563e88fb1866c2de0cd61973678dee37d8d5a7f861937ff8851863c2d6799618b8118301861c88a2b888e1860c3c6801617f2bf82c60e260870fea08585eca260379e713e9d06a3e9617780887a9813caf68134ecf3df8ecd3b4ced241fa1733d987a9813c1d681360eb1908331418c6b283a4f3b4188f3985bcec681d83017fbcad62829fed85acda637d4b2b2c083ca2ca60572c3881a81561671159c457e7cb0e1e49f9d858cb0e33a81ea38d89f224a615f3ef8f9d856c1a200f497f257897d855c1820dd615309c8ad634f9ff92c7cb022c7614f09d9ff9852c0da08c61473b08f69813e04e1ea6143204885984fcfbe3a160cb2b6a0c984ecad67fb61372948ded84ccdf62fd89fd84bc27e7fb612b3678ded849c27e0dc61233b68f521a0611f3cf8e6300090063985fd31e29fd1846cbae2e061170b18309057cafe1df815d7e8cb0a7e86113257826e260610f2bf8776057606b206a0697d4c9f60cb4e8b3b08e893f9d01e3f94e973df8e953efd07e3ef43131009f510c0c31226d8301842c77a7c34b272c083c62c96107379a0627f861033d38f6583fca7e298837183ee0763db60f72518ace2bc888683b8e863a3907e4138fbe405890226b8b1526cc9b626c868183cc95e283827e34f8ad6260499b258899983bc18224e82297eac9627ea60eb1d787a9839c9d627e8ded838cda230c8de5837c9fe3798c5a20b457774b9b7215d9d497f4c5aa7f460db1249a593abcdb63aba059826ca1282660d70b58b0e0f083ae0ce8332)) (q (ReplayFast.packedGroup 6 0x34885c56f4dbd27019d1617a9e09741c06608da5156fdc6021759cd56f4dbd26fd86027415bd317485d66f440ab02a831a95b6597339882624765932b9888a32f87ee23863af2198bb601c8805820ca4a820625324ea3ad7d1cbae8944b872e19f45963c0ba942602726b89ba2c5a0260e2658b28e81060a7832d961daf673785267765d5f3158df1746c0722ed88662005ccb14c807a06f5a7b14da52d694c4561de9d55691da527469cca1269a45694da7a12384a66945a7b69e84927576583004802e06b654795184ae1259a49951e54668f657f73e851e6c4657b0569f7f7df81b195dddd673b850675d65737759b061479ced95bc06a04e656b002802a0ab6567001801e0ab65631259cdd957c39a05881f5956cbc611162f3281a2f1955ce964086433281a431954c18208c5abf2f384413d2cd3e3d25ab76af85066ad5367062817e4d9654f01e843d90de4363b5654b3aa8ec20da4f4b83c827e3fa8f4a1885d47751850e73065471289cc1950c6a61159c4d94fc02a0ae653b2b382728626537055a4ca06b653394ca536742860a6f1653718186026fe65337839bee1869cfd82fca0e82f652f2f184418c9c0760ae437b2b6818a0de437f301a3250dac36a299837d94ac906297ca5e2c5652738f8e4236ca065948cc628004a6f29b8e69947c1f207b803d946c07e945c15206c651305681b1943c082022899d942c48636c8c06391467f1f6a2010fdc3ee0fd867d941cede3f18eda2bf81ce2048e6a940ca6e24062db8b68ed593fced60608ada8b664fb348a4f72ef8d7593cca2e2b7a04a81480860aa64ef2a48a961cb64eb3038485939de6e93883be21f8ab620a8921938c9f60ba8922937c89a00f64db24a892627da4d72ad83bd7eaca327ea64d328c8879933c4fe3258c8a34064cb01d807e26748ff335881222188fe38a64c78298e41930c10a03c803d914c07a91464bf05481fd92eccea2228d062478c3a31489f28f0645f255a45d92dccea34164b33ff8efd0edc35a0ed64af20a81e62486203049a20192ae3a21f3620f0d4a20d929ce7a40e64a3056a49f01981b1926cfbe925c936924c886241648f06087c66ac636f28fa36d889c2ea8894f4709d8a120d18f45922ccd66da64873e98dca21464832b8a0b1270caf620489c1853cad60b2a14d91fc34685f647b28a80d6897640b075908b90283953d1c2ce422a1ed187c9823d1861d91dcd92363986d91ce47291d9d661479ae991dc5061429af591cdcde6b58512733646f141850e7765d7f7789b121449d7d91ac082919cbce11364630b1908a85f645f0359fb1916cbf62fc89fd915cac626054832818a122829481914cbc6153844d913c1ea0eb430b0b28309912c7c625f64474ec8e4a4ea644300284fd90fc5420c44fe713d8b813d1cfe63d1643b8fc88698fec2728fe64373b0837590ce0268f7642f1bb82bf03483010acc2be00382b190aca4a3168869909dfe237a64232fe8485907c5be16a8d81906ca42824622f282a22d905c38a7fc89813d8c07a06b48a72298f61904c16600f640f32584fd902e2a224264072a38b1d900cc6234263ff09ea3fb1aa83098fdcf4e3a963f301c9f418fbc1d60e163eb036822d8f9c81207489098f8cd9e80663df2b18b158f6ccea24763d77bd900a40b63d32fba0658f3c9fa0ef63cb2fb8bb22e063c71dd81ca0e463c38198e358efc07a11363bb2ef8c7e2e063b738387298bac1ce8ba89058eccc6637d63af07382258eac1ce0e163a70349f118e8cf963bf639f2f088018e6ca4679f638738d8e3a333875a8e189098e5c34605763930d183898e3c82e27f638b073a25988acad23f2a22a25e63873f38ee60e363833af9ef63efa2ef8bb83858dfcf9e214637b1f19b3d8ddcb6235d63732f287f98dbcc6221e636b3478d758d9c2da04d636305481ad8d7c2de0ce635b206891d8d5ca7623063530d1837103ec0fa0b68b398d3cd9a34b634b01f87fd8d1ca528cda34327e83318cfcab623b633b01f8bca20161f3204a1f18cdca528cccc5e37d632f079803d8cac8062f088ed8c9c0ba121632308e89218c7e0262c5631b3678e358c5c5be34b631327389f60cd630f2f49f418c2c12a7ad63072548b158c0c64a7b7865d8bfc9fa0ce50173f190158bec2d60ce62f38bc89818bdc97e8bccc2e4038b158bbc9ba24048771f088758baca7a0e162e71f0897d8b8c0ae13462df28f8b2d8b6cec20db62d70b286c682662d31e483b18b3c7c222f62cb01f88018b1e07689d61ff3178de9216c812073885a89d608f87f8981216cfa6216485f217885a25da08d8b0c7c209b899d8afc9ba0c362bb02981318adc78e8aa62b304ca2af00782a98aace0e38e62a738e8e361d68cce0e489068a8cfc63b75ffb09e9ff9844cd32844629f01c806623a629b01d81ad8a5dff60c0629336b85ae34b49c32708faa216628f2e0a28b2258cde24762870d683bd8a0c06a04c627f2d88d7189ec85e7ffdffe25e6277) (ReplayFast.packedGroup 6 0x65fc16690356f767499a614199b92a1d9d2669852267c480b01f8bc22024053014825a5c98a863d799d2669850614899ba65799f159cc94e61f4a8765f99922a196f659c4a8719189ea2728a8565fc05265f8446020806e59c999165fc9ea2728bce2a15977033823165cc0060028209477d1de4788b8165ad8be33598a1658c1d259541930649715657c15a90f595b10184021cc501f34b8b810fbc3ee4074f1b3c685a5655c5aa1e5594f00481bd652c07a956593f80f8df164dcbba01e84455bfcbfa11e56fb34485a53d7d956669851e67444eb5ce8e525d0425b664825a13a96fa27a8b0227b8b0e27283da5bd8f5d5becb0a9738e525c54f5f3d7833513ac25a2c08b0e13a83da160805227b89ca18e933a0cd44eb27a89ca37d84e95bdcb022c383de04783d94cecbba4ce56732c089ee2c389ca976533b132806e1114f5f1908a853bece7a3be4f3b67299a612999493bdc6be3d14c6f669994a12b99e92e9d9ca669848e66c4a8737b84e9014c752014441391193ad096cba667440533bd84125bd89ee27a870e1a596e610084f613c805212285021728a8610d843a14d99c267d99f2096847e4ce8f5e1919672664425b1988b662fe847200f99ea0968c6e166c59a3ce90455bdcb0a2c387963bdc0522a88a9e674858267299d63bda5ba1e6872a18b997e0d9958513acb0a2c096f613a993239499255bdcb0a2c098c262d8e4a62e56f330184795b2d79a5e38e4a5e551a702e84753d7ca9e27a8f3f16d8d2d3bdcaa22a7872d3a0d75e0739341345c7721df974d2bbc06a04d4a87160805119dcbfa4ce458366999ca12384a6122867666c858265248a702b847d167c0ae11d458302b840f2fe847d064d7123929709063c096039409f1318d05016df7a02740530148752016817a2a185561c3818e67599d21e699c9063d6da0148a861d4805a05e8566155840e064870e063440f1d4805a05e8a8615585665b68052472999232284062c08b0e3cf83da04784ce1388bae2fe85b62e0418f06399f5064ccf2103418f16099d5014c0525b680522c098b60148b0a630805239298ba27a89ca8cc414735a98b1014c7522a88a9e0148ef61ca405305189ea27b80521a441471d49a061e99a01014c75210486626648a8601685021728aee27a89ee192864e1a5826e96b8f3e0838ba666a993665c805296c81463ba8efa3cc8e82167859a064818e34582622288ada0dc8dfa3af88a66824f3f2c08b0e0f74ef72c28b0e1e54a873d784220fe8752016817a2a88a9e3cf873218b85b26648aa22a68b0227b8b0e27283da0f782fa0cd820e08f81763bd8a853cfc42210d83fa1d484f23cf91a618b85b26649672468803d59ccb0227b8b0e27283da0f780ee0cd51a72a88a9e27a8b0a27b8b0e1ca86961e54f3f2a78f3e14d84f6108843a0fe89ea5b991a634b933a2fe8cf94cec47e0098b81469c5aa11d80ae9754f3f1d4805a14085ca2a88a9e27a8b0a27b8b0e18c86461cc872a1e586621a5a5ae6748b022c399c2664997e65a825e16683de01383660518f3e0838e820634f5f10887522c18aa22a789ea2c289ee2c395ce5b796ca3d786321cc872a59c87960758cd61a5a5ae5b999753d7c4222c096d22728b0a5b789ea3928dee5b54ef72c08be739497092a1cb0a27b89ca4ce9412469a0ae0cd4583160857a65aa5ae66c474f301847d016c7520164463026846113acb0a2c08e4e117ce5664b409f027857e11744132c28b0e9718795016d6f22a185021728b062c39956674841215699ba0168eea3bf9f063c58ffe1d399f613a996a054820a02e809266c8572117474f2c18b0a2c38cf231f9ed633b99ea66c8bda2e48c226788b32213996a6528236080441365596f214085426748ba617299f22e784123bd8f5e1d399d12e9c7a6672440f5b984d1016c3ea27989ea27b89ca105840e2e999de01699fe2368dfa65f445f2f9845d5b9cb062c296e55bcca8666956e7325a5c12a1d6fa14c99921088b062798b0a2c08b0e2728a865c396f657484f659e8cd607599626538cee0808bee08f995e64f887a656884e5b94a875be853214d842213d8b062a68b0a2a1a5d25bf995a23b89365bc65d30fe8e4a468a5d25c456fb5be9955976c3360f656fb15199921088b062c3a5da977a5d609095d65be9335977caa22a78731975d94a27b89ca97565db6648b062c3996a08e8201975c62e672833665f82fe50365c72a88a9e97165d327a89ca972e5ca37d65cf2c09709972cdee30ca03d8f7ca068f765c716a87315bec1ce5be65c33018ced96fcc223c2cffe3c265bb14c995596dcc067cd65b3014840d96bcb062c3816602e820919dc67667265ab2948df5969c5fa1809d2519dd9ea12a99a519cc67626f8671968c4ae696659f2928a5204e659b05984fd945c0c602e89213bccef232b5e5f0149e5d200df2220080721385bef9459bee1839cfd945c5e21779bc9782c81224f89011a3c9fa38d8e3a301868e1215c07))) (q (q (ReplayFast.packedGroup 6 0x20989fda04c7760d1a1ed256c95a0e5680f818a0318bfc9d28bf680b09d8981854c2c61b7a151a01c15606f65df9778e39a00cf2e40867ff222a4ad7d0cbc27d067fb9fe93fe1b6942d9fec6de1bb96899fdc26602082b99fcc9ce24867ef2f488059fac79682e67e71b486e61ba93f56c4c28e6c467e31ae86d255047eb293829e1fa67df10183fe1a767db0d1827291867d710184021c867d31d1a7919f3ccc615967cb2c1888a964a5967af8abe92b9f619f1c81224c88559f0ce36978a0317c3c2ce1dd9f0d9efc2ce1dda10e115a1219eee04284567b727c89d29bacc629ba67b305e80ce09562cf221a2cd9ebc7f22395e730b19e720e167ab85183759e9c2c60b3945d9e8c1821f1904d9e7d5b256587c6568679b4e893961f193996c4c35e6c4632b8ca88e59e5c4e213382da9084b472d190519e4cada06283755dfd77e07393499c0e7020e349ab35b87ee26a678f3578d2d9e2c17e0dd551f1da8762547678702e81f59b9c7c69b9a1f1932e4ca06c47eb1fa9eea932a50e02367837b48cea2a38a9224789f238d61f324ca1f19dfc55e7cc88e99dec9da2af67771f688719dcc6ea918676f069825597bcae297b8d859dadf3215767677d88abd84ec26e84e67631da87625d6670b1f0a7098e0c1ce221a3820dd487720388759d7df2e27f675b39b8f759d5ca0e34f834609f874284e67531ae86d21ba94299d1c6ba1ba945d885c93688566e79b9a7459d3c7c69d1674b3a58fe99c6c8869c667472838ad225e5f6b0b69f699d0cdba876673f1b986ba5ac632f14ca32d9cecdb61e28e419cdcbc21fe6733115978d9cbc2de8c2672b327889d9c9c93a3f267237af8abd6cade3622d9b299c7c7c2033a7119c6c93a240638b25388868e267172778e357e1ca2e7e1671328f881a21b5f6f1ee9f6d9c3c6de1b1979d9c2c26e664643b2068a3e90ea6319c1cbc22eb88699c0defa08a5ed333a9ed22c766ff36d8e359abc4229ab66fb1dc876261865d71978bbe97566f71dc876a5e459571cc99561cb66f31da87625d466ef20a80c99bac12621e66e73f18fe19b8cb5a2df8d759b7c0de0c366db01ea6658ddcb4a8dd66d7786860e7475bef6fb9d0e78085ea6ff66d31218826301892d9b3cb662de8dbe98766cb13381c213866c700181b5500c0a607d52df50080da4b766c3022a30d9afc08211266bb05481f59adcd2636f66b311d847a0308c0d887ca2e7e1a21e6645f6b2089f699abc0f211984cd9aac3fa10085559a9ddaa1789d8d9a8c9d227586959a7c422159669b2f184499a5c9d227586919a4cb4e2db8d759a3c1ce240668b029812d9a1cdb639066832728abd99fcd22991667b33581d29246677208887999ccbc6113632f05681b5077c1de8cb666f7cc887199ac93a8a966672f38449998def68d4465319e8d32165865189cccea89c64b72c1881a7da6273105a4b62ac8896313a2718b8e2e2138665f60f80d64dc665b35e9c09992cdae2dfa649995c43615962e38b88131994c1ca08a664f0e181c624b664b206a1be66c82e5991cbce35d66430fe864998fc1ca0e3663b980a637001800a07d663328fa0018d5c88607383868a8e2a22404a63298a35598bcc3a314a06598adcf291b9d79989d7ce34f98b1988c422133661f1ee896627f661b065819e00f5b1316ca60d6aadb1225d9aa9985daf222b9db5984cb4e2d78c69983c2d209a6343274a341982c4060ff8695981ddce77889766f95f532739f51980c87a21b8bb67d065ff0299fff019813544ad12644a803d442d10e442803d456dffe2145157455915a00f65fb460918600f65f736d8daa17165f303d887197bc9ce2c865eb2c889ce2758922974cab60eb644b2b4a44919dc3fe19d61572b6a1558fec2ca8fe49172a38915864ca0a86465a728aa5d1345c78234565a312aa5a18bccac68bc63c7182a5a58d4c2ce8f1625f28aa25d205cace8d447b31ec8815970cb0a970468f030868d732c15a73262d3290a12981ac2ee8b444172c2a0690fac3ea10565e73f59ef685f62f72818ac68bd599328b999191ac64691a65e316da061937c92a249882a93765df36c8daa819a03238f5f6b2589f69976cabe245c16a245600b36da009975c65e1928d2235c65d336486c637665cf0f082d60ce835682b5e0b2219e09971d24639592c1970c9661ee8a5236789fd1e6dc6e1e69c6596eca2e2b7a04996ccae22c865af1ed8b7a2d58a3a267a04a0a88d75956e53270285d26f565479519a45911c0d27ec643f0729a9d90cc7162af642b282906967acad667a5a030609ab149bcdb6680525749b8936252925549bd26e24f9251905c7be1eea3d97dec7b61eea429682ca362675a0729489661ee8da6680c2de27f59ff09e827244a59f390c838967ac27e0d1a415675c74267559e310884e1677c2f627f59d709f8ad67f359cb48a87c648c59c349e926a1f1929166ec752108864d66cc1de226892166accce3058cf9664cade26750572849055) (ReplayFast.packedGroup 6 0xa32e1f22858acaa64646f737a46e75959eb28482c60d1827ea3da46217f99e99b5e396792dfc68495cff3759e4940fe8ca40fa6d5184c61273f45e71799e0d780de0217686067405e0374385ee7805e4b3739e4989ec94e1f1a279a6fccde8d669bb2048942073908999bcc5a99ba545849cad684969b70f0a18da6cc3c641669af1d08ace7f369ab0118b8a21289761f4a83a30949c32048a2a2708f9a3758e7282769a713c803da68dfde879806a0ae699f364a7bd902c812902699b4218901a65c2ba0cd69934058b15421cafe3f08fce39a8ee6421698f8938b81a62c0c611f69531d787aa7f5a951a61ca4286869837f88e068c6697f2908d9e379697b1a88ed287b621f16a87354e4ccbe2e04f1b2b79eea8874b432eb8de92cdcd9e390441f2cd8b423c6841d4ccd3326ee9cb61829c914ccd3326ed85fe6ef533317e86167294d532e88d514b7d2de4cc80de03493914b7d2de51f69772ed8805a5cc8aa21187cd416ca462cb4d5325d8caa4168d51a5bc97632a905a352581b2fe9819a5accc623a581b7ae848203089fd5f4d81a5f48e566045e1397192a9219c866a52441b5e5978e395976d016c05a1065d27888879559cdc826d4857e711538359c9381742d87e250989d6fec01a0028135178c5364ce45df1789e12a5a86121779bf9178e96e1789d2617c9d01178c5e21859d09a5bdbc66f385e66f5696b7849bf217b9c0d784c61a18385ea78469670859ac1a58c01a002812d3bec04a3be80e5118c666118695f9469d0621b4e470bb8e46a56caba0ef69571dc90650c2c6b60c2695307582ce0e4694f33aa0a68f0694b2ed8c69827ca268275f6f2939f6e00f80fe21b69472b2895287a645709ba455a50c0a692f62978a5a4498d9cfbe7bd83468bb62a3075876a0e3a0268a862630b683c207883ad1fac1222938ae61f69faa1fa886e0a49f6e066a261399c3328d98329353c25e25d8d120a18e6635342830978281a4fc636798693b2ec8dde35d6937225892da4cc01e00a81fd3becefa0fa692f2b698ed31be6b211e8bfa31b692b9558229a49c4e213480ae1215f071e3835a8aa9e8227e997e0ef44637c18f321188b3e168692301ba91f2ee84499afc96e25882b93c1c6469af43ef2e383ee1f38f863c1691b83c827e3faa9173b38369a40c00a07f6587961a9018f3e5da8f3658f036894e69a650b0f2a2dd0bae50a96382ea0ef5e0fa459d0a78485f67836917a459d261749e19a45c5ce1779d1da44c456164690f3228c821cb690b247892620a81f5a41cd826828d756f2dbca17c9d1d961e9066c2851e961690714885266bd690373c9ad614aa585a3fcc0e8e367539d49459a3ecd961a068f709c906584fc88624e81d2241a13e83b68f3258896a36068ef0f182d688868eb254a31e8d468e736486c27c34e4736d8e4597ac1ea97a83ca2a38a96248a8e327d83ad421ca720e549bf0e4838e26e89be29e8a7e243908638a68df251a89694aa8db402a829a35ce0e38d68d321287cda33c6860df68cb6ff9c0a1849bc9835e0d60d4a5cda31cd9e8cd4c9f32784fda30c27691868bf09d9065993c2c227da64da2ec2de369a609a2dc6a21ea68b362c8e52648682b0e4838e26da8298bacfbe7bda2e994acede94a8fc626b89097a5cd6228d9e9597ac3ca97a49172ad8915915ca06915684f0d7a84da11ca06a11631736ba315912ca0a91265ff08da5fd837e0e2837485f289885d94dc96294d6507250a50523fc93223f64e30b8a4e189eca0a89e4ffb2848ff9823ca128234fa324c8fa1052c3f205247270128725a27ca1625581cea2768af18ca8ab3488d8186ec9ce86e577b07381ca5de57571d8876a5d568a71e58729a28ce0e8c6677b33aa779a27c812297689b3128df1a25c9468844c3f30f881e21a4a670758a65a24d88639498dda23c6ce1aa9839a22d8ba3949931a21ccbe342507725181ce285902e204900a2978fbe41d56e33688df54ccd33203596e1a20cbbe360687f25b896a1714b472d18d41a1ac1d6a1a687b4058901412c6be4126873034a871a1dca362686857281a8557c4c0de7c468731af830da1bcc4a37a62133ef9ef607383920e389ba884677b2c1888a9de8d859c3e70e50b86ae5136867313a8658cbc07a8cb686b1da83916e2c1ca6e2686730d8b81a18c03e044a311a17cceaa0f685b33188eda15cd329156853251987535fc96a35f684f16ea60d990c406990684b1328d09a11cac625e68433188869a0fc88a24967232588b06222a5969c860c72c1a0c51fcc7f22675e7b2c1888a9659e7a32f8cb6825539f075939da0ecf8640d62eb073a2ea26e8909a0dc88a8d66833033a199297cede7bd8fc64028a5e240682f2c1a5968254a6738d8e3a333875a94a838e2998a7a2c5901624163072b2a3059c8e5929c860972e09ebe825682b2998b158bbc886073a2ed94acede7bd8fc6402a529a09c88a8f668233138869105c88a105681f2098929a06c93e6f46817)) (q (ReplayFast.packedGroup 6 0x3f06887810a0999fbc04aa34675b060a7019c8c6c67b465a73058d3296965bf313a885267c99e929cd6a0aa6467009803a0bda61d918ca3637d640baa4a09d8f4c38640289b62c563833678b368f48e398c3cd9ea60a5a97f5c7aa7f59e6989edd366e1856e759616f1f18fa1808cb0a5bcaa7e9ac408702187fd7e0c3ce8865f4b09ea2957bfc0d285b5ed30d18a12a305cbf287a3f9728cae69c85c833d68eb68265c7b3d4867171ccbb235c9c632d88c69717c9528e95c272b4a2795f8c0d2862503b3b4838d40cd742393973d3e4cad6a2f4f870d1a9b93c2cada8e04e9b0d1a46139ed4165c895da3d1973539dcaf625080d62704e5b335aa61353c7aa808a3dd32ad73a395973d306cd622e5cd5680c4b3f9d687a928cded233a88f72a4a3191f4c0d68a5468b81e8309168caca2c544630d1a4090a1ccd684f40e709ca9ad025c09621280e69298c29063c6fa1bf9f7503ae90a08040475f8804670a409b2eda2c9011c18e71c8caa1408bd20229f167d2844e919848a17286267199c866eb9c620979c761689c7a13284c268d9c460bf8046118809a39d8e9a03a828620c89729fb45a30978d122e5848a374868a68d84be7118be21998c1e16888f640d468b374884e30a90323cc8e590cecbe23088f0a7bf418f5f8818e70a40e3025804a2e68846a5c821a038418f0639c7a0ce8caa716851a6b085022ee9f4a0128b9a01ea3be91985ca1899c666eb9c8671882fe353433b063833a68d85024ce9c790ced7e270a428b28ea049063c18e2109c75063ccaa716851a5f885020639c2a6b0807a7cea466172863a7219bae7198dd2306418f32a9c5a5f8818e010804a1228b9a146850270a9a3691984be7099c867119c663748be228c9efd063ccaa716851a5f885020638b3e2f89c2a6b09c4601e84be9199c6668d9c8671785ca18285da8ef9bae7188b520999e621a282ba0aa8a3a0ce418f1228caa2e69c5a14697e2140818e70a9ac2709807a68da4667199c86374a9aa3099bae40d863a1f4418f1229c822e69c5a7bf8f9240d903a3e18e7a1f388a212297e270a9c460a284be083818e68d4f931228f91720cb9a96f5c271409c2a6b09b5201b9c253e4cb9a3084cab716851671a4c1b0178b9a32aa96e3e48b3e40e8c19717cdd22e684b23509f4e30a4cab0178ca9118c25e11847d33e1804a21287d2a34897222882ba00a9f81709c2368d857e31439c595bec1324c2c01a06b500305581ad396c25e5be4d4b3529c261479c5d352c5121429c352dbcb6e3604a333c28c251f5c7d67298dd672f47d73738dca728442f1408bc6332428baa8aa9e1409c5a6b085121429c6a70a8bc67d29bae0138cca31f9c82aab9c860a29f227c5808a8c38832318848a99c897271e85ca1898b8a2f79c627198c223448dd240d9002352428b140851271a850a70a8bc67d29bae0138ccaaab9c862d79c7225d842e4e8817e06187d63e38e9e0a297e21829c650a2c5ca189828a0979c6110bdc8671c8ba21429c2a1449c6a1408bc67d29bae25d804e2698a3228d842e99c86267189c6639687d6061818a373930910bcba22f19f4a6eb897601b9a361d5862610b9c627198c6a3969c7a2128ca9aabcb6e18f9abe919a692360848a022806e3708c5e25c9c7268d9c7a2e3884a1f4aaaba0e8c29aa9cb6e3326aa314081b9aa7c502aa781ba6b0646718fa465aa7dc7e1469c5992dc11e3f447e72069f8e92da28a1f9a071aa6c3ca8016a970a89f85aa4e0fa1ea6a8f28fa4068d663b32928da68ec63a32ea87d28e883e9aa2dc4670a849268d4aef8068aeda98ea62912606b81a8aba7e76a870f983de0b5a2853d1c7621ad8f45889e22627f6a8320489422426a7f2aaa319a15cc2ea156107367a105a9ee5568fa6a77316a19da9cce523939809a9bce4a5f26a6b1d187a9a99c27625f6a633f58fbe87c6a5f367a2a9a96cad6a026a5709ca16f85b8369894c1828d98e86894687735aa875a94c06604caa4f00681b10dbcad609d836da92cc6621e6a473358e29a90cada060a725a8fcd9e8ad6a3b0b0aa377bda391a8cc35a0b583c20ec6a2f0b583c28886a2b294a0d5a89c3ce41662ef24ea2eda88c1120cd6a1f072aa1b1e0838da85c0ce2ce5efb98f9efa99463830d1818224ea381a84e3663af6a0f05f8231a82c11e0cd663f1daa63da81c27a9186a03324889d3a4ce923dd69ff2ed8de5a7ec2d280a487b29288793c1cbce3c168d32e3a8d1a7dc35a383878e1cb69f3a608cf529bc94a8f7490f3b78fc63b68afe20481d629b890da7bcda6294a16a37b8bb2a2a4d2ba1f9e6234a8abda7ac6e2a79c276037a295a78cda67ed69df1d6a2a9a76c02200b81fda75c40610087353e5c16a07f4e7f6b0821268d40e33e58e7e038526f2c2926da74c2da7aa69cba729c29a73c51a73369cb716850a6b069c798998b9a0cc26ea0c69c333aa319803c78680369933699fb9296c2ca8fe82721d08ea63aa8fee3b08a722968371) (ReplayFast.packedGroup 6 0x759b916d8db62abd8b121ed80162d98b560098d9e7e883da121a336ab7aa9e111a9724685b6300caaf6009820a4a1aa9e4619b6207591e16e9c032009820a4a18b722de8b662d5918647781d6335aa9e6e96afb09d8309abdea3eabcd24639492d54a4c2724a491fd8fbc2c60d1a3ed8f4cace0d18946073a52a8baa3d17a7cace7a76aef2049265abac1d24535eb30f082d67ac6ae71ada09dab8ce4e4b56adf069a96996bcae696b6adb0f29f01ab5d99291aa5b9ab4cb120f64e471e48e45a56c7b600587be00c8ae279fa1e228ba32a2388cc606b51d31e49f9e0bba959299ca66474690343a80d6499521ba2292194a4c7b609b8276a40929194cc93e747df7a49a4a5f204893e2975bcb747a53217685ee6f26acf40285a1ab2ca16ab1c93ea2f6ac327a8ded184de0eab086127806ac378385fe780631f8c7a391722c60272265fb005803a00c802697e6abf4aa8ace44f6ab30f1aab1aaee95649d6ab71ac87a9aaccae282d620b0f0a209aabc2d69706a9f4a1893ea9fdf7a4996a133b0a7d1447c01600e8032009910a44a9092447911a0b286b6284a09e03587c63aca7c73eaa7c5267c7b6005803a28d8ae6267a049428e95642845a324d85a139ec2faa84a4a644f8e7a4a36a1339492a9a55ca4279f692b34ca2d1929c7b6005803a664a4a696e6923369a8fd987ca36369a61da40ca3635a89a5956cd6a59bca3a59b5d1f94ca55a17585ea74768ff2c08a4298768af132a921a22cda62c382ee98764ff0d1a4fe8e4674f7cd86999d2cc8a966673ba4a8b15117c45ea229929117c45e6305f673309f659c0cbcea2b66c70aea4b7001a901857c1529b1a4bd240c8121f188869f1a15e24064233ee88bd8f9c276413633318fa6658c4dade6bc848e6b562533318d01887c4ce90884e1882c2d692d5f4b3178d095cfcfc687c57370359f495cbc48e76e4b47a96aa662e88b455cacda65054eaf834835a9ce8e0e3ab997e887875559bc2a226955db0a8a875505ca428cc50330a6a3111f5c93a89444eb13a8dc21f590325c9485b0358a220b1885a375966d4cfcad6289a20aa9950ff8959b3d13ad0fe5cf933e88684e94cfc4ea544933e0f19415544c3ca886533f8f984ea2909e7e46e933d23fcd961de88fd4cfd72e544972a4cf973646fc94e9d250ff5cf95da13a8a4243f91bd5c6c34641a4a739418e6a29ca3a943fd71a5c9a70250590fe13aa1fa5448e7a5cd670313a9f824cf5f4b1b39f499a1c6ce09ea1158f9e1fa13a571b22884ea46e97198b1c346a84a0c946eca428288c5a8068ade37a89f246e571b5ca894e544834606097267be9719822cda68cc5c9b289a08939ecad609d8772a5587a67b447d738690fe5cf84ea5c98e7a4cfaa26505a1fa5c686ea54497365cc95da2ca83ca9428ae21f557331da9ed139ec4ea39e971a9e097320749c9a828972a250a3e63f38e96544a0ee08b972e0359e7e2919415726c4ea39e971a9e097320748cce2b8972e24ea4923f38e9683b951139ec4ea39e8b1e274a8d55c8c7929a147d713a9f025cb97261ba87d539eca929bf8e362748e791f5c7d65cd87c65ca4e7b5c884ea2b8972e2b7a7825cc8b2e39e81ba4cf893a13a8ae25cb972672686ba54481826c75c9b38690fe5cf4e7b5c984eaa8983ca39e95115ebcfee3f5a74d59bc1ce25088120b1a2c682747d7726a3721fe8bb61f5508b0b39089545c79e9c0550f0ff83fa134550b2b59e9d541cada060834690d97ad46bded21e98f9143fd1ae43f9515440c6a2a5450ff13aa2d22908d9e37d8bb22c0910243f9e7e3168a323179fe2865950a541950e59b9abe25a8932a3f551746b95158fcdb865d0c3aa08051af46b84ea29091bf79f972d46bd1ae5d051bb21a887a2f2a3f146cc9f2366a28d46bc4ea28c84ea2908d9e37da2d25ccaa7eaa7972a24c91ba7ef8d5a46c91ae7f851bb13a8a423678df6317966e8b48bb22c0a8f26af91be46ea8ffa6a8d9e819a9721a3c68e7cfdf3ea3f6a9f13aa0172908d9e8056a7f5cc84ea8b48a423678df63058d322b6915a3169729a6ec4561ac9d31456ca0a1f189322049159a6bcd32a4fc6b6853674b09d80d6912a74a95450570d19055a36c3462059fc60e25c270368c16709689f27a89de3238cf90cfc33e1cd4cab348a93d13accaa13a9725a25c1cea27a896a3669ab3688c3237d697376da96f73a848e74f68eb4ce9a69a34e01a3168da2366a2b237a63bb3688d9a8accd0a8ee8d0586ce0420c1504b0b290495cec06a8ac571f0549e5932ad73a5c98caa5c7a1b18f9ccce33a97328f9971986ccd9e806972a46e91be37aa136a608c5e5058cea59b86e2a3497315c7d73a5c98caa367a01a5ca91ba46fa1b2378a982317a19633a966e5c797321b2a8d324f9db586ce1b25c98caaa97875a367a5aa5058d3236791ba46fa8d68ad8ce233695da80f8fda5c761b35c9973646e91be32a8d9e28da1b1a30cacaa3a68bf2b383468c7a10d921e486)))) (q (q (q (ReplayFast.packedGroup 6 0x1890ed497c382ab4515b2b49159495caca7175253250a895493c0628e8523b284aa653c6ca2e3c6522b073a8dd052c51a0525227284aa59488c896a6f521f346a939484cacea4b49172a98915482c54e652417305ca729327c17232752072b99e95480e41600551ff005a0dd479ce0e9f051e325aa649477ca2a9dc51cf24ea355472cad288b414b31c8149471c1a69f351a39f9a7f9465dfc6855518b13188a5461cda22fea5a945ccb4a2d88da2310916b9188d81455cace8c7514fa9e902d452c7469e2514334ca13944ac0668d8511f51282765565113384a315443e586441c56613a50ef2eaa4aa0fa50e301f880a236a4d28e747f32b987f1435d0d679d9d32435d0d669684a276e50d7127849a69b50cf43590ce736849e73b50d77309d3212a9d41433c4965cb4b6f2d38b6d15fdcc273d857e6db50bf7368dd673b50b317a9c8942adc2271285d271350a353984565504b6779989fa8164b570478b3907ec2ba00f82da41c40170058dc297181f90e3c1d61da838d07ec01607e913e0d18b722de8b662d590a24aa924643a86ea42a928e5cc91dd42ad0ea28a87b62dc8b7a2d98b56664826e9dc876a47750a34aa928600581fa44f8a460d189661eeaa26491aae242a926e79f81ce9d89276427c93a9d6509b108a301425ca0e2578af620497ad423ca460f450770b3888607588122888932a6641fb41d81fa4aa5077005918641d908e2758b2d424c9fa8ad508f27e83a6491a2aaab85077461803200990761e39e668a183ca07f5077491aae20054e7b36482ca3fb4a67aa183b507ec016370a5c5005c01697e81fa49144632848ad63b58c2ea4aa80907ed2c229981fa2c09a067de972aaaea1fa44f90ea49991a2a7a928d07ed2c2299928607ea9567de920a481893239e9222367a9dea35a8fe33391c60b084624434e7ba55920a7de920639e90764254e7b7e08e7a42f50771dc81ce8e28fce3b9910e3e8c3460e341fb29992c24a1913e79a8ede3f181fa42a9f8292990ea3d1928d07edf7aa5592768e29265005c1fa00592a900ec04671f401742691064b09286005803a290a88a41d83c692982ae4238fa24248a42a2292860058032a559f7a06c911ea8f87b649e99c24a49a01424ea3e43b4fa3290a88a0f1908e929909242c90e2a559f7a2b590d643381821f18a0aa408fa1424e4a6290a88a424a9564445093290a88a423801600ea4a60ab87b600c9092484a9567de827606c920a9239205424ca42a22908e0b286b6365a4a62bd801600c8026a559f7a06c8132424927264e925d424c2ca1ad8d962bd895e284a09a3a9aaee3fb508f92990964e8908e42490a21ad82ca7de8ffa427507742691064b08a42a22928641d921e43aa9567de9ece1ad82ca7c09276499912a3fe928d44acae22b790b2444df7a447509b44192c244a87b60058032009a9567de81b2426922a489911206091420f190c6929813203599ca6865143426922a06087b67c099ca6b3512b07e9239441d2c25448a6707e92a91a2cae20f29ecd07ed2c24a187b60058b7200e8b6607e91062998b0e44a8936452914e7deaa3e33b868aa22a00e6818a3647f82aa43b99c267f9c191a2caca24daa3e7de926a2858b66009922212191560f08b1643b868a4505157a8f8aca24d9f7a49a8a164798b164028fbe78281c659c468b4a48689453ea3e493514b386aaf144ad12aa8f927944ace5248a4a674b081fa299a8a2abc4a677de92564a18cce2999172a329169299df7a44a925228592564a18b722d98a663868ced299d27a3678e0e299512b7de92564a18ccea32aa7d446ca1687c910b3efaacd441d2c24a190aa442911a3339286441a5f9446c9462dc8b7a2d98b56461a8a24b583d6477510babd92c141dc2d600c802644643d70758cd61e0a52a26f41fb4b09b6242a92c26d88b120f590760f781f9441e3d244f41fb0099b6200c907607e9286005803a2d9912a6599a061219b4e46589fa441910a45584568cd9149442d286441912a0099b6200c81fa2d984866d389462dc914e4428cee9229221442cb12005803a00c80263839202aaf910a1da91e1453c9468d4a52a333a8d6462510744a89462c4914e47191ce4798e0e472aabe4418762478c346809a385473c9461dfa8967de91cd465d28641d912a0099b6200c81fa2d98b729708cee4659b69462c946335857a462a89674751974b58cd6478512b073aae9446c1fe8885077aabaaf10f5d0ea4b090766d880260f5803244681fe834511b4a1899e0f5921e28789462c4aabe2c5901281d900e30b900a2bd801600e803200982ca465912a446895e204aa3e3fb8d964505197287919609d928d465c2caa1c9c9a4979196a96917b317a19d41ddf7a4b043d76d88b124a1aabe2679f7a28789462c5900a7bd801600e82ae2c483d6009813245e82c68ea90760d1911945ed16a43d917a03582766895ba727ea3356d8eaf64a18b7200c8b66009820a6d88cee6e9a532479918a) (ReplayFast.packedGroup 6 0x540c19e092855e33c892624a8a8e27389f26869eea37b8d3251e95021af86d65e7550351e96ae54098395abe8b262a5503853958514fc48a07aa7e6939a4da06796f21578cf2433425f1d5850207aa0d20f0a8caa25a7e697a853e14e852e1bd8702092a4e68a1a64a930804201c810e8a789d627d89222a39eea5409a1a8398d326f09556097979e5f0942e1afa14d097c25e3bcc6b2107c6e250a425f76f9be27369d8e985825e1078ef1540d6a26f29bd234c96ae5b696be54056af5ac96ae25296a95afc7661a89c0274485ea78155035af970654094121a8a14d9fee4ae222a7f9a37c5469a08249771db8215b9d3117cdbe277185f276366179859db1502d1a21b386ca50257d35f4aa72a9b97c5a32c1ea33a878e936689797a92424b38e524a868873179a19974c1ea249892a2ada8e16c8c1ea00fa4e2974a4ad510d1a25109b225f26873710a32595fca961cc5de395f9de15a4d69a5a3894a5a4680b75c9cea1419dd136fcd1a36f5c632d49c619fec00600681bd9b1da5e1419a55025c7322ada6c67d8404b01280959f9c7be9b141772a38a9605d4d533728d519f3dc6a70a8506716662b1ee87be247801591bc4ea73ce46e98a9cf21459ccd98ae46e148a6296d8db6213a5f5b16c9f599f0e7aa247603b273a0399ead97e3278921979cc3a2e055bb5108c5a50c54a36189792598991a52895ba0d1877697992259e2cad26aa67733368d019d6ddaa7588506736672b3408bee342671774d850674b66c71ee8922005664300480360aba6419a9c3460b1a8860db594f00b994d7fcd2267fca47d6f7e6a66f79be19a9dbde9a96683a2b8d096f7dbde17e85d67645bdf6f985ce6f75c4300a800e06f460b1829c41149c01200d82b9143c01e00182b9142c50a1438526a73450f6b5850e6ba60932948d328245bf79168c696f0dbc26fd9be217a9d8d6fdc6021749bdd6f0dcda6fd9bc194fc00a94f664b0c8806a0aa65df1f1894a8bd65c301fa97589fcb4a89f63cf5e584566194ef7509975a57b97823bd953988dc6ee7b45c9f0b18a1e4555c8fa2b8de970dcb7e360460f1839c9270d86026ee460f7239c321839bb5723c5f617e9ba970edc3a72785d2723614b2ce824280a5197465a395769ca9238d5d8b383a5dd256c91e2488cce071895a38a5d7ba4ca6c50a9c2760a9a09974ac17e8525cfb0cd832a0b583dd6c2e9460b1a235142dcf275e850a6c25cd37cf86956cee7aa1ea5aef13f8c9e0d88abd6b6c34682f451b6ce9aee734851a6b65aef149850e6bb5b3b6ce9d2a1429d8955ad4ea1b99569735c9de8f345db97085da76985d273e45db18185da73565c37719cda17b9d8d94cca4a367a1c9934c9de323a071931e1fe8ee8df57e1e5ba86b9f8592ac74209fa1268afdea291248572898fa681da2be21552771e39275015cb9a01587cd929c16607f5a3768d821a6d45eef92993fe7bb9409929e4a65a986c65b564a71ad9eee5ad501f100870e407648f28d89fd922cae6873602f35ba051382ce06382a02d918e1fe2f3a92590ce362001a4bd26dcebe26daa358abc0068ab57e309c86d65f86417a2e9215846cf0684663cb11a86998f1c27e09c946d8edcc0e1a7639f28da39d8e8d17a8bc639f8128d62379638b09e95798dec6de09e8d3e70263570749539812cbb62eca0498c7ccea63e624b89283bd390c9f2390631700381358c0cace40b622f2f3a06580be02e931619f87e82b184ecc0220b611b7cc8bcea4160df020a91d82acf0a614605b09c91dd809cdf696a8a420f645571559f7b91c84e97dcc55a91b84e97d0cbc62ef903d7b3da5e1289dd5401ca528244ef32e78ef24015e9727789e21a45e7730c9a19783c53e13a5e0314d84e9259c40225a89667805d432a989622a29d41782c40225a89663228bc62e05e03322a119750c8ee9b05d1f25a89668f25c9b1d484e9722c3aa0f65c5f2aaa715712c43613a5c2315284e9703c42213a5bd708fa6896c6c0727d04c232e484962f88c21686db1a68643ef21283ed6dbc55e13a594701da6bd18dc96225b806a18d82b90bfd97a0bf99456dac9c69a05b636d89b6a6ba85166bd5b6b14a851a7595b636c29d7a1449dd96d3cbbea3c5b231b8969d6c6cdc211799c239298b56b3d03e1bc9bc96aaca0a82a5a2709ba449686d9c262e5a03253a379293ca4e04aa00167fc9f238c891d539d4e637d59eb2539ef9672ca8e24749132c189da2448abd670c45e659ce523939925652de261e99e3564ec16607d57336058e4e60756736c797326c8503f40f96728f19bce1819c0d5ebd8861f198b15dfce4e57045e71799e02783573322a9b19184c01e00a81f5179c5e6184572f60187c65f7567340fa3c617d85fe6f5555b2918b1d539cda63678795512c71a90c539f36b9f714a4c2660ab52876aa9afd49edaf2736850a75852770d6a3b549cd77e072939d49bc7fa8dca9fd49ac322a93a281354c05e35452672b599e90fbc04a0fb50ef)) (q (ReplayFast.packedGroup 6 0x8e2c74613a4ca32258ca18cccc5e108a92587be51215649132908911858c81e33b615b3308c4e34260c7001aa4d422c81224c81d642260239e08f0a63e5f9b365a7bd7d4cab22ad87297d0cdea3668d817bac1ce20489428e15e677a3a6368caa3623319e0578bcfca6455e2b1b0a7bd781cd0a238a5c223b5d8f0da8e8a08c5d532c3a8ba681aa295a4d692007847d749e9ee7345d13331aade8eb8d09382c7923829f9d735cbb63425b231adaa69682e9823415803331a0113f2cfca56c57e70f0a0055d8e3d6a874fcb3f297614e4ccb64e457d306aa6555f1e33683487869d35693294a9aa8cd96915d8d76242d509b1d4842298884d20c890995e7c12aa925763a2caa3e59656873319686ab781a61bda7695afe9ee1a455032ee8bce37c4fcb6398fca42d9502a2c8a52a288cea3388cda84a80164a2a03d540cf96540569311f88a6001a9955a2c7426015503540873a1d58cc60d1a8b2601aa5ea28875a3338cea5a2834660b9762626a1ee075a52a24fa01261e5687ab79f324715503294a8b2a31aa5e80898061d6834654096865a2e97a615568760b97625b386a61159d51540c74262c492f24b801547ccd9a9188d813f2cfca3e5cf9647c53f709c86ce70051f37e8992147bc2c61daa39147ac19a8564fcb2c48fca0f6a8b2a8f90b5470df06a7d518f81ca0193f2cfca391a8b1424c17e0da4fcb3f2949642490b76478e5662c50934a3a8b2a28aa5e1d68cda338965a4a295b28c79c9e80f893e94c98cd3f2d49662c965a61595b203998053e5ce1aa2c4ef305f9af5391d09279948773838875244cc5e931485b250885921dc35a2c3878e8ad9cd67a046872258925136ca4286544839c688763f2425f05c9449091ca460f182d60cb40cb2b8a0c5016c0be2768abe2448f95010c1ea9f980ca091825e42d80425af848201684da930868633c84e11a1c1ea092a7e6a0f892693788960679f4233244db1009b225a284da317a6e1016c1ea9f990b6010805a120c3fa914a4c2092405b01081ea9f9a5ea01683fe93084e23178e465f4405b13484ce317a4c247c91ea39591ed010c1ea42d825e09180ca9f9848254096be0108cf25bc91c21a1979e5a8404307a96be9f9a5eaa0fa4da7a2892a0e783a67ae86863bc91c25e7968646396924fd86b69379d1678a9b9e7569e2e0108b92016579f40f853e7019bed3bcc1ea9f9892a7ae868627c89ce24988962ac8aa67a2a83e46aa5ea2c38bae6fda16237b9c063bc9bee1b2853d5afc2aa99280760924ef36568b825a88d565558ef25e746870fe86869a6568b0908555540c1ea83451ab339a81d1a1e52e01b97e5120c0ca091825e42d81ea9f98b0e46a9726330868693689267a2892a341839e0e98aa62ac89ce27c882a2099bf637ba0d21209c0665687325f397e614da64a5af9bed1a1d7263308cc607aa7e697a8cea3398cf254096da47083fe11f88a6001a4ae20a824a0aa844a9398a8e438868697c9a1a51e9a0a5f186d66fb550333c95025b691c343390d601ba69946ac0ca091825e42d81ea140a52e46a8ce633ca4ce91ca75a090a7fa11fa0d2951853e5a251ab07aa83e2498d062259f9942dc25e0328d0a42d91aa07a824a46d980274984e946dc07aa4751ab090a8ae44350b7342825e09180ca07aa7e646d8242992a4c2a2ba586159840646a90b65c986ce6fb51b7032a5ea74483fa1008e4673c855a47091b63949725744c1ea0928d0a314a7e674484c25f9a3bd391c1ea3915d1307a9d12391ccea24a8e4620aa21d749c50273c8c9e7c28925744cd0a317a5ea68651ab090a4c2961856646a5b2310183fa17757c7551942e5ee97c65ed97c209da5dd5afd6be14f580307aa7e6159855a090840283495025f9540b8f1a38a4f143bb37a9a19097c1ea09783b92f9d40a51043bb07a80ca0ee89f62488ab29f99b222ad99590eec1ea9f99b229748cea0eb8ab624889f22f983b9091c1ea9f983c20b5a5d20eb83ba2ad89220919b222ad892227c8cea2f9e60a7494247041a58a091a3267d440cb07a80ca9f9a8caa259b22097c252019824d032c0ca07aa8caa25a7e697a85f2930825d17cd6da152cbe65c5453f14f86ce1a893f9097c75607a824a151825d14fd6a61aa93fd097c75607aa0d2a32a7e697a97e6540a88613840cb07aa0d20f080ca097841f1ac86ca107425f07aa7e6a32a8961d5a0d212295025f9a64a097854a17c853e1bc9bc117cc06e122a4e61bca33217c57e707a824a067a61a938a6ed152c0ca07aa0d212295020f0825e1d5a8caa25a7e697a854a14f90ce0e997e6092a6ee98657e79f982421578cc633c89269379e8a24a8a8e27395567ba979f5e797db394981d5e7d8025f6979e5f9454b07a85495e7e9e650f40cb07a8756032854b152a8dd5afd6be1b586a651356bf5e786be50b40cb07aa0d212295020f0825e1d5a8caa25a5ea14f83a603255035bc9eba24a40cb9f990ce540803e937882a33c80ca090855d) (ReplayFast.packedGroup 6 0x4f6909a16397123c8a3ce1ac9c794b0c03a649451b313803a25c851a13a4417635841663c451b0b58b0a383a9b61e3835a8a1a2aa1579f06a7592c24f689de36a8db233aa4e2a7d851a03853db619875e5e5534f2d28c52a4953272048932864451b90c86264e4851945ddafa6c3857a6b751530a6aa21436e686810a125313dfa200e94a600e90da00e8c4e9e08e460f2855e333a2b62749e7e5e593ae642a13e63c50db5998f466194c4f00e94a6313803a436875a46b9665436c3da4549c65313c03a529878e00e8b0a25c917636d82ee5c89f9e81aa7de7848ce22aa8aba81983e60ef90da08f8c4e3428bc221c52531ad986545dc03a2c28e0e0d6a2b61578e46107a9d62778daa36c8cea0f9823a00598661ad8972619a4e20b2939289a90d1459c2ee80251531e89c6d436ca569d750d32b5a09a7fd92393e1c4fe0028445360c0a69294b330f98e4528cc752a7d48f76e1a05e759455f1e39e81118c10a887441f8ad878e27ea285038c78e0d6873500ec972107803aa8990da0388b5a2df8462360a97d118e95643440e3107803a36780e296a414b0199bfa06c40e328c80168868b0a3678a5225ca9b24368e0e8c68ce23169fe225a916e890a95649b88f6312aa260808ccea97875aa319fa25bc84628b48d323488f861ce86f6038a6da0528b3226d86ca1a895c9052daf276c9d620529dbd038c5020be8b0a25c855e8c99152038a9d27ff51536f08b3338391521ac95f25e897a63c2934d038dbc20808b326969db276f80e26e0515357193265a5968e0d19ee92ccdb9e7459d5a760a9722cc4f870be852613c91523c1a8ae3e151530be85667b2a3260198f870cd82c2454874293697fe5f78f864d651536e19a5e7769dd20389dcd436ca32005a956a898d9e41ba5aa434c02e00483fa10088f6434403b00e841d399c1d2a44452715691b6158403b00e8e0e8c68ce23368ceaa97a8c63678b0a25ca13696a8c4a1499c360e08972454a5aa33c8c4a806a1361d69d1e39984621d0a386436a5d25ff92525f75153806a5aa84d8a520b7a8ba7479d25149ce0e8c68d9e8068cea3388cdaa97a8c62c2a2b6149a4da399452710183fa45f85264549166a069175399e5aa33c8c4a806a1360058a52747846243683de71a86f61be916e4f68aea825889e002a53e39953db9df81aa8c98e6545bc01e0b4a38d436c0165a18aea097850a1bea096227800a065844a157450b156a6da15844631d5844245184ea7c2a58500ec4620e08d9e806a5aa84d8ad625ca8a28aa8cf2480875a41b80120fe8402a5d91461d484ea00e850a0f7994e1ce90d9451c55a91b50db0d1aade23a84ea05e9cf20dd86423afaa3a85244632948d9ea6aa1363598d5a11850d306c90cb1429b6d1e4e0ea6674463367a8a28ad8cda48091822e0441f10790ca1e48462816aa5e1d6a95628c8a428b4a1a234c8c1626d95ba50e915a50d50cb1e48462383a31a333a95628c91baa8f93da4f993ee97c93e9118ea5e1d6846209d8a12a558d9e46e94168b48d324898fea39c830a367a2b67e88a5f5729606a7a96091e4ca4236787922c78a9238e875a2978463118a47d1e4c792297ca32005a95629091ba8b4a1a28658d3230590da434915a43248f733c88f68904793367a2b628c8016a558a4236791ba505a1964599146a7a916d107ca5e1e49fa225c82b2a97875a0e083da46b8e0e8c68cea367a01a520941a09f99d66ed841e1d09bae4fe541b50f941a50a943aab194316ebcd9e8069482a97875a46b834687f8d3241a94451e4ca5ea97a4261e483da4fc89720ac82766eb6427297a425982ccc67d26427a8f945725c82b20f694564f793da09f86a26ed545709d9bb61b386b657c4a5f515a6090e3c1d6297838d515e61690954075019455985cd3225ca8a23368ce2480a03e990873a41590e5909c9729789202985a425501c6b25016617101801200d83fa0ab865583ec30a83e9061982e8a233a8016367a2b60f68ce2336a60a37a918280f660b367a01aa288cea0058ce23369fa28ad8c4a31796f2982a03e479660b00880120fe914604eaa8997cc27ea9849b70d1a12626d9069974d35a6759371970e0668c6597709b836665d8b3994ac58e3c98f71940c6b21a896990ebcaae0eb46671998591851e126851a8b584bc1ea84b64e32baa5d9936c74257f63871d0980d757e03e4449d5e2e062a722181d68e189ba8a9605b1d0944579cc1268db560f647949693698b294aa4e29e097827e8960e28a86ea59698fa615834647b82c6477a05a0758d929ef8eda7bd826e6019e725c08ff23d48f66033867a1a0aa6a165845294084e9969ccc23148d09583c75e1da960d94ad91e62ca4da9388e0e1e3a78238e8e467a089d20f28cce79f93a2639978284f98f9944d0b664465031d48422135a5a6196647b2bd8a2a91e89422048ea63efa50239e64e71b3a7d9938ce4e64864db42d9915918d0b662a63d7074aa818f1c78e29963938518369))) (q (q (ReplayFast.packedGroup 6 0x80a8b467ac826e97792612dad8f639498ed2d1c0168828a528358b6a2dd92ae48591da467928233b8cd62d14b5b0afaa32882835a8988476572aa2e0f0803a2d696861d5a38a7149cae4a79eb26378faa60f529f2e88faa614893e6174fab394a7325c24e73618970e11597912e8d92e24f990d2d6c01688283c229489728359eb28be8b5a00483fa100a5fe201a9ca298eade13a400300087420fd44bb25380da95442bf12e9512a558a422c382be2988da60bba00e1e1a922834972a2e8a0a23168a8a379a7429f78d068aca5b616f869d2e8e05a3ea9489298c2be12e9512a558ba239ca05a5228a6246e8fab4b894865039446060894e036827e7634a63a55948a81689723178faa4b8945e5118182365876609f94820da8ebe3b28d0a341a15a41e8fba3298cce90e8e2a524893a2984faba55948a81692e25219446060827e3c4e2be0da4e73a5591baa55951239c948a04f92e2521a58e5034e73a558a42317a1fe34c8d6637da9aa543948a4b890ea521818228287c6253a22a46c94912e8c2be00e94ad0afc4baa558ba246ea00e5ca8276544a9569068d324898fea39c8ece0af8faa1d08f120da81824e54fab5a8a9ea5f742bf5fb96ee4e686ce0af4f13a7a97364cd4ba309d84ba544a9562b58ba234ca93e4898fe23ea984646e9372284a65e60fa08e1f1894e89b4ba312ea95600e8d8a3988ba23c487420fd97b13c4e9565448d8a87f8f112e8c5ca87f83f6611983ea7a96b90fdcafa284895ea4f82ca42786b636587664348ea63aaa0763fb87ae2e88f4e41e8c2ea3e83f650f86793c4c2763c498464a781820da8ec681d8fde91296aa1b882bd4a7d362a7a93293c4d09e1ad8766aa44e634b0986d362e95646e4cd3033a0012facfea05ea9151eccc5a4a9400328482762be8ad6257a93e0b2909e1ad8d961d98e924348ea63aa8e723e687ae2e887ca3d3907a3b0867aa3e83f60dca0fe34480a22fa834e0d28e2a0008e6233487b112ec03a12e8d8a3c495ea25c82b209d95f23948786603978e1b3876e7004f1325c82b244794ae60786ce6f84d8b12e803a3628e52527980e116978d362c9720ac8ad652b911e28482ca42786b64348eaa81d87c23b0901264b981e2c587420da817a22b98f623a8cc61d59bfd12ee00e00e95f200e85ca362929e2b593b252ba93e0b2909e1ad90d234c8eb281d87c287f8f1240497165e6992e115a446034902e25184baa24990e30592a72929f8d362c03a1728d8a4a7ce523c0d78e4a7949d362d4aea4f82ca42786b64348d323a9a0761f08f4e3dba1fe5e697161d79b2211584ea1a0aade3628f024b0529f4a9929e09855f361b8e5261755eb394949d504c6b61ac9411577e0d201689fd572c1eaa8b55c79ac9d31116c7421db909e81d8f6ea2d42631db8d9642786b6a4f82ca3a98eaa81d90d23d3907a30b8ba2a3e867a11682614d5e09226d43530b58b0e29483c297393560d4a44d345c76634595dd436d812436966156eca821a554831d0941a3b08f6a50e543f2fa826150ec766a2d543709d909e810941950cd1ae1e783462b583723b1a07628490661e8a11550ac306087836d217cc1621750532b58972060972e22f4c7710899ba84486492d1c6b27704a8327f8c0ea6242633448a122be8ad62578b463508e024148e2a3cc8c7616982622a0541b8e2909213a511f09f911d4fad5d61ac96194d5c2d62948da67549fdea689eb225b826673450db0d18a121d090d94c6dfea91242073658afa8e582ce08152c363d94ae3a498dd427ca12abe4e930b286b63fe4c4f16a8da629482de1a58b3aa82866746188a5146cda60b796bd00ec51a1d0941a31392c24db8a4600ea78279f9fa23a499d61994e931d0931a585965257a96461a8875e07487aa3a4a0ed146d41a31392c24db8a46146803a57e93560d1a78279f9fa25fe977a5d5909e5fa52c37e8941a4fa851a00e98161d092c210598664f686a2353541b7e8851a00e941a59998166759865506e9b631353fb22189368a8451b3139fd214653ef33a9e894fac03a4eb514b0d19e6a7f19149146cc4e1468a4600e98664db93ea59993ae79a8ede3a39e7e63ca782642927283b53eba898c4d4f9ca0a9e8536f0f1a18d199d84e4db8f0a610451b4b0866600e851a784986659992ba0d19e6a0b387623b59ef667c8c2e40284164eb93e663c8cc6ab78d0234287c22ed8cdaa11a0a634c91e54f9d2ba7848a0629b85a2426d8d689c99093c8c9d227eaa09199c03a61984ea1d1803a1468c4e2b589723c8834679a9fce1d88ed63b79ef609b8ec23c98f669f48376452817a13a8746784841a4ae98f24eb9062a9a971204786653c8c03a599466709281c6199a6ca10c863e9789099199cf2210c909a36a85b6a359d923338665426cd7280c91e63408db24e44f23975a585146c03a25c8c4e3c88519105c946255895210599093c8c2d6383a18e1e3835a8a18a321d4927615782ea07184e61658cce6199796) (ReplayFast.packedGroup 6 0x7e0a33213a84724dc983e5d698464d999e911cc34679a914a3b5aa124e64467a5591ba7e089724c7964a58f81821f184665ca900685a95d634c9c25119e9565929f824c791ba58f894e586876611995d64fa80da69da2567894467294a9aaa5591ba7e08c5e87f94e68dca33206e9b3110dca5e6c4825a11a8a5208b803a2d6879a369a8ba0b785aa68186961198a822aa8aae40187921cea38a65584f613ca03e11c803e0a6843619247930969a0611982de2948da616a86962a090061e483de3948da64018d320d18c4e806826e7fb98d11e6c46a00e822e2978f463bd83de1e587993bdca5e08b846a3d1a38a2d68ef63948346617970a36586b29ef978d3d1cb5a2b58e526179e6a7f39ef609b8f663d1970a418978d3bdcc5e3bd50eb33191c6ab78cfe3169f1d11aca5e08b803a11a506b32d88e911bc6f61c0869111aca5225c846e36982de11a906a2c0972a85a9006a7b8c4a436c696a3c8a8141ac46a11b966a0d1992e6078a061d0a09241a4f03047a19911ac46e0b78da6294825a16a869611a972a13eca822a2a24111ac46e0b78da616a86960969a06a2e966a0d18a521198a822aa8aae64b846a1cea38a1cc84f6972446b281846a4019142313446b0f7998d119c2de36985aa1a59b12a2e8a523179152119846a3c08df27d8803e757864235984fa7b0446f59a834611ba9567e091ba63d93b263781822539efa5e6447711da1553dee072972446f59a8a5264b986e1d89e6a3b58c2ea6a8f7a5c586b21e5979a11e846d3dee33687f89fa34ca4563c04f476e98f03294aa0a0f7a0293bdc11e6784e8b3688d9a7d94b738dca86e1fe4b5b394965d297c22e00e8e8a394803a08b8b5a3a28ad62978da62dc8a42a5591ba2c7a9aa37d8dee2a38c1634c8ef60d187727fc90ea52190e65229aaa92a915a3f594465249ef680f8fa233781c62494ef74fc963e575a9ea5924b7359787725279ed21b89709297c03a08b8b5a3a289722dca95646e8a5e0d187723c0945e5038d961aca7be3bd4f033d19ed21b896b9297ca5e4fc80025924a5f29793dd2dccb721728f793a2d66a52b8d4f09d94312d6c22e00e8b5a3948b120f6897235382b244794ae6ed86ce5f64d4f3538e8a52b91ae59a4c771d48c753a2c5aa3698c5e1d6a69637d4d4f2c4a1fe52ba9ae57c4b5b08b803a2d68e8a3c089720ac8c5e08b803a1e58d163de8a4287f9416a6a950e34c8d9a353a93e4fd97b13ded4562dc8f2f675985d3a2c03a08b8b5a3a28f035ca8f0245e949e4898fd67bda47e5974f031db87725794e8b1728c5e08b8b72290a1fea6a950e34c8d5a8cca38a3539056a4f9619353cc5e43aa2b1345c76e3454b733c0985d2d6cc5e25c8b5a2dc8a425caa1fe505a9aa47c4b7343694ad2d6cb5a5ca992d2d6c97287f8d32528a1fe3568d663178a42a55a9aa543a3327d28cca2dca2b12d1c1823c44a7f27c979d25fe5025ac86ca5ea466f1db87665d442bf294a9aa0b58da65f1422f0afa9b208b45930f1a21911dce8a12e446f1159d5508bc2be25c822e8038786146422f11d82be00e822e11b8e522b5a3864ea980e617827e36587665e3943a8518f663da8a7e41e8ec230b8e2a506836a3338cd605e818264098eea0d8cc663488ea282a2e511bca522b5992e28193b261b981e09f87421a8846e5c5979a1d790623538f6a255894630b98de643897e31687c27e3446f60786a21d0827e5e6875e1ea8f6aa15a1fd08bc4760af803a08b8e5211b8a52617978e164970a1ac8456a6a847a74c45934a892aa6c4835a2948b0e25c8c5e2d18aea8cda9aa87f89de80f9f2aa27446f3948a5211b93aa5c29902617978e1ac81d2115a9aa11e9a522d69b7511bc0166c482d62948c5e45493aa64092a2617978e0a198ee164873a8e2842233184d2156a92611ba9a5164c1d233587663658c5e2be895e86e979e6348a0a204aa823f08fce39a8f7a3cb87aa19b859108bca5208b926264b928261b93b263d979a5c5895211586b2a6a847a756528328182d62948ad631793b263d89522c590223a5a5520338336800826e97798dd498c22e64b93b263d990e5e691db074a0f508bc22e222a596476926211e986e4ec979a5c5875e1ac84567559c4e75683aa2559e92a2452636c492ce4b58b45476c88a9659b124ac92ae61897922d1970e11ea9b92d1c2d62948c5e454a51e222a596a0f892233789f264f422f0b58a522b58b46071992e28193b264389462c590223a5822e08a80ce05e817e0cd84ea09b8cc6467e26a8bd4b77368a3312d6c3aa7134b472948b0e64b8b4661b93b25c5990e5e686b2074845665ba6b26dd4b472818ad64ec990e5e689460748b164088e9608a817a05f84ea33186ff1d4a69d11dc2be00e8b5aa8b95caa8c875a2da89722baa20a0d6a26211d83c22c38b462dd919e57c87423ea8e52714998a640978e1bfa5da3359d49467d7da6034b77607986e1d086a264b990e24d8d4d2d1c0160f082d6294a0d6)) (q (ReplayFast.packedGroup 6 0x52b86b685da1e919bca368cda1fea6a89f23668d622e08cdea4d4587a8f86620108a36258835a2c3854a2b38576abc92ce63d9ca24818ae6643845a251858652b82d68cd89fe5c59eba19b81c6453a01aa24466f251979a07484566de45871ad82ca7eca45e03383f6a244577a8f93b1152ea3e64b445b368a0727afa24d010ea3e220403b544803a00080422678e52152a386116949d152c54a5f9949d152c35a28d89623868b0e52782d688283c25729fc2962a2629ac835600595f24a8970a5e3803e115829288386f271442e31b386e25a6404300e8e52010414f27e9fb9010c00200e814e8e1899e28d89622c3804236982ee801878683489fe08f81e207a82e25e399025c28a821db8cd699b9f2e77c42e328d896236989fe8eca13220b40432678e1a4aa95f21ad8766365835a28d89622c3980e5e3827215298ee26d84ea0b8804238784ee50e42e39ac8faa74c40434a8980e3658a362588afa2c380420b88d5635885766348a2623f8a5a640880e07a91aa46c89fd15de4029ba881e7d942e331792a23798e8a7d2404327d82e29ba98d223f990266c8041152d78e4a887663658e1a728990233584eea9a906213aa60a15244ef3d98f6a41e8ec283f8e29053c00200e899e28d89622c385ca35aa00e29787464aa866e617a38a5e38d961a2970a9aca0e241284563d58f5274e9c467538f2642083aa6dc857638a85863808dfe0538d463cd84ed15dd2a23338cd615d99021c6870e24a8d0227ca78e7d94a5f803899e35a8e1a57ca1fe5e3970a412a10241849b7062a392a9a499f3868903a2c991500ed512a8f803a000888228d89622c3890288283c25f9a6b25c5979a85995f1240d92e63d8a362588b0e52b8a1e2408da60bba0d227f81c607a880e643910a885490364b94ae28789025f682721d098f657c9cbe5e6a07683e90125c5a1d6168894a643a232a24490328d921280395f235a845a87f94ae504992eabc92ce63d97165e689028e2895aa248c5a3428e8a379495b2529f11240ca1e0b2906283e8f6e3dd826e81d901a814830e1688a8e037990e815a891220e8b2646479ba2e9a0641c47930a4a60d1a2cc5e2dd8df1116c2d60f082a280a44371ad86e25ac403b00088a21a2aa3e00e8a36258868a2c3835a10d879aabc97da4b3979a1d09ca211695f2220a20a0f0aa329ac97165a184561e448835e695f21d7874252b82722879cbe83ea07617c8f6e7d29b2213e479b1a2992d1e4c756714445b28d89622c38da60bba00683489fe08f81e20fd9f2e20b8c3234144370d6a00e35a95da87f95f2266899e52b992e2b3a8924b397167288ba27c443f7316a77508bc742607403b3f29919000c43600e8a4679f822ea89800225c87924eb96665e598f20d181ca0a1818298f990a7be8ede2538e8e63582227a6881a033a639098cad64c6403b000822e1e69665000c436a6c8792098845a10d822e00e93ae63c94a65e58286000990a619878683481c60fd873a1d0973216aa0ba82891be63543f709d81822b5836a3c48ec63b298d63f78e8e48ea71e0884263116835a10d8ae22c9879279f8a02a56822e00e93ae52997964ad92be09d876e220873a1d087468e282620fd97321e185aa80d9f52166488309da1e263592ba79f89ce2718ae22b588826428d8679e80ca2228ce61f08e124e4923a2fa88ed220c0d609d8812250933e76387c205e817e23a84fb33184e9116c4360f2a482942838208baa9aa8988820fd94a65e5845a13e488308b803a52a98f66368e9261a479b35394a51e4c22e00e99311a1ca0a24c8901194cae2a16459b2288cc6a1688e205e85321f09d9677b9ce24138b9e0d2859a32c43f708b94a60fd98650a6c1e20a644fb599aa9a619447324ca9710a6c3ce0b5835697a801682b803e0a6824511accde1a1443700e99c208bc22e297846a10d8472a559f8213e83461dc86521d089b68498d323af90067bd8fa207187420d1a1263af8fbe7bd99d697498468bba4aa6149e9a60f465313e897219484665ec46531dc9f82a558d9679a82ce5fb935a46e8ed63ec8eda0d18afa25797de282894e9418e6a41497fe2038a76220895913ec4fa57f44675caa9ee11944fb1d0827e7e0a956592931e0608f1246e963d11cc46a08b8a5e10d8b5a39487728e184724d5980d11ccf2e6034467294a9aa0b78da65a48695048c12221e4437297825a11a8a5208b8436119847236982de16a84775ca84fa1a544730d1a95646e9f822b584721ce879211d937260f984625381827be975911dc7720d1a95646e8ad63659e6a0b38ed63b68ede30b8f523a3847619481821e686b27c384ba5dc479b5ba894e7be9681194de6a3b68f52365a9565bb86b27c3977511dd3964e69a2619444730d1a95646e9f822b5879211c937260f984611d96b911cc7722b58d9679a82ce7f384723b58eda7bd826e13a8c2e3d48f661d48652541aab65bb46534e593364e686b21949aa91e4c346294a9aaa5591ba) (ReplayFast.packedGroup 6 0xdc0360e38e1a1fa899e28d8d6a394a7a60d187720e28eda3d4a076386873a4ea949e61786b6365a09e19e98d2165899a63ba4fe09ba7ea814438f0e3a7a619c8d6a7ef94ae61b992e4ec8a1e1ad87622b3a45e455a892254899a63d46730d193a26459e2e10dc18225482f77be978100dc0360bd846a3948d6a1dc8e1a57ca1fe79a84363b442f72d680370e3846a19c8ace00d986e4ec9fce541826ea1d98f500dcd6a28d89620968d9e91989b2479802200d82f647f8cea8c68b362a4875a814826e4199fce42e46737ef992d11ad3a26458fca54198550e3d65a59a8d6a28d825a367a46626c918247942bf2948d6a0a895da956832a8d082bd039c7627f5404300e80421a280e623f8a4e0e38e521dc8da626c82de26da8ba0d18a368e1867e603978e401a9aa5c28d562e086ca40e81c6075846a640438f36980e626c82de26da8ba0d1867228d822e297867e5f69006a6aa01a5c5979a6378d562e086ca1da8a1640e838e071846a6434a5f19c822e0b78da60d18a3625898129bd979219f970e1b2903a07181d66418b062a0869a1a5870e1bca279293c8fe00e80421a286722dd8a5e2938b9d297c3462974b7700e804223f868a0398b768cd8b9f394834625f970a6179f9a5e34b7723f83461a2803a0108672297c22e2978a675f695f21d8a979297e6fa618a97a6044a5b114a121293ce52317950e87f92aa8ee49b70058b0698749b328d8d62a2648ff00e804219c965e394803a59a40e719c80e623f867e26c8e5226c822e52b8a1e5f682721b3a7ba20549b364b949e0b8c7728e1a47e3b6a0760b8980e09ca8f693983024848a2603383f663448ff19c87e91fcc932896467f28da089039c3da19f87ea039a38625fa6fa7249c961d5949e5a1980e484a8f519fc7ea19f80e739497da57c80e652b467f8e1a6fa527980ea3da4e64848a2619f98d11fac592597468b010a992010868a152cd6a152468b0108d6a00e867228d868a1fa8e5257ca1fe5c594ae1d882ce79a94122878eda7bd8e9a81d900a09b830ea1d80ce03798f6a2485a2316a00264347eb19c85911a2c03a0f6804235a825a19c8a36258965e0d1a6fa1e595f287fa6b210d9c5639c8d965e3a7be5c2443710d940519cdfa27efa8a233aaa5e1a2a8c619c83461fc8ace1fa87428e297fe5d296864fe97ed1fac346a28a8c6a97875a33a881e1fa98525d696ba07586ca40e47eb0d187e9220d68613a481f5ff97b25d296a207586b240e47f30d1a8a2a31aa5e1d68cea8e1897e1a487f25d4a04e61247f30d1aa5e1fac75aa5e412331681211a4c97e5ea9746a5497f519cc68aa319fbea97875aa288cea480a4da19c8ace460961a57b93ea575965641884563d98f763d3901a26c85a22c5964a24f87ea58f467328d9612574917e579897e41884563d98f4e19c8596306a1051a2e8a23388cea4808d9e2c28a36258a12a3558d6280c802200d82f627fa01a20b466f0a787f117ac742a3d45bb1d6a8f5164ce5259a454b8398549010c03a00099162b3a8b23f2a8a25969782010a31d12de03e87f40430d193f900ec00200e804212d8ade89044efa4c9e6d12dc5924e8a956639818252584b6615a00e5ca968a601970209c86ce7bf44b7525a95663984b646e98cd12dc2ca1ad93a225380d68278eb23a3a551053c35a2c3814d010c042000803a394899e28d89620d68b0e13b82d612d93aa905921a617978e3698786834869227f869a02e85ba16f8c0e7cd8586a7898ee35882867af990201681ee264a86112dca360d68b0e1d9868a8e193aa4a892aa60386a25e3943a3d98f6a3db8f723c78f4e3b08f0e3a3866e5c2845619c881e6409ca263b818212e836a63485ea3168cd212d481f3358e6519bd2aa4a8a33687f91723668a7e16198d263b894e060828608a9902071866d1a2c2d615244ef38683e680195f24ea899e28d8d961d9949e1ad82ca1a2a38660382725e3943a3d98f6e13b8f4e81d8cd61a0a09e0c099023ea98d2033a5211a2d49e1ad83e680193aa28d89622c38d6a87f970a034868a5e3a6b2412845668c8f5a04f8eb62668c5a0c08de609b836627e89a66aea51a888468b52786b61d987aa3d98f4e412978d152cd6a15242bf7468df1053cda65774043000803a01082be1d0aa3e6078d6a05382d6152d5da0a8a55a2ce9d1a37a414f803986e35a992e2b393b20f994ae1ad82ca91798de26698f606089524959fb25c580ce0538c66820a2229469ac50afc03a152aa3e1a282be57c468ba8f83e680195f1161c9624818ae615ddebea63454b000803a010aa3e1618ada152868a15d8182254881e071979a476822a9ce990e3a38a163dca8924188c5a2939715207ea3e4b3aaf215d89521a28ada299875a5e691da643866e5c586b211590623d98f763d3901a26c8b151a2cadaa8f8a3615d8182254868a07194ae1ad82ca87a92567eca45e402900e5c580cea248fbe3ec8c5e9488482643468b2b68576254aa3e299875a))))) (q (q (q (ReplayFast.packedGroup 6 0x38a861e32c8e67a89931d38ad36e387ea264ec4e030aca659351dfa24ec4cb30008e4e32c8d461874dffa6c9659351c7420008d46a46818263d936e5924d4787e965a87e936e6484cb38e6861f00086d21d0a1fa00d960e2838ad609f8d3e3d2861e165840a17282b235e9bc9328dfa26374c678b39991313cfe61cb4c1b5ce8f192fac93a8b14ba301992692e7c3464734b7b2de91e12e5e62a9374b770669f192d6c93a8d940e338380e1015c8b60154b373848f3d2bbc23644a4a9b18ca67d299cad648e4a5f9d5800119bca3a19b49172a68915293ce5600040373708035270cce23368cea0058b8126dcaf6270499f1e18ead25fcda246c492f98aa9f123fca12a81481f28a8e791fcce7e6d447eb1ae86ea4f7476336e87611eec156932476327c8dae8a3433f0cf8dba8ed43630d888928254693586a0aa611468b393800107fe1f6ab54003000803607f991d19fc2ce81f9e6907fe1fa07f42930a4a84d19cccd68f541ff00d81fe0bddfa268642e333784f6328425b2c18dbaa0541ff07f803665941ff0b882f607f8259117c8927ea87da0a49f6d096c03611741ff00da3c6071867e07f855e4eb8cea83d990907fc0368f1868a096867263c835a1e38e0e0baa9d60b58b0e28e89622b9a5ae9de805a2af84ee27f888e224a5f682981fe49d80e281280a61d5852e435a6ca5a796b659f86a2161467f00d825a602985a1a8978a161c75e105c78e76b42f719c868a00d82f60b8c41600d97560d1825a0b89816a5e9865105c03659942f728e8b0e0b5835a0f0a9b60d582f69b3a26296292c683042bf22187f1096c67e19c80361a282a21618ace5999a1a5e59fd26199e6a3b79ef63a3900a09693ae105902e99498d60609faa63c425b00d86721a29a1a7f498665e58a3a258825a1a482be9aca9ba5c4469300d867e19c868a5999a1a7f4986679a9ef63d98ed63b097961da92ba0d19e120a88a3a13aa38a9f4aab663c86925c442bf0a88a3a0af46933c88ae6268a8d680b8d5e80c468b00d8002944467f00d867e3869a1919fc03664c867e0d6867200d8002383878ea6da2b6157841ea7589d233a81c6005990a42d93ae76282a235ba0f626898f119fc67200d8002644929a4a5992a28e82a21e3a9b64e9855e762978a3338cea35b98fe268a13e63a467319c803667046737e880364f6869219c867e1a492020f6803616193da2b396664ae94a6619868a0d182c691f9c9e2878eda7bda0763d9830e6c880ce13a825606998f24fe894a426469300d93da1e39dae1a2d252529467f00d841919cc58600d966652993ae1059c9d164e9d61378c52979458700d992511ce5a613a44371ee87be24b42f70b583c20cc42e300d874260542bfa828422047a79500ecd9e26c8d5619f4037000803a00da1fa0af9f82a5598e64e8818246e965a0d198ce25382f50afe956290a1fa0af82e282284350b8c2be87e965a0d182e261594965e08d961ada7be5c08c5e4a3928a886a3ba80942e30d19856525978236586b69efa1fe5c042bf2908b1e2a58a9287e8586164868a19ca08a0af949a5e197061da91ee1b88ed10afca4287e8b1e2a48a96164868a19c8da616182bea5598e69e092028c68e3a333875a11c91ba0b8949511ccce2336a782290a08aa5598e63598d5a80f91ba86886760fe927e4668472496468b1ce968a65699224a38d66356867f80ca8a119ce1fa64885921618a422c78a9287e82bea5598e69e08042480a31a3338cda338867246e83460b8945251f9422422948d19ce03e48390de49f91d617ac6b6a544593290a1fa84a9921161e1fa5964437596877246e94965c098ce0b1a47e1b8a1790cfdebe0cf8b810e3df6216142e30d1a17ea3d8ede5f5973e5fc42bf2b08b1d08bc752159856210e84f640740431d6aa5d00dc03a00080420f7803636982be0b8838e2588a367e88436164822e7f7a1e60a78e525f6a08a806971604d86ca6669ee508bc34628d8ace39497da52ba08a08b97e25c54593000803a01080360b89fa216444370b89fa211a438f3e582e30af8da60f799162588a365979fa2603992e0b8949e7f7a1e6822970a1b2999aa748aed0b8ca3682282e10afc2be0e3a99210d446b39493b110dc3464e884363f2438fa6496590afe9926454037010803a000803611a85ea2b382be1d0968a47e91f64d697b279a9ef6402902e5f797da367a8a20e3a5310afc5ea11a83460af83de2998346a31a8a2a978cea1d6820220792723e89b5e3b586f23b09b5620585d66d645eb11a83460afa38617aa6fa57ca97a60345eba31a8a2a97897e33a875a1a485eaa5e903a072975117ae97a4da42bf0af846a19f8ace39485ea61b822e5f694ae1d8a8f517aea5e19c875a47d85ea439467f19f95f2485867119fe3861d89e6a7bd8f6652786b61ea467328d8b0a367a8a284aa4660e3446b0af965e28d8e5259aa5fa460a1b50e3c9b22e542bf5a2846a596403700e80420f7800200d82be19c9659) (ReplayFast.packedGroup 5 0x4db8e65088d3b259a92ce6078222a3b438b02880021a28a0e25785a62bf834635394ae4b89fa29e0a7629e9945e50994920e28d921ae8ee69ef8f9a503880e2049e7252145a7028868a257a1fa00087461e7a7821698dce37187ca1a495ee4fc961a595875e0b2909e4348af63a987c23d3881e1a08812115963e88095d51f2e78200592e2429931e4dc82ca434878e8ad87c276289d227c9e7ea08a7991e7c0a21a293b259a83ca942a48239847473519fa2aa69669169c0a21a2800216986924fc961a1faa14d1a4c3ca39145a700092e24dc86ea853429b9cb9f3d088db120a640a3028868a0888ad67e88382083a78208092726d483d22919e7e16987a66e045a79d8838200085a61ae8691169c3460839b3a40e81820719272072a85e5dd4223028868a35383460e0820e87e979a52ba63e0728a463b79e7e3a398f6060a0ee7be8222643894e03398de206a63a7a6459b0609a010d2c8928ca40a31a280a20d2859a7e89619166d5ee9e09656074820e08080021ae859a2919e7e592893a6e7459b08380024fc83d291ea2de58f434f1e3a5a6762434b87ea2b61579fa22748cce166834a1cea38a1e7a9f613c855e333a2b6274878e4db8e46107820e9e09e7e92988760d38006029a56609d9f8a68b9c120879aad166d75a9e09e7e614a13e611434b00086ba1578cce8ad89d24db841e083861e87ea78279f834a0d3827650d8a321d4a4a69599bfd0d3d426524a13e522434b5d297fe84f97ed0c2d39223840a359a8ca2297835a1e7a38a1d187a61ce800218780365cc868a283827602886621e185aa82ea0367d4a0a216698de1f498f5028c68a09d80024b492caab88a0e257861e61ba47685382ca0c28d364348ea61f08f4e1a0867a32c98f60a987ca29a834a0d38fee16980a28474cb34b38ae28789e7a6378e7664349b725089b5297ca5e328e9b252b4a5f1a28cb261b861e00d97321e1a0d216a81c62978dfe63d4a5f1a28cb261b8276000818246f836a3288ec63b28a3e81d8e8e90b8a5e318971537fe69679f4cb300086ea09d8a0e0b2830a50d90d23aa87c23b0836a05e8182a5a98f5297c18283b822a088990e25380ce80098dd1d0c26e03382451a2e1fa00d960e1a2aa264e8468b87e80365838a461a2834679f9922639a78206098fa3c281ce24e95151a2e1fa00d8dfe583461f87e861e297800200d960ea8993a2393a1fa00d861e297960e291874279f992280898e5187c68a32c861e)) (q (ReplayFast.packedGroup 4 0x15ac0a215a965d297c56a028820e0f7861e0008a5e8e1992e7f4985e1ae9c65297c0a215a8a5e61780a2039965d297c0a27e8992d1fac01607aa7e51d1da5e0849b8515aca4e187879ea6d879e1e387ea4598e0e0d682ea028a3c61d185020008c76297817e2bb9af26be9ade1ae975245d856a65f9ae92bbcaee0548f621334a5f4da86ba2974c771e39166028a3c631d861d297ca5e76b4c7702880029cf850276b8a5e05f9af206e8aee90ca36240ca825297d3461d793691fac79e1d185021fa4a3306e8ae694d47eb383835a1e387567c1872d1d1ca4e1f287450d2c00a0d247d3028992d1f2c0a200d82f51eae6e6921a1f11d1c61e1ea80a2a6d87451eac4ea00080a261786ba0d680a21e7878e383a3c638fa2b6a7581c63338cea36a84ee27087aa97d8a325e384e64ea99021d7a13e16398ee3ca8e6eaa0a5be63447ab49d80e21ce84e65e3875e94a87a91e7c0a21d1c036670468b2689f21187c0a20008e56527438b2228ced088cad62b698e5039c0021ae80e5028c002393838aa898002028838a0888e1e0d1868a2b58a0e187935a4d29fd21da937236486ba79a867e9ef8ed67bd85964cd8c2e3d9aa6a169cc7613a4223187838a0288222) (ReplayFast.packedGroup 3 0x19e87520d3856a028985e0b28002364875e1ba970a11586823d68ee247b8416597434f108834e597834679a867e4778eda165826e3fca0763d4865a897868234c80ce1148c76135467b028985e1d792a215a800228aa3866038272939a0fa597970a1e39d8a10a934d187c75e19e456b293800239387d2328861e34d8cb215a8ca2297861e028a6f202880028e1a38a4ea985e108811e36486ba0b39e6a29684cd32cc7d2328861e32c8d370289fd28e14cb315a834602880029cf978e5c2a99e6174bd710c8c522f54ca31e79fa215a80a2039985d31dcc163188dda28898d1))) (ReplayFast.packedGroup 2 0xc34e8e28a4e028803600082f661740030398a4e028965e02880360bd800215a86ea02880363959a1a1068586617467b36ea3c9187cd920b2861d114c8a6092434f1f2834d105c422135434f15a80021ba80a200d879e3959e1210692a2617875e36482ca)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,33309),(5,105667),(14,8989158971638946),(16,66974271),(17,22859012653),(18,2165426927223971337),(20,58554549),(21,22279759104525),(22,4511425703008870543),(33,14595962014357),(37,2309235990655799987332),(38,16039071025805),(39,31988207241),(42,13766483585673),(50,8811583144565402),(56,34272269471),(58,8387783135665802),(62,17133872687239),(72,17138179453585),(79,13766483845257),(80,8670227179323015),(81,17144080541760),(82,7191378387868297),(83,1182892211136540293541008),(85,8811378329066123),(87,19670830431770),(92,27702433451),(93,15209858668683),(99,4277237836005866125),(100,17488091893800),(110,27425579149),(112,31320526479),(119,3735817411837107844),(126,469914741051359855680754820),(127,15490517915813),(128,27690344591),(129,2290930479854796317),(136,28507683357),(139,605626866724381323720743564),(145,15483263068296),(150,8142461599575702),(151,4006951489757085355),(152,1533938094539289620),(154,12252775786643),(160,4973807084423358980),(161,4473854441044497),(162,16797136160921),(164,28636426899),(165,3843905110712587398),(166,305071034699898287030714838164),(169,785375704139084082193),(172,28501422229),(175,22962928652814),(184,17211606277805),(185,6838365632402564),(186,4602480794112179866),(189,65126583),(191,14519709495833),(192,19248976242696),(194,2236207099252552336546),(196,31854777994),(202,21515020424),(206,1895035234288684559),(207,78678277509403339588070769624167574),(210,7755157955745931),(212,2300445528026483864209),(213,11016496292491),(216,1107159247668910194508939),(218,19524392069132),(219,9998206727893516),(222,5118802502559740948),(223,32125832847),(225,19657937923086),(226,8953285932849867),(227,603189996239213113677253764),(228,19662099983374),(229,10066995192540174),(235,14521326185614),(236,13078217176214),(237,25543392910),(238,34155385056),(239,13078081645710),(245,4475091802676767),(250,20075359784997),(251,3699591022661129),(253,17139791925896),(259,31316856454),(260,17488091881488),(261,8175235813952648),(262,65126446),(263,66928270),(267,16317976496685),(269,62490254),(271,12392635386500),(272,15692245061797),(273,15691170269828),(274,15692244011652),(275,15692245060228),(276,8103972904967308),(278,603213589625130023880574106),(279,1968278351810740695684),(280,6415191361522821),(281,8776399034607769),(282,17474099905040),(283,16930406487702),(284,60117548),(285,2301059110978654659734),(286,30917873831),(287,30914203270),(288,108599914646847932809764806429252620),(289,30917873286),(301,4493834203495223970),(302,9575450416527889),(310,8989156282296994),(314,88108),(315,14181755332240),(318,62233132),(319,31452124810),(322,4421844090102305960),(323,28501420679),(326,8775502728620185),(329,4259608950400701608),(335,6415121008323112),(338,33476143769),(341,25277581452),(343,66968735),(349,586208347920316431466054810),(351,8385310039236132),(352,58542121),(356,1182827898958428990157960),(358,3535753771460344337),(359,24471752329),(360,24202298039885),(361,3139213373105034537516),(366,3443991207833516569),(369,16654588274322),(374,32795871285),(375,8597929985124405),(376,16317833628297),(377,16792832002101),(378,1425428596997766681),(380,34150109224),(386,4401294476116772885),(387,12941315352629),(388,21245010063),(391,2861427364484499398169),(397,16864638741129),(404,15489449941644),(409,17133742142089),(411,28642194053),(412,11760318273576465),(413,8530729735639207),(414,15899748553366),(417,2996110820121608),(418,4403127724828609172),(419,1206513735508808806535335),(420,34284584593),(447,16242135356044),(456,25550742698),(457,1804823127164985353),(464,15483263003145),(465,6624438387745293),(467,32122162822),(472,8706235780656802),(484,14661179749011),(486,1177920686343361721344650),(490,293080321850639226738347076),(492,33474581188),(494,1182643180091755008696461),(499,11406618723912196),(501,2784860963086856),(505,1178012975165693229614230),(506,51199633),(508,11014211964945),(510,15696548434117),(511,14595962014340),(512,8178469798251177),(513,15696547383940),(514,31865277069),(517,9999035523676692),(519,7444210364093853209),(523,15833181032070),(533,7586881547922321928),(534,4262747667444241),(535,1551522952028839123104264),(536,2273154701721233337481),(537,8741766837915785),(540,31191304328),(541,34283296927),(542,17142341012616),(543,1792762621681473227908),(544,7225945901572652),(551,16108059989642),(553,30914203273),(561,4511953607518947994),(570,31729223820),(573,8386822673037359),(575,1533409159787852825),(576,34150131796),(577,11759150178276366),(578,11759150178274318),(579,1356409523169436475604502),(580,17141399638690),(581,32131618447),(583,31998186694),(584,27836124302),(585,31998186638),(586,31998184590),(587,17556949293218),(598,1750638918863966745),(601,16317849118379),(606,11970670340647492),(607,8777913016878242),(608,11970670340647444),(613,17075365308565),(614,32805067465),(615,17548073583775),(616,16796599294612),(617,16796599290004),(618,8072368135432852),(620,33484819157),(621,572496182292838989963784),(623,5156593958729039374),(624,17556010027170),(652,4511425430014730381),(664,27566088748),(665,23376048437785),(667,24202297252425),(668,1018473647945519507741355025),(671,17144354263705),(672,4439367835573112470),(673,16247776430125),(678,33350313637),(699,6063347908812429),(709,24202299093072),(711,59095256),(712,30256771232),(713,30256742041),(714,30256742033),(715,59093152),(716,17553573097616),(717,33081648821),(718,17131724417160),(719,23029765142584),(720,33484298981),(721,1533938094539286545),(725,8772542816397457),(726,14536584854256145),(729,34287992991),(730,17484865378369),(731,32945055924),(732,17139657445573),(733,16247378223755),(734,4385112914132804228),(737,2057554399915956258),(741,8388127270444164),(743,1425851493431651345),(744,3681985254224108169),(745,29974153257),(757,8601235373517481),(761,8738116372300345),(762,2784860963088401),(771,8142874722520726),(774,2079102966554844799113),(776,24753123380773),(778,24755145314344),(779,213845),(783,17142210728644),(787,605607847985859228419310746),(793,1569904773301517074340364),(795,1996037798770672472105),(803,8425243860378778),(807,53303467),(810,32931145365),(820,15971963998729),(837,12528184492607),(842,2051558879628159169685),(843,17212950832818),(850,6626366317419021),(852,4123796761241621),(862,33350330548),(863,8742591207155380),(864,14179201261193),(865,31998188230),(866,65389257),(879,8953906156915894),(890,65399016),(894,32936921749),(896,4475042307171708948),(898,8987709009642655),(909,34291182830),(910,34291182782),(912,34288012990),(913,66928799),(918,2290824721524350484),(919,16317171194027),(928,7257884856958479),(930,8777914221419170),(931,217873),(933,221969),(934,1587452352362983956),(935,204565),(936,17143954770068),(941,219929),(942,15240887951174664),(944,213789),(947,221981),(953,221983),(955,201509),(956,6624290744318481),(958,665327331016819347974),(960,7612422758410385),(961,32927468181),(962,2784864855931409),(964,1533938094539286540),(965,199467),(968,16996433733777),(969,217903),(972,199475),(974,29973614633),(976,215861),(979,211767),(980,215863),(983,15349719308333),(984,11841933744778),(990,4493834069012474530),(991,14661582138504),(992,117413),(993,8248834239844517),(994,203589),(996,2994940296313369),(1000,19662099986958),(1001,215881),(1004,213837),(1006,217933),(1007,211791),(1009,217935),(1012,17132664728712),(1014,2092665373828857369),(1015,215893),(1017,4367592538999445154),(1019,7444104811786046486),(1021,567737355584182770225186),(1022,1533938094002418198),(1023,208745),(1024,2309849960698871880324),(1025,33484271257),(1029,181071),(1030,220001),(1031,1182864974000693092908715),(1033,12527377609257),(1034,10492233063878159),(1035,24202299085329),(1039,16792828323893),(1042,10915890115400217),(1045,4087236379032089),(1046,59064473),(1047,17280321821324),(1050,31595006092),(1051,8989152118129817),(1053,572496128179279692062239),(1054,211839),(1055,603204246493442935081223322),(1057,3091958432413905595406),(1059,15491049798800),(1060,9996490889242641),(1061,1118157802722487996950),(1064,3284965267565465116),(1066,6274247718627878),(1068,12253555608085),(1069,33341620820),(1071,31181566500),(1074,31720032396),(1075,31182112809),(1076,2995352075776534),(1077,31182098473),(1078,595950589974333913268048022),(1080,8354665730480776),(1082,4493973705511230097),(1083,2678969353654309),(1087,1959036855622700140556),(1088,1425428596999347743),(1089,16243072505900),(1091,31724750988),(1092,64087735),(1094,7572182309449),(1105,31724754084),(1110,4088545417140809),(1114,4494257453208291508),(1115,1163827537165161588667027),(1116,17144093698217),(1121,33480855193),(1122,31333109385),(1123,8777019662107810),(1125,1172757472211851555857),(1127,4258620478284144660),(1128,12392094298681),(1129,24471752335),(1130,60661390),(1133,16035841395341),(1135,2995972832768529),(1136,34274891935),(1137,14112771098769),(1138,1948551218563944980),(1140,34273574542),(1145,4602343773656672930),(1146,3699788614818142854),(1151,1178142607094646497160326),(1152,130755),(1153,33480354509),(1154,31853726349),(1159,33216123572),(1160,61710025),(1161,23380213643801),(1162,3876957338484241),(1171,2960444330364965),(1173,3418182885061137),(1175,21648949791),(1177,2994939356789273),(1179,4494255456309579973),(1180,27686616591),(1181,34274895007),(1182,11704359481389),(1185,8598475708082700),(1188,14592593963652),(1207,3826100923738925065),(1218,11839114382980),(1225,3665026476184084),(1228,16792827275317),(1230,31317904009),(1235,30783656612),(1243,34284584601),(1248,4042272049052555840),(1252,8530935485400226),(1255,4457805617201508002),(1273,1533938090377750545),(1275,34279887502),(1280,10877042234505),(1282,14588946967061),(1290,352252385969729494486747719697),(1296,8738116372296244),(1298,7826077127376555),(1302,8738255421894713),(1344,17144227410085),(1346,9998210889430041),(1347,60904099),(1348,33479278225),(1351,12515685449244),(1366,59095193),(1370,4473985939682913308),(1390,2272956331815449743510),(1393,4006810749037998118),(1394,27824829073),(1402,15413597209112),(1404,17484859605558),(1411,17070924277789),(1435,16796192172697),(1436,8316999641100300),(1451,17484867479616),(1458,34156429358),(1464,33481150168),(1465,32136582823),(1468,32125833383),(1469,15349720893485),(1470,3608941878620525188),(1471,31320527015),(1478,2092772301066223133),(1479,14038809517709),(1480,34288004767),(1482,33479290537),(1485,1533938095216669201),(1488,14181890072719),(1496,1173118887321046627345),(1503,34123055644),(1515,14595392834112),(1524,8317624586164869),(1536,33474056877),(1542,2273154701721228365991),(1613,16034767653517),(1614,11772274744966),(1617,28367202957),(1618,13494271379521),(1621,4584466258030312602),(1622,33603798682),(1623,62215821),(1624,7258844643729935),(1626,4584397118033920047),(1628,27690344069),(1629,1286783064463853854403089),(1631,32123213455),(1636,30254925972),(1642,61922921),(1644,27835048587),(1650,32001859270),(1655,595841864647957296680346758),(1663,17556672713919),(1665,17140997254809),(1666,17556949271714),(1668,1293724757577654612497),(1670,66711776),(1677,11014210888209),(1681,8174203805159465),(1684,3428585057472503337),(1694,16310720090277),(1709,3068228997557279244),(1711,16860476166309),(1715,16793230977077),(1718,4263158245244445),(1723,4511848055746156715),(1730,1750107985870594574),(1732,47526547),(1734,16315023723145),(1738,3537446405188655676),(1747,32945579700),(1752,16243074618508),(1754,17209454072986),(1755,16240656586796),(1762,6694797196410385),(1776,23933823029),(1780,12254117404725),(1781,5922058785329796),(1783,25279670325),(1787,6626916070092853),(1789,1173300048544921586585750),(1793,16860746704530),(1795,24337795628),(1800,31859231276),(1806,12254120550453),(1808,27425580685),(1810,24336730668),(1815,66968787),(1816,17075106320552),(1820,8742591878238376),(1824,10948188398957078),(1826,15418840658063),(1827,17143946103433),(1830,49637932),(1831,3418389980396057),(1832,7508523752178842),(1842,27425327757),(1845,61983429),(1852,16243074091053),(1854,7896163329056904),(1855,8600954972960825),(1857,27417975433),(1858,4042487003575779345),(1860,14596089127561),(1862,31326309001),(1863,8636626584839842),(1866,4902736166918568465),(1872,16246168177292),(1873,8314941269628454),(1886,7473267293364367),(1887,8597928905074733),(1890,17554119163042),(1897,34290130141),(1905,11426506759723),(1912,8597928099768365),(1920,31854512684),(1921,8318658605847752),(1922,16317441463973),(1923,31859234348),(1924,65126595),(1930,2183897761444019738),(1938,10103764011989530),(1942,14038809516682),(1943,10280714513697293),(1944,16654588274325),(1945,545057498543893459748076688),(1949,34152500960),(1950,3970464950958769306),(1951,59093197),(1953,15489718391438),(1954,31998186126),(1955,15489719176334),(1957,28369841842),(1958,30253355662),(1959,5119507910001701913),(1960,174877),(1961,12004196973291532),(1962,4439367835568378503),(1963,181077),(1965,13833189533832),(1967,17279518606498),(1968,2125489690048142591130),(1969,33733826186),(1971,8175711855596071),(1972,2994939759442457),(1973,17486887361703),(1974,4511425704485265035),(1975,17075374762163),(1976,4511425704489727115),(1978,2356472129819516875793),(1979,8738253811249704),(1980,17075369240229),(1981,211743),(1984,59091616),(1985,34270697119),(1986,32123213453),(1989,26486067365),(1991,28506688165),(1992,27432946341),(1993,17075373435059),(1995,32130567823),(1996,26488164517),(1997,30914203279),(1998,13012184418957),(1999,2272956331818542517910),(2000,8777913559263412),(2001,17144229513944),(2002,65394857),(2003,191337),(2004,27296102578),(2005,10774259543598631),(2006,17205419928211),(2007,11842739051140),(2008,13353362459780),(2009,8530935482505890),(2010,8670639898833543),(2011,1857435438436982527108),(2012,16243074091068),(2013,4511953607518925965),(2014,12942391724172),(2015,7188488948357770),(2016,33479275153),(2017,8600685085300936),(2019,15971963998916),(2020,4439367835580964487),(2021,1163753641890538370178698),(2023,34291150495),(2024,130743),(2025,15489718099083),(2026,28642218644),(2027,13078217174155),(2029,33484826837),(2030,33484810933),(2031,34290903733),(2033,147229),(2034,16040145817797),(2036,34273585817),(2038,62509165),(2039,17135753573012),(2040,8989158574228642),(2041,34291176167),(2046,2092913038017704470),(2048,15971963998856),(2049,48054431),(2051,33468279455),(2052,65394889),(2053,34290909897),(2054,65400009),(2055,65376951),(2062,33484296391),(2063,4494221511301360290),(2065,9893138809500692),(2066,16042431721685),(2072,34289608370),(2073,8989294401258658),(2074,34273575071),(2075,5066204208534424598),(2076,8777913827689634),(2077,215833),(2078,181017),(2081,16035842445477),(2082,33476931241),(2083,2092913033848825864),(2085,1107159247668909791855770),(2086,9857472864203286),(2088,59095241),(2089,8989020060222626),(2092,59095200),(2093,30256742553),(2094,29712021682),(2095,4263158245243418),(2097,27418237575),(2098,9997656972077073),(2099,26759229106),(2100,48053902),(2101,3897948306243662481),(2102,9353375796773),(2103,16035841395349),(2104,33484295896),(2105,65398935),(2108,23380884744733),(2113,4602449325162325154),(2114,9893142582298644),(2115,19661164658202),(2118,8636830850306213),(2121,9998210895723034),(2122,34290919640),(2123,14252498304657),(2124,4494256488447059094),(2125,33484826777),(2126,16451656322694),(2127,3875720115534353),(2128,5912387943879447048),(2131,4087235848452633),(2132,4263157299952153),(2133,9997661133616145),(2134,60134061),(2135,7262022546824845),(2136,8953285926556359),(2138,33481125529),(2139,850138490570293909512),(2140,28321164851256),(2143,19662099985433),(2144,30247042713),(2145,16248049867460),(2146,849633063622406318088),(2149,8989155074337442),(2150,14868009003144),(2151,30246252693),(2152,34290913496),(2153,16795894581781),(2154,33065624735),(2155,15695473642133),(2156,10033596720490504),(2158,65392839),(2159,8670227180917398),(2160,59091657),(2161,5921439235773062),(2162,17144231342281),(2163,16247378778764),(2164,33472991880),(2165,24202295917081),(2166,4439684908055106198),(2167,4493834345769429666),(2168,59087561),(2170,24202299088921),(2171,2180397364566133119620),(2172,22967089928777),(2173,26488166565),(2174,115413),(2175,65398953),(2176,27029230225),(2177,32125832838),(2178,17133874262673),(2179,23932512403),(2180,14536653850295825),(2181,11758256690334734),(2182,65389216),(2184,21516594318),(2185,595841864647958121852769412),(2186,1071499419523797518348),(2187,4602519764505021090),(2188,17138985554577),(2189,2182737157393496601),(2190,19657938711054),(2191,59095239),(2192,65389276),(2193,14041896262276),(2194,7297071899817102),(2196,62495405),(2197,14595962014345),(2199,19257708261896),(2201,27836125838),(2204,17551302427810),(2205,7568867561991580686),(2206,6626366581143599),(2207,33350340308),(2208,7047339814490758),(2209,25543126158),(2210,61710022),(2212,17212682104501),(2213,1533938094001367048),(2214,11839786261130),(2215,31729193605),(2217,1206513730503195508882970),(2218,66972862),(2219,24199113351),(2220,8636832474039458),(2221,66972831),(2222,7047339143139972),(2224,15147331783189),(2226,15695473642125),(2228,34290919649),(2229,9859950664497689),(2230,10104240880494604),(2231,59085472),(2232,4186388964260782212),(2234,14538715573272081),(2236,7984500744212),(2237,6677218756628),(2238,14864923570824),(2239,33193800328),(2240,24202294082065),(2241,24202298038801),(2242,13835337804948),(2243,8989158027117721),(2244,11429481566732),(2245,7048439057683078),(2246,34291184366),(2248,7297072974078605),(2249,14592727393421),(2250,3970640873626081412),(2251,14041767813261),(2252,8776738604931753),(2253,33484788377),(2254,16864778488461),(2255,16247378228876),(2257,17133874524820),(2258,14595962014349),(2259,17213353486002),(2260,19661164658193),(2261,10610549263),(2262,31998186697),(2263,14868010840712),(2264,11839114910340),(2266,17281938999476),(2267,15488912020104),(2268,16864779538629),(2269,33350340276),(2270,8595173534886425),(2271,7425597418674359364),(2272,4602448570858699938),(2277,19670830431773),(2278,59087513),(2279,17144227412181),(2280,8772535283130388),(2281,1750639122602799633),(2282,10068163423644689),(2283,31328406153),(2284,33472999081),(2286,8777915305133218),(2287,15692245060237),(2288,4602343361617167522),(2289,17553573093518),(2292,3876957330356753),(2294,34279888070),(2295,47270111824),(2296,66974409),(2297,1588262417285526028),(2298,9575656574951950),(2299,10068165572442649),(2300,3717699248930715662),(2301,159513),(2302,9857678894709273),(2303,5047133655950176790),(2304,61969065),(2305,59093195),(2306,674479280155275832337),(2307,32123213450),(2308,3500820990655270020),(2310,33484292791),(2311,16866929110707),(2312,7659361836674353164),(2314,2092665923316234778),(2315,9859944751048721),(2317,10104245042033676),(2318,4187377981426866377),(2319,5005807879725580),(2320,31452124805),(2322,23376050819604),(2324,31856872077),(2326,8213862748890262),(2328,17072550619200),(2330,32928516757),(2332,12942121703469),(2334,2182526808952676878),(2335,19662099986969),(2336,59087520),(2338,16246439254668),(2339,4494255868762229910),(2340,11759150178277902),(2341,11759152459979278),(2342,14538717854997006),(2343,14038137640073),(2344,14041762306697),(2345,14179201261190),(2347,27836097159),(2348,185125),(2349,27686674053),(2350,8986267379913378),(2351,14175577119366),(2352,3500750621911618697),(2353,8776880610693794),(2354,3970782161124006538),(2355,45176458),(2356,1178151740606210692957338),(2357,13975596903566),(2360,1182800049685013090874511),(2362,4006810749037784198),(2363,29712021674),(2364,8600477307580562),(2365,17075377134260),(2366,17075375794355),(2370,30251761297),(2371,15147331832453),(2373,27836108423),(2374,14045251968653),(2375,3735817413582200452),(2376,14871242822280),(2377,8988400770710690),(2379,16310720352421),(2380,34290919625),(2382,895749925456350556680),(2384,5851608278916649),(2385,15965241806889),(2386,19318233638924),(2387,12392635386509),(2389,181009),(2391,11084677324422),(2392,6625946055496231),(2393,28494080647),(2394,28494080651),(2395,7048439730082438),(2396,8175715634696237),(2397,8175716446294061),(2398,7189384180866701),(2399,17209580676266),(2400,23128252557),(2401,16243072505901),(2404,30791802573),(2405,60661450),(2406,31452124815),(2407,8775843361131652),(2408,18281157157),(2409,60119721),(2410,33484820633),(2412,30255717024),(2413,32122162831),(2414,32808217284),(2416,4602448914733434018),(2417,65111649),(2418,4494256693794400930),(2419,3897947000169374865),(2422,2310156276534588028047),(2423,6677217972756),(2424,34289608373),(2426,30253334161),(2427,16385488820896),(2429,17556665624210),(2431,13766481484425),(2432,3898583210733932676),(2433,8598481078889020),(2436,17074032578728),(2438,3500891359399975558),(2440,12461489343624),(2441,14592720038464),(2442,122051),(2443,8989294794986146),(2444,15973171958408),(2445,21244223109),(2449,17075377105061),(2451,5160506106352254490),(2452,9575653082669580),(2456,28388538203665),(2457,16860475116164),(2458,617735029999551124986143246),(2460,16310720350852),(2461,15971962392711),(2462,6021283025603812881),(2464,31722654345),(2465,5047133657292357145),(2466,5921439236297348),(2467,6019629290723229201),(2468,33350342324),(2469,29175148210),(2472,29173310630),(2473,2994524086612492),(2474,25278367372),(2475,6451201581589127),(2476,7825802244214951),(2477,8953906152959155),(2478,10877042236038),(2479,28367202948),(2480,28507736741),(2481,6626362529171976),(2482,12529670626952),(2484,7297070828166278),(2485,1172901587402880727578),(2486,16860475116173),(2487,5047132831447527958),(2490,14870436729489),(2495,34291178679),(2496,32939009701),(2497,16317308572358),(2498,30254860821),(2499,6415945658826809),(2500,15489718126728),(2501,6626366555704357),(2504,2182737159272544793),(2505,5984022706571452940),(2506,121063),(2509,16315023724741),(2510,1750639675707759628),(2512,4169151857939541654),(2513,12527377613369),(2514,31854777999),(2516,8738255421866553),(2518,12942121660461),(2521,1182643179879890703420548),(2523,14110754415240),(2524,66967787),(2528,66962127),(2529,11497396838026),(2530,23380213668425),(2532,9997661137811994),(2535,14595961948700),(2537,24467488279),(2538,16451790002347),(2539,7755226675746949),(2540,21512854025),(2541,33204556433),(2544,14252095658155),(2545,7659221030466258952),(2546,1040888994796137601376900),(2547,12942121713709),(2549,49903779),(2551,16930540701334),(2552,6415941483393564),(2553,99982),(2555,22279223282185),(2556,29179614350),(2557,14592735267477),(2558,14248055216775),(2559,27836883591),(2560,181039),(2561,2309849960703174187652),(2562,12942121672749),(2563,4602273061315110050),(2564,19661164658205),(2569,34279889606),(2570,6351137682297994766),(2571,2162384094298133578906),(2572,14868008937993),(2574,185157),(2576,14870436743337),(2577,23380216818244),(2578,31719770761),(2580,3718009644050841617),(2582,15145852557964),(2583,34279889550),(2585,8530729728574626),(2586,10068167992557078),(2588,7473129860442765),(2589,17139791915668),(2590,12425591528131598),(2591,28367743155),(2592,16868814727348),(2594,17140191948447),(2595,24442595865),(2596,34143781448),(2600,66974446),(2601,4584466258166627482),(2602,16866929109171),(2603,31320001161),(2604,34146927188),(2605,11263474171670069),(2606,33468270233),(2607,1750498385116020253),(2608,1750498178957590033),(2611,16449637535375),(2612,33473004706),(2613,66972910),(2614,1749582213826227220),(2617,10915477798539807),(2618,16034766823432),(2619,30240748174),(2620,32943220404),(2621,1659510224232135193),(2626,8388132642300042),(2627,16318107056282),(2630,4263158245243404),(2631,16035841395332),(2633,15973836477092),(2637,16386830994574),(2640,14175577119369),(2641,24202295128593),(2642,8741766838717096),(2643,4601920599122347170),(2644,1425428597134089759),(2645,65389261),(2646,30252828304),(2647,3898301529181986445),(2648,11565311006345),(2649,11013928002063),(2651,11429465846313),(2652,22323175465),(2653,16040144767620),(2655,17556950864097),(2656,8989158037357730),(2657,34290913505),(2660,33476144821),(2666,65392344),(2668,59063961),(2669,34267280017),(2672,34291184335),(2673,17070931634752),(2676,4439367835569164935),(2677,33604322970),(2678,27691655311),(2683,8775501788309145),(2685,34274890911),(2686,17132664727699),(2688,16451657373322),(2691,9575652813709832),(2693,17131724417033),(2694,10071464107324430),(2695,10071464107324433),(2696,7611458537465989),(2697,59060881),(2698,4492423457056567953),(2699,21380801166),(2700,25543127697),(2703,66974367),(2704,11686650724760081),(2705,6885977045511994415),(2706,17138179461768),(2708,7191376240384649),(2709,1082837881437034504),(2711,66974398),(2712,3876132708717076),(2717,65376885),(2723,32002907849),(2725,16797807241881),(2726,30247042705),(2728,27418237485),(2729,16730702321836),(2730,22349963628584),(2732,30252809881),(2736,33484291800),(2738,1750181244730883613),(2741,15490522110117),(2742,30254907025),(2743,27566103185),(2745,5046604515971968017),(2748,66684513)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31321,get4 s31321 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31321 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x418989531ce402026848a7769cde6979dd2773884639848ab34288aa056a4cd22ac02631784ea06b8c762e641af06b8d09218c726000841e3da41af41980263178c62218807a06b815222a81b106bc02601e81ae14c8aef3178b9906bcc5e2bb81ae0568b9b89e8419218c0263188c5e4199f72056886292788ab7849a1a92e911e77448674209dd1218c4ce00947fb212aaaa9fb449f4d080024bb448f01ba665009c026342417300096d9009c0261238d021278726000919217c8f3e4439f727c291c605c449f316872600096d24cb96c22559dd1123c026308428f3778de22188e75017c50206b402774d917e009848e7379daa1279dd6a2b8bba77690661c9800201792462ea8e7e6bd828e23a916a3408c963de428f3bd9895017cbaa0a3402774d917a01787fa39f917e419909a67399d201b8bba4ce8c5a04d8e7600984f681c47fb017917a45f909a67399d201b9936316853297f8e7689e8d9e3fc47cf4e280da621405f45f805e0a3c726000a72a34288661fe88ea625405f45e917e9ca8d0234288663c68d0a64d8532140883246d806e4199dda7749dce7598b9a22a8c7232b90424118f163e2902a1f39b8601781529a29be60a39f6e4808f45460da5e7749af60878e6945fda5e1269da945edd36737848f1239da9124c49273751776b89b161269a15110c44210f8b4e910516b28d8a4a7c7505f2a4905d459d40a50b51572a5a33d0efc2d60ef51531fe9895453cc5a427487b292887a800a161452dfa25bc514337d8a4a04f4f4b3d29f9544ae1baa92511f39a910b44289562509901442d10a61d894661f4c130fe8c11442d8d639598d143bd0ee78e884e6a050ef21088466a248b312a9d021759bcd12ac5d21809bf1129c4a67489a4212c9d0d129c8b212984aa6a250a34688be61b5947522cde1612b9a711fec7fa79188b26cb4c13367a31a37aa1ba304a22d2f8cbe22e48c1e92c9e5d422d27257b5073a6a84853fcd76e5e38e525e64f33258a48d371c7c624048b322b9e3d1fedb2a22c88aa6c947273428ff277690663409dd287e90ee3368cea4808726290a9563128c5a8e087fa37190a2773905222aa8ae563884669747271c990ee7e896fe74d8eeb53f908a54e47273408ff243b920233aa1fa7748b1277690663148c627628eea7c784ca7739a5e2e688aa2118726563820e086a3f29204eeb4198c522708d0e4809d8a318a62e1229dd27769f724439cde41c8f2a7c29d9235ea33a14085ca77383ea3988eea2118f3269784c676a9f5674d50ef3fca1fa3dda9563128c5a1fe90e79e79dcd437d77e56f50bb4e293ae39393b13fcce9254e8ff234250a70f69c693fccf96340906633a801636799ce6748c4a316a3827f890a24298e7e3ea9f1e3fc50a73388cea0058c4a8199fe23178cda3d591b68a4906e4f594fe55b86be76a50a34198ce233a8016312a0663178d9e3369f7273790724079fa2764a03e5bc9daa74d85d2428509fa2498d13cbcf2e8ec8f0d124c49269747471d19af5426ddd61279da9422c45655b50830869b8541cc70e7dc43270c9831e27f50670fe84027dc506372c9caa22a9cad40cd1b640c50530fe8f79413c01a002813940edf229229f1d40ce8ae0924f3f0fe920233a8d9e2c28c4a3169fe2762896a40c8faa7c78f3d40cc3fa4808ce27f88cda39f8f5697891b53cfcf3e3fcc8ea3f2caea0974fab3559fb505cccea05caa5e1c58e0e1008ce23368b0a3129fe23caa0963558ae93e6cae68124f9756195be39595b53ddd5be5708e4e5614f7345c8de93dbe03e2cd4eaf3ab87c65ab446b4e2846a4ea4f6b3519b5d3d5c3fa80fa6d93d2cb0e8894f47abc92a93cfc5327c24f372ff8ced3cbca5e85a8f0d3caccea0058ce2336a0a64079d8931dc23a31d4e6b39a93891a3ccea0058ce23368b0a270a0a6819896a1a34f1f8ad82013c6cbee2ee8c693c3c4d2301a925297ca5e1384ef722c9dd12dacb6a6254c2330896d9361cd862739e7d3b8d5aa07394dd3b4c07a02288f13b2e0669bf4eb3059a7853abe89261f4e935618e8356d8e525704e7f1589b6139ecdea8c68d9e381916939dc13604f8a52a744e732908df539bcdaa38d4c23308971139ad3ae39593a9308ce565c24bab0909c69018cbaa01887cea0e8c21399cbee4624e6322a90ed38fcbc28b24e2b4ba93b603594f1387d8325d984565b44dff284a68508be8a23388cda383a03e9789f6608b4ddb62398aa1f1987d371d52a54b89325494d4f4b6946203693fd351cd463a081ca075937d351d31658981d25784d3734d930207592ed34dc1ca073952d32cc0022b69895328c0024c581825884c770119cb1313c0665be4a5f019a2e1296c2766ee4a4f29082eeaa6814d1f4c5822a047cb2d4aaa51eecf0a626479f099a3251a0d7ba1f197b519fc00205f818a4de45871e0926515ac9621ee44634e28b46621434f3c298a1039c0e64cb80de4dd40e703580d25b040a37af8c4d00dc0061098461) (ReplayFast.packedGroup 6 0x1114413009803231c80620fe8bc63389202042806e0258c7e03c844e12d8e69042c02600c8cf23da904204284d606dc0964cd410b009803202580624808cea31f83fa2f1a0a63c780262f1803233c90423da809631f810a4c8a27a14d8f8503cc53689e9349025c0320098cf202580f2104920a65782363ab81b5104c0f229680f20258062009803233c84de1558eae1048312006800a308a59e868441300980321378cf23ab80961408c223708411137c0f2025806200980324808ce233c8c7e0fe8bc601b8446112853689ea1de106422f00094fd03cc0f22bb803200980f26578cf2410809606d40f3009803233c904202580624808ce233a8c7e092825603c8556100997e0598cc23319f66a80a0a625a8c223bc856d03cc3fa2f1a0a676283aa65c8446112822e308409700c80260258baa03c40970258a5a042c02600c80f333c84dd025c02600c8cf2134806200c8cea3388026092812603c882e042811e4808b0a31f83fa2f18b82829a06625a809699c8cca12d8b9a7e883126bb802a4708ae6295409700c806233883fa00992022f1a06631fa0a62e08cf214da27a106a1fe3bca702025457315c912d15bcb0a2ba944aa9743ef15b83ed295ca56677506308da941417c3e271a50472c2944940ede426a1884a78d407304fa68a292807221a4f8b060aa55304c06e1124a5b08f9c69104c4126bd41b789e9681041c02600c8cf213440b302c8869018c02600c8cf230480623308cc66868f462da8f8a02981060fe854e4118e8a80688023db4063304802600c8cf231f997e40e80620fe8bc601ba6721119a1a3d1a1fe3dea46a35a8a5229289028ae823e3a480022969479018c4ea155a576a02815208d806606d88a22369d367379dce210806140ec02600c8f8b33c904213785f13dbd03a6bd4c13009810630485364174c1300981062f183fa00ca7e631f9a1a81c8ff289e84fe3e1800a8cda67287f9fba91a89023a480023049479041c02600c8cf213481053bcca363558de515cc00248d410700c802633c8eae17c403315c802600c8bc6124810500cc10615c802600c81661248cc20c4403300c802615c81061008c8a10d84d239dcbae1ed4033009857204180323308493124a8a278444933228402829a8d500cc02615c810632284020c48032056816639d84926828c21124c0327178b0a3ab84922eba0a60938e36381a066a198bf60c9904d39dc02615c8106a28995e39a8c736bd9b860859dd1178c5362f18c8a3e144133ab9d367378be27754107341857204180261788536322a62a6578f6a31c90661044c732eb8c8a1008c5e30ca07269e8f6e2e041076868f8a0098572322840230c89666749dd231c81061508cc67468b6a77388ae6bd410700999d232284022eba62a81c8c322598c5a317995e39d810603b831200a81662e5824e20b832539dd04e0c44c73316909e2eba62a81c8c5e39d806631c8cc62da894e25293a931ce62a13a8e923bc8c713e2c4924188f89419e59a092506331785f13e2c4ce12481913bed202a604c1309d9be515ccefa15c83fa3e2a62aa608c113e2cefa3e2806e15c83fa0098f4641780a63418c5e3168c324cea8ae04e9f663a28d5a84d504701b8bc60fe84469678e8a37d4f8b15c8efa3e290421379045417e27a3fc504717c94fe00091923044f8b15c80263be8bc60fe8c5e30ca62a9708f8a17c50437b39d3540eddce22b9dd140ac07a153a3613e2d17e74d4f6b6979af60879dd1209c91e67f88268f04f3f61f89326274efb3be85723c5cc5e341457315c84191ede0a61ed4efb45e85725a04b432ef8b413bdcd4a6b2457374d9d6615c9ddd3abdd369589dd5124c49274d486308e8861399cd1a991486302e83aa9ae44b37759daa12c9a5d1c9e5b609240270098d09097dcde6979dce0978ef9012da5e6e19daa7739dd63758049097ddce2129dd5009c0263408c060ff87261308c5e3188c524439f725b98c967c29a1a33a920298b868e762a0a640789c621881a609789862ba486334087263179a1a0098e621078cea0f788611c9cd021c98002009a5b63ab8e660928f153abc026340914a34080263bd8eae5b98c965bc840e19d80c2444896a36b8a823cacde26864eaf3bd80261c980027dc993646d96fe3ca81a66868c5aa64a2ca2da8eae7734f2b0098d0230188a61c9800268685f24e28c5a42780da69748672199a5d3c5c7464e24ef73129a19398dfa20df4e3385a914132be16a461848531dc0064c24c7339aa98211a498b090a49d22ac15a14c8f611ede62e38d41af060a919009c0267d281ae4438026a128026137802622aa40206b910e39f90663148c7209288ea41781661ed9d42022a97640e8d020959a1a7cb8b0a7628e323ca83aa2629f920824c7306b8026900910e7c88726000915122acd0a06b910e0098c5e132918106bcd0a06b88aa2bbc23a71a48ab22a8c7214c8aee0094c7334281ae22a81a6009a40202685021c9800231c8242)) (q (ReplayFast.packedGroup 6 0x9e0843692083ca79f8a421cea1fa2e68aee30289d22ea4caf56a8c8700098a5302d6362f5c0025374bab1ce9fa28aa875a3e4958656a956e54e86eaa544b9b58395b12bbcf76000963612c8dce4154acb52b8e4e5294a5f62e98a62169635296d8866378e4e6354437a55843526de2ea389a211256c3460b1895910dc4369209e7e0f489d28ad443710d8d86339a95a2c08ae279f89c682c83d22739e8e07ca55e32380ca2958e12490888a79ea82e4e49cd510dca566308a5692083d256190ba87e804a2578016878947a62e98a66218276363894203589b60b2983a10da9c635e82b270749670b28965295c00243749871e58735260d47a56182764e28f120da89666218ec60b28a3e81d8fde60ea42e299878616a96da1f0a0cea104967284827686c83690c1ca1209d8305256ca12542827686c48f758a8002534483b4c580024b947fb587800253147b74dd80024bf47475f3a88e51e45e31f0880e20e886e620456f9c39459150c2fa40986be60d453762c98861f19895137e9c638044bf555a37a4f544b351e84a658d43b765f83b5129c2c60d18ad609da046826449309da54a826446b000a7e1114c0ca56844370bb95862b5827628a92422b88b021ce835a1e18752aa685aa5c9938a05f836a3b1a0763f7a42e2608a665b68d321f0867a7a5911215d93922f544132b4a16d103ca3e948421f7799afa0879a610bdc21e6a7416b4099eed02ec77252d404b583957900cd96a5da402700c804a009a5b602e840e34141632b28959009c03201283fe009841205884be05a85564189a1a784a4ba7414163104803201280ba0ff802605882f605a85569aea4be6869e1233a97221218b4a949886271a42f705884120128032009816a2bb855505ae74a3309a1a3988491058c41200c804a00984c2058854e0548f6205480ba08e8d060df9a1a81a8cea0824163104918200c84c2341841268680320ff80262f19e127628b0a01284c212280ba31f837ea338cea2708e2ea038256382820a25a816a0588abe10d8cca23182f510dc42235e89862648f0272242f77759daa37582f5104c03201280ba317841212f8cae1148a4a10d823629744370098032012841202e845228d8a4a27484be155a74a3319b1a10d8eb28ad809677344372968049025c0962da44133178d061048c5e138804a009902a10d441331784e287f80262d080320ff84129148d063568c062708f468ac4453822907110dc41231784e201280320df8f6a44aa08a4e5916a43b9039104cc5e3418c5e138803201280ba32ba1fe0df82568228a369c09c8a9a542f76979dd67738f6e1fe40936869e12762404b0128032104859e0bd803201284122298c0a02b840e167809238c441301280321318d06012803212f84c60248f0e1048e6a6868cea474905e04a910a774441300c804a13184be3c380923cb8c727e88469012c866024804a39a410b2d28411012c10a00c8026024804a21984360ff93364d288f632285e267484a62fe8bae10396fe19d89664e780c22a08de2444410b01280920098cf22198109012c026012995e11488f602488664d2445302484522198e69114c032301802631f804a02483fe33ca7e612da4523cb404b024874639a8f161d18092009804a33c9dd64eb8dd676a404b00c80261d1848a0ff8cf2138a7e6931916a012444f2f1854e332425f15381b9094cb42463410b12c9335025cdc642740930248d06024a7e602580320ff80262fe8bae5bf8eca0098092042995e23d8ff106dc17253f40930098096042920a00c8c0633c88a61298c220098cf2025803230188a609496f285a809247483d9024c026042809600c8c062298cf211f80c6438809248284a60839ed609785029fe410b042809600c81b634144132d78cc906dcbfa114410b02580323018451027c0023a040970258d0602780969f980320ff80261308bae3178c6206d8e5e04241b73178bae32d87b6686410b13a8026a028bae00c8bfa0ff9a1a3329d8a8198e3632199fe3e5800262581073cf894a24d9875027c09600c809e0098cba33080969f980320ff824a153854213887b631788f65b240970098cf204184e204780963c391d24294107009803233c8c7e122820e2f184be041824a1088cca2368049025c02633c80323018c7e9f983fe7b59a1a12da1fe2d0a07286e8df696a81068ac8d22355892266c89d61388ab6025a4c1041c4be914824903cc00a00a8d6a0ab40970ac8269018c9ce27c9f4500cc02600c806233a809603c81060428cc232fa15d042c06200c8cea0418096a769202762974271a410700c802633c810a3ab806203c995e0258cea89e81064c8967a59d89467744107041810b018803200980f202592023388b0a31f83fa2f1807a15389c28198cca25a88de40040f3025806200c8cea04280f21558d82009803203c8cf23ab8c7213481b503cc02600c806233a80960fe92022f180f231fa0a63c740f30098bc6042806e0258c7210480f2) (ReplayFast.packedGroup 6 0xc833e290aa3e43d90f2865433f10d875206e875200c9fa23788baa4c384ea561956e06186ba6bc42633f88a7a908425b05f9ac1050c26238a80da4f2408700097be3c295f500cc08600098c2050808611d873a10d800200c825aa89a1fa178833e62c440f7f2a736342433f1c28aee0008c0a3899885096c4361ce870a22f825a87e8466103425b25c84661df41af1ee93a1050e9b211d814200c951202184361ce85e21c281ae10d870a1cea1fa000982e5f0946e4e8987a1aa80d63e241af2bb8461050c03254480861d58a4210d873a3698786860882ea2282ee9f781421c281ae0968ade0cf425b00097c251b93a24b796ce06086d6a9541af1e182ee369a7de290a88a860a0d254480022c089722bb82b249b86be06b89fe0969f2e2c78a822a4869e16f9f660b88cf63128b811afc13e650998203987c651841431e182ee369a0d2544835a2908b028288c5a2a28a922b78de6050a1be9d0a4a61cd85be907a8822d38cee33d4477021803211d86bea6c84361ce9f821c2877f1df8346000938a46598391dfc00258d46bf11d808600c87b600084361cea1fa362947a000877e23d987a48b982e48c82c68e58a262448eda5b3a0761afa6dd1dfc00209d8a4e29982ca1df915e45887fa3fe86be24495cd299c0025808e266084a4f0009826588877f1df8f91103c00223d93a2639840e60b4a135b686be60e47b711d8436021800200c8a42544a1fa17887b651890c2431946e4b694661f18a0a060894e2848c5e87f8d323598df688a897e51a4a1351894664b6894e51b87c604f93fe0369a1e8d29a991ede1fa544800262c84361ed8d324898fea3b38276000873a0da867e259c7525c947b710d873a87f800203982761c287b62d1a2964cb86be4d747b700087b66088182259446300084611c2c002625447700c8a423698df637b862a19084760b7a19a199c696131866511dc032021847610d8da62908dee18a8d3237d8c16a6480022c08b1e807972a2a28a8e1c290c243193e251b9466518a5ca0d1a78a4568fd651a9ef6337a64e56e470ba648a42369873a37b8d3200098b21b3c002415963511dc0323698a4237b862a36982ee2908b0211d46b71b393be1a893c1021d5c20219585195c6be037904a8fd830d021c086a8993d61c2865655b86b6345879676b470b00c8a421c28da610d8656568a1fa4f595b253795561dc8fda09e8d3287295951c2c03210d86565688da62908dee34ca9925caa01e4f595b2284959653794fe9e282c61b880de3ae8fe9195c0325448085104ca0a104422b073a2123a1818608a4087570930e1c28de200c95864f5a9b25378d8a565894e2908b1e2a2843687ea79e1dc86565558a4e55b86a27879e261bc80869b09bd1293e9ee29346571d481ba13a81866cd9b3e1bc80868dca6c21954a4f2908b0236982de5ca95b9256c94e24e959109eca2609e470b1c2930d1d9da928959e4d1c2c70a561433f26c9f86355833d1c2c766570433f1e18962290835a2c082ee0cf870a05347670be80321d988bf0f4a2191d9cde200c8766555a2422b795b25cd85e256547671cea00e362956e56582ca1ad8766902482f3698a4286a8df637b870a315a41ea3c8ade29346cf1ad86ce55045e33628031098c2fa0348e2906bcda627f9f3e02f869e47f882e2d2a41d00cc8be3dd800200ca1fa62b40333dd800222f81ae4e18436624aa2651d873a25c8a1200c988294285e258ca9c65c697c900cc276000826297a98a200caa61098c2620d19631178ca1225788be3dd800262f8afa10d989206b93861cea50a28f96320d18f920b1895a5428e221d480ce3af8fee13a85e22994e270d182612bbc97200082764594a5b3339fd922fcf7600081ae42eaa2687e804a10d8cb2625873a51e8aee29697ae22f97261d497ce382c2b235ea37922fc2769128fe23ee80020628e0a29e834622f963624ca5ea6294aef9428aed382c7c6299c2762999ea20de427b2b4827a1f1a10a9a14de310d95a106bc1ae29598b906bca5606b98c1260c1823af8fae0daa70aa9046df63997ba6b6962106be1fa06b440f0d1919506bca5610d873a06b86de295840e291820e10d873a1d4972606e958619f989662c98865eb894ea6c96360d191963c4983a09b90fe86641af561989662c81ae5f346df295840e10d873a5619896a6c96363c28346629a1567a68ebe071976e7bdaa19103ca5662e8a5651e8a5610d873a103958662597ce06086dea95a91a035804a8708a59103ca5608384361ce958662581823788cae87e804a2bb82762608b4603380d2296840e5b64de32958436625820e1d481ba1ce8de2380e1fa0124de35618f0a302893a060820e260827603480d60da96da2968ec63188fde6d08dca4894dc73698aff0b7869529cc8122888afe0b38d9229ca27510de39a10d93d6363c00251e4d8758395ad360ca42295443779f8a4210d8bab56f8b9b00098b910dc43687e9e7e2908b9a92083ca1ce8aee))) (q (q (ReplayFast.packedGroup 6 0x37a8c4a25f44230b7842112cd4e20009639129c63e18e8dea839933a2ce449f3018d05124cd023418c324e4447758b80025354423401a16a369864218a86662ce411f108811e0008476480913641b447711d842204780021cea8a27e88cea53793d654e956e17a8cad11dea3e108c2ce047c11e1089202490906d11add4674b4437101840203844237e8842110cc96228d8a81108d47a0478d9e108873a28495867ef98b28ad84b106bc88a06b41db21f803e07683e67eb44230478d9e317a1fe3568d6654389c2a3543971388276033a08d047c11e62e43870d188167a7a79209b98b2a1d9895047cdc20479c990ddc2a21088f7e8c2934e74688010d3c34e62d436b00c98b50d3c00256d411f04782cf0008369047d24649080321409586383811e267878e0d682cea6d834e51e42cf62d95862b38a1a8f1938a071817e1578cea32b89469ce411f58d83967f4983a0b383864e2958600c98b60d18ace49192421ce976e1dda10ea368ed63b6826e3b08f520dda8e605e811e5b64387561803262d83462b3873a05f83763af8ec27bd900e0e1a3aa8c081c632b93ee6214397561803262d96360d18ace1ce947a49783964e29fa25db983a8438ed63b68ec281d83769eca25d0e5c2c6561803262d83462b3873a05f83763af8ec27bd900e88ea3aaa5181c632ba85e625437b255895261c436b00c8f9506bccea06b99fea35411f0478f22092a8d68aaa6ca1bc863e10ca80d0cfc2a20cf434f0ba85020d6878e383800200c8e468ad841e1579f0636a823e08e8cda03885921898c2215092790cfcae626a41af33a8e42a0940872a49ee900cc33e00c849e9e0873a0deaa260e5836a11a808687e81ad021c2fa021aa269e0800210d834ea97875a35183468499fc63e84437a89a7820009632589883aa288cce84f95e10dac49e0de839600caa260cfa78210d873a0da849206ba1c2129a7820009fa235184da4df93764d7934228888120af82ce3648475136c3460008f0a855982a5d7a6623af44a7870a782000962620e87fa2608fbe35182bd124e1fa124436b127837a0e58032a8982fa0cf84361ce8972124808609fa0f23fa8ece6b68ca20da449300086dd0e5d36e00c437b127833e00080321ce846a2b6837a124a1fa0e58d8651b88f65f085baa9743970cf849287e837a11a849e00ca782000873a1298a42a97875a7e8a12a34c86ce4f8808651a944e50783460b381d67928395129c00258c9476a719055124c37a11a833e00080321278e0e10d8b027e7849251d84da15b8d8628b8ade870aada15a98824e18c1a6844493a8f80310dec33e0008dc23808dc211a833e000837a5c9849e00c873a13684920d184a682f8085124c0320cf849e0008dc213695f612493e1136c9722bb8e0e0009f9e15b84dd124cdc212444a79e080160008f92129875a1bb9242762a5a65b6449f0cf80020de8965124c2fa25c8e090dec37a1408755021e782000808650baa264d4437b124833e11a80321ce837a127936e13686bd0d3c0020d39385127c33e00090c212794750dec4920cf80020bea1fa0de8d8648b849d0dec032124846a9e0833e000873a09d84be1af8346415837a34c8ebe8b49ef6628a3ee5da46bf0cf8002457849e58c44bfa8f8ba906bc1ae23d4493124833e11a80321ce84da12f41af00081ad12fc49200c833e00084bd136e7820008cae51e8f0aa89938912fcc0a4db9479124c2fa370846a0cf800200c873a87e804a0629fa2000983a0b286c6124449f00ca78200584d911ac33e0008436625446711998850cfc46a0cf80321ce9fa21a4a782a89a1fa1278a42a97a24284a875a2b08d3212f870a53782ce1af86aa7fe957a54ca95256946bf4f193ce1af93b91c2d54652e954e54686bf1ada95112fd55e52f95424f08fda558449f56f8d7a0ac84be56c446b11a833e00c873a7e885e21af92f212792e64bd92fa1a8a782a5493011afc46a1af843600c833e1788e0e1cea7821c287aa1d78d360b387b61dda3527bd8f66a2d95821df95751edd53654b877f367877d1d7c0329e086be1788e0e1ce94c253694ce52d86a28c6893a1d781d23338b3e92447ab383955252e954e36782ce34d877f221a6691c2d54a55c94ca566910254a46bf00c86bb7e8956d178ea3e56f446b4c3833e1d580327e884361cea78256885e2537958611a951e32b893a884a171178c0329e0833e3838e460f1a2b61e3835a1578daaa7589c296991a276da15a25644771dd9085119d38a29794790f2c7c628288121ea433f0cf83c9118d56a1ac86ba53e433f378803210da78200584620f3a1fa119833e2908d9ea61a19649b8c5e0088012445912644890fa42b813a1f189320379a99119c032805833f00ca7820cf80321ce9fa256f95aa54e958655b86baa54446300ca7820cf8de210d875206e838208095aa4c384ea49c893a0619aa50cfc33e0f2e2de00ca7827c08de210d840e9e795aa565893272e433f0cf83ca537433f) (ReplayFast.packedGroup 6 0x36987860a481f207b869a00f84320a7aa21058c0026308002803983a0059b122c4842aa2c8a52a6a811e009aaf20c3843a3fc811662980fe42789568c090223a581628cc85f21f384ba2da823233183ad058e3024088e962558b12005842aa2c811e00982d6000972674a99768e885f1045c9460748cd68f7900a3ef907a2418a7605840ff2948c5a800811603f803e07b889a899430f000801610e9389053ca5237082d62c3830e369900685a87861a68bb214684321319186a3c8b3a7af8992053443b29487ea835442b1529a190fdea6266a93250ebc17a0d9919d0c2cae61f6899a1178d560c2438f6309886629835719c976d0d4c11e5f4430f681923d0a5e1ee15941fb0b583c20d58b0e1369a060d441db001801e07e410f2c391a60eba6b1034cda287640170348b120058b31034cb12686810e00580d20c38d8e09c8b12000938a0a58eaa81d8ec240481da8c0a94613a909e6008b690c3cb1200583e680141eb01e81b1078c42a2e041db1d2909103dc4321a64017034800203d8e0e0439f9e3638a1ea8f878e8aa841e1578e4610d8db236a81c607a823a33380160769d8a32185768fe8ea63efa49662593921fb88e9076c56e09c82b26f8410f03480025f340f707680d22c38ace2c4800251e9a1aabc924228781e2629810ea2c829681d901287a85a224f8b6a03d909d0a5ca1e00097ce8fe9839043c002630895e2c4800251e97ce686810e60e8746204a14ea9d909d078c00203497ce2c4947a0768ff20788b6a6308a1e2c49a1a2b3800260ea3fa3a9a0763d39012116a1ea88c894a42741e30d68002490aaf22c49ca284b8902203895e630810f2878af2000983a0b2a3fa365a06d03dc3f626687da03d810e35586ce0e341db363a0d280181c607a823e2c480026868ff262981da4278c5a8048d0631f8879076c00224f8812875900a3ef890a33598c1058cd961deaa45034c30e0588b120f98e462c49a1a2c480020f9947a4e281da0788b6aa5181824038c2e0a59226a2c8d6a87f9ad217ca0c687180d268e42972c48d3287f983a49585f1078cb12000947a4e281da2b381e2a2c8d6a87f899a17c909e255a3a660e41e333181da2c48ace0008276078a01242741e325580d640ba2f24048d3281da1fe2848301076cace2c4a9928078902427827625580d640ba2f24048d323e9a0762178de9058c30e16e81622c4866e5839202047878e49da9f68ad841e39184f210d85b227e81e208e823e76281da0a5843a1fd808d19bcb1219b89722ba887519bd2020478cc6069aade342a72a9aa86fea5287de1e39d8916ec1622c49a19058ea3e058456300098b111ac0026214163363830e2c38b12000aaf24908562a2c8d6a28da992838a1fe17c846a2da85ba427816260e45bb316866e7d98d0915dc00260e446b28d896216ea2524818ae611a8c8e97245630009242abc811e2c4897209d85622daa5de4278a4a316a15a3428cba3de456333190ea0699d12158824a9ca84f607a8ced116d04a5b6430f04791c22c49a1a363a00e0d68b0e2878b12000aaf23fc9242630983a0b286eea2c8d6a28da1fe83885f2284845a41286562da8f5aa24901a3ad8c5a168830e33498a5116cd6a2588ae6481845a2cd85751bbc00260e82ca6308d962878ace2c48af225782761bb8c5e87fa1ba34ca2f2489a08e3f580ce3fbaa4a20f98851bbc00260e82ca63085f22849c8241243b72d983b6a7d43cb24c83c908ac93a08a44971258be11b7c48a42846b73108f71117c7be11745f700086b5150c6e2150456f9d4856d12ac5f612a42e338582e11b3ca4a30f46bf0908ba119bcd9a3bc46673668fa9196c11e196465f047865d193c11e193464b0478649190c11e1d5463f2368e3d18ec11e6d3462b0479945120c11e7ce405304780510aac93a12041fb07e82a9053c2ee053445b2778459189cc96407436300b836117acdde8ee44df0479955117c66e11744db0b787990d4e8ba0d444a725b916d11ac9ea9344463368a131016c9e601644239c59cc10e5d1728dd43870008461063c94a4dd411f00c811e0d3412300c9a19047c11e048815f630814700095c1048ce52063873a1d484ea561976e58d8ace0d181224e2817e90daa1d048c11e00c9a1a561818e58d83465db92424918146152842262c983a2578a060578206a2f8ed62038c2e0489886204883632ba84606ecd32136418f047803268681460b58b0e294875280384ea4919242561976e60eaa2a2b3877a4e284a6a6a818e8cda1fe1908a7e2ce9886033895640ba556a83418f56184ea4e2817e5db983a5b6847a115a31266b9d3a06e818e1bd8469051ce520e1976e51e95862b38a1e0478032686947a60e82ca0518c5e87f8d3235a863e0e598b1051d83a0b296da284904a1958f5a6218eb6316a09a0518de90e1c3863928ba90e1dc9a1cea00e51e976e56196360d183861e084dd16eccc60699155164d832000956515ac0323a444df7f1a17d136e136)) (q (ReplayFast.packedGroup 6 0x140a7a9345c5029f04cd3140aad5332c5023d84cc71409aed25dc97613a4cc3140a08532ec5029d24ca3140a8e9327c50287d4c931409abd321c5028ef4c6f1409f05315c5023274c4347184e930fe6ae13a4c1b140a671200c80213a4be714093392f8c50265f4ba3140a40d2e6c5028d84b87140a52d2e0c5029334b67140a4692d3c5027c24b4b1409f152d1c5027b1454f15384e9109c42613a455315484e9151c54613a453314c84e914ec53a13a41ab06a84e913dc4f613a444714084452cfccba13a4b3b1408cc906fc50206f44ff14084fd2c5ccc213a46431408641065c19613a419f06784e913cc4f213a41a706984e92bec99a37c450766d99ce14199a12bcc5aa1934a7f6c1851275d45d76838512695444375fa6061759285008c4420084a7b8aba56d1b3cc961ee45bb1b385b919bc6ce19b40a31b380a1043c6ce04342331b3823129dc6ce947438f1b3838d29cc6cea3444931b3849129bc6ce39d42531b38251209c6ce2094a671b38f49297c6ce4144a4f1b38f55284c6ce9494a071b38f7912dc6ce12d47631b387610d8c6ce0d8403b1b3803927ac6ce3a249e71b3a5c9272c6ce47a49ab1b3a80d267c6ce4e4499b1b3a071189c6ce18949831b39d8925fc6ce4e745eb1b385e925dc6ce7d949671b3a4c1256c6ce25f49131b3a381242c6ce8ac49071b3a30d077c6ce07748f71b3a10522fc6cea53487f1b3a86521ec6ce79e48771b3a095217c6cea0b483f1b39ca120dc6ce479482f1b3a271205c6ce98b48031b3a6190b9c6ce0b947fb1b3a5cd1fdc6ce7d847ef1b3a03d1fac6ce41f47e71b39fe11f7c6ce82947cf1b39ebd1efc6ce7b047bb1b38b8100fc6ce00f46db1b38ae6258a7c9186c6a61b69835182c73e561453f14f86a61b286d651346031b389ee27880b67d89eda00f40d30f780d21868602182461b729861a70c42931ee90b20a447bb6ec9bb61749ba9034c0d26ef47b72efa8a90ddc48a0dd47ab4688be65b5479b1e694ee1a9955d1e6c6ca1a894e91dfd9da86999791dedfb684d82b11d7c9caab047571b3a9aa7d947532648ae91c7d242000913512ac4aa22c443f10083fa9aa9f7903bc6ce100a411008e52e10f807a39f401b00880ee00683291c2d7ce076c002555401b1b3801a07646cf1b392451bfc8426a546ef383a9c11b3c00244f45fb7889c1617e9e311adc2ca8ff468b9b0865d074cd3a2e141bb06e8cea42241bb1a2931e07481b91a2ccea49c46736238002567466f1008fe5195cdba181c69a1bc8695034c0d26ed45d71449bda25d9d6d173c51275a45c7327871e6da45bb2588ae6068a765167e5867d79cf10c2c6320c2458b3529ab63bd45770b28655159c3468b6a47d156cd5644443770dd90cd116c45a91f44ab6fb84aa17e85ce6f1454b76a8dd6775428b28e9f32943a6660a2452f2b5a0f209f9ea5146d18611e44db31096e1131df4237d4103040a675028debe7d8803e1ca85c202844bb197826619344a337a90d612390cd116c2c63b6a0760c1443b29480fe37a8deea2ba2fd10dcd9278a44337e9a49d00bc02e00483fa100a6aa06c8cc6156438b8788cc62b89e06340a72a32483890ebc1ce29c438f829a2a90ddc59e31b433f6ef9cb60d99ad10c3ca1e3a640f736980f50c2c62e1a289a50bacd5e978429f238995e239429370b85d670c4227007a31506eccea595416309d8ed63b68ec281d9429053c11e7d6411729b9eae9e240ff3c1848e0ca40d31819ba9005cb1200080160348162045820e0d680fe10d878e8f18e0e7e8a2b6157a5c60ba9d8a0718daa3338cea13b81ba1719276038864214b8226625814e286a306629a49a402422728e8f9a078c4d24338c2106ec0fe1578cea0348162971800210d878e7629fa2383835a0ba8b12045820e8f180160b5811e0cf8d6ea7d989659ba4a67c1895206083762eda51a0298c226d09a6a1289ae5058c0160b58b12045820e03f878e8f19fa28ad855e2748daa33a84ee0589d7a17180e292980a60cd416303f855e33a8cce2c48116083a3c60719fa2383835a1e382ea00080d22b3811ea7d90b610684e69299f0628180a69888c2260e98a61158946162a8022c5414f0348b99045c0d20058b1203fa9b639a410f7d982e207840d30438002a8f924a034410f38680ff0009242034cb1268680026308002043938aabc8b120058a520b580d203f8902045829242741172c48162abc835a7288b6a254818225880160b58b0e8c090223a584ba17c8c5e87f86b686e86663589ebe2e08cde225a9362af81c6264aa1608940ff00081625f3aaf20058a520b58b1209f81164278c5a48880fe7e3896e1f0a1be8bda07225487de2da4117abc895606ea2f1034c002005810e0588b12053983a3fc938aabc8a520b58b0e629811624089620a780d20c282862da429f2c48002427838e405a301043c00205897ce2c4801629482d60f0a20a07e85f2043983a9508ff10a4cc5a1f9423329482d62c3a0d2) (ReplayFast.packedGroup 6 0x5b1463b2228cbe21746376b09c6a1479c2918ac032961859eaa8807e86145ef3228bae2ce45d30f48d5eaa5458324a8926273a40515fc01653b457b77d88da6c045531fd873113acbee1b343b71e383b5125d832005955d121c6ca1a9960111bc5ca1b787a90bcdef64028ede3f185a226ba21502bc11e0e58a520b7847e369866a18182f28d79fde02b806a9af83ba2a042f303082de369846e0478396294847e00c83de03f82f23ce817111fcf0612383350bcc2de181846e03080fe0cd9b6e18a8a8103fc2426db40af1bc8da60b786060e58a52047a35e7f780fe18d82f202b839611f43f37018caaa7e43bb661999a17499950e5cc5e038cd0a030c0c2038811e39e42f30b7869a19e87d205c40e31c78b160bc898203880320ee42b719a80020b386ca52d84b21db9dad078ddea6be9ce21259d39038c0c21c781e225d8d2234980e213e8b3e00c82b6806866684d8b72254809676c82ef0bb86690bcc6f203042ef1b286d651e42b70388121078c0e200c9e75038ccf22c58b3e1c78315030c2b61549c226b599a666880e23a184fa19a811e00c81e233c8c0673a85da0308dfa1219ce622b9fa22da41e30ad8e8613e9c2219a85da37e9ce607887ae7089e0e7339cf631e83f22c58b3e047871e00c895273b90be39d8bde2e385f23fd83963438975078dc220388b162cf848a34182f219d40e307882b670880e270f871e2cf8b1633c82ee0c5c7dea3542ef33c82b63a18b1613e8b3e708811e1c780322549a1a2da809e397909ea5c89ea30c877a86b894a25d8d563769ce5038cb162cf871e00c80e227a87de68640e37088e860ad81e20bb83161609cee33c80e2a3587967369cc27389cf61e88579038dc2278382b60789cee33c8b161c780320d680e20488c321f387360ea857e3fc42ef3a19e0e04780320ac83da03882ee1c7803227a9a190bbde0e03881e20ad9c2200c9a1a1c782ee25d8d5634b42ef30c9ced078c71e00c84ea07889ea2bf85ee0f682ee1e1869d17bc2b67089c29078cc16708803207845831c786961958dae25d44eb3059c2200c90ce13a84d230844eb3059c220ad866a13a8a52134853e73644eb1c789ea37d42b70ad9c220fac5da19a42b72d884ea04782b63a184fa37e85ee2e48b1615480320fa8efe3ff85828da8e620478b9215484fa37e83ea3bf8ffe1608d7a26389722c5863a4938c2a3759db118ec71e00c868d160cc162cf8dc23078bda2f7863a16099f62c18ced18ec11e1c7897635582b618e9c222c28c0e8cd82b11a3c8321a39a19160c11e0ad863a3059c22303a3361604c0f030847d2d8c4ea04782b63a184fa37e85ee2e48c161548b62303a5aa1604c0f70885ee30584d200c84ea30840ab95b80aa7aa4b632e490363bb83e9160cdc2047871e3078bda25d8d560ac43eb0fa9e5e6bf44eb0478e8618e85ee3059c22433848a305858296880c21c7806a2298b628dda59e13a45ef17b8e4a3ad42b71c789ea3a040c31c780c202b84e20ad8c0e2a08d1a25d42b700780062638d7a29482b5392cb162cf9c221c78cf22fe897625482f325a8bfa1c78032122847a11f897e0bc91123478e361608f2a56e45ef39a8eb633c8e862c584fa2cf866a3ae8e4a17b8dfa76685d276c45ef19a8e5e86b9dfa17b9d99392ccf22c584fa708855219a85da0478032487a31222b8b6a392a36a38d4ebb2cf89513adc66a76885d276e4e6b39a86693abc2166834e0b0868e090bdc2f66e441bb06e8ced3a1dc226f0866905cc1723a14eab19a80320f7829129bccf229b4e8ba8f8e8934bcb1625d87ce34b4e8b00c87c93a1d4b20b394ed3a0cd1a93d46b787aa07a1ad4e7b2c5871ea2a8d227c98a3613a4e771c787de38d8e7a8da4e6f1f3873539add9e1749db5398ce36686495333c871e00c89523178a6e68649531c780323088efa17c418f4e089520634e5f1c780323418c5a21f9a1a3818e6d392c71e00c8b6a3be8d05391d5760b394cd390c03259382ce6274e3f00c96420b3988d38cc0320f642cf0b3800200c8e9200086b90b3c2ce38ac00215a42cf0b38e0e000866a1cea9c254e910232b4e2700e88f519ac11e19a97cd388c8864728ca60fd466b000811e555457b15e866a5d34e0b6e482126c04c872ee8c8639f46ab0f0a2f917dc5f64f195461aa955d31bc99a3cc47cb0278e921b6c01662d4647191a70288345bb2b9a592222a4ae9658b061f386da16ea7ad140cc6ea7d402314080211d5c5021f244eb1d584e9380c50295345c714085c500dc03613a466f19b84e9167c5021674de3a1684e9028c0a213a402f00b84e9043c10e13a43530d484e90e2c38a13a42970a584e9042c50204243b714083b5313c5023134ddf140a58131dc50231d4dbb140a29928cc50228c42e30b884e907fc50207f441710584e9365e76e13a49eb27a84e90c4c5020c4465319484e9149c52613a450b14284e9361e15a13a4d6f140a805356c5028914d4b140a87134ec5027104d37)))) (q (q (q (ReplayFast.packedGroup 6 0x2b2947917be1e217b820e2228ae287e8b1e2739e6511ac46a56545efa55a1e22b88b1e291820e119849f14b849d174c20e4229272658452f14b9e7e2748ae28ad847114bc52e561853687ea95679f8a4614b804a2b88b2a274947a58da2aa7e8875a9c8983914de9562ea452fa558baa2b88b2a79f8a462f5800228089d2828a7824f5959632b82c6000a8d67e8953a333956ea1a8d92243450f2989f1e310449fa558a55076c49ea55803231081d911bc03240f85e60ac826693c41db00ca1fa87882b235e846e40f81d9127df3212784fa23a91b6342449f7cc8e022e188e911bc46e35e813ea7180e669f434b2fe849d039c0e635342e766899ce14899ed0a7cae2315829e0b9815a0d2440f0568ae2315829e0d2c07e01742e73158ae223b831279f8a3e28b8349093c0b687e8072093a21a290a9560f182b20b989f2206926e103940a1438536706450f4e28417625894e621440f0ac95464d497c25ee97b61a08aee2539c190b9c0b6093a21a8908a8e2a28a422c0840234589220e889fe25689ea3128d09093c0b687e8072a6c82b20128d7a5f38baa8de9479085daf26e0821676d40b702d8ae211c40b701c80b687e98b102dc24e02d41e31fb8de902dc1e202d80729e08c0a62e958663098964e2976e3628182072878285a98861e5894e6e8a57a6cd424f25c81e229180b601ca7822838c0a56198c2625938a5db8cb20d1818214baa1e5f38ed63b78ec230b8e8e832826e093897a34c82e6621894e99442e7291868a7e3424f1f09f8e5eb41e307880720f4a21a7c080b64e2824e0b984722cb833f2a3a7f10b9c3d24e281663ac940298c9c764358655093c24e0598eb2500841635ea9c6721424f07da4a2087dc76a599b5107dda3671d41e30f48c5634581472738b2d02fcc562e8a90902dc03202d80be051816698d829633c8675051c1461948921051c9f602d80be00c81460a5800a441a49e27380762cb83360f4414733c858102fc5ee18a40b701ca32e02d8c562f98d1620a993a08740b7051816607d80b602f41472eea32e9e08402051824e01ba8ae07882e67a68f190b9de8a0898b95093e32e01c821f0329389078c40229085823258a05051cc5e13290ba032c2f61039a6902fe32e01ca78200c840205981f650080be8a280ca8db8c3a3179c0e04381e228b8a460518d7a14383d24cc9545078c96a07d80be98d94022ee80322c08a66399897e3499f861e5850e82e83360f48b21051c03228b8a4635e850ea7183d20cf40cb05981f602fa28a98d94027808bba100a91e032814613a8d01051cbba7188a4229740cb28f887e98085d27c040731a782e60328072059824e05181f602fa28a13f80b63aca63650081e29e080ba00c84020a58bba19e821e1e5870e1d886951a7c2e6342467b000930d0b9c0ca0598072093814607d80be8a284fe3ac940278082e619dc0ea194ca8e11ccb1e423a0b10b9c00233c84d695194fd093c1e203281662b8888a1948312873414711c82e6093a1fa7f281e20328402a89814608f86768908c4a30c895a2a38a9619e8c8a7808cf225d891e27d869e0ac86cf1fb8b351a7c08e077869b170826919ecc4a29081e201c800200c91063408c9629784f630295964f595b209e955513dc002568447303281662e042e787e82e5114c7f621742e703281660b98be20c48cf50b9c2e67808d090b9c4520788072032816610084f611c8b2e00c91069e08b0208f83ce295a24227a8d062a28a922a58de6339891a1fb89fe86787b602382e6a2944739e08d81114c24e07880ca1149f2205980320c4a585114c24e7c881e200c910687ea735093c0ca07981e20598072100922213f824e08fa2dd093d22228fa78200ca6329c48bb621f8c36093808a4418cf2aa3424f0288b7a1e541e303280720788ae2093845255683d1114c0722228ae29e080ba2c0a5b2271944a71b424f08e81a62f8a5ed078c0ca01c81667df823a051e7828868a55032c1e2000953a3159e86565807230289262488b4e051a78202e8ba205b8c96276a59610080ca1829556093930e6e2869a1c68451093c24e09283ce4138e4e12d8ba9032c9222769e8600c8b0231c9dca4c3871a512824a0328ade89590e5051e78205141e301ca78202e81e2295440f3ab9a2102ec00211c80ba54f41e38908a8e19e881a87ea956103a21a370882a01ca7821a786ce5ca8c5e7d287969b49e0265781e11b3c0024f594fe9e786e276c469f87ea95600083ce4c3840e00095a2565a79e2539df51a6c1ca2539b911a3c426441467b2488a8e890867511cc76a1db84b101cc6768908a8e965a1fa88683c6a558a4297a80029e08402570930e54e93d656c95a21db80722499e862488c96565a79e27c80d65cd894e49b95566a684b604f4073a5595a288683c64f5a5ea4c3a1fa0ea8072565a79e035894e1d940738908a8e87ea9568d68c5a206a43a98c8be211c807119de78229542f738282f511bc46e51046575b0894e) (ReplayFast.packedGroup 6 0x40c1024e280023949305040c1ee4e240570509a19013c04e258a6c2015811e32785460404057258804e2f4896a01581da3168d71076c056258804e2f4896a27789c637d8d71015c2fe34281da015804e10385aa327440f258804e13ea6c10bfc1da015804e16a8c627cc41db015896201389e2a1f862e076a3ae7ad840e70399c60bf940e51786b251e440f01381da3188b49076c056a1f862e01389de27889c637c81da2d2a30a6718baa9d1828360e86c651e41db27789c637c8056a1f9c0e2ea99c607684b9040caa62a28de1015c04e01581022d2848a32785ca20c896267e99c666f99ee344880a10b99b67828bda31199e63748b8a3099f4e35041032ab8aaa0a099ed015c0560138b4a329808a0fe896e27185161119952056803e3188101015cca62aa804e2ab84f6750404f2ab8aaa103849e047804e18b805613999da13a88b665484f714c873113ac4f662544e7127804e18b811e2ab8aaa1cc805678099ed12ed6da1b09839015c9c601589da21a4447673852a67b405701380822ee8c62111404f27189da21b849e12e86320478aae2aa804e01582837808731015c9da2718be621a404f127811e01399ce67b851614a84ea654404f12784ba18c811e172840e20c9c0e67384e666d84ea671997a67699be67b99520d9804e22d805653d95723e386e23a78281139c49e04784ba18c8aae2aa84e61cc44eb1039cc912ec4ba25880021df98b112ec9621df95b1127c49e27189da21b449f27689c6a2b886910bd95214499cd103caa62768a8a27188e2239886e21a8be6153440751b80024f443ef31f8b390ebcb422ce43a76bc9daa1479cd90e4c38612e826617987090e2c65a17787090e1c65e40f87090d8c5d249c931d0d4cc8a10b433b152833a1448a7e3759d610cedaf23759b050bcdcfe7858dca78641cf050aaa1018e9c22ac8cea8f6892e01881cd075c88624d876a07582f20e4a82a26ea8790c2c7a600942fb2df86cd0bdca3638942e31c78af90afc9420eb42af28985750a7c74a182427b08e971d08ac40213a421b2cf82e1084c40634887b9074cb5229741cf2098a11017ce1a0178d8a295405f87e8002565814213d8e1a295800256c8a4207b894e083800205087c607391360178cae886827a89083d24f58a8e035953a1db87660ea892216089f233789e5017ca0a1f181ee0178d329e28fe2084a7c5017c8fa00081ee87f94fe036805e1a141cf00095561f181ee25380025cd93d644c913a086827a56a81ce30283c6a3b82d607186860338fd1073c88628287c62b4894e1dca68e26d81ce08a8fce3e78fae3f58ee621488ba9e281d226f427b29081ee0508032890a9b22a3827a27c926e652427b083892298d87fe77d421b38680322048cae01ca242a6ca4ee06aa9ee1e542133f88fba3f58fbe1f18ad29c982120af41ef000930e07ba1fa00095b25448c0aa8993d605095a208680722908b1e2a58a9238684de5558d8a09e8469086c21a386951202eaa262908b1e2a58a9287e80024f595aa56c953a0758cd626f8eda3b7a0763c98dfe163955613984dd086d5122f541ef3868a55076c0022ea86e653f41ab2a4a57d050c1aa12781424e241ab06a849e18a82faa55853628a81da561a1fa01282765db878291f8e9a3b58c2e3739225076cae21278b2a58d41ab14b815d050c012920405f8d58cad004c38a083829e05085ee00ca95614baab207ba1e219d835a0178cbe004820e0bd813200781aa87e880506ac03291c8ae22398cd22ac82ae1cc9ef2110960e3dd405f0508cb632fa95617baab207ba1e283481da004820e2b88b02313805e0d88c3a175a95617b852eaac81ee878a0d2076814232d8ae22c08cbe0838012017836230e835a377863a18f8c4e657817a1228c1a33485ca95aa27e34188a27b581aa0c2821a15e9d7277f83ee74f430b6e59b9a6d19b926e3884e35441ab69a9a226999a5669b9a4a2e388420ce4143a5585ee14baab207ba1e200ca0d2076835a004820e2b88b02171859e23b88e20fe9f1e22a8c762f48c9e2588a2e28c830a20f87ce385872230e83a633ea13a06a401317baab20838ae200c800a0508012171838610388ed004c032083a95617baab287881420d481ee19da0d2076835a004800a2b88b0232f8cb60c482f601e88ce21d8c3a175c34a13545439b19a3d0bdc2f617543530028c4e8a7806e0c4a471076c20e04f816a150414300c84fa0d4814207646770838c723138865145d9b6673851667b45c72248c560e145436e09a5a0869db507bc1ee0e2de7e14b8a2e0e241ab3cd89fd050c1aa1a340e708380e6000814107bc03208385ee07b8b9a0e683aa87e8ae22c7a1e28ca8ab27d485c61cb438739f8cca451416b7bb838605a854251d41ef17b839a07b820e92d4657194860a5554653000874a5f341ef87e85ee07b820e2b88652004865601f8879195c88a2b8803287388e60c487e27c7a471194c88a2b88b9a878a32918ae39a14ba956)) (q (ReplayFast.packedGroup 6 0xa7b8bb2258a45a1f3805a181406b007809604781fa0f083f1018c09e58d401f01a801e367a5aa047871e0258bb224486faa358e0e2c284da00c8642a3c80c2018888200e8cda2baa4e22af9032031889d007c0da01a8096136811e146864200780f602680d206e8a922a5898503dc0321bdaa320488171034c01e19080c213680da146809634c866a0478032026840a7cc81ba846828a1e5817234782b61cd862a0d08ab623c8222034827e24040d319a873a0dc8ec63d080d2188409b0309b6d007c64213680da146806a0078096294811e1c780329b6853a0678196069880202687f625b82d21e484622db8aea03d8bb20dd81721aaaa2e572906103dc7f603d88761e595ca227401f1368a521c7801e1fe817200c851a1e581230278ff2034983a6949dae1dd84b1036c06a02581fa02bc64202b40d31748669026c0322e985f101aca52a6a8096136864201a847a7cda0d202b406b02584da00c8a5201a9cfa3c1809a371856a00080d219a80320f7817242a82da3fc40d3000848a19a803208b849604886a67319a4e12b80da4539a4501ac4da0478096123866a6f080961c7806a17aa01901ac11e01aa6be0c8831a294a9aa13688a6025848e04d80a688880d20a384a205c40d30ee8669026c4da047871e19a8032367890633aa2b618283de080843a0a481f601a831a02584da0478b0a367a5aa2eca8f20a3409702583f60fa409737a8c5a1c090061c183f619080c2294811e6db809601f809aa5d88ca26888d61d78d29025c11e40180963a88666798409719087020fd80c26db809606986f2a97848a04786421c083f60309b6e1e78c5a1c184da19a803217c8e924278902036827e68aa5fe0ef80d1025c11e19087020fd80c26db879e31686f2a97866a00c80963a443f719080c21368a5219a811e00c84827cc83f61bcaa5e3a4a01223a8dea83789a6025c902025827e6fa43f7294864213680c20fd8dea0479f32120803283789a623a8ae90fdc11e1c78a5223d80320278e92838864203084da19a828a240827e37a8bbaa478c5a1f3909e8d387ba08685da2da83f662945db2238ed1174c6ca1a99839136e1fe8cd8d9a31784da1c789090e5c6420e545cf0059585172cd66260452b14a9a92793884a795452b14a9a8e2139e5114ac8461bf451317c8d0a48290cd127da9e6df85126e1445f6b09c6a1449c59115dc7e71a852a6b0429b18ba7f508cddca1739af903dc7f639b405b83487863698a520d682d62c389623cc80f60168232264829906eca520b5847d063d3c6005947105bc96235f41230de8e1e00585c9006c03268681220478e0e05b9fe67e88b0a030871e00c818e2ec8996a3c8d7a9a4921e2608d7622f89920c5a2b61bd86fa2af9b6e031801a227a2ae15b83da298820a06e9b590b6c45660e426726a8d01063c66a0488e0e176816f04782661bca5f638e41231c7866a00c816e048818e3839ace15f8e3a26089d22ed89a6918418f19a816e0488baa34f866a00c871e3e59ace7e8827e2609c0a314849d05bcbb20479f2600c9a1a19a8bb2030811e1c7a8f24878d76260a2b67e886f61be9b6e0068e320a440d319a803203440c7055816e6db401b0478d7a3838b0a190871e28e879206381960698802006898a0b69f6a03184ce718418f0478d7a28e871e3aa85d217789924e28abe055a4ca117818d006c71e0068801031c9fe031a4e918ac79a562955e6949521186c24a032860b20e82ce4e245ef047803215b83da71945df00c80020b394da3958475175d5ae00098ad174c66a00c83de70e45cb557845654845c7067868d163c0023a4805e570457f00c80020b38f96a8f94dd058d8b628795862b3815e30282c60d1976e5d88782a8781ca686846a72781626c2894662c989632b87da1ec457b9e08cad14cc93a14c416f05b9ee1136ca5213645770d1a6d5098c1822b693e691287c6098454b4899ea20db45370fe840245145332b681822fa8b5a09b8fae319452f3428f1a340451f291a199061c67e0614447111864a1c241874be818655c412f3698e7102cc06e04f812e28f80b108bc22e0de45170739a1913dc14200944eb3839a19139c15a36e838512eca5228144ab1938709127c49e1b286d21a896b5127c61a5b586ae5a9437b15f96d1063c71e00c818e127883e0de8e3d127dd0a255a851040c1024e3448b040938e0009311111c4aa6fb442f0009389105e8ae37d440f736a0da74c42ff65499ce14799a1076cd9e2908032383a8a23388cda103aa5e1d69fa2a8f82fe00081da1c28c0a4e28346a89874687e947a23f98b10bfd5860768a42a8f9fa20bf870a4c38c0a55baa269e986a22c793d687ea12a2b095b234c9ff90bfe8a23368ce236782fa44d82fd103c2fa2c78a9665682ff1fb87e6a5f41db0bf8002367a3e22908142076926e083a782a8f8ee2080a79e6e342ff8f881429e08d9ea8f8e0e302841656198a6625976e0d1a2a5076c1423678ade8e79f861c78039) (ReplayFast.packedGroup 6 0x1903d08cc0069f5422f0019959089c0063d7421f0018a8507fc00695c41fb001a57507dc00693b41a70018555067c00682e419700187bd064c0061cb418f0018729061c0061cc417f001872105cca460cb4157001875a1c84107831a20503ad88a4de98925889872216946502fc00645140472ec8211010c00205b8046041804203a80069e08202351849d010c006041804605b804200086524e296367f4817e60e976e02f877690f825a08ca7825d040bf00096364e2817e5db877690f825a6be974205980bd03ac00600081429e080ea0618d466a8410b0508351041c1ce011c16e3838b0a0f7810aaa88dde66380462379f7632f81562608cca1c58105011c10a05b83de001aaa231d80029aea85e3519b5e6d9804614888aa6d2410b05b83de058810a05980020879389058c006117410b05b8e0e0428ba238d410b36a8db200183de058810a115899e0d4416f0018501058c0060fe8402162404305883820f4804207680029e0a2de1194163058800614083d1058c0060ed8c09010c0060f983b6302800251e80f205f80020f9804262d8baa2879fa260e976e1b1a8be1dda8c20c3a6a6016989609b9faa012404305f81621588ad609d804215941630018d9e05f8e0e2c28a3628c9aca194871e35a89b220d40f310b930d02ac00613d40270018b6602a85563228bbe2ce8142009843e0a7870a0e9831203c9a1a2ea83163758cf295c40f312e80f1042c0060f7863502ac71e0018bbe2d980aa042807665796f60588c8232d8d6eaa881be1d48992a89a569058c0062d98bbe02a87ba3478d1a05887ee2cea75a0509a1a2ea8e363758cf295d4163001870a2ef8b3a050829e009410b001896a141840232287b902ac0062d9995e04296f614181420d28422058a37689f82a2263a75a05b8c362fc8c3a02a85421268c2105bc34a34184d24338ce206441630428c323418ce22d9834a05084d214441070f78105047c0060e44107001a7cd03acc560598be203a40e30018385024c006024910d030c00617984a9024c0064518006139405b62d938a255988500cc006009401b001910d003ce7e001c00619080c1001c01a047a68200382ce3028e8a001401324f86b5003c006004805a1e380061908012383a31a333805a1d686ee003801a151809205886420068546001800e00486ee016875a383a31a333809200c83da038810608087f24c54107190800600380320f6801a1518255038cace006854619a873aa3d946a8f482564b8409300c83da55f94c2391922a09592f9001cd0a047809235e8032686801a2ee8642151811e1c78e0e2609fe6038a91e31a8006002882e1e3820a18640e30068c6219084260478e0e7f98bba1c789822c2809205b854600c8f9615f8e662a6a6921e3878a1bea8d622f841a17b861a28e87927cb8baa27f80e21808ae662540930068bba1c7803268680921bc8265038c03204180e2286983aa2f9635038c03211d8592390987e364877641d401b1908172006864203841730478012016800e1c7866a00c86f21e383da0a482f60ac41630008369048cbfe9ad4103312a8aa43640ff51e95ea52b40db2d38d01034cc960e340931c78032024405ba978011007d5f260e401300c8e2a00486da15a401300c8e920e5801219080c200c826e000800e0f6811e1ce806251e801e01685f20d18102804909e29e80de3658cb286240130008032003866a047873a19080c20e58012034806217c8346804909e037a53a62d40d30038d8d004c01214f80fe03480da04840d300080d1048c3da18340ff00c846e22c812e312a1faa2a40137cc801214f8da603f803229099929069502a2a9bdd03fc01214f8026036dfa201640137cc8a5203680fe27889ee27e9502112807a01b82d604886a612183460ca8a5200380020098df684d81da66483ce6068d3260b810245da42a06080128069871048c0da0039f3200095ce5a9802607699925b785765b340ff294833611f9c8d036ca5236982de5408c120cd40d306386d60de40c7302815e01798b25db95861619479026c0d2050871e00c80da1d5810a0268bc21ee8c8a155880a870863d026c142036875603480320318556026a1faa20409b050a5ba352809903dc14234e40c703180db0348032451910e03d807601f80d903dc15a05081bd036c0d200c99920268b6e342a72a312821211140d30348cc23248de9034c1fe2908c5e1318bce87f40c732281420eb40af35e8a42131409b00c8385025c1ce00c910d01acb361ee405b00c82ee17c401f027816251e400f003809601680ad003c096136811e0079c06003a6661c0806a19080c270182d232a8a520fc80fe0cd406b025811e007805a00c83de0fc405b025811e007805a1bc8a521369c0632a806a00c9cfa089809aa2a8bca1ec84ed026c2d601a84da0258b0e047801e016a87e701800e00c8a5232a86f273e828e86e86421c78d6231b821a13b405b01a82d62c3801e0258a52047871e369a16a))) (q (q (ReplayFast.packedGroup 6 0x8ae9c0e95982161c280ae00e911217d402b00a81420fb8d0500acd062ef8bc6036400b32284fe32e800a00a8b9502ac0aa2f18bbe2c58d06036c1a607f829234d8dca80e8ba902ae78202a8d0631f81623418ce697aaa260fe87ba87e80ce9e0808a29081d206e40c30508b3a78040ab87e814297aaa26033a78202a823e16082d20698c7e01c8b3a099808902ae5eaa89a1fa9e0a21a0698072022c04a0178c0a0578782561845a51e402f00b807708d82422cb833e82c402f87e814290e81ce2cf8d063398076416814a00b86be3c382a21ee832a04b85ae93e407787e814290eaa51017d76e0179799015c0be030815a87e80e20508076796aa264a440532ea86723959895013c04e2a58aae2a88aba02288da32d805233181a5014c08a32d871e3278b4a0158c5e01440570098055022c04e455808a03680bd022cb4a00981427d29a19014d16a0ce4027013808a0098b4a02a80be9dc805102ac08a0098b4a01388da32d8052069408b0cb88da0b440270098cda32d8d01009c04e2ae8aa22ab8a960098cbe2f48cc602f40270138aba1f78e36270805202a88da009808a06940270138aba1f78e3627089821c4a06201481422368a6e00980fa0c38ba902acd0a02f82ee31882ea7c740532ae8aa22ab8a96331404f0bf80aa0878c9e0138052231421f02a821e08940ab08780aa0bf88d22f082ce05083fa09483423418c5e0b943430fe8a9e0d283427c79a1a0fe916a87fa9aa1fa4343049a1d268642530bf8bc20b383427c78c620fe8cb605082520d4434332782fe2f082ce050835a35a83410d6c3fa0d68c3a1f3435b050a1fe0fe83533419a1a0d2ce2e26042ff08782ce00382fe0138bd20fe81427d2a4027c79a1a2b98c5641189810d0da1a0108f950bfc21e00642cf2d2821e0b382250b8c34610d4227089801a0bf88c50b3c21e2d280ab069814202a84e9087c8d6236821e0b38b760b88b4a0d042e323682e22f48bb602f8b4e33f42e30b388d62368b7608782e20d0cb4602f42e323682ce235821e0508c9e0b8916a0d042e32a78aaa0b88343342832e0b942e30cb8c5e33f8c8e0b88d6a1fba33a300a6e90b3c21e0b383fa2f487ce0b383420d28ce22d78bd232783fa28185150d2c2ce2d28c3a2368cf50d0c2ce45a8b4a0fe821e236814234282e72059a190b3c8da01f82cd087c8da08782e6013c9620139f1d087c8da23288d62af8052327821d0c6d0d606d41fb07e887211a42c30008f950afc35a1e185aa06341730a2a0a22a49f9d021e1fa9e095860a2846a02181720f4963632b8a4603c814208881da0b085d663982be1f58beaa0c982d0b0c0f2050831a625417356181da11aaa26583814215e9896a8980ea09d947903ac93238840879e09586076846a021aa265838cae05098962cb89d282c8a9238d8ccea8981da0c4aa6209d9475021c28a58da78232b80f2561814208881da11a808662b831a624408711a881256180f20d18142088828a0af885a02187d62e78bea0c680ce0b0826e05c8405021c0f29e08142076846a03a982682d8db6021431b0608b5a1f18fae9c943132cb83ca274a0b23339da50bcc46a2048af6568893228895b29e7895e4258fee372a37d0a8c4e20c880e10a7e6127188bfa2ee87b90a2c2f20a8829e000846a56d86924c386ba000936e4f5828e165828a3a98f4e54e830b1ba861d0bcc2a2395829d0a8c2a24e286920b542a311a82a24db82d717398b50a8c20e2cc84be7e8a78210781c651e983a91e8cad0a7c002178428b0b2aae502ac28a0068cbe326840205080aa1f284ba0f683110a2c01a32f840238189c212441fb0a281fa213831902ac4fa19580a909fc012027426727a8e71075c29e0a88de506ee8ae1314163017815d00ec00262597ae62c818209f9ab1008c2d617f861670040131c7801236781da2c2870a1bba8a2a978ce2336a01a8688dee3178cf20119d1e00e81620ac9bc27cc802229388ea3f282a1058cdee01184a60589bc28c98019058cdee06ea0de293a66610599720929cf9004c012058800207695b5004c6eea8f8e0e004816228d800256c40130588a4a2948a36076870a00480321cf82f60f882020d8830a6d640138c68cce0588a4a2948a021c281da7e880320998012631977263281d658f40132b18342522801263842676149846446983d058ca4a2948a3628081da1c29fa2383a9c2621947a62d98b2629983a2b1801103ec2d209982f203e83da05840d3157878e03482650d0c116185a5dd0cecdea37d8da21fb400700185c50cbc00614d432b00184450c6c00615042ff00182fd0b9c0060b9431700183890c2c0060c2431300186350c3c0060ce42f7001850d06ac00606a42f300185510bbc00632142db0018441008c006008402f001802d0b5c00617e42d3001843d0b3c00616740a300180a10a5c0060a542b700182f10a8c006149429f00185090a4c006778428f00192750a2c006a024267001a9f5096c006a434257) (ReplayFast.packedGroup 6 0xbc02205080062b7a6c22a3800a2068a3e899a71221a80a601b84caa2b8b2e0039bd66c480ed008c1420018ade9b08a8e008a266741a711008c142732807a0fe803600b8d5a08e81de88680062a3a5962a5800a3e0802214b402f00d814273280062a38926337a5ea9658a962a483fa002a78200b8d0900fc3fa2ee803e1ee40370018142732807a2a3aaa206c81522498cde00d80062a3a5962a58a920fe800a9e08d0aa6c802f2ee802d00fc1d27039bf500dc0062a3892227c89f62738926337a5962b78a8a0fe800a9e08d0a2ee87ba00d8c5e07481d500dcbba0fe8b022ea9bf600d9c0e35e9112295805e15ba6267719d85001c0060028d09001e242050a0a2001803e226808e03c809a13281ea032409b2ee8c6a3c68bf624a408f001803e2258ab62ac81428288bba89083fa9e0a5ea46a8c6a132824a732802f00b87b900fe23e24840078288bba89083fa002814200e8cde3c6891682c803e079823a0038be2001845100fc03a2c78a4682c81423398cde2ee8b0224583fa0f4839a21d403b0028d0100dc4c20a740230fe8196170810d002c03a0088cf200d85820eaa7821e5a1fa002808ea898a4611c861298d803e0aea199023c02233c803600ea78216083aa002a1fa020c0c61c2400b020803a0088cf200d85820eaa7821e5875aaa3814287e8bae16a800a8a2891e2ce8a8e2ac8ab62c781862808a4601c80c20239c722bc408f16a81c60129586088808d002c03a0088cf200d85820eaa7821e585aa020875aaa3846a071a1fa2eb8b0227389f62768b1e6fd8a922a58ac206a822e2ea807200280b62889586a89960e023c5a63f59ef63e88c09020c03a0088cf200d85820eaa7821e5a1fa8908a8e2a48a96247822e27d808e02084dd023cda62908c323178b020268102444897500ec71e02a803a00f802233c8a8e247882a9658a96050aa8e87ea7361608bae09681f62ce995e030816602380a1020c02233c891e27ca5962eb8c8a1fb808102ac0220508cf2160803609e82d200e8a8e24789f29658a962a48bae02baa2602aa19d02bc03a2a58a9202ba9b202d819102bc0220508cf2160803609e82d200e8a8e24789f29658a962a4a1fa2eb82b202ac1923228082084819d020c00a2cd866d00fc02233c8a8e247882a00daa8e160a1fa08f808200f83228a0403f132803e03840830088cf21608142741803608f8a8e247882aaa3813604f806ea6c80b6069403f31784ca7b7832900ec02233c8036aa385822eb8b1e2738a468a2803a029823e04fa28230e84ca03882120ca403b0088cf22c789ce2478ab62aca28a291a242050aa8e87ea7361608bae08c8192063995e0309ede047803a11c81de023a19e16a81c213381b605a840d00ec0222eb8b1e273a28a030a2422918cf22478ab2aa3858297a80f209382be07084ce039816a69640372cba0b227399c9008c022341803e2a3803600aa516138874d00dc03e2a58a92008808200d8d063398c7e98c814287ea7362f180c211387ba87ea782050802e065a9b297a878616d829a03c870a00e80ca17d83aa719403f008808200d8d0631fa632050a1fa9cda7822c789ce00f8b5202b80c202c879602a85be9a840b302ba0b200d8022050a5ea0ea80f209780c902acd068908baa2c789ce82c80829e08e1202a847200b8ab60d78922077886296d830e10940ab384a782050a5ea0ea839e03c80aa03240af008814298ca1fa9cd8d062c789ce020803e29189c682c803631f846a2c0802a02c995e1c5871a976824a02d80ae1e196f102ce78205081a621889222ac8ab602ac02e834a5ea04140830ff83fa00a403f3398c7e02040373418ce631f8142008a63287ea73600d803e2c789ce08c808325d87ba34d8bc607e403f2a58a9200d8d06339822e07d8976242995e04280d900dc02298c8d0631f8b5200d803e07d819e65780b603085be092837e00a403f2a58a9225aa7822c0803e7cb80660ec8b1a27f8d9a36b8122063406727583a22cb403f2a58a8e89240373418c7e82c8b1e27389d600d803e935892100fcb7e2d48142245839a21740372c78a46273a24282c896a2df8b52050802298ca1fa9cd846a14a8d06339a7822c0847202e804a1f3803e2ad835e24881de08e8066069817e7bc808216f82da0df80360c640672d48c7e030802a138872500fe5da064995e092402f061819216f879500ae54613581b5008c02200a802e0fe854e48281ce03d8966090814666c402b01981422c581ce0908b2e06f89ce66c402305080aa00a8b3e2c5a1fa6c6a43a11a802200f813e02bc1a601c8d0633982d287e80f2050824e12d804a561859a625403f291905a2c783222a380e20caa596084402300a8b16050a1fa90e9b1a02aa7822c083fa01b9e023418ce625d896a02b8a46a6c905a2c7831e0c8803e0299f2e04d83267038d9a36b812236f870a2ea879605580220ad403f2a58a8e01b83fa05d892220a869a00f40af01ba1fa03c814202c8132)) (q (ReplayFast.packedGroup 6 0x814013005800200698b60078142625800632b80f224e81822218cb22ea815e0048ade62c802211aa2de0f1947a00b88c232980323f0802900cc27603ca07690ba40206d402f005800200698b60078142625800632b893a0578fae3ef802b99e976d008c016000801a62d8142625800632b893a060841200887420984013005800200698b60078142625800632b80f224e818232c8baa0578b26828947a11a8a2a03591be62c80128508f9e3ef8355004ca2e035893a2218c1637580123f08fb687c8a5a230401f0038016000801e02140270058c0a000947a0d1a1fa62ca6a63738549007c01e03c81da2ea8016000871e7e88142a89a50a870989651e828230298b29a99ed2062875a3618981007c016000808600b8016000976e28f80160009fa260e801e302a8123b78fc63b58fb20768baa0d1843606d81ca08381428b78c6232c98960f4818204a82a9007c016000801e05c9839007e9b2005800251e82ca19881da2ea82820a28a3e083871e8789896060801e62c895e8b582a64348ea629a87c2207880e10780d2a57a70659c401f8708289005d586163801600695b60768006050a2de2ea8cae568846a7c0831256c401754e801600695b60f383c603c8c0a07280060508cae08095a224e9b91006cb1200340170038026006871e005828a36180d1005c01e005401b54e93d6007956e0b29586009801a3b6800605b8caea1a8c09006c01e55b93d654e958600981da2ea8f520c285960a38017302801a0768015009c162561401f0039586058817230295860e083da0f4820e07b9fa2057401b0e083d20f6820e4f582c6561800605081ee32b95a20578932076846a006a1fa28f81269ba8c628808822341a6c28818029006d5862ea93d61ba99c655b8d922c080060508cae87e82f228f8eea57140174f595862ea86ea76d401381d88568b08301003c34e00480262ea8f96003834e005963603c8a1a004841a0079fa2010983aa30801aa2f8052308805a13ea401009c0120b0400f004801e10680320038f960008baa2868c0a60e8346843a8be7bd900a009846a252aaca01481ae32b40337e8801d004c01e1c7a8a23388d9e0048cda0be87e6078401f0d39a1a007846a00f8a71007c03e686803220c801e252895624f8b6a03c809e629888a9ffa59600e804e1958036068819a27287f62e085b206a887900ec5ba0bd4037013865623a906a32f8039007ca1601180fe0128056018842a00d803e3fc9a1a00c8e92195a8be007815e401a16a15683d63588c321ee821a629404b0128062015c0163a4404b01180fe240804a17ca3de4088e964029ef66868a5220c8ff200c80563a4a812007900685a82de34c8c328bc811609b83662da83320cd82f609080ce2298ca2a5b9b1d015cff203c81ca8fa404b686a1fe8cd8d3227ea2f209ba3462d58e9200583dd011ca163fc9a1a01185f23a4809e005a1d658d900ea2f8c2e007a08a87f8a3634c922624040470279a1a011801e037804a87a9012015870aa64890281d8e9200583060b19635015e07603786d60c082723a4404b2b38e91011cff20ab815d00fd24239492cd00ec7ee266806900dc27e0b0402f0018cad003c00e0a240272ea8a1a2c4800e00b8cea60e8cae00685a206d9896880a40200984f900bcbaaa35a7b606d983a006d6360b88419003c78e00b8002942801a15c800d00be50a0b5401b00685cd003c00e3e5401b395aa5e2ea400f00485ca94c400b2958089001c00a001800e00b80f201d801900bc02e11a820e0038006002814200e90ca02da9b200d403b28f881aa57843100dc20e0038006002814287e8036a58a49e006403700b846a28f881a083800e001800a0508c62046886a90e8bca024829500bc832083800e001800a050802e00d803a05290caa6c80b500ec1120a54037001800a025402f20c820ea948019003c03611aa1fa0038072001800a050803a2808a42291804a006817a00b80f297a8c0a561989651e97ae0d1a3e500ec00e00e800a001801a337815a00f891a27d803611a8ce687e807210081422c78a922a58ac201180f209380b679682468a1870e0c587ee00b40470028d0a003803a001801a2d38cde05e882a27d8ce601c840297a8802a89804605385b21d6826a09b8c0a561856651e40471c2a19e09a8046095403f001800a006803e2c78b2e2a3a32100fc00a001801a003803a33980b63378b1e2cb8d0a2a389220ea819e011805500de1fa001800a050881a28fa712980807e006402f0128023561989646f9479003c00600280bd001c05e03c803600b80220018a8e9658ade2a48a8a0fe800a2c080ca0038d0a3408f82059824e02d8cde2f89c4a07c806629d80a200f86462748625017c03600880062b7800a9e0a5eaa89805e003824a0598b827038081017ea26001a5ea00b80222b7800a9e0800e3428d0214b8bba08a8cde29081d202040370018a8e017892220a8035017c0a600dc06e00b800aa12813aa898135) (ReplayFast.packedGroup 3 0x800a03c400300580025db800e0078142625800632b8286057400b00580020038142625800632b800aa89a1fa51e98b209d80ea3628469002c012005800200698b6007800632ba1fa62c815e2eaaa2651e82760088c0a050989603a846a8288a962a4a1521c28026062817a5db800a137878203384f27b4a236092820a0a08c3e06d402387e98b20509896942976e3968469004c0f20048016000801a62d801e0509896060800632b8baa0578c0a0d18b5a2fa87d614c8ebe3eb826e03398b20dbaa422578a0e51e87c25eb8a46147886e60e880e))))) (ReplayFast.packedGroup 0 0x0))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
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
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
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
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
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
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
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
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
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
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2969:=zl 57 0 [56,59,61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  intro h16 h24 h62 h64 h78 h87 h88 h92 h93 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31321 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 44 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,19,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1780,(zp true [25,41,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.2.1,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z177,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z177,Z177⟩,⟨Z1095,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z2018,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2018,Z2018⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(zp false [17,24,29] [] 0 0 (by decide)),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1321,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1321,Z1321⟩,⟨Z2242,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2242,Z2242⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1497 93),(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 53 0 (by decide)),Z35,Z35⟩,⟨Z931,(zp true [11,25,59] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1849,(zp true [26,37,59] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2663,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2663,Z2663⟩⟩,⟨⟨Z193,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z193,Z193⟩,⟨Z1131,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨Z2056,(zp false [3,9] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨(R Z2968 u62 62),(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z390,(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u96 96) u126 126),Z390,Z390⟩,⟨Z1352,(zp true [14,37,47] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R Z3262 u128 128),(R (zp false [29,39,51] [] 0 0 (by decide)) u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z618,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z618,Z618⟩,⟨Z1531,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1531,Z1531⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u104 104),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 62 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z986,(zp true [11,35,47] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1890,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1890,Z1890⟩,⟨bk113.2.2.1.1.2.2,(R (R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u24 24) u88 88),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z262,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z262,Z262⟩,⟨Z1168,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1168,Z1168⟩,⟨Z2178,(zp false [9,33] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R Z2997 u126 126),(R (R (zp false [20,27,39] [] 0 0 (by decide)) u92 92) u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z480,(zp true [38,47] [16] 1 0 (by decide)),Z480,Z480⟩,⟨Z1385,(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1385,Z1385⟩,⟨(R u45 Z2312 45),(zp false [3,29,33] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 5 4 (by decide))⟩,⟨⟨Z724,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z724,Z724⟩,⟨Z1592,(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1592,Z1592⟩,⟨(R u113 Z2521 113),(R (R (R (zp false [6,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1019,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1019,Z1019⟩,⟨Z1967,(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1967,Z1967⟩,⟨(R u120 Z2773 120),(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z299 u78 78),(zp true [21,62] [16] 1 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1299 93),(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2225 43),(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3052,(R (R (R (zp false [23,27,54] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z512,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z512,Z512⟩,⟨Z1422,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1422,Z1422⟩,⟨Z2329,(R (R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2329,Z2329⟩,(zb 13 1 (by decide))⟩,⟨⟨Z808,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1731,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 47 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z905,(zp true [11,19,62] [] 0 0 (by decide)),Z905,Z905⟩,⟨bk43.1.1.2.1.2.2,(zp true [25,47,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2626,(R (zp false [9,30,39] [] 0 0 (by decide)) u104 104),Z2626,Z2626⟩⟩,⟨⟨Z181,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),Z181,Z181⟩,⟨Z1103,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1103,Z1103⟩,⟨Z2035,(zp true [41,47,59] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z354,(zp true [26,41] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1325,(zp true [14,26,47] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [24,29,57] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1504 93),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨Z2435,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2435,Z2435⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 57 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z936,(zp true [11,26,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1858,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1858,Z1858⟩,⟨(R u120 Z2667 120),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,25] [16] 1 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1141,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨Z2064,(R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u88 88),Z2064,Z2064⟩,⟨(R Z2972 u62 62),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(zp true [35,37] [32] 0 1 (by decide)),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1356 u92 92),(zp true [14,38,59] [] 0 0 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.2.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u64 Z3274 64),(zp false [30,33,51] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1550 93),(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk113.1.1.1.2.2.2,(R (R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z88,Z88⟩,⟨Z992,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨bk109.1.1.2.1.2,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z270,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),Z270,Z270⟩,⟨(R Z1173 u24 24),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2200,(R (R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u24 24) u88 88),Z2200,Z2200⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z489,(zp true [41,62] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R Z1409 u92 92),(zp true [19,25,37] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 7 4 (by decide))⟩,⟨⟨(R Z749 u16 16),(zp true [7,35,41] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1617,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z1617,Z1617⟩,⟨bk49.1.2.1.2.1,(R (R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [11,37] [16] 1 0 (by decide)),Z158,Z158⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1986,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1986,Z1986⟩,⟨Z2801,(zp false [17,20,30] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨Z310,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),Z310,Z310⟩,⟨Z1309,(zp true [14,19,47] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3067,(R (R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [61,62] [32] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1426,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1426,Z1426⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1755,(R (zp true [25,31,62] [] 0 0 (by decide)) u96 96),Z1755,Z1755⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 39 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 47 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z920,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z920,Z920⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2651 u56 56),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z185,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Z185,Z185⟩,⟨Z1113,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87) u96 96),Z1113,Z1113⟩,⟨(R Z2044 u104 104),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(zp true [26,62] [32] 0 1 (by decide)),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1333,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1333,Z1333⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 Z3218 64),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z602,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z602,Z602⟩,⟨(R u93 Z1513 93),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R Z2483 u104 104),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R Z2483 u104 104),(R Z2483 u104 104)⟩,(zb 22 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z960,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z960,Z960⟩,⟨Z1873,(zp true [26,47,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u120 Z2673 120),(R (R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1145 u88 88),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2986,(R (R (R (zp false [20,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2986,Z2986⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1360,(zp true [14,47,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [7,26,35] [] 0 0 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1578,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),Z1578,Z1578⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [7,37] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z999,(zp true [11,47,62] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1943,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1943,Z1943⟩,⟨Z2731,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z286,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),Z286,Z286⟩,⟨Z1278,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1278,Z1278⟩,⟨Z2204,(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),Z2204,Z2204⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z501,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z501,Z501⟩,⟨Z1414,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1414,Z1414⟩,⟨bk109.2.1.1.1.2,(zp false [5,6,29] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 9 4 (by decide))⟩,⟨⟨Z755,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z755,Z755⟩,⟨(R u64 Z1632 64),(zp true [25,26,37] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,30,39] [] 0 0 (by decide)) u104 104),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨Z163,(zp true [11,41] [32] 0 1 (by decide)),Z163,Z163⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1990 u104 104),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2818 120),(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z331,(R (R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u87 87) u126 126),Z331,Z331⟩,⟨Z1313,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1313,Z1313⟩,⟨bk107.1.2.2.1.1,(R (R (R (zp false [23,39] [46] 0 1 (by decide)) u24 24) u88 88) u104 104),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3092,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1430,(zp true [19,35,41] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk109.2.1.2.2.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨(R Z828 u96 96),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1770,(zp true [25,37,41] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.2.1.1.2.2.2,(R (R (R (zp false [9,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 51 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z924,(zp true [11,25,35] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1837,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1837,Z1837⟩,⟨(R u120 Z2659 120),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z189,(R (R (R (zp true [13,61] [16] 0 0 (by decide)) u62 62) u78 78) u126 126),Z189,Z189⟩,⟨Z1127,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1127,Z1127⟩,⟨Z2050,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2050,Z2050⟩,⟨Z2946,(R (R (R (zp false [18,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1342,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1342,Z1342⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3255,(zp false [29,30,57] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R Z614 u92 92),(zp true [7,19,41] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1517 93),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,30,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z982,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z982,Z982⟩,⟨(R Z1886 u104 104),(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨bk49.2.1.2.2.2.2,(R (R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u24 24) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1161,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z1161,Z1161⟩,⟨Z2155,(zp false [6,29] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨(R Z2993 u126 126),(R (R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z471,(zp true [37,41] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1381,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1381,Z1381⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1582,(R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1582,Z1582⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [6,18,23] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1009,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨Z1959,(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1959,Z1959⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z295 u78 78),(zp true [21,41] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (R (R (zp false [23,27,33] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z508 u78 78),(zp true [47,62] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1418,(zp true [19,26,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk109.1.2.1.2.1,(zp false [5,9,33] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 11 3 (by decide))⟩,⟨⟨Z773,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z773,Z773⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z173,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z173,Z173⟩,⟨(R u93 Z1076 93),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1994,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1994,Z1994⟩,⟨(R u120 Z2867 120),(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z344,(zp true [25,59] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1317,(zp true [14,25,26] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3102 u92 92),(R (R (zp false [23,30,54] [] 0 0 (by decide)) u24 24) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1493 93),(zp true [19,37,62] [] 0 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1775,(zp true [25,38,41] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 42 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,19,47] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1781,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [9,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z178,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),Z178,Z178⟩,⟨Z1100,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨Z2020,(zp true [38,47,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (zp false [17,24,39] [] 0 0 (by decide)) u104 104),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z351 u87 87),(zp true [26,35] [32] 0 1 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1322,(zp true [14,26,35] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk43.2.1.2.1.2.2,(zp false [24,29] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1498 93),(zp true [19,41,62] [] 0 0 (by decide)),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 53 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z932,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z932,Z932⟩,⟨Z1850,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1850,Z1850⟩,⟨Z2664,(R (R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [14,19] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1138,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Z1138,Z1138⟩,⟨Z2058,(R (R (zp false [3,23] [40] 1 0 (by decide)) u24 24) u88 88),Z2058,Z2058⟩,⟨(R Z2969 u62 62),(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u96 96) u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1353,(zp true [14,37,59] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3263,(R (zp false [29,39,53] [] 0 0 (by decide)) u104 104),Z3263,Z3263⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1533,(R (zp true [22,25,47] [] 0 0 (by decide)) u87 87),Z1533,Z1533⟩,⟨(R u49 Z2505 49),(R (R (zp false [6,9,23] [] 0 0 (by decide)) u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 62 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z988 u87 87),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨bk45.1.1.2.2.1,(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(R (R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u24 24) u88 88),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z263,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z263,Z263⟩,⟨(R Z1170 u24 24),(R (R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u96 96) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2193,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2193,Z2193⟩,⟨(R Z2998 u126 126),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z483,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z483,Z483⟩,⟨Z1397,(zp true [19,25,26] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u104 104),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 7 0 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1610 93),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1025,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1975,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1975,Z1975⟩,⟨(R u120 Z2776 120),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z300,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z300,Z300⟩,⟨Z1304,(zp true [14,19,25] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk107.1.2.2.2.2.1,(R (R (R (zp false [23,27] [40] 1 0 (by decide)) u24 24) u88 88) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u64 Z3053 64),(R (R (R (zp false [23,27,57] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [59,62] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1423,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1423,Z1423⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨Z810,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z810,Z810⟩,⟨Z1742,(R (zp true [25,31,47] [] 0 0 (by decide)) u96 96),Z1742,Z1742⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 47 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z906,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z906,Z906⟩,⟨Z1807,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1807,Z1807⟩,⟨Z2628,(zp false [9,30,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z182,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),Z182,Z182⟩,⟨Z1104,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z2038,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2038,Z2038⟩,⟨bk49.2.2.2.2.2.2,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨Z357,(zp true [26,47] [16] 1 0 (by decide)),Z357,Z357⟩,⟨Z1326,(zp true [14,26,59] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z592,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z592,Z592⟩,⟨(R u93 Z1506 93),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R Z2457 u16 16),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 57 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z941,(zp true [11,26,47] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1859,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1859,Z1859⟩,⟨Z2669,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1142 u88 88),(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2067,(R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u88 88),Z2067,Z2067⟩,⟨Z2975,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1357 u92 92),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2294,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2294,Z2294⟩,⟨(R u64 Z3283 64),(R (zp false [30,39,51] [] 0 0 (by decide)) u104 104),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,25,59] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 26 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,26] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z993,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z993,Z993⟩,⟨bk109.1.1.2.2.2.2,(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z276,(zp true [19,35] [32] 0 1 (by decide)),Z276,Z276⟩,⟨Z1254,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1254,Z1254⟩,⟨Z2201,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z2201,Z2201⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [23,24,30] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z495,(zp true [47,59] [16] 1 0 (by decide)),Z495,Z495⟩,⟨(R Z1410 u92 92),(zp true [19,25,38] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.1.2,(zp false [3,30,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 7 5 (by decide))⟩,⟨⟨Z750,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z750,Z750⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [6,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [11,37] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R Z1038 u88 88),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1987,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1987,Z1987⟩,⟨Z2807,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨Z320,(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),Z320,Z320⟩,⟨Z1310,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1310,Z1310⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3070 64),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1427,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1427,Z1427⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1756,(zp true [25,35,41] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2574,(zp false [9,17,57] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 48 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z921,(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z921,Z921⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2652,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2652,Z2652⟩⟩,⟨⟨Z186,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z186,Z186⟩,⟨Z1114,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1114,Z1114⟩,⟨(R Z2046 u104 104),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1338,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1338,Z1338⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 Z3220 64),(R (R (zp false [27,33,39] [] 0 0 (by decide)) u92 92) u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z609,(zp true [7,19,25] [] 0 0 (by decide)),Z609,Z609⟩,⟨(R u93 Z1514 93),(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R Z2484 u128 128),(zp false [5,29,33] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 59 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z970,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z970,Z970⟩,⟨Z1879,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1879,Z1879⟩,⟨Z2674,(R (R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u24 24) u88 88) u92 92),Z2674,Z2674⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,35] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1147 u88 88),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2987,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1362,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1362,Z1362⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨Z688,(zp true [7,26,37] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1579,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96),Z1579,Z1579⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1003,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1003,Z1003⟩,⟨Z1950,(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1950,Z1950⟩,⟨Z2734,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z289,(zp true [19,62] [32] 0 1 (by decide)),Z289,Z289⟩,⟨(R Z1279 u29 29),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2205,(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),Z2205,Z2205⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z505,(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),Z505,Z505⟩,⟨Z1415,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1415,Z1415⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 11 0 (by decide))⟩,⟨⟨Z756,(zp true [7,47,59] [] 0 0 (by decide)),Z756,Z756⟩,⟨(R u64 Z1638 64),(zp true [25,26,38] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [6,39,54] [] 0 0 (by decide)) u104 104),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z164,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z164,Z164⟩,⟨Z1042,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨(R Z1991 u104 104),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 Z2819 120),(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z333,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),Z333,Z333⟩,⟨Z1314,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1314,Z1314⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [23,51] [40] 1 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3099 u128 128),(R (R (R (zp false [23,30,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1431,(zp true [19,35,47] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,18,39] [] 0 0 (by decide)) u104 104),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R (R Z829 u78 78) u96 96),(zp true [11,14,35] [] 0 0 (by decide)),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1771,(zp true [25,37,47] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 41 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 51 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z926,(zp true [11,25,37] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1838,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1838,Z1838⟩,⟨(R u120 Z2660 120),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z190,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z190,Z190⟩,⟨Z1128,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1128,Z1128⟩,⟨Z2051,(zp false [29] [40,46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2949,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2949,Z2949⟩⟩,⟨⟨Z380,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Z380,Z380⟩,⟨Z1343,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1343,Z1343⟩,⟨bk107.2.1.2.2.1.1,(R (R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3258 u128 128),(R (zp false [29,33,39] [] 0 0 (by decide)) u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1518 93),(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,30,39] [] 0 0 (by decide)) u104 104),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 7 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z983 u87 87),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1887,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1887,Z1887⟩,⟨bk49.2.2.1.2.2.1,(R (R (R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u24 24) u88 88) u104 104),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z244,(zp true [14,38] [16] 1 0 (by decide)),Z244,Z244⟩,⟨Z1164,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1164,Z1164⟩,⟨Z2175,(zp false [6,54] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R Z2994 u126 126),(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z472,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z472,Z472⟩,⟨Z1382,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1382,Z1382⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1589,(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1589,Z1589⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [11,21] [16] 1 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1010 u24 24),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1962,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1962,Z1962⟩,⟨(R u120 Z2763 120),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z296,(zp true [21,47] [16] 1 0 (by decide)),Z296,Z296⟩,⟨(R u93 Z1287 93),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u24 24) u88 88) u92 92) u104 104),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z509,(R (R (zp true [59,61] [16] 0 0 (by decide)) u62 62) u126 126),Z509,Z509⟩,⟨Z1419,(zp true [19,26,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 11 4 (by decide))⟩,⟨⟨Z774,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z774,Z774⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨Z174,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z174,Z174⟩,⟨(R u93 Z1077 93),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1995 u104 104),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z347 u87 87),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1318,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Z1318,Z1318⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z559,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z559,Z559⟩,⟨(R u93 Z1494 93),(zp true [19,38,47] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,19,25] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1777,(zp true [25,38,47] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,24,39] [] 0 0 (by decide)) u104 104),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 47 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z883,(zp true [11,19,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1782,(zp true [25,47,59] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z179,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z179,Z179⟩,⟨Z1101,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨Z2021,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2021,Z2021⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(zp false [17,24,57] [] 0 0 (by decide)),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z352 u87 87),(zp true [26,37] [32] 0 1 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1323,(zp true [14,26,37] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk43.2.1.2.1.2.1,(zp false [29,33] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [24,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1499 93),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z933,(zp true [11,25,62] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1853,(zp true [26,38,47] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2665 120),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [14,19] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1139,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨Z2060,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z2060,Z2060⟩,⟨Z2970,(R (R (zp false [18,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2970,Z2970⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1354 u92 92),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u64 Z3270 64),(zp false [29,51,57] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1536,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1536,Z1536⟩,⟨bk113.1.1.1.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 62 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z989,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z989,Z989⟩,⟨bk109.1.1.2.1.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z267,(zp true [14,62] [32] 0 1 (by decide)),Z267,Z267⟩,⟨(R Z1171 u24 24),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2195,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z2195,Z2195⟩,⟨Z2999,(zp false [20,30,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z484,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z484,Z484⟩,⟨Z1400,(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),Z1400,Z1400⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 7 1 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1611 93),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [6,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [11,35] [16] 1 0 (by decide)),Z139,Z139⟩,⟨Z1031,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1976,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1976,Z1976⟩,⟨(R Z2785 u126 126),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z308,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),Z308,Z308⟩,⟨Z1307,(zp true [14,19,26] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.2.2.2.2,(R (R (R (zp false [23,27] [46] 0 1 (by decide)) u24 24) u88 88) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 Z3063 64),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [61,62] [16] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1424,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1424,Z1424⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 13 3 (by decide))⟩,⟨⟨Z812,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨Z1749,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1749,Z1749⟩,⟨bk113.2.1.1.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 38 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 47 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z907,(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),Z907,Z907⟩,⟨bk107.1.1.2.1.2.2,(zp true [25,59,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2649 u56 56),(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z183,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z183,Z183⟩,⟨Z1105,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z1105,Z1105⟩,⟨Z2041,(zp true [41,47,62] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z360,(zp true [26,47] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1327,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1327,Z1327⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,5,33] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3211,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z593,(zp true [7,14,59] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R u93 Z1507 93),(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2474,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),Z2474,Z2474⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 57 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z954,(zp true [11,26,59] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1862,(zp true [26,47,59] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 Z2671 120),(R (R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1143 u88 88),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2075 u56 56),(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2976,(R (R (zp false [18,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z406,(zp true [35,41] [16] 1 0 (by decide)),Z406,Z406⟩,⟨Z1358,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1358,Z1358⟩,⟨bk45.1.2.2.2.2.1,(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1572,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1572,Z1572⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z997,(zp true [11,41,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z277,(zp true [19,41] [16] 1 0 (by decide)),Z277,Z277⟩,⟨(R Z1275 u29 29),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2202,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z2202,Z2202⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [23,24,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z499,(zp true [47,59] [32] 0 1 (by decide)),Z499,Z499⟩,⟨(R Z1411 u92 92),(zp true [19,25,47] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z752,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z752,Z752⟩,⟨Z1626,(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1626,Z1626⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [6,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 34 5 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [11,38] [16] 1 0 (by decide)),Z160,Z160⟩,⟨(R Z1039 u92 92),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1988,(zp true [35,59,62] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨(R u120 Z2815 120),(R (R (R (zp false [17,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z328,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),Z328,Z328⟩,⟨Z1311,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1311,Z1311⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3076,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),Z3076,Z3076⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1428,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1428,Z1428⟩,⟨bk45.2.1.2.1.1,(zp false [5,17,30] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u96 96),(zp true [11,14,25] [] 0 0 (by decide)),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1768,(zp true [25,35,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2575,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2575,Z2575⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 48 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z922,(zp true [11,25,26] [] 0 0 (by decide)),Z922,Z922⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2653 u56 56),(R (R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z187,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z187,Z187⟩,⟨Z1115,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z1115,Z1115⟩,⟨(R Z2047 u104 104),(zp true [47,59,62] [] 0 0 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1340,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1340,Z1340⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [3,9,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3237,(R (R (zp false [27,39,51] [] 0 0 (by decide)) u92 92) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z612 u92 92),(zp true [7,19,26] [] 0 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u93 Z1515 93),(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (zp false [5,29,39] [] 0 0 (by decide)) u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(zb 22 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 8 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z971,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z971,Z971⟩,⟨(R Z1884 u104 104),(zp true [26,59,62] [] 0 0 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2678,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1159,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2988,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z455,(zp true [35,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1365,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1365,Z1365⟩,⟨bk45.2.1.1.1.2.1,(R (R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,(zb 0 5 (by decide))⟩,⟨⟨(R Z692 u16 16),(zp true [7,26,47] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1580,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96),Z1580,Z1580⟩,⟨bk113.1.1.2.1.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1004,(zp true [11,59,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1955,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1955,Z1955⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z292,(zp true [21,25] [16] 1 0 (by decide)),Z292,Z292⟩,⟨(R u93 Z1281 93),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2206,(zp false [17,29] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.2.1.1,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1416,(zp true [19,26,35] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 11 1 (by decide))⟩,⟨⟨Z758,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z758,Z758⟩,⟨(R (R Z1646 u16 16) u24 24),(zp true [25,26,47] [] 0 0 (by decide)),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z165,Z165⟩,⟨Z1065,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨(R Z1992 u104 104),(zp true [37,47,59] [] 0 0 (by decide)),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 Z2821 120),(R (R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z335,(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),Z335,Z335⟩,⟨Z1315,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1315,Z1315⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (zp false [23,30,51] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1432,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1432,Z1432⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,14,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1772,(zp true [25,37,59] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [9,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 41 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 51 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z927,(zp true [11,25,38] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1841,(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1841,Z1841⟩,⟨(R u120 Z2661 120),(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z191,(R (R (R (zp true [13,61] [32] 0 0 (by decide)) u62 62) u78 78) u126 126),Z191,Z191⟩,⟨Z1129,(R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u87 87) u126 126),Z1129,Z1129⟩,⟨Z2053,(zp false [3,5] [40] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2956,(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2956,Z2956⟩⟩,⟨⟨Z381,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z381,Z381⟩,⟨Z1350,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1350,Z1350⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3260 u128 128),(zp false [29,33,51] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,19,62] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1519,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1519,Z1519⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 62 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z984 u87 87),(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1888 u104 104),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨bk49.2.2.1.2.1,(R (R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u24 24) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z247,(zp true [14,41] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1166,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1166,Z1166⟩,⟨Z2176,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),Z2176,Z2176⟩,⟨(R Z2995 u126 126),(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z475,(zp true [37,62] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1383,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1383,Z1383⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨Z696,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z696,Z696⟩,⟨Z1590,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1590,Z1590⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,18,39] [] 0 0 (by decide)) u104 104),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,26] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1014 u24 24),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1964,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1964,Z1964⟩,⟨(R u120 Z2764 120),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1292 93),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (R (R (zp false [23,27,51] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1420,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1420,Z1420⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 11 5 (by decide))⟩,⟨⟨Z775,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z775,Z775⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z175,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z175,Z175⟩,⟨(R u93 Z1088 93),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1996,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1996,Z1996⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z348,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z348,Z348⟩,⟨Z1319,(zp true [14,25,59] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (zp false [23,33,57] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z565,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z565,Z565⟩,⟨(R u93 Z1495 93),(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,19,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1778,(zp true [25,38,59] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 47 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z904,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z904,Z904⟩,⟨Z1784,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z180,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z180,Z180⟩,⟨Z1102,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z2022,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2022,Z2022⟩,⟨Z2893,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z353,(zp true [26,41] [16] 1 0 (by decide)),Z353,Z353⟩,⟨Z1324,(zp true [14,26,41] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1503 93),(zp true [19,47,62] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 19 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 9 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z934,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z934,Z934⟩,⟨Z1856,(zp true [26,38,59] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u120 Z2666 120),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1140,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨Z2062,(zp false [5,6] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨(R Z2971 u62 62),(R (R (zp false [18,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1355 u92 92),(zp true [14,38,47] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u64 Z3271 64),(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [7,25,26] [] 0 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R (R Z1541 u29 29) u62 62),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [7,11] [32] 0 1 (by decide)),Z87,Z87⟩,⟨Z991,(zp true [11,38,41] [] 0 0 (by decide)),Z991,Z991⟩,⟨bk109.1.1.2.2.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [15,24,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z268,(zp true [19,25] [16] 1 0 (by decide)),Z268,Z268⟩,⟨(R Z1172 u24 24),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2197,(R (R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u24 24) u88 88),Z2197,Z2197⟩,⟨bk43.2.2.2.2.1.2,(R (R (R (zp false [23,24,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z488,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z488,Z488⟩,⟨Z1403,(zp true [19,25,35] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk109.1.2.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 7 3 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1614 93),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [6,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [11,35] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1979,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1979,Z1979⟩,⟨Z2787,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z309,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z309,Z309⟩,⟨Z1308,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1308,Z1308⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3065 64),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1425,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1425,Z1425⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 13 5 (by decide))⟩,⟨⟨Z821,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z821,Z821⟩,⟨Z1754,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1754,Z1754⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 10 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z908,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z908,Z908⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2650 u56 56),(R (zp false [9,39,57] [] 0 0 (by decide)) u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z184,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z184,Z184⟩,⟨Z1112,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1112,Z1112⟩,⟨(R Z2043 u104 104),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z366,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨Z1330,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1330,Z1330⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 Z3213 64),(R (R (zp false [27,30,39] [] 0 0 (by decide)) u92 92) u104 104),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z596,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z596,Z596⟩,⟨(R u93 Z1509 93),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R (zp false [5,27,39] [] 0 0 (by decide)) u92 92) u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 57 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z959,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z959,Z959⟩,⟨Z1863,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1863,Z1863⟩,⟨(R u120 Z2672 120),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1144 u88 88),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,51] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2982,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2982,Z2982⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,41] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1359 u92 92),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1577,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z1577,Z1577⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,35] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z998,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z998,Z998⟩,⟨Z1939,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1939,Z1939⟩,⟨bk113.2.1.2.2.2.1,(R (R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92) u104 104),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z285,(zp true [19,47] [16] 1 0 (by decide)),Z285,Z285⟩,⟨(R Z1276 u29 29),(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2203,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z2203,Z2203⟩,⟨bk107.2.2.2.2.1.2,(R (R (R (zp false [23,24,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z500,(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨Z1412,(zp true [19,25,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z753,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z753,Z753⟩,⟨(R u64 Z1629 64),(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [6,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [11,41] [16] 1 0 (by decide)),Z161,Z161⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1989,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1989,Z1989⟩,⟨(R u120 Z2816 120),(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z330,(R (R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u87 87) u126 126),Z330,Z330⟩,⟨Z1312,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1312,Z1312⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [23,33] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3080,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,11,41] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1429,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1429,Z1429⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R (R Z827 u78 78) u96 96),(zp true [11,14,26] [] 0 0 (by decide)),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1769,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1769,Z1769⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 41 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 48 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z923,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z923,Z923⟩,⟨Z1833,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1833,Z1833⟩,⟨(R Z2654 u56 56),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z188,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z188,Z188⟩,⟨Z1126,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1126,Z1126⟩,⟨Z2048,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2048,Z2048⟩,⟨Z2942,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1341,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1341,Z1341⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,9,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3252,(R (R (zp false [27,39,54] [] 0 0 (by decide)) u92 92) u104 104),Z3252,Z3252⟩⟩,⟨⟨Z613,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z613,Z613⟩,⟨(R u93 Z1516 93),(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2486 u104 104) u128 128),(zp false [5,29,53] [] 0 0 (by decide)),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z972,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z972,Z972⟩,⟨(R Z1885 u104 104),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨bk49.2.2.1.1.2.2,(R (R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u24 24) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,37] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1160,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1160,Z1160⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2992,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z459,(zp true [37,38] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1368,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1368,Z1368⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.conC 10 (by decide))⟩,⟨⟨(R Z693 u16 16),(zp true [7,26,59] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1581,(R (R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u87 87) u96 96) u126 126),Z1581,Z1581⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1005,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1005,Z1005⟩,⟨Z1956,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1956,Z1956⟩,⟨(R Z2757 u56 56),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [21,41] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1284,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [18,23] [40] 1 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.2,(R (R (R (zp false [23,27,30] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z507 u78 78),(zp true [47,62] [16] 1 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1417,(zp true [19,26,37] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,9,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨Z772,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z772,Z772⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [25,26,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.1,(R (R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [11,62] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R Z1067 u29 29),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1993 u104 104),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R Z2839 u87 87),(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z341,(zp true [25,47] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1316,(R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1316,Z1316⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1433,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1433,Z1433⟩,⟨Z2382,(zp false [5,20,30] [] 0 0 (by decide)),Z2382,Z2382⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,14,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1774,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1774,Z1774⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(zb 51 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,(zp true [11,25,47] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1844,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1844,Z1844⟩,⟨Z2662,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩⟩,⟨⟨Z192,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z192,Z192⟩,⟨Z1130,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z1130,Z1130⟩,⟨Z2054,(zp false [3,5] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2962,(R (R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),Z2962,Z2962⟩⟩,⟨⟨Z384,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z384,Z384⟩,⟨Z1351,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1351,Z1351⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z3261 u128 128),(zp false [29,33,53] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1530,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1530,Z1530⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 6 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z985 u87 87),(zp true [11,35,41] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1889 u104 104),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨bk113.2.2.1.2.1,(R (R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u24 24) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z261,(zp true [14,47] [16] 1 0 (by decide)),Z261,Z261⟩,⟨Z1167,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z1167,Z1167⟩,⟨Z2177,(R (R (zp false [9,23] [46] 0 1 (by decide)) u24 24) u88 88),Z2177,Z2177⟩,⟨Z2996,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2996,Z2996⟩⟩,⟨⟨Z478,(zp true [38,41] [16] 1 0 (by decide)),Z478,Z478⟩,⟨Z1384,(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),Z1384,Z1384⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 3 5 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1591,(R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1591,Z1591⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [6,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1018,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1965,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1965,Z1965⟩,⟨(R u120 Z2772 120),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [23,24] [40] 1 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3047,(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [59,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1421,(zp true [19,26,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨(R u109 Z2328 109),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 13 0 (by decide))⟩,⟨⟨Z776,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z176,Z176⟩,⟨(R Z1091 u87 87),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2017,(zp true [38,47,59] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z349 u87 87),(zp true [25,62] [32] 0 1 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1320,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1320,Z1320⟩,⟨(R u107 Z2241 107),(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk45.2.2.2.2.2.2,(R (R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88) u104 104),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z579,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z579,Z579⟩,⟨(R u93 Z1496 93),(zp true [19,38,62] [] 0 0 (by decide)),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1779,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1779,Z1779⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 44 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
