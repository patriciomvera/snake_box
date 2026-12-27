import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s16132 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8781451897892126474254) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 105015844192414) (lf 7449960495) (lf 16107724912)) (node (node (lf 3691241495) (lf 8781442906086034505770) (lf 3691241495) (lf 3691241495)) (lf 12322785372643846045710) (lf 2056427) (lf 927825091356885016)) (node (lf 57727112241189) (lf 9076798002143725928598) (lf 3473729) (lf 900822184887795756)) (node (lf 12886352040) (lf 1925315) (lf 107214866432016) (lf 136354475212896))) (node (node (node (lf 40133852209157) (lf 101166478721066) (lf 40133852209157) (lf 40133852209157)) (lf 565315) (lf 13577312604388730732592) (lf 954873085252239432)) (node (node (lf 84122774184073) (lf 140753058463804) (lf 84122774184073) (lf 84122774184073)) (lf 62128917192777) (lf 25636552814) (lf 123155503644696)) (node (lf 101716168335497) (lf 15101272265) (lf 3375445) (lf 16107044910)) (node (lf 11437512781245968597014) (lf 16443547845) (lf 1080971123154092056) (lf 1556563))) (node (node (node (lf 25839664226311) (lf 17181327410) (lf 25839664226311) (lf 25839664226311)) (lf 13893181639) (lf 16712114389) (lf 100059182366736)) (node (lf 157232243359758) (lf 1745107) (lf 3326217) (lf 105563719991326)) (node (lf 59926672416811) (lf 1007643) (lf 3178857) (lf 109963377180726)) (node (lf 106115288719529) (lf 108807751488355205487820840) (lf 360483) (lf 1071972721602969648))) (node (node (node (lf 1204243) (lf 17181802604) (lf 1204243) (lf 1204243)) (lf 7969930299079227113608) (lf 2039929) (lf 12885426192)) (node (lf 10773348923201055662114) (lf 974937) (lf 3178789) (lf 100059182383148)) (node (lf 35737416622125) (lf 193520556769360) (lf 3219847) (lf 123158187999296)) (node (lf 67623924949035) (lf 16040960235) (lf 12483584058) (lf 8560036922513145774088)))) (node (node (node (node (lf 1335443) (lf 8781587005880947834894) (lf 1335443) (lf 1335443)) (lf 175926223011888) (lf 132507192058063) (lf 900827140072210486)) (node (node (lf 12282175639) (lf 1062953977073467434) (lf 12282175639) (lf 12282175639)) (lf 131405666967695) (lf 17249034485) (lf 819738698689396760)) (node (lf 31338833174537) (lf 8120901717) (lf 3178821) (lf 1080973869248479276)) (node (lf 131954281685160) (lf 8929278100447367282850) (lf 131954482479120) (lf 9150512902146787754038))) (node (node (node (lf 40134926082057) (lf 127554758180906) (lf 40134926082057) (lf 40134926082057)) (lf 1663171) (lf 141303419347121) (lf 1008919579315667022)) (node (lf 972878684850667656) (lf 14027448521) (lf 17249018049) (lf 8265096191712208519192)) (node (lf 101716705222793) (lf 14564270233) (lf 3490135) (lf 954863182198259758)) (node (lf 9076626847213796245654) (lf 7047274535) (lf 10940039198) (lf 15839518828))) (node (node (node (lf 43433863667727) (lf 13153894460) (lf 43433863667727) (lf 43433863667727)) (lf 13893165191) (lf 2023543) (lf 131948911886352)) (node (lf 999886538786652302) (lf 1744981) (lf 3178773) (lf 123155906297886)) (node (lf 33538393350181) (lf 2056347) (lf 3195245) (lf 131953610063926)) (node (lf 136901614297257) (lf 132506789404873) (lf 123158389325868) (lf 8559928836122088685576))) (node (node (node (lf 7748434236364146507923) (lf 8560036937906308562980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7181295691) (lf 13872496543863466033208) (lf 15033171984)) (node (lf 30239724216359) (lf 974871) (lf 3457327) (lf 12482723884)) (node (lf 62125695688745) (lf 140752589668560) (lf 3408255) (lf 116561655005256)) (node (lf 1126004372998013082) (lf 15772246187) (lf 13423108168) (lf 93468018163726)))) (node (node (node (node (lf 2617319431) (lf 114360215797796) (lf 2617319431) (lf 2617319431)) (lf 141300197744817) (lf 131957436235982) (lf 954870335869190202)) (node (node (lf 12282159239) (lf 1153052357899960362) (lf 12282159239) (lf 12282159239)) (lf 8781650092016033906830) (lf 140754267570412) (lf 1080947480969199640)) (node (lf 31338833158153) (lf 6510288921) (lf 3162439) (lf 1117024657037197356)) (node (lf 837769598262853778) (lf 7047258181) (lf 107212584632344) (lf 1004417075643023374))) (node (node (node (lf 110512261111943) (lf 97868346441776) (lf 110512261111943) (lf 110512261111943)) (lf 14295834821) (lf 16443662515) (lf 1117015865977405536)) (node (lf 1269907) (lf 132505178595529) (lf 141303956250849) (lf 900806791724892190)) (node (lf 8560118005452542083208) (lf 761931) (lf 3408225) (lf 1008919572671741998)) (node (lf 35737953558553) (lf 15638257863) (lf 878307491057238046) (lf 2097375))) (node (node (node (lf 13825597574) (lf 2097212) (lf 13825597574) (lf 13825597574)) (lf 57729259970569) (lf 974951) (lf 102258474074128)) (node (lf 8191210140077751713934) (lf 119311307415701) (lf 3473689) (lf 11274649640)) (node (lf 26941189349415) (lf 1827023) (lf 3252619) (lf 113262180548666)) (node (lf 136902151184537) (lf 136905372803273) (lf 109964249595950) (lf 12751798280))) (node (node (node (lf 1243039678052057092) (lf 1153022670682914852) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 15906463941) (lf 9445854497302812360888) (lf 1080973869248479248)) (node (lf 100616656707719) (lf 1777863) (lf 3326259) (lf 14227767340)) (node (lf 35737416605713) (lf 1925349) (lf 3539327) (lf 116562057658446)) (node (lf 173727132655660) (lf 16175177963) (lf 14228414548) (lf 129751902421006)))) (node (node (node (node (lf 13356032135) (lf 11140562982) (lf 13356032135) (lf 13356032135)) (lf 140750441922744) (lf 62129454063665) (lf 900827140743299136)) (node (node (lf 10330573028832560988180) (lf 129755123646524) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 44535523123217) (lf 17181868268) (lf 105563317338136)) (node (lf 57728185999369) (lf 15101272277) (lf 3359055) (lf 13422362670)) (node (lf 8929061901273685835922) (lf 15638241477) (lf 878304192119652376) (lf 11811840048))) (node (node (node (lf 109962438189190) (lf 127555160834096) (lf 109962438189190) (lf 109962438189190)) (lf 1630279) (lf 66528306045013) (lf 86864371630096)) (node (lf 1261716) (lf 16175079633) (lf 1157561459784024256) (lf 10603577374)) (node (lf 128655344099490) (lf 1007699) (lf 3514795) (lf 1117015860944044078)) (node (lf 35737953443865) (lf 1908841) (lf 1080971123556745246) (lf 1004417077522071594))) (node (node (node (lf 1225005488064806920) (lf 15973466222) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 110514274869385) (lf 16712130743) (lf 131948911902736)) (node (lf 1351843) (lf 972894631594852500) (lf 3440927) (lf 109962437656616)) (node (lf 61026049777679) (lf 1585320401323098192) (lf 3449251) (lf 136351925076026)) (node (lf 1531963) (lf 9150666052579048063176) (lf 131954482479150) (lf 6493992579054663139336))) (node (node (node (lf 116558434312338) (lf 1071961175925571620) (lf 116558434312338) (lf 116558434312338)) (lf 1941701) (lf 9445854496202495295672) (lf 10200907800)) (node (lf 1035927981061849222) (lf 2023647) (lf 3244349) (lf 837769590141796396)) (node (lf 62126769446953) (lf 1990887) (lf 13086605328) (lf 123159530176596)) (node (lf 105015911309471) (lf 1957999) (lf 15033983072) (lf 8781397854696597929998))))) (node (node (node (node (node (lf 1204359) (lf 855785093800067086) (lf 1204359) (lf 1204359)) (lf 1581121) (lf 7449927759) (lf 16644333688)) (node (node (lf 10268893331) (lf 1153018273038991402) (lf 10268893331) (lf 10268893331)) (lf 12322920481182758551566) (lf 2056379) (lf 1080947480969183256)) (node (lf 31339370061863) (lf 1777753) (lf 3506497) (lf 927843783054671916)) (node (lf 131954281685160) (lf 1925283) (lf 107215269134352) (lf 136355548954736))) (node (node (node (lf 22541666230281) (lf 11408998442) (lf 22541666230281) (lf 22541666230281)) (lf 581699) (lf 132507192107241) (lf 1008916280780783688)) (node (node (lf 828746454143238280) (lf 140753326932028) (lf 828746454143238280) (lf 828746454143238280)) (lf 53331750363153) (lf 210014909153390) (lf 131951596797976)) (node (lf 101716705222821) (lf 16711950553) (lf 3391829) (lf 16643981358)) (node (lf 105015777091763) (lf 16443547813) (lf 1116999920173121560) (lf 14161674320))) (node (node (node (lf 25840603766799) (lf 12348522552) (lf 25840603766799) (lf 25840603766799)) (lf 15503794375) (lf 136905641205973) (lf 102258474057744)) (node (lf 157232243326990) (lf 1728707) (lf 3375377) (lf 109961766567966)) (node (lf 33538124898341) (lf 2056403) (lf 3211625) (lf 113261912113206)) (node (lf 106115288719513) (lf 108807456308923179341512744) (lf 1335340) (lf 129756532932668))) (node (node (node (lf 3422724115) (lf 17181818990) (lf 3422724115) (lf 3422724115)) (lf 8560262138234951729288) (lf 66528440295481) (lf 13422362640)) (node (lf 11275640994) (lf 729111) (lf 3227941) (lf 102258474074156)) (node (lf 26941189365777) (lf 1153045214564909264) (lf 3416479) (lf 131954281152576)) (node (lf 855786745484361882) (lf 15906726059) (lf 13087752250) (lf 8560081958509419560968)))) (node (node (node (node (lf 1597587) (lf 93469494558756) (lf 1597587) (lf 1597587)) (lf 175926222979120) (lf 1080995317913796814) (lf 1008913531129298998)) (node (node (lf 10671546515) (lf 1071961176328224810) (lf 10671546515) (lf 10671546515)) (lf 8781650092566125297862) (lf 17249034477) (lf 837753097467314200)) (node (lf 57727112241161) (lf 5973385241) (lf 3195205) (lf 1117002666804314156)) (node (lf 11289920815357025861650) (lf 1876069) (lf 136352529055760) (lf 9150539923744552026166))) (node (node (node (lf 79791760605869319544422404) (lf 129753781469226) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1613893) (lf 141303419117745) (lf 1008922877850550356)) (node (lf 972878684850651272) (lf 15101206735) (lf 17248952545) (lf 10603560990)) (node (lf 128105521225897) (lf 16711884953) (lf 3539287) (lf 1116992771199516718)) (node (lf 9076653869361651826838) (lf 7449927719) (lf 13087522846) (lf 15973736558))) (node (node (node (lf 113810124955783) (lf 13959299132) (lf 113810124955783) (lf 113810124955783)) (lf 1646665) (lf 991351) (lf 136347495268368)) (node (lf 999903581552459926) (lf 102762974726248130400632900) (lf 3375385) (lf 131951999451166)) (node (lf 59926672416805) (lf 1126021966727823514) (lf 3375473) (lf 136351656640566)) (node (lf 136901614297241) (lf 132506789404841) (lf 136352529055788) (lf 93467615510536))) (node (node (node (lf 1220629) (lf 855777398694952996) (lf 1220629) (lf 1220629)) (lf 1695947) (lf 13872496543862660726840) (lf 16107044880)) (node (lf 56628540203047) (lf 12618104419557378146326) (lf 3522863) (lf 12885426220)) (node (lf 35737416622097) (lf 1153045214564909264) (lf 3441023) (lf 123158724870216)) (node (lf 1126002723126591642) (lf 1941613) (lf 13423370312) (lf 96766553096206)))) (node (node (node (node (lf 4765048839) (lf 129753378816036) (lf 4765048839) (lf 4765048839)) (lf 141300197695665) (lf 131407344877774) (lf 1008913531397734458)) (node (node (lf 1253401) (lf 1153052358302613552) (lf 1253401) (lf 1253401)) (lf 1712209) (lf 17181917428) (lf 1116976278525034520)) (node (lf 57728185999397) (lf 8120901705) (lf 3293511) (lf 12214255662)) (node (lf 1089973376620322978) (lf 7315693637) (lf 10939990040) (lf 14161313828))) (node (node (node (lf 110512261243017) (lf 11811651632) (lf 110512261243017) (lf 110512261243017)) (lf 125908377215173) (lf 16846315699) (lf 1117024662070427760)) (node (lf 1532059) (lf 132506252353743) (lf 141303956250817) (lf 927828389891768350)) (node (lf 32438747504683) (lf 1007709) (lf 3440993) (lf 1080977167783411758)) (node (lf 66524816023607) (lf 16577781927) (lf 900827138461597726) (lf 950356289404665892))) (node (node (node (lf 13825720463) (lf 13960200272) (lf 13825720463) (lf 13825720463)) (lf 99135164195684672269221896) (lf 974903) (lf 109955994992656)) (node (lf 303139) (lf 134704738771093) (lf 3490073) (lf 11274666024)) (node (lf 26941189316623) (lf 1826975) (lf 3375481) (lf 116560715481146)) (node (lf 136901614182553) (lf 136905372803241) (lf 116559171977262) (lf 114358336749576))) (node (node (node (lf 10268876947) (lf 104464610983972) (lf 10268876947) (lf 10268876947)) (lf 1663173) (lf 9445854497302812229816) (lf 711652306961285144)) (node (lf 127005875314855) (lf 2023641) (lf 3359031) (lf 15033172012)) (node (lf 62126769446957) (lf 1876163) (lf 13086605347) (lf 123159127523406)) (node (lf 106115691405495) (lf 16175177957) (lf 14228676692) (lf 130851414065166)))) (node (node (node (node (lf 1122313) (lf 12752044070) (lf 1122313) (lf 1122313)) (lf 140750441922736) (lf 13577312605488510992464) (lf 954870336271843392)) (node (node (lf 84628054252196339615170568) (lf 130854635290684) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 62128917192783) (lf 210014909153390) (lf 109961363914776)) (node (lf 97318121824421) (lf 14564368585) (lf 3440975) (lf 13825065006)) (node (lf 1499191) (lf 16443613413) (lf 878307490654584856) (lf 14161412144))) (node (node (node (lf 109962438312073) (lf 129754184122416) (lf 109962438312073) (lf 109962438312073)) (lf 5302198343) (lf 16712114419) (lf 10603446288)) (node (lf 1302559) (lf 132506252353737) (lf 3293443) (lf 1080950779504082974)) (node (lf 128655344099490) (lf 679963) (lf 3539297) (lf 1117024657037197358)) (node (lf 66524816023593) (lf 66528037642313) (lf 1116999920575774750) (lf 116010288382000))) (node (node (node (lf 1225023082331250702) (lf 2097342) (lf 1225023082331250702) (lf 1225023082331250702)) (lf 128107668906181) (lf 16577880247) (lf 136347495284752)) (node (lf 1368227) (lf 1098997070630109332) (lf 3473695) (lf 123156577386536)) (node (lf 11142328842871013457934) (lf 1585320401323098192) (lf 3506553) (lf 109964048269376)) (node (lf 33539064487979) (lf 9150666052579048063144) (lf 136352529055790) (lf 8560027915313891016712))) (node (node (node (lf 1237015) (lf 1153049058962374692) (lf 1237015) (lf 1237015)) (lf 129756332376260) (lf 2056315) (lf 819738698689380376)) (node (lf 1384489) (lf 2023623) (lf 3350935) (lf 900819985864507436)) (node (lf 62125695639569) (lf 1892547) (lf 1335312) (lf 131955623329876)) (node (lf 105565935583414) (lf 7584211023) (lf 16107044899) (lf 855777397218557966))))) (node (node (node (node (node (lf 1335431) (lf 8781478919489890746382) (lf 1335431) (lf 1335431)) (lf 1441187618913452080) (lf 7449731119) (lf 16644595832)) (node (node (lf 10671562903) (lf 104465013637162) (lf 10671562903) (lf 10671562903)) (lf 12322920481182758518798) (lf 16846315707) (lf 1116976278525018136)) (node (lf 26940786663433) (lf 6510288981) (lf 3522881) (lf 1116994970222805036)) (node (lf 16107577512) (lf 1990851) (lf 109964249595920) (lf 9150422830154240180278))) (node (node (node (lf 40133852274697) (lf 107763548586026) (lf 40133852274697) (lf 40133852274697)) (lf 1614019) (lf 141303419363537) (lf 1080973874818842696)) (node (node (lf 972878684850667668) (lf 1153052362060709992) (lf 972878684850667668) (lf 972878684850667668)) (lf 62127843385361) (lf 17249018097) (lf 136349643374616)) (node (lf 97318121808009) (lf 15101272217) (lf 3359063) (lf 837769590141796398)) (node (lf 135802505339063) (lf 15369543845) (lf 107212987269150) (lf 14966980688))) (node (node (node (lf 43432789811215) (lf 17181376568) (lf 43432789811215) (lf 43432789811215)) (lf 13490512007) (lf 16443547861) (lf 109955994976272)) (node (lf 1288046537603203086) (lf 1990867) (lf 3457297) (lf 113260301500446)) (node (lf 59926403964965) (lf 1728667) (lf 3309929) (lf 116560447045686)) (node (lf 136902151184567) (lf 108807751456828358694338600) (lf 548908) (lf 140750642372676))) (node (node (node (lf 10134659219) (lf 17181868148) (lf 10134659219) (lf 10134659219)) (lf 8560262142083443769480) (lf 66528306077753) (lf 13825064976)) (node (lf 125355601207458) (lf 974919) (lf 3162407) (lf 113254932529196)) (node (lf 62125695688749) (lf 123709958062288) (lf 3359103) (lf 136352327729216)) (node (lf 1126004372998078634) (lf 16040943787) (lf 12886237248) (lf 1153022668803866632)))) (node (node (node (node (lf 106663500726406) (lf 96768029491236) (lf 106663500726406) (lf 106663500726406)) (lf 106115691389105) (lf 131957436268774) (lf 1116999922186387510)) (node (node (lf 10671546503) (lf 1153035865225297962) (lf 10671546503) (lf 10671546503)) (lf 8191291231262545068174) (lf 16846332141) (lf 900803493190025240)) (node (lf 26940786647049) (lf 6510288969) (lf 3293509) (lf 1080977167783411756)) (node (lf 102816619585683) (lf 7315726437) (lf 878288798956634136) (lf 9150666024534118629430))) (node (node (node (lf 92919001325703) (lf 134151828045866) (lf 92919001325703) (lf 92919001325703)) (lf 55531042054213) (lf 9445818463007429755056) (lf 1080980471888609364)) (node (lf 3959676955) (lf 16174948559) (lf 17248952513) (lf 819741997224263710)) (node (lf 128105521160329) (lf 9150593986187708924056) (lf 3318163) (lf 1116994970222805038)) (node (lf 1515577) (lf 16040927463) (lf 819744752982736926) (lf 2097235))) (node (node (node (lf 10604372102) (lf 15570108476) (lf 10604372102) (lf 10604372102)) (lf 57729796874311) (lf 8121147447) (lf 376848)) (node (lf 999903581552459918) (lf 102762089264516544363790356) (lf 3408153) (lf 136350046027806)) (node (lf 59927477755949) (lf 6510321749) (lf 3457393) (lf 105565599039546)) (node (lf 106115288604825) (lf 136905372803301) (lf 1335342) (lf 96766150443016))) (node (node (node (lf 46730922074131) (lf 1153014974101405732) (lf 46730922074131) (lf 46730922074131)) (lf 1925323) (lf 136905641107641) (lf 16643981328)) (node (lf 88859811084653856798556166) (lf 1777875) (lf 3162419) (lf 13422362668)) (node (lf 62126769446959) (lf 106994141370981130044981282) (lf 3473791) (lf 131954818023496)) (node (lf 35738222026797) (lf 1639370194860933164) (lf 13825761358) (lf 12751847438)))) (node (node (node (node (lf 9597689991) (lf 17181212708) (lf 9597689991) (lf 9597689991)) (lf 106115624272048) (lf 1974385) (lf 1080971125435793466)) (node (node (lf 10330428896601853558792) (lf 1153035865762168882) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 53331750412361) (lf 17181917420) (lf 100065759117336)) (node (lf 57727112224777) (lf 5973286937) (lf 3424585) (lf 12482723886)) (node (lf 1089971177395601554) (lf 7852564517) (lf 13087473688) (lf 14966620196))) (node (node (node (lf 92369178402950) (lf 12752126000) (lf 92369178402950) (lf 92369178402950)) (lf 15369674949) (lf 9224480056519836713138) (lf 83565836697616)) (node (lf 12550660251) (lf 15101206729) (lf 141303956119745) (lf 1080950779504066590)) (node (lf 12483649698) (lf 761883) (lf 3473761) (lf 1080980466318344238)) (node (lf 31339772715033) (lf 15503777959) (lf 954870333990141982) (lf 116009483075620))) (node (node (node (lf 26939175854089) (lf 15570813032) (lf 26939175854089) (lf 26939175854089)) (lf 99135754527527676485877768) (lf 16712130803) (lf 113254932529168)) (node (lf 319523) (lf 134704470204565) (lf 3522841) (lf 102265856147496)) (node (lf 61026184060967) (lf 1843297) (lf 3408249) (lf 123157785346106)) (node (lf 1116998273120780440) (lf 132506789159081) (lf 116561319460910) (lf 17180983304))) (node (node (node (lf 14295408787) (lf 140748494700580) (lf 14295408787) (lf 14295408787)) (lf 1941707) (lf 9187586568371679461560) (lf 86871619387416)) (node (lf 1035920284480454790) (lf 1777815) (lf 3424567) (lf 16107044908)) (node (lf 62125695672337) (lf 1876131) (lf 107212584452112) (lf 131955220676686)) (node (lf 106115691405471) (lf 16175177957) (lf 15033720928) (lf 17181032462)))) (node (node (node (node (lf 13745036271623) (lf 17181229094) (lf 13745036271623) (lf 13745036271623)) (lf 140750441873584) (lf 13577312605488510795824) (lf 1008913531800387648)) (node (node (lf 10330573028832560988168) (lf 17181425724) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 53331750412305) (lf 25636585590) (lf 113259898847256)) (node (lf 101716705222823) (lf 16711885013) (lf 3457359) (lf 14227767342)) (node (lf 31339772796967) (lf 15906676933) (lf 900827138058944536) (lf 14966718512))) (node (node (node (lf 1171471) (lf 130853695766576) (lf 1171471) (lf 1171471)) (lf 5302181895) (lf 16443662549) (lf 3087368208)) (node (lf 1288046537603203086) (lf 1080987069898670280) (lf 3547567) (lf 100066161770526)) (node (lf 26941055131685) (lf 1007691) (lf 3195235) (lf 102266795671606)) (node (lf 66524816023577) (lf 66528037642281) (lf 11275624488) (lf 116011228856368))) (node (node (node (lf 10035389090457605750792) (lf 130855843250256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 119310502109321) (lf 16577781943) (lf 12214255632)) (node (lf 1400995) (lf 1098995421161226388) (lf 3490079) (lf 131952670539816)) (node (lf 11142328842871013425166) (lf 193520556802136) (lf 3539321) (lf 113262583201856)) (node (lf 67624059232307) (lf 9150666052579047833768) (lf 12215148598) (lf 1153011673687425032))) (node (node (node (lf 2080579607) (lf 1153051257985663012) (lf 2080579607) (lf 2080579607)) (lf 1695823) (lf 1007675) (lf 837753097467297816)) (node (lf 26940786663461) (lf 1630359) (lf 3375425) (lf 927841584031383596)) (node (lf 62126769446929) (lf 1892515) (lf 1597456) (lf 136353669906516)) (node (lf 864796144299327646) (lf 7584210991) (lf 16107462768) (lf 8781415869095107444750))))) (node (node (node (node (node (lf 1597575) (lf 1071961174449176590) (lf 1597575) (lf 1597575)) (lf 175926223011896) (lf 132507192090831) (lf 878307492667850806)) (node (node (lf 10268893319) (lf 140748897353770) (lf 10268893319) (lf 10268893319)) (lf 12322920480632667160590) (lf 16846250171) (lf 10200924184)) (node (lf 57727649128487) (lf 5973385289) (lf 3547567) (lf 927851479636181036)) (node (lf 16107700401) (lf 1990819) (lf 123158389325840) (lf 9150485880549023481910))) (node (node (node (lf 40134926016521) (lf 114360618450986) (lf 40134926016521) (lf 40134926016521)) (lf 1630403) (lf 141303419363505) (lf 1117002671837872200)) (node (lf 7969822186296669536392) (lf 62128917192721) (lf 17249018081) (lf 9150404799263056248856)) (node (lf 128104984289445) (lf 16711885001) (lf 3424599) (lf 927841584031383598)) (node (lf 9076653869361651925142) (lf 7047274567) (lf 107212987285534) (lf 15839420524))) (node (node (node (lf 43433863553039) (lf 1556540) (lf 43433863553039) (lf 43433863553039)) (lf 15503843527) (lf 1117027414004498644) (lf 113254932512784)) (node (lf 105014031999119) (lf 1728659) (lf 3522833) (lf 116558836432926)) (node (lf 59927477723179) (lf 2056395) (lf 3342697) (lf 123157516910646)) (node (lf 101717107875993) (lf 136905372803303) (lf 1597484) (lf 1071979320820219984))) (node (node (node (lf 12013707411) (lf 6494001601647080685604) (lf 12013707411) (lf 12013707411)) (lf 1663051) (lf 13872496543863466164312) (lf 14227767312)) (node (lf 15302172834) (lf 581655) (lf 3211559) (lf 12214255660)) (node (lf 26941189333009) (lf 140752589668568) (lf 3383707) (lf 113263120072776)) (node (lf 1126004372998078618) (lf 16846250155) (lf 13087801408) (lf 1153049057083326472)))) (node (node (node (node (lf 4630585349) (lf 11006345252) (lf 4630585349) (lf 4630585349)) (lf 141300197744825) (lf 131957436268750) (lf 900827140340645946)) (node (node (lf 12282224791) (lf 1153051258388316202) (lf 12282224791) (lf 12282224791)) (lf 8781650092566125297806) (lf 17248985325) (lf 954846689523777560)) (node (lf 57727649128485) (lf 8120967257) (lf 3342661) (lf 1117005965339246636)) (node (lf 133603213631667) (lf 7852597349) (lf 107212584615960) (lf 14966439950))) (node (node (node (lf 110511187370119) (lf 17181261866) (lf 110511187370119) (lf 110511187370119)) (lf 11953940559313576148996) (lf 7852679219) (lf 1080987068958376032)) (node (lf 1302683) (lf 123709085573321) (lf 17248821441) (lf 837756396002181150)) (node (lf 8560081976655523119240) (lf 761939) (lf 3375457) (lf 927851479636181038)) (node (lf 35737953558569) (lf 16577798375) (lf 878301993499017246) (lf 2097363))) (node (node (node (lf 113260302033030) (lf 15838576700) (lf 113260302033030) (lf 113260302033030)) (lf 57729259986953) (lf 974963) (lf 100059182383120)) (node (lf 999903581552427150) (lf 102762974726248130400632852) (lf 3424537) (lf 9150404802561591132190)) (node (lf 59927477723173) (lf 1843423) (lf 3482023) (lf 109963645616186)) (node (lf 136902151184553) (lf 132506789388489) (lf 1597486) (lf 9127297032))) (node (node (node (lf 46730922074117) (lf 8560081973902582349860) (lf 46730922074117) (lf 46730922074117)) (lf 15772278987) (lf 9445854497302812360920) (lf 1116992771199516688)) (node (lf 88859811120682653817520134) (lf 1827033) (lf 3195187) (lf 13825065004)) (node (lf 62125695688721) (lf 1892581) (lf 3506559) (lf 136352864600136)) (node (lf 173726931304492) (lf 16175177963) (lf 13826023502) (lf 114358739402766)))) (node (node (node (node (lf 11208351879) (lf 93469628776486) (lf 11208351879) (lf 11208351879)) (lf 1153027620231119024) (lf 62129856913457) (lf 1116999922454822970)) (node (node (lf 10330573011789929414664) (lf 1153049060304551992) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 62127843434569) (lf 16779215084) (lf 102264782405656)) (node (lf 57727649128457) (lf 8120901657) (lf 3457353) (lf 12885426222)) (node (lf 1089973376418857106) (lf 16443580645) (lf 878301993096364056) (lf 14161362986))) (node (node (node (lf 109961364447366) (lf 114361021104176) (lf 109961364447366) (lf 109961364447366)) (lf 1026937276696404162) (lf 2007157) (lf 10200743952)) (node (lf 1269909) (lf 16174948553) (lf 141303419248833) (lf 1116979577059901470)) (node (lf 15704875170) (lf 680011) (lf 3490145) (lf 1117009263874179118)) (node (lf 66524279136281) (lf 9076870068535266164902) (lf 1008913529518686238) (lf 1062965521542905892))) (node (node (node (lf 44533509398537) (lf 15839248492) (lf 44533509398537) (lf 44533509398537)) (lf 128106595147973) (lf 16712130791) (lf 123151745138704)) (node (lf 417827) (lf 1098997070630109380) (lf 3359007) (lf 105564391079976)) (node (lf 61026049810447) (lf 53332555800657) (lf 3424633) (lf 131953878499386)) (node (lf 1116994424628641944) (lf 136904835670185) (lf 123158389325870) (lf 6125057697579801018376))) (node (node (node (lf 14295441557) (lf 1062953976670814244) (lf 14295441557) (lf 14295441557)) (lf 1941713) (lf 9445854497302006923448) (lf 9150296712871999160344)) (node (lf 8486322021408760414342) (lf 1728711) (lf 3195197) (lf 16643981356)) (node (lf 35737416572945) (lf 1925351) (lf 107212987154448) (lf 136353267253326)) (node (lf 106115691372703) (lf 1974509) (lf 15033172035) (lf 855775198195269646)))) (node (node (node (node (lf 13745036271621) (lf 96768432144426) (lf 13745036271621) (lf 13745036271621)) (lf 1597507) (lf 13577312605488242360368) (lf 1080971125838446656)) (node (node (lf 10330573028832560971784) (lf 140751447654460) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 62127843434513) (lf 25636585582) (lf 116558433779736)) (node (lf 97318121824393) (lf 14564368537) (lf 3539279) (lf 15033172014)) (node (lf 11437512781245968695318) (lf 15906676901) (lf 954870333587488792) (lf 1728572))) (node (node (node (lf 25839664226315) (lf 17181311024) (lf 25839664226315) (lf 25839664226315)) (lf 98531217785703672605851654) (lf 16712114405) (lf 360464)) (node (lf 157232243359766) (lf 696403) (lf 3293449) (lf 102265185058846)) (node (lf 33538393350187) (lf 614427) (lf 3309923) (lf 105565330604086)) (node (lf 66524279021593) (lf 66527500509225) (lf 878301994170105896) (lf 1062965522348212272))) (node (node (node (lf 1225023082331250696) (lf 130857453863016) (lf 1225023082331250696) (lf 1225023082331250696)) (lf 8560262142083443769540) (lf 1117028513516142774) (lf 12482723856)) (node (lf 1466531) (lf 729159) (lf 3522847) (lf 376876)) (node (lf 1450033) (lf 193520556802128) (lf 3187075) (lf 116561118134336)) (node (lf 67624059232299) (lf 9150666052578913616040) (lf 13087719478) (lf 6494001586253917896712))) (node (node (node (lf 3691192343) (lf 8560081975002093977638) (lf 3691192343) (lf 3691192343)) (lf 12322920481182758551622) (lf 2056435) (lf 900803493190008856)) (node (lf 22542605918217) (lf 2023575) (lf 3440961) (lf 1116992771199516716)) (node (lf 132504104607913) (lf 1990891) (lf 107214597963792) (lf 131956428636256)) (node (lf 105565935583390) (lf 7449960527) (lf 16107044931) (lf 8781442890692871716878))))))
set_option maxRecDepth 524288 in
private def p16132 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x233606e88cc846f089411b4435858a10d2034c2c700d103de06d80f681f3036c07c413581ba04d21b4c34f06d10d961a7836481eb036c07a42dd85820b7216cc2c105b10a361a8828c86d70d3c1b5413981ba04e209bc0dd026d0a3e1a8828e85170d44145429186a20a420cbc0df032d066606f81988323037c0c8419381be064a0cac0df0329033e1a980ce81930d4c06440cb86a6032a066c35301990ad619082b481a307e4068413b81ba04ea462c321118926a618e844108e522b61a988ac8487090c1804987817a24ee19f828091ff000c03c44d58622135445744919332124226ac4d50a7514de03e893a8a2f25a423444cf83f2023c0d342b5869e0ad41b243bf886e11c2014c8ff0a6e14cc29c85590ab6133c01441bf8a9e0b9428b825480530c5c0df8029077e261a4d3c09d09a611aa4d2c2ab04f5268e03e80be93430a544a3499f91ba082a4cec06b1271266e27e82089333120423f83888a2b156428a4997929602524c9c3f3132526560148644930f261c04e499387de0e2247ec47d11f90d9e1a784ab06cd159e23585530acb159c2b2849c932311f44814917922e263e17182e111752636187847d122d262e226846a859b0afc166498986a60c941b3498785d211aa4c2c1bb0415251e11d82548fbb146426142db863a0b6a283c4410de112ee25289468003000429684ba87cb03741f2411982321f72263c507098d260e0dc86788a33159c28c40278046009c33f43e38896260a04fc0dd07c5025604f82e301290aee25582ba93070ff420f84a1121a152a4c0c4f309f90b6e16082da85af0b0416b44ed858213b22a6c54f0a9912461fb849092ff115c1e3846e928f12644a3847285b7110416d497d89fa082a4a3c3f307de251a4bdc4a5121113ae28384ea92f303a40d049738ada13a62a784e88aab0c5c4b944dd8aaa11a226bc04309ae030c2b384dd0a5e14e41ae856f06661272068c353011e02d4068497784d60d2a26bc4d70aca02fc4bac341093925ce04c84d308d122ee45d80be92e301dc044831f014924061a9890091fb112c47e496f817e239e473820a92db237410445558a461552279c56709e5247e0578353010a0c94456825b06ce083c48f80b892d702340064969921a154a292c5670a4a0baa1b1c34112050aee1a782bb06420d8a282c5070a09241e483809892cf15b428ec54f0a392596012809c92c7113423e849d12c3243c1ae495f895e0d9a4aec313077611aa4adc1f304292466057891886b30c34150835892b30b141a5495788fe124a4aac45908e5254e012809692a30fbc2408490916f0d4c45b494f861a0a8c1ad48b783ea22da494c4fd0a06159c29c84d70a6e24a405f491b923623fa4a6c53b017e137e28384de89eb156427a494b8a6625262ac84ce928f115c22a8388928b120c249494389fa140c2b3853909ae14dc4a0c0bf127f0cd41ae48fb91f6240a46ec8dd0ac924f603f893a923714bc2b3807d1235247648e84d692770c44056892f017d244e26e8913041124e616082da85af08c416b48f5810223d249bc06b013124d616082d6926714e429b493180ce0642497c8c1013124b603e88f4925706c4105492985c60d72493c3b9035a11da492c16d0415248e19580a492430ff424f491f8152005447c491d8ace14ba48dc4d7017d24661a981f7011e032a48bc35d0a5e24562b384d70aca23ca489c5390a05244619383d108ed12d61a783230969243e297890d8ace1592485c48312130fdc24a490780d602e2482c0770171240e229849c920307e404788b691ff0c441ae48fd893a23ee2b2856709fa081a47cc0730019129e1a784a691ef0d3c1b348f5815a02fa25ac4b506cd158e15f8305059e158c45748f3919202fa253c323094d23c604280a491df011402e48ed887610fc1c448eb8a721372253c4a706cd23a629b85390ab5239e26b88dd8ace13f227cc34f11b913b611882d8876b06f418b809c87670ed41d9830089a7156c29c84d289c313b427044e389f2138a272c0df09c90eb61d6840c91cb1164471c32707ae11d2286c52d0a19238613a834a84e709cc1a54551848a003223cc31b060111c623882f308f113e62a884f884e309c41a544ed8abe13b226ac09d097b12f426a40e581b20392272c06711c113262af84e4812302440d54071899201c21f1c3e3026d039e06c80e689df139c2b084ee91c310c40cb48df8246038e06c80e287cb0f9409b48dd86320d9246dc4c311b3159c26b48d785d613642ac852691ab00441d480ec82770f8c09d48d3889611ac468c20b0fb7155c2ac84fe87bf1b0c36683bb0d950f761ef836f07b903f608380fd0fb512c61a7832309620d9a467c34f055609ac146425b815e032212bc25b04ae0c02466c3e7026d1216243848507110e9606c83a501cd232e19480a88ac714c4291c5630a452326174849c918f0d44120826b05520a32462c34f056a0d8a461c483092d1046135827a881f10441bb840e9183135c2b384ca917f0cac05448bd815a11f406088bb893a22e626e85390add079609a8137015702cc1f383e90695028e05582f50145078e0f2834903c522de05a80ca916b00cc13148b38c0a180c1c448b1862e06dc23448af860a0d341ae48ad815e032a455c6a50eca06c43a548a9810202fa453c2a706220d820cac0670329) (q (ReplayFast.packedGroup 6 0x1252353c20f107d10ce1268524825f07a421981e2823b27ec3914061839a047409781c10d2a1a84030836d0d2e0c0c33a89f90d3d088623e8396825f047403081cf039a08841b68303025d19de418883303b6207a1b1c2f505fa098a110c061039e0704110874b0efa0db4181875913f21b32110c06106060884363822103821d14030807f06da26c43a9422180c207041a6867700c20d3411088af0a5e2364486836306da0c0c35f467786da0c0c39e853d0d79145e23e85168cdf0dfc223455f895a2422045c08b1159144603f807d0d79137603f8a28811b02344b143df880a1fca1dbc51108d50e56226886487170c5c012852886f3006c1304303815e02e208ec06101720d2408e412b895e231208ec4af06d209dc24a40cb810224bc45440658746039a030c1cd038228c40e781ad040603ec03080cb06f212bc4af821b05e20bcc181832102fe04ac091811d00c9034e1dd83e280cb04d41b480cb00d601e40018009001601344678277081e125424c83b7086e26641c580650cee0ba4229866f0d4d0196225839500ca137419a84e301a60eec1ef87410e9e02042af40d39142034c43d44e38e421d5c09986f4819702bc0654379839a28c403581cf035a0de4271878086f3073451881cf025e0704518806b039a06b43678379061e1e1434b807f142202623c2c34d04411b3e34f87450d8e24f43a9412f8eaa1b24056812e8a6f0c3c29b466f8f121e1c3c2878d08fa0fec24f856b1292026c012866e8cef1a9433b87890f0e1e143c686cf0f1608ec23e83fb00fa0afc46a46778cee1dbc3be82bf0eb21e0c3bb847d07f608ec46a4931894225a42354865943e11aa423c33306b91aa6250890f06b519de040807f0ced14de18483170d510ec61d883af0601138e3ac86a50a6e1b32246c34d059d0e563a9869f0e8a11f44e0437994661cf20f8c34d060a0e6a032c88f10da221c0a78064825f1b243aa87810d4201f4225855e81a7050c032c0d309c607c2030c1cd00f202c40e081cf041e08340018379068e11fc51884810272080403280c9025e0e7c2468061126203ec1ca44e1869a0a9c1cb4395841a083c423882f107e21044328815027e076c21780d7072a1384069439b88a60e5e50a835a825f1264223836f07460e5c1d0805101f204bc13d82a913a50de60e68079038228c449881cf041e1254249839b088e000c1bc80f9103928ce34a85370d79207609d820d041e211c417883f108220740ed81510e2928c60e680b3090601e403381e703d6083c04f8494945f01fc04c4847908e083c42845178a2e1272516c431032928ae04f81ea945301f436742b385660da2513c45300fe026426588d909e6243406181a102b2128a512c335066622ea065c0cb011601e2511c07f0aa9288615c8368943f25a44c84a1d889a145c4c84a1b854e0d7a50cc033038e02244654a1787ee1042500c1c508b2280250ac5650a5d247648e89fe94270fdc13d49958da2008c4ca4a11929214cc457425f864e0f4412f4955838a2552078c43701e1283e0b783fd083d085e0f98216941b05bc02e4a0b88fa1272504c8af140f27242974a0584520d2a501c933115d2806259891093ff0d341ad49fd82de010c02e49fb8086030a4fcc8af015a14bc46c88a893ef0d2c0f483e987d204da48bc0ad08fa245a1cfc39f01cd27d6225846893e70f5c23b40bd808a02f21e9c3d308e127c604089ae8a2314442ad49ef92660d724f6c0450fdd27ae120828a93d30bfc05249e7808a03024f2c32b07a6074c23b49878476261a208c2ad082101561428055083d26ce11589b293c7021405449e187f60a1414182e7067e02f24efc2310a7d277628e856d094122f602288bc89bb13741674433886606524e2c9c50ad9259e4b3849a93b7252428d49d98096096a12ac23b008a095428d49d7811e096a12ac51504a92756079845d076d274e00a8036930f01144c349d18a3a136a4e7c99906952736174846893970cf424d49c991b224341b1c3631151271e1c4826f080e0a2a4e2c51d0505270e225849a9383240c4b488b089a714a4269898a8a37136428d8986937f0b9c12949bd88fa26ee225849c933b10dc4ce498b836e262a404c047101126e64bf8999092514a603f81b701390f061e085290a8526de19e8280936b09b41a549b3859a148c298835c931b0a144b3849e92f30b34291853106b5258e045800c91ab149c2b584a28ac709ac145456186460d922afc47d11750db605980b881e30fac24c400180020db2048c0f10121156629983608aaf23642a7c52f06c1152624181e68a8f0ff4250453f8482097a11ac2351269079606e81e48a7b02b44c6453988a625e2117c34d0ac50886187896281fb041407e418b8216235206bc0d7031503b606a80ec81c3088411740d381a60382167c2bf059d0b2e15f82ca8a2314e428845298ac214a2285c5610a1513de2b084f68a5b15842a444c58a9e1312293c5590a4d14ae2ac855689f713ec2a3450f89f6143a289c52d0a2512fe29684be847f157c11f436d8a7e0db2294c53d06d90bae29582ea8a4f149c17545118a520baa11fc511047d144e289823e9363112c4d7c47d015a22ea4d6c3a901df035407742d786360b5a4d5c0af010a032a458c44d116124c606f893092bf0d3c4af48e58392239212dc35304b5) (ReplayFast.packedGroup 6 0x4343f047d7844a089c19482628fa30ba405f47c5869202e23d4c17f04391e8624184948f3b0ca4112822707aa22d23ccc229058602cc3cac48306951e36156878c8f1f0a4c3c6c2250452284a085c31f02151e2e11482c3015e0d2a07fc1010fc621bc07f887e84bf0894113825e8dcb0cac161822708b20224180420f841e02fa31ec1bd03b914fe158853e8093012437280430c8d012602480450c79155e18785568f130ccc1a0891a83d71014387418b81be03740f540d581aa062a3c3c20b11ba12823c2c1ed11f91d4e06e81390702003208fc11f03551d163ca87a902961e72399c42f01ad1b3e022878e8a7b0d3429e46c780fa269a35dc35106a6196435d80450e651a9e22989f0875703d4003838881db004407640ef802203ba076c3ab01d91096212840e8ceb0c144ff4629853a0d822fbc32511ed155e022829d0aae03022acc405093d0e7611d829505010e5618e844112690cde204824705150cbe186829506b50b66186836084ff11f4490411785be0b9c4a6835a821f15b42b7851d126609fc16f835a821701dc16c4107873a0e8424c41018202043c08381170fad0406085811502021f7a085c10b0fb10b5631883bb0c450b4e3178623052e18a210dc4c70a75083e182891c839b0aac1b54159803e075a085c10b10cd026e09280e281171c4c0db868680630c6447b401f843612b410d820f02b2007c0e781cd01361a9418780310cea070434a85950b2601840d686a305a6022c4b588b685a30c3c1ae421b82b2007c0e781cd01361a9418780310cea070434a8061035a086c35182d103ea0b4e34b8395143a0eec21b82d70d350b460e6809b006219d42ca859300e1086e0ac801f039e073404d86a5006219d40e0869502fe086c226830f035a07d43438697132215ac2958469086e254433c81390266220c0b1863683230a0c090c33106b5026e0ac801f062200c403081cf038206b404d874b0d7a02bc32e833706c214bc299890d12921b1c03d89068137056400f803100c2073c0e081ad0136064431d409b80fe01840ac801f0622073c0d680af013619b42fb83610a662524483409b80c2026c168807f02b2007c18881ad025214cc090830300d60264197811d0cc50b4605782d1017104860ac801f0a22026c03088a702421db425683f706060b5424c412180c206b408e409b82b2007c0188061039e07040d6809b0242064636686a70d7904860308159003e026c0e781c1035a02bc36781210ab20bd400188ad116e096c1078191002e02e440e82d309311b3e0308159003e026c18881cf038206b43a5833706c214bc299890d12921b1c17a807b126e0b62363c8b7137a1cf22acc0af00c2056400f809b0622073c0e681ad00fe048417a831b115a083c10680b9107e01ac01b80990faa252402b8558824301fc18882d9126a01ac21b8099024225242fb8558813700c403081cf0382026c16c893500ea10dc32e866d0c7615ec2be88b10aa624344b588b71322197a04dc1cf0cda0704030803105ea197418d8159003e0c440d6863b0cc622b405788b7041e02e432f806b1322026c2b544338a5e24344c8409b889a01fc29589491316026c128824f0f8a149a197c44d00fe0c442658949097a14cc2ae835d06c2262c19784328d87012c006433785260a9c151829d0e921d0419b87428d4f144408e86c28a230c44151802506c2252c29444ed84460e9c28980cb8a8a0f0a018c159003e032c01884dd810211341878a25085b281c1ae4245856e0fdc2164031819602ec0ac801f00c207340e081ad0d2a144412280310e8109160ac801f039a070434a80bb0a22032c187824509b214cc4a04245839a070434a8159003e0c3c0d68949013a009432e4031863617742ef830f09da01ac0ee89490a6600c41498360825314ac4a48128823b0c6c16b84ed086e01ac09040cb839e032c08e84ad0f0504760ac801f039e073435281c101761374336811d114d032e42d8159003e073c0e686a5035a070405d82450e96032c035836d0401032e18880ca848b056400f81cf039a1a9418881c10e9606b41a080ad0eb20db40358a270e4500c618d823109da01d40068031048a09822fbc293054e0a8c14e87830ede1ddc19bc3d50636277a08ec52f11b20472126c0df01ba078c2f0423f89b6147426c80450476149c19b828083bb0c5c04c415980c2054e18c895e82530c5c09488b0825b0cf413f4129933a0262090c44d1445007e38f81cd0d4207043a3807f039e1e04226831700c206b4334801f041e04843b58129025a132c04c806b03c104b646c84f3121a27ec0d0819f0d9205540fa81dd094504a600f820d0d4d048600f820d041e19a40e686a103821d1c03f81cf0f02113418b81ad004a14a426584d111b213cc48684c513f606840cf86c903ea0774251815502b21e643e6805d0a4a04b41268838803f19a40e686a103821d1c03f81cf0f02113418b87a1003e1dac01285290fa2132c0948121025a149441a881b10aa08ec0aa8153049a1dcc42c87ed0512214a00fc1cd0d4207043a381cf0f02113418b85f90bea01840d6801f00e3022c4b588ac803f092c3d0866900fe17dc16486c9008627ec3f684d900a6252427a852704fa026404e81a1033e004c031801f01d608fc03841e1863613b20eec75508f607740f088230276))) (q (q (ReplayFast.packedGroup 6 0x146448682e692cf070c4b840e981d205721e6c45708aa0e2447683cc91af0a2c147824900991e1e19584728d2b02bc06643e784061a54455433f88a6068219cc3e702710a06463803d02fa016a0eac2a3050105660ac81d485d307d403842e7850a0a0c17289ca818b0b9c24e856b0ade149c475833b01890b9e1a0833911ae0312061c40502d61e1a060c0c301820b9c174833f0682259c1434987853a28c44c389a38a5e279a070c25101c11ea60e787a89153120c4fb488d815a0c3c44689a31152236402b854e945302cc2a44a2788b2072c434498f815a11f44c7836093df243446c8a2893d3129448849e78186030417189ee930f136c4f4851d05be0a12221c29d074724ec29783a2846b110c11a44f589ea136a11ac31d04691236182848c85970c141654129836e04a202ac29f00a904760db811c847f0a6411f41218532261a08bc0ad008a0a744f381170241286e1868a1a812f0a7433a40758462078418d806b00ea15441bc8096944b0b942514a1b8546011451949fb88820b5a4f8c31d095211044aa43f1815a243446c847d11e50e860d6820a85ef09ac241818b07ee0ab417b83f1092e0e844f849d1854e286c512836091cf236447389fa8747011414e8a2706c20cd419882df018227441d148e78086239a51ac07705b528ce11d8120944b0b8c1708a2494630a7449d4a298182030c1a088c885b30a8c16c4a27853a0d7c49d852e8fa32364486849f09420d043e8484789fa140c4a1890d1266211c46449fb921a236446489fa944714bc1af4a0d890625ea2afc4830abd06be0d7820a91771284172881c8a7310dc11741b5836a14e2243c023090d1e26188807d08a610b43c48335117501be1828a0c804300840378096890f06d404e42f7890e101c17b4a1f800e089c026828c879b0f34238493b8a32236402280c301820b9c49d494d80fa030a17bc35104d60ab417b856291b7236c34c4553861e154a1e7c04312990f261e783c9071128560d9820a942707b45094a0585862812454c07d037a22a2509c161041128461538360941b10dc246441b8776106a223c373070a111a4bbc3f7056e09ea4acc26b051d22c6458869885970d34165429184d60bdc148491383da244a208c17102ee1b421fac35112ed0fc61a8826b055a0cdc20883f507e2256226bc44b00fa0c3c26b49e1808a2782503c27704ea0a2a27bc4f709cd27fe05689de93f309ac15489ea8503009402e412189b6236428e852f02420a024f8c351066e25661c4848512b127be19a835a93d3136c46c851d0a5e06424efc043018110861dd8420939b091c18049c18166062a4cec1451045159e0b683e28ab70a841b045538aa626742ad446b93de140a1dac44b0acd093e0de807d0626112c44f88bb0aa6132c4d1833908d60ed412784d88a2f020406141058896145a076c10501d9269e18784fd0a06267648689331339269619989ba877b16bc2974179877a05e420f41e381be03740f143b7862e06dc22683b6933b211c4dd41bf837e03024c5c16b00b9017e151805e930302b44f3491382e2082200bc017009902fe48980be927f0c3c225807d113e1e24297893f117525e6059890492e708c408542f785ee0d2a178c2ab05e2158a4b7c16d02d619aa4b5c2ab06c925a617189cc8d2b06cc0de8694837706ec0bb820a92c7117412148bd92e6056a1b5c44b11790abe19082af06d5254645c89ba91a32344234494d82d6016a363c1bd00fa1b1a497c3bb0a511546113855089a32524268424f849e149a46dc1b70e7d22de261805c9037154c4ae46c7916e1c8227ac043098a206a277c0d509a313fc105442f837a0c5c225892e837f236c02d419f8d8e06fc26840d7889a06cc23440d5837a14ac4a484f50a5222c431e83b5033e0684217806301ae13bc06a48b782d622da22fc37b070a117c041494b86e60dec1ec434986f6089c1c082290691250600a804c927b00943ea493780761f52033c483016607cc033886e925f11a42a988d9121a25d44d1491d87762472490c31b126924760b783e2923725a44ae406780ce079a1d1c04505010bbe177834a83bb252c0ee4217895a05fc10b40e58746039223cc44b119d088e1a8824108f1032e11180ca910704cc441490792321d2247ec90d1415239e1a080c089af135c39048d5837a1a6a467c07d135d23060b6844b07fa1e1a45bc04311ce030a45ac20b1302067a44fc8d9121a227a454c0ad12dd228603a800c8acb112c105896f09fa0d042b2489f93760d044d14895933e26f2446c07d125a23041da487f862e06f423546c7862e1b1a437c0790171020e11382c3060101a6041806885e70bcc4f4486981be036c0d44867832e06a2432c88d112a076c44f45af921a26f22d6c5ad0b5e0032337c3710cdd216e19082af06c90bc6178836490ab2434292833913750eae06d83aa89a70c5c269454788a6151a429c08113f514a618b898a8a270c5c29442238446144a41cc305069a25e241ac085116d20c6192895e903b0fec096849e88430d6415085350a9a108223cc2c108f11e5605a83530f29206e0128a0c8c570c44185862a8fc70c7449a47e1844a08a44d247df86a21e623ecc373070a0e041bd88b28693103414842d586921252086c3fb080a1762080c2d50c5d03fe1a6839681fb040407f80fd10d2) (ReplayFast.packedGroup 6 0x96c38f803d0eaa069428e856d080a11f424f41a58e3e101414241a3865e0c0c03b808504b600f40d28261053a068c3af8717080a258433a41a3865e098414e81a3060601dc48c883506ea08843b481f10e81088641a8919065e098414e830300ee01a4042825b06b608840e8802f00a10dd619e847d0e2a1cf4229810e84431df43ac874b060a0d34110435b853a0c3c225818b146e043e14e840509361284199810e84c315ec0d18663034a0dd41a68305065e198448c88350cba197c229847d072e0a4c13041a5865e068c1ad8293053a06941ba8305069a15ec130c57d06ea0c0c035808504b600f4326840504c208ac16685210a32243424f84a1050f0cf4143435b865e021412d803d06b60dd433a852f139610143264375860601dc333435b865e068c1818077010a096c01e83750ed21c74202816b06b6147c51d4375865e068c181806b010a096c01e8305069a19d441c852f0a7608ac28c89cb07f6101438c837502ee0d6a1bac3290e421b4c50c83d500661c4c131839b047226da1adc4c70a0a082c1c3805c865f068c181807700d2021412d803d0ece1dc438d866506ea0cbc3ae816b06b50e1e0d6801b11950cbe1ba8069060601dc3b8834d060a0cba1bac069060617bc2f680770ee20d3418281a30ece01ac14989b304c301cc130435b8cea14ec28284c71316006c1d088ca834701a40d183030cca0a8c042825b0e3601dc3b8834d061a00f41d8875d065f246441a87430ea20886229822083470a541818077010a096c01e81a3065e19d41998331073a147438e856d0ab1068e042825b007a14bc28c890d073a0cf42ac808504b60c0c0358077007a14bc28c839d067a08ec14a82850a62148c48685cd0b9e1c740d18903103a12341ad87130e4210dc19581cb09750d6e2028722834b0a7433141a3861e0a540c5839d0a321474297856d134a0d6a0c5c30f08960cf4198839680d305744ec80690bf217d452e406980d202144d581a30316248c0e889688317068c195806913b226ac0358077034a0dd41c385f1077e062c0fd43bf869a0c1441a81d10bc211f450583970ad20a9c15185230bfa17a424684b307a20efa1c3c9d911f201dc2f981a306560dd40c588af0bc623f4297437580d202144ec83530892114c04185dd11f106962be857b11f1062e4ec80af06a61e6447c84830315068e03489d9034a08f41c3837511f215f42e786050346177a1bac069135608f41ba8968870f069403489d913560dd40fd85e711f20db21bac1a513b20dd43028a5c86eb06941ba89bb0ade24cc45789d90be629721bac83513b211f42f18a5c834b01a42bd85cd0bba180c0d185e5106a17844c8856f126622bc11e85f0834705ac0d989a7041501a6042815d015e2404034837506fa0e0c1c385f50bc2289c4598929069a24142f84069883a27640ae89ab015e01a42fc88f907d901a620e8901135602144ec80af06a6139c47881a3034a01a4041800c89cf01dc47c86e50bc617cc2738604883b24044ec815d06560ca420e88f90bf215f42f585e30c0a0a8c4fb44e7869a24a21d8c2a30761107617680af0f8a0fd21f6c8f1034601a400643b182d60d7a134c437118508f6057890482bb0ad40ae417984b6001c028415d92ea0aac2538a5f12ea0a4c192883106ce103c0ae87670eea1d741dd85670e35057619283671062129c52f8975052617dc042825b007a26ac531856d0a3a13a42a68a6107f60a14141823b047a099c134875b02f2198c0be841d083e05743ca83b10f8105761c6803d0e9e1c640fd815d02b6066c4d6813309ce14b41f64a61894e297c192836714c615b428e89750526021412d803d0eda08ec530828494c7112c25083fb14c310143904a5f856a0c941b3878312ea0a4c042825b007a1dbc155877707f608ec142851d0ada127c250847d08a61d64480874a94bb23e41814a5b88b206a252cc06b060525a61b681fa8c7b06f44b4863c94af1014251435f91d20d7a02fc02500bd295603e81bd0ac9294e40f8211105d0a26144840e81c30e440704a5188961282498c405089624c2527c81f1066050c4064231846209ea148c351052128ae01988ca81d3059c07449d9810e27624f5c8c10dbd2716002805087bb05c42c443b18856061a1d7c3fd080a1c3211bc3af0762095c11b831d07b911ce18e8472832b06541b64407880e27aa24dc405008e271424d406780ce0db24adc1c312b5065625484830f42251421d8195145529360db895c949723ac496420988d60822143c2e5050d26d64da838881a705b40694019803203d24bac32506c925864e5852e92530c3c4b089bc908f13f44238929121a0b844ba4a4983f226aa523c1fb1355291624180b3148911ce249847108e60ebc4cc402f810e00bc4654a4591c21e8247dc07f036e0262451c1b111f521d64518875028a221a4c7c98f14870fc42974419912a10644fb4a2f836228ba4b2c31512c909861948551001a00bc1304937804a24da159c4b705652906297890d04fd28fe00a8050947b12ac1594a3b8ae20b9a51cc8e702d625f2001c00300a123a610d805a86130c24187877888cf0c3c1dd835911d2119a51bc71d0e2a11f407f44318862064a519c80f027a208a3d2c17d11a51e8e3d187a5069528ae0598a2a8f170d4c3c549f7877a279e18783609397)) (q (ReplayFast.packedGroup 6 0x2852015c4a70022019c01586850ce619ec0708049095e12ac375815d0d0501262538685089a004c189834f06d21ebc1558a450d0219f411f88f48057019c009824b094e0c5401280490d6e1ab403f851309a6113425e81a7095628f43d6802b0d6501260338013094e05bc1b48293009201cc37f87110dbe13d44294049947a014c02487f480e7019c0b78013049624dc1b482930062004c01284a7025a1bac0308845036e1b7c039874882df129c00984af095604b43754067894e004c32586390c6a190418981b702de0da425784ab0dd6192412783bb00cd05be253864b036e113400982b906761922096c12d0e92067c37f412d80fa27240d8832881a708ec14b83fb025a270a033c3410769004603380d3002212ac2fb81de8023034c36f81df106202244ba84a7030e0a4c009864b0e2205bc1fe80110d6e292412d8705007a0aac23e835a8023010c00841df894e1a12069c6df01a61bac257883100260da41498a210d06247431a40d383be12ac33c86df12ea0a4c00980d30de9077e2fb86df040618d40b58a210d06061c1fe8893081e05b4157867e82db0a94069406780ce129c37b81bd02da1b7c1a281df0c7e28e40b586b5095620fa0efc1bd0896080c36f815f030e295451e863901861aca033c16d0dbe1bac2578093094e00c403381df0d6e1c1423e828904fe127c38882b303d50a26525856e83bf1aac03e89b10dd105b60b6808f1202096c37a803d0026092c04986df095628f41b489d305261f5401286430c8e11f40ef416d93ae1b7c1fe841502da0a4c2b082890dd60d1400982a50c950dd622581bd123629421adc1df0e1d05b636f83fd082a0a24375816d007a061c0084289895e0da41448862868b06f4460433b9392206a197c325096e23da194c4cb12c90bae1f8899a85cf0a7c10242bb921a14641fd829f117509f601e80d082bb05f40d985648027004c0ae863f05761bd4173897510b60aec2fb817d040609f437742e790621baa0aec013064a05741b3870882bb004c173815d0d610b9e0098975052619141558707040b0fec1028045018106d60c3883e819712ac510401385ce1bac15a867f05d6032c3858013056a0b9c375864501ab05ac36f40cb856a0bac2588708802706f418b844b112a295438086b112021bec03f820b11a6234427e84ff071e13cc486885501aa068452883a7002606d420280ca85d70ad433f82e70dd6129c175870a84fb1b7c212818704fa20f2184c96d093d0bae0de89ea85cf04ac376427d84fa0eba05ec23f0a4e0cec05e4267862a254a12ac045053208ec03e89db12c905be325816f0e21094618a802504a9069e35a86b707761ac20cbc44d0a2e020411f4191811206a40f984e48303011450d8a311345059e22b83c708ed049e0cb81a6824b009411d8047053201743ee828481fb060407e4123858e0b041a2886e82370c741ca844112fe11bc1cc849081f70c44077c07f090d038e1ca8441020e26e2070c67b010219ca04dc3110046059c14e804700ba130c26285190a6a0642015c23b05d5003e133800f07d60b32007c00f0136051c1d2884880231fac41e8289106d003e1c9809b0282051c13383eb059a20cc07180fb02460494093811b10861f3c4268819001e094400883a901c21424286850f0992151426080ef078a06dc01542df89f60f0a071c3eb04ce038c166409b84ce202c04d88211046053446f881e8137099c40580e304ce202c03282671016208c0a6881f024e20a408d881707520b7c41281250f96003c04d80fb0726092c4168465078a150c28580e085bf099c1d2880a8137099c405809b074a209204dc2671016026c16f82e701f6048c0938829071a046c40b83a90f96094400780111042019441684650ede0f1423885410a8a12a426484bf0eb626b40d8802a85cf099c071880a8137026c16fc81f029a208a04dc2670136202a031c0630e650b364058813028e203a132c26504cf053c4ce42659056050c42741af835e08e611c8a4f027e28ca130c79b027a1e4a11cc1af103e202c0a48822835f0e7c0d78239105604fc4274239829a050441141af903e20ec0a3883282ef05dc0d7419f80fa0c5c0de83bb054a00940cf8964825301fc094420589be15c426d851d008a0fec17341f1864e11640e489f283bf08ec11041a588820c7425d41a3837a2252074c08d060101ce47384c313f901a6042825b007a057403481a30ee61c7c33480730ec2246441a87470eaa114c23e8405094615b428e84e901d21b6c00f8a2b0ed6056e11d8299050901ce0d1815d060619a4042825b00e601dc0348773034a1dac0ad8293053e1dfc194871f0ee617d40288551002a00bc13281ad07720f443c083091261056e0d1815d034a1dac1948303010a096c03b877900d201ac0ad823905be0b94334871f0ee600f420289cb094214842a5856d0a3a0a0c1988267059a08ac4bb877f141e0ee451f826282b7068c0ae8669010a096c38f816b00d21dcc01e81f104c20a1428f851d0a0a13ac2b6815b03460574042825b0eaa06943b586690e3e05ac0348051005e06b410281df093d09860ae81a300d21dcc202871e834b068c0ae8669010a096c38f80690ee600f411d829903e20692110c405131907c64808747080a114c4ee8284834b057403481a30ee619a414c823b010a) (ReplayFast.packedGroup 6 0x17bc0d381d10656278c01c408383a20cac47880398bf215f422185aa806712a410c401b8036069c04585ef044a18742c1829d08fa114c085861b060a03fa00dc32b011617bc003801b0b06181c37280830b62013c367401b8656069c0ec85ef07020dec003801b014e03dc3728459010600e40278139082600cc15e80fb05a60a5414e829b0ce100ce01983d70fad03ee3e387910f720fec0ab86ba81ef07442f7838100160dec003860b0afe0a740678749074616b40428003081628ac02883fb02d9033e25987a8814f006c0d381d90bde002c00380f70c1615fc14e80fb0f3a029c06740fb8bde069c0ec801b01ee182c2bf829d03a20e04005837b000e1d241d185ad010a102c51583fb057a217207bc1d1070a002c07b40398966279200dc1d103b20e14005801b014e00e407bc08908b2049a01cc37b000e16fc07b8038814f001c04280fa807315fc0d3860b0bde002c003804f0b5a011414e88030fee28c40848103116d006e00d84b303a2069c2f7800b000e029c305857f053a00e417f80851222033e2d681810c1100e600d8007019e00e407ac2b704bd033e0e888be814f12cc0e8832b06f6001c04484591402255401c80f50322029a00dc32b034e17bc00d862f0b0e182c14f8083040a16da00dc1d1065607642f7800b000e06d40db87490b7e15fc14f817b074616b404289e3019e006c01e83fb139622da0dbc1d107020e141bd8373011211641d581aa836b17bc1c0800b06f6001c0da87490afe0a7c1d185ad0006102c02883fb008e1fca0dac1d1070a002c1bd80070112116407a8866834f022c25a85e682b3137c2b884db0a3a0fec51282848117129c2fc808b0b5617bc4c7891705361e3c1a681588117022c2f78225072a069c2cf847d036a19d4297890d0ab216420dac5ef05361e3c2d041a786a6080c0ec86e5148d05be047817882b308941ca862c82a708941ca8153044a0e542c486670f1e083a0a9c5ef000e0a740228181009e19d43f78621056e18b2045c1590b5608941ca847d0bde129c315808b0ae214ec2ac899102ba05bc0a9860b0c460c9c0414153844a0e540a9416f844a0e54253862b0bde05bc14a836082df129c2eb408b897a17bc112839508fa05bc0cf808b0c4222bc297890d0ab21742045c225072a17bc253862b08fa118410f829506c214bc299890d0a2a127c2ac849d02ba232420183ff089e15cc04580250af1022e11d829501160274129839103720f020cfc4a70bf105be25e8225072a129c3158327010617e4112839508fa17bc0b7819f0ade24cc4578361053618b20cfc99102ba1d220b7c327044a089c252878f07a20d84131852f0036243424e88c9089202740d6891082db0af440441598bde24b426f857102b2057623e83fb093d056649688d90a5e046c253862b0bf2054e45783610f1e18b2096c225045209ea095c34f0166281207dc051019d038e1a980b514090386028825a81930994166408388b20d4c047808281170c344d0406f80fa0942001c0030e4203ec064806f03ea07dc181823d00d61c7c04580e10e4a193c071868881c30384328868b00fe077445340e1861e11f44de8a1d076a15bc21b83bb12660384453864c81c30b5c346406f81f6038406481f503ee04ac39687390cb61cac4c8856f1266229c037412b8582000c1a984a9063a11041ca82250926041c2e6899908e6115c0e7846f011a08da07dc0e101f607d40fb87150e261c74326847d08a60c1427040fb81921c7a071c9bd121e229a064c12b01910386001872081931c6407d80e3000607dc06487490c9e0a94183824b094e20c4257872b0d120da44de83bb004a15ac2958515128e0aac07040c981c6000c4c8856b129204b432c84a71062032439d412d81c626442b5852b08a604b452684b50e4504b607189910ad614ac22981f7025a2574418808a825b20c4253869280ab01544a340fb82a6038c00181f70e6a1ca42ea85d301f6247c34740fb88a626442b5852b149a12d439b40c987161a42037c23d0d25000e03782b3015e01bc25b800301920bd447b4003800601bc25b832f006221ba037c06900de12b40fb87130d0e1c8c0db8159108901be38f80690d0e19340fb84b30f521c4c03780fb0da501be25984cd0a46173418180d507ee01ac38e806f0931035606a811b844a0e52071c1f50e290386393892f0e5d035618e80e280230044379402b894a046a009ca030add0046015801101c201a400984af0dd612ac253812d01aa192c324837507f20fec178864681ab0354039412d802618d4342868302da1b7a070c02b0022038437583690556257c17a803113120c0c12d88ff00a103864c484a701c218d4325807f002600c41b48667057e288432483bb0556191c11d83b681c32884070407380fe01ca070c6df02d6080c0da40c580fe259442a84ca802300443734073804a0c540d884d10139019e0be82bb12f901260db807f089a0d1444a84ee80570044015832506ce20c437584a70026012432586390c82112c32481b306750126192836505260d9c02486ad0e92081415586fc80930c941b388310dd6004c12584a700921adc35a81a7062606cc3d24049864a0d94149836710621bac253801300921c4410282ab0e1d01260408313089a0124155870d047601140624049889a06cc0be895d0fb6)))) (q (q (ReplayFast.packedGroup 6 0x68a00cc30107660062075c433115d0006116800080e701ac29c406382d60c5c0de807f089a01cc105810f11a213f427f84f30a5625240d0887f145e03bc075838f00c60b7c278415b88fa0c22054c04702b5021e04380a8836b2524077415d87aa05fc1224107855a285c083815c83570fc42978a1105c60b844d741a78536272a0d1c311040e0664451419f9482229a02bc311120606c40c8807f0ad615bc4a48933013a015c1b0419d87fa1f420ccc33308d5064648181b1133d062e17481f503c50606476849882f70e7c032849882f3089c114828b003505be09d8339092905b62a989f482bb0d1c19b899882b30cac0b388ed079a1e1a09ec00f02b204f441d4159801e20aa09ec13d1025055e37486a70d5505561d280651269054e1f08423075905461e388ec827302cc0f4412b854e23a44534031806217dc03c4127808e0882087c16b1169043621d843481e703cc0d5410992de19340be872081db0554076410385da0bba07fc2c1069503ee003804c81ef082c46e849e81eb1f7c00d40e1862e23ea06ac4a501a9035e1378406809f08a402740c58692006a053c7e1003502163c6801a80f705ac0b186ea80cf035c45840558f1a0bda028c29f13c100861858020809f287c00d401f83f6000c100401b8036120c09580550036019c02a801b0906014405d801f08c217bc11280070f32013c1fb86cf092e111c49f810b0ae9019e1b98799121603dc1fb85c901ce1d1202ac38106f6102c00d85ef0f3204343d5405180a216aa01cc4050941007e00f819f0c0900d64e58a22806707140f98032803f15f4302801f007217bc02a8035000e013c1bd838108260f7a02ac0350b4e0a744c3818107f6174407a85d8806b011401a401f8b2a181400f805184520b0c3ca801a803f001c02785ef053a006c1aa838106f6015401b805108160af44f6801e80a30a7402885b30b4a00943e987d5096610ac2d881710f9901561c0801b06f603d42058007009e17bc00f80518d9e1e6200fc5b907f61eac3cc401b8bc601ec028801f0036019c02a408382661fa2033c479095a07641c081390b1e20bc099859080a3007c00d80670bde014414d801b1486279a028c0510bf1019e23c85a080a30154257801b003e17bc1c0837b0816218c22583fb119e168200fc051044a042c00d80bb00aa17bc1c0837b000e013c2058831003e011408687f280a3015419782250216006c05680bb0bde001c027801f0aae011419781d9070204e42e483f7001e1fc200fc5870a7a199a00dc5ab0036015425689190702076409c800b070a0664041401b80aa001c00f801b014e257a00dc5b90036015400f85ef000e20c4257858d118a16cc4a583bb0aee013c01b80250f9200d602385a6803f16ac07f80551232006c00f81d700aa246400d835301c2117c0ec800b070a0664112878b006a087410a8489018e24d407d4035800e01440ec8055070204e4112891900360d4c070845f06e60dec00f83db000e00d41b182bd00160e140cc85ef0d2a021410880c510c9007e02a80e107020dec20585ef044a019c49a878b0912007c10c88cd0006171c09984051121007e00f805481f71e2c23d8537123217bc34a8003010a031407d40858c1602142c340fb88960e5c0c5834d021e199a070c007014f0bd40704067801601e4181405580f617bc02a836b00ce05bc2d5405581f6015415a858680cf029c2f385ef00ce040c353857e8207180402280ad053e05f40df4067814e01ec2f3800b000e019c3a485ad007215fc2cb817d0345019e05386010bce01ec05381030366019c2f741038b12040c2d784fc820706cc492857881ff01a42d540fb80f6029c2f789f7018b0a7414d8588814f0154112822912ed01ee00d87d880ab006c2f780a700aa03ec06286310c4e0c3403d855a818b029c02a80c50bde006c07d830f05360ef41b040fb8c4a18cc317829513ed031602a801b014e252c080838106f618bc2f7840b09720fec452407b8a5e24340ae4055814e179c07d80c500aa006c2f7862704760a5c0ae83fb0ad615b44a4851d050a00f412d816f0b1600e403d860d0b4606c44b24055818a17bc01c89bd07f615ac2b685150a3a153407f857500aa167207fc3fb037a0dd40338584818b006c312863308960c4c2f7823b02de16243a481b3018a00e42d040fb814e006c2f780fb0b7218cc4de856f11d626042c440fb803617bc07d86270b7608ec14b815d07f615b428e8285008a162a07dc5ef01f616cc4de83fb0ad615b428a851d0a9a01542bb40fb8702029c1bd840b0036252c2f780fb0bde0eec1fd885e81f726f42b6856f0a3a23ac496859d12ea161414989e0814f032c2f585f90bde0a5418685e7014e006c1b0853b0a0a284c4fb85da814f17bc14a801b014d03de21584290259029e4fb85ca80ab0a7c18983bb04760152050c047050502162f7838106f6001c0018047080a104c02880f90109006e0d385f90bde15f400d822500160e5403c80a10b3e0c141a6811706061632050c57d0036002c112839500f217bc14e847d01420c0c2da80ad130201f4022893b02b214bc0a940a186220d3408b83030b55022e40387fd010a1fe410681510ffd02164008805033a1fe2041c851105e076c4204039810a05e200dc01b0bde069c041808b014205e401c408b8036) (q (ReplayFast.packedGroup 6 0x68401e807b01ea027405d8612813b006402780270ac2068401e807b01ea027430a80bb83da056a04ec2a7106d01ee2c1859b0c3e04ac30e406d804e199c2ba8581069a0c2c0f6820880c3046c0278011004e006400d80a7025a0aa407a806100da07b42cc86130c1e1604308805f115d01b62c1859b0c3e187430c805f114d0186003800b01ea1d4c0ed8010809f089400d8a17009e09dc0bc404f895208941ca801900160b54437402783be05d40b98582803301a400ac01b01f60ab402740138166120c461827700c1004603680130de2004400a89670cf10056008801500261bc433c86e712f2055a008c01900221e24036802700261bc44f886e680db009c00985070dd601b400c8011041e009c03d863f019e1e2437380130de20c743f1893911ca08ac03580290dd901ee33c806d804e004c51a86f0804f006400986f1002218fc37b84dd0dce009c375820f127e06ec33c86d1063e01dc052402780321bdc00884dd0dce004c3788967004d00fe1078206804302cc241827280331aac00ac0150176008200ac0af0032246400a836d03ea062c09788cd01c5005637480191232171c2e180110622024c23e803f0c821b840cf890700da1bec00a802505b21f5429784b3121a26f437f406d80261bc4160831b00da14bc4868559093a1bf4224824101d101b600986f100220d8414e86fd00830fdc0e8403f80220c444c8863f0dbe15bc0da819f12661b4437a82d902ba1bb200cc6eb003206f43758011134e082c31f807b0dbd006600c86f700261bc43748441072a02bc1a982c11186120c13840198dee004c378831d02aa11f43758353058200441ca844105b608ac035863f00ae00a437386ed08b2023c472825104ae1b4400c80fc80530a8c0e782d8804303b433c4013804219e4009802912020102009c013004301a4014401380260044182834d06ba14bc486899100421b9a009c01100261bac036867d007e008437c406d80da01a4357406d80220c141a6835d0a5e02ec11d40418022004c37586e7007f0c141a6835d0a76141429989490a5e24342798453013a1282000c3050001008633c8011060a0d341ae853b098e141429989490a2a14bc48680130dd617142e0863f0dd211f44de849f0dee232424e82e508a2113c06786df00f6067c20086f501d61bb4000c1d5004a0a8c0108267007e0104129806d000103ae25281f0819f1b4420889830415004e009891900530044182834d06ba08ec2974027927e19e2009c6e700220c141a6842d0d56065401380110052114c067864301d608a41fc801281d7114c0088305069a0a7411986e2819f00a407580108053004437c88af08fa009c37d852f121a1b842ac849f0dfa0fe44fc4027819e00a4008834d004e0d64297890d043e151c4c886e2819f00a4008834d004e0d6429a854d0a62148c297890d05420c14043836d00d60b3c21b88c307d61b7c2a383fd08361bfa030c2750f4500a60148011069a009c1ac852f033a1b7a014c9190d55009e06780270dea080c008834d059200a4368822100c212b410e40cf81de19e2013c24b0dea03bc37b84b3019e1b4401d81ef0c6a009c3ea41ef932a1f52077c0ed00220d3431f894f046e14ba076c0690d550276188807f036203bc19f8991041602740f784f701d9030645c80c084ab0a7418889cb0a9d049e14e803506660cc409382e50935094612c825d0601093e43a824f10fa051c436424f8286053c4474245841e1b32121c1ed0da908fe0b283fd026622f413f423d847a05240a7883a847b20340a68812847718fc355823791ce1b7a11ac1350279064e21889570325074615481d0832b03d40c5408780660652016c32511f200b4043422d864e08b2088c87b112e04443f341b5932206d42b540fb81f603120e7c1cf0a6508ce20286a881e3119c078842083a7074c0ac417986f60e0420681788027004c2504035808e00d2118c2c108820e5412b8474845b115c1214035853a101401a421b88a6295a02fc21b00bd026e202809a84531c0c4fc8700820f041c484420187ce0802058c2c70161043623f810c84431b440bf86ea820f02140834159894a056210fc6f904fe1b82092c4050249083e27e884711b2243419a833311e50066160831d0031065e1898045032d01be12a892700dd08361558368817b08ec14c831700fa011412a806f0a36118c05e40a58112071c0524015802a001c01b4015806e001400a808c840b0a7c477420191b622aa0dfc233037d07de32b86590ca60a6c4638654816302c41a541a1844e08a40d04079801201e20f5c0250f9d05164428873028a22620f1c23f008a2532074c35301d10236046825a81cb039424c41df87ba187a0eec8d50edd075e1fe81d6817f02b405f400f801e215a0e7c025062a14544a481ce83b7003c42741d787f61cc20e8c26b0461073e4df8266831f116c0c784ce837f0ac40df822281e7117407941a787f6069a069c2970776034a094c319044a006c0538935091e0732069c3fb083e152c28c890d01a501262258317009204a4517856b097a12842ae841710fd0576256815c821b115408640d78562035a0e2c0b3115101be14c806e837f0bec22d89c68153101405441b786a211744e641a3858208d424289b483430a3400d410f83920f4a01cc40500720a1c2ac40ef8362) (ReplayFast.packedGroup 6 0x25d44b582b90bda0b9c00a4009800a00240348593060601e40358031063213e421580150052177402484a70c0500a6002830300d201e427c8009006210ac00a859301b6037c01485cd068a180a014c08f08b2060c0e481a8804f17d406c80dd003e002401380b70062122c13b827502060d92013c36d0bc200142f280d901ba007c06f83f70af600540be8676803f04f4008400b89062702002c5cd000a002c2f081f50499002e002801f0015001600f80110af600142d4804d0086009c06e824d02661fea013c57b0b52010c002804d0022037401380830bc1009e000838301ba036c1be80df03e610342ee83fd0115007e00880dd01b20fdc064400b8b9a0044099838301ba0df4057800102ca103400583fd1102224410880cc8033001c0388919003e001c0008011011a002e01e823e800300043bf800b095e0056000877f004e1a8c3b1801502120064105400b800e009c351800b0d9600043bf85fd118a1db404689d3127a19aa013c00b00d21b2a005c0010efe009c351800b0bed009e0138763001600a43c1842f086e11e44a28756805300043bf8029118a1db2014c02900021dfc191866b00fa0c540e681e30ee900a6000877f064619ac22480290eda01bc0e6877480530004462877e804f00a401386a280530004418877e804f19ac000877f001623143b68369096a1e0c05e82ab0ee9002e000877f095e1d8c00380010efe00542fe84a700161e0c35183250cd606ec15a896b0dba1db43ba81970e9202940e3802c802b005427e83030d9602e405983f10ead0056000877f002a1d8c01388310d45009e00a876300021dfc25a878300d613fc4a484fd01c2241c44f86ca802b00043bf80150d4601a44ba86cb052619ac28084c5079e1c8200ac10900021dfc00a8019837a006200ac66b00d613fc4a48095004a00543b64019894e1e0a00ac0010efe0c8428084c510b60d943ba829300b6011c3904001805e1d8c08480270d460c4401b875708fa000410584fd09fe00cc486894900d6232404c4001804e1a8c017876300020064365810900361d24047866b002a1dd41a8877b035a06f43c1831d05b611641ca823100d608ac014876c806f001c00c86cb005e1d8c08480270d46006c3a4808f015e00543ba835100021dec2fe81f901a2012c4508033041606b40de81b9031e1e0c36e80f3034500ce000877b134e0b6c3c1401b862224ac0cc8190802b1c84093866a80031c841a680010eea00d43354001803601a4000826f015e0d4c1648481016221ba000c02f0ec61c840008161002100060008775115e14ec282852f121a1464390802f0ec6006c03486a312561d24047825b007a00e2000c8af0a5e2364390866b00021b2c00a89ff0ead000645780370cd600cc29d84c70a0a00bc3b180690d4624ac3a4808f00021d5c0fc80d1007a07543b6804f0f0606f4105404f800e09041a8802f0ec617f422c832706020b141c4820b0f7a06b407981888003001c390802f0ec600dc457853b0a0a01a4351892b0e9219ac263853312921454297890d0bfe17ec2fe820b035a06f40dc87830dba116423e8a0b093e23241728451089e0fe420080010eda090447183d713aa23b201bc02f02121d8a019c02f0ec60424003802f0ec6006436580690d4622bc29d85050bfa24ac1058749035a06f43c184590cd600cc3ab80d1099e063436140338e4200bc3b180190d9601a435188af0a7614144958749041606f43c1845903721b740d684c70a66252428a852f121a17fc2fd847d1416127c46482e508a2113c2008001087e238c3b6402f800e00442fe866b00321b2c038818b0006138c09a816314a5009e034801b8d96006600a875708fa02b42fe8915122e263c265852f069a0d5c149877b00321a8c03e80750eda0a8c335401992e619ac16c876c802b19ac00c801b002a1d2200dc00706da01ac24181f30166079c0c685fd0036003435181c300ee00bc3bd876d002708bc15184370025006e00d84d70f05006e101801a802b1e2400a4019804e00643bd40278ec6009c3c18395088209e446140278166241436386a280330064457401b80661d8a00cc52f11ce1c8200ac6a300d21b2c26e8a090f0628d43bd400b8efe129c3c1809302460d3c217843708f21d5c059848311c2230a003c08501f600642f38015044a042c07a804f00360e04005822706f60dcc003801112321d4c07380f9142e01ec206803707b2281c09e824f042604c40c240198032005409485f8803315f407a85e3004e01b421b8019037a0c3c082406d802a08940858595002a089416e806b1242009c0de85eb05b200944cb4027809e181200ac0150afa1e2c00d8027014e0aac2458368804f089400d8a17009e01ec00880270c5e04043118175054a013c31883e30b9d009e112801b142e01ec003800b01ea1d4c008804f06a20e04113837b004e246420680c5140e01a4196845f018e003a013c011044a006c50b8027009e12e4003800b01ea1d4c0368011004e173c0c3888280f7006c1c0837b081a27e2036c2250036285c07a804f0c2e184430a844b069a0a9c1af80f1007a231c036404f810a013a036c0f50c1d006600c859480c300f402d404f8236013c00880270032006c113806101ea09dc50381a10ac20fe401e818700f602740368586813b006402780270ac2))) (q (q (ReplayFast.packedGroup 6 0x7ec0b0889d03da1cf400d86968013032c334802500121b2400880270e8e02040468a0d0ea9009e0128005004e00be0e5832b094a013c0b3837106fe00ca013c0cb0cd2004400486c9004a1a8403e8123011a1d54252836d09061e843d88082802b272427e81768013032c334800302d601a43508353004a001425280270eaa11f40c88747011e005424a8499068611fc240843f0066015c004876b024a1dcc0db803708da00ec36d80e5005d009e5068025819619a43c0844b004e01a435081bd0006030c0128772804f032c3c0844b0cd21b240138773008a02b400140258196009c03480250d41009e06586690d9200440b880890eaa02cc02a402581961e0433481bd004a1d5405c8894804b032c01286c90cd21e0418b81bd089610540ec800302d6018c4688747086e07e4461809f013100963c086690172295200cc01f0e8a011a009c311061e1a92001c64d0022000c06580130d72009c38a800500d21a1c03782b50032274c38c871703da07aa009c00300261c5c2578031000205d400188c50bee1c64343802500fa028c106871a8063004c38b8003096e17dc46284b505661a1c38c8723017a1c6a009c00302e2022438a84830166080c02880cb0002061c173871b07ea02141cf80b680071c7c001871702e200c435c801301121c52018c71f00061c5c0b8802700d21a1c05f80310e3a10dc16b871900be0b62028c13500a21c7c01380870d710146065800102ea014425a82b50e461c641f280d305e21c6a028c0cb069e061c023c09f026e07941b880a501ce1eca009c0030025009e1a9800500d2009c38f80cb008e061c09181e5035d009e034868700061c5c0b88311016a014400080550e360a741b0853b0a0a131c013871300c20342028c0030e2e05c415388a70a5e14ec28284c7004e1c4c068803d03aa069c38c82810e3500c6001871700a21c6402c872300e21c5444686b900ee02fc38980310e390146001871705460b64012852f0a76236428284c7002205c4028805d004e1ae401e87130176034438a4059802201644fd871c80b3000c38b8171115e14c429d85230a0a0b2c013822b0e26000c38b8171000a22bc297853b11b2131c02886b9017e03440fc8071145200f4391818d00b60164193855105260de2018c01100061c5c16b81e1086e01ac018852b129218f4220872280630b5c18d82c1000a136402886b906a602bc0498445087a00c205fc8af0a76141438a80110177193400189130e2d021e001808680e3000c03886b9010f004c008407180e201de0018717037a01fc2268a590aa901c6480871280a3000c009892d0e29009e49587168007001401386b9000600b2013c005004e01c425980d50c9a1c74182834d00a21c5408b81070e3501462af802780a21c5401387230d4e245c389834d13e21c72028c027010e1c8a013c0770e2a000418784dd0e2607cc3268a110a5e236428c80510e360d4405d81c312f2256c38e8185004e01ac04c822f013e09a205dc1f30246071203bc00103561932038c72309ba1c4c39180710e2a245c23c834d0d0e259c38e407183e601dc0e1812300e101de03b81f300f501de0e0821680e312b43d881c48027193400980710e45004e38b8171061e004c389808112862852009c71706da01ac0b8820f127e261434386d300ee286438e80130e3101c6241807108861c6c24984a5000206ac4e887150a5e02cc4f787d1007a0fe41484071886e110438e834d045e245c035836d0e290056008813b002900e606b82c10636088c0db845b00e200e429f404b887610fc0194037881200da019c04b0066125205cc171002102de3cb80b7027e051c3df40b78f7605043e140b1884e235a056c40501821282053c0a50f661edc0a687b4814b02940a4814f0f7d02963e1814b0f7500de12383cb13a900c601b80308147081426188d90a320482049c3530125028614e84050141027618283110d3d02662418138806f0ddc1368036812b25444ef4093811e258a046c17103da02fa045c0b306da120c0f48549013e28b4461408983da0baa042c2610f2d020e05b88e080f7086410a8079895a061203ac23d109e203c0a58832800f001c0e94071800e06fa037c007011901b6003818080af001c0a8404f800e0562025c0071325012600381a48057001c0154047800e0ba201cc007079100de00389ce8067001c4cc4031800e0e22006c007001900be088802f022604543f2402f823221c2016c00700e100a64288815028620ba013c0a305e6022408f4009800e08b44764005800a00242f2400b861e05b2004c0090016178401485a9122e1a9c107834d0bba17c401681ad004e25c42c94027804e002c2f08009005216a4107802d035a245c1a685f108f2233c3018449094a26a2014c0690b2600bc0348593005206f4301402f80120c4400585e108fa00b427e84ff0a06269c48689491266180c4648099115e01ac16d85f0805b081c0f68010804f009c0168009000216a40d5857a805b009c004800100d211f42c98311005e17740168603037a10641da402f80d2164c23e800900ae15ea016c029011e116443481c90b7a17340b483fd01ed00a6034859301b6037c0d681b10bba023c52d40278016178200ac13303da221a004c0050bca009c2fa800902be00142d484a70c0629542bd8593064a) (ReplayFast.packedGroup 5 0xf420282548033000c00c800a8027001c3b2801309ba1b02009c0070eca066c0348201000e002c34c85110eb601fc226830f0006105408e875f057e0d3445784d50a5e14cc011801d0a4a14ac0338529006a10e4276400b800e1984004c4ad0022157c1fb849902de019412740078012004c00d80690c760014003802f0cda0fdc00581ad12e2199c1a689170cbe0db403988c2801700fc0058437118600440f6865e8037004c31b801b094a19b40de802100260fdc31b801b094a19b40de844b00120c4446184370aa611a200dc0130c6e006c33681bd002619b4485802180221e1432f401b87ee25ec008848102f6006a009c013000e002422180031472239c0d6852f05b222bc019801900621dda00cc8e70a5e0b4419a83330129004e0088171002600240028003024e1b141fb8a17020e09ac15683a501620062009c0b9004206b4034800700120014009802508b201244f4809d0006049c3b3869d0546017c1b04025802600840348009004a00ec3bb401380260084015852f121a00dc0138039008a125c008802100d2009c015853b098e002400383531226011c0de869703f201040e282c10cdd011e352875904fa0752022c47b090626ec00889130eb100e60108069000e00441f7891300821d640de8696806f06b40348007000a00e422c84a513d21a6c0dc86d9021e00dc0254039800e01a400181dd01ae00e4020875914260042020c1f9026e026201cc00700d206f44de89010d2d00ae01081ad000e023c0348009000a0b64457803303ba00e43be81bd0d3d004e01081ad000e023c0348009000a13f4281890d12660b644578033002607741ae8333005600e44dd877c8057004c1b0829d005600ee0de869c8067001422c804913d21da2015c0130c521dda010c0090042000c0b5802b0416140c4d3893305b222bc018c76f00821df2015c021004f001425281068043001c0048005000605ac010820b0a06269c4998777115e116401587708043000c0938008800f001c010874b002200c40b882030012269c105891304021cf403480b30d7a110c02a8742804300440188009000e009c01089a7048900860b882030416244c0d982010eb21b3450484430efa1ddc160810b06a20082013c011006205c41018009000e009a018c0110012001c32e866d0366269c10581610005009e03482010026082c27e8503121a24cc1ae8333120500960938002803704dc127401590a221840a78814800f0014252800706de0dc41f9806c800f00442528005141a064c086803306ee006c2528203000a01a400381fd113a07b412186bf0cbe005439e401b894a283400482030006)) (q (ReplayFast.packedGroup 4 0x6bc0084001801e0024000800b042600440038079001a01344a08017049204c42b1815301910036064826b12b20f8400640078012002c10880110026061421480068027084445682fd001e00040bf802d0ac60df41c1840c801f0044004800b04ee0322006c28d051e091c213840c801300440008351013e002c00981e48003084410984a9001a004400784ad095e002c064840f04ee000400481d710b1003603d80dd07d204d409b809f119a022c0598a2911860634337800d01fe0be404840138f4e1e4c0a7879e8013103c00980091135004e20780130013002415382a107fa07da009c8790286222a007c053138a00b2005c211000a0e7c00780108013209c42581431021001e0a28007028e050c43b400790d6053c444400581ce0dc409b40038012004c252800700061d7400281068007006c297890d0a32001c00c869901961d840098003001602a404d80a10eb61b5c19e81f104361cfa00dc00701961d84009800b000a129406a81070ebe025c3ae40198006002c00380690d82010c0098005094a283408381ff00a61fb2009c0070026032c3b04013800e1d94009873f0896001c00c86c10006002c1fb801b0e9a24a45058331069a15b42b7875f0a3a24cc05082d90eba07443ad401b800e01a434c80af0006002c02a80d10eba) (ReplayFast.packedGroup 2 0x1100060004003800500060004053801f0e8a02ac0018001026e007a002c003000208d40018001027608e2001c0050003000c0004007813e08e2000c1870002004400380150022001c04f8028800f00040bd400581ce0dc409b81ae8003001c0008011013e001403a40078002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16132 : (runProg 6 (evenMask 217) (s16132,get4 s16132 0) p16132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h31 h63 h64 h70 h78 h80 h87 h90 h94 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s16132 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z7125,(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1624 u87 87) u127 127),(R u63 Z2802 63),(R (R Z4456 u26 26) u90 90)⟩,⟨⟨(R u43 Z531 43),Z7575,(R u43 Z531 43),(R u43 Z531 43)⟩,(R Z2018 u47 47),(R u126 (R u109 Z3139 109) 126),(R Z4959 u86 86)⟩,⟨Z993,(R u107 Z2241 107),Z3617,(R Z5455 u86 86)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R u113 Z2516 113),(R Z4008 u72 72),(R (R Z5644 u26 26) u90 90)⟩⟩,⟨⟨⟨Z156,(R (R Z7322 u16 16) u80 80),Z156,Z156⟩,(R u49 (R u1 Z1688 1) 49),(R Z2866 u64 64),Z4600⟩,⟨⟨Z593,(R (R Z7790 u64 64) u94 94),Z593,Z593⟩,Z2066,(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),(R (R Z4986 u26 26) u90 90)⟩,⟨Z1023,(R u107 Z2273 107),Z3707,(R (R (R Z5517 u26 26) u87 87) u90 90)⟩,⟨(R Z1385 u31 31),(R u113 Z2556 113),Z4108,(R (R (R Z6261 u16 16) u31 31) u80 80)⟩⟩,⟨⟨⟨Z306,(R (R (R Z7352 u16 16) u64 64) u80 80),Z306,Z306⟩,(R u107 Z1815 107),(R u126 Z2984 126),(R (R Z4801 u72 72) u86 86)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u109 (R u107 Z2129 107) 109),Z3359,(R (R Z5237 u26 26) u90 90)⟩,⟨Z1099,(R u45 Z2311 45),Z3793,(R (R Z5589 u26 26) u90 90)⟩,⟨Z1444,Z2650,(R (R (R Z4317 u26 26) u86 86) u90 90),Z6482⟩⟩,⟨⟨⟨Z406,(R (R (R Z7394 u16 16) u64 64) u80 80),Z406,Z406⟩,Z1885,Z3052,(R (R (R Z4828 u26 26) u72 72) u90 90)⟩,⟨(R Z905 u26 26),(R u43 Z2213 43),Z3488,(R (R Z5419 u86 86) u87 87)⟩,⟨Z1203,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3868,(R (R Z5612 u26 26) u90 90)⟩,⟨Z1484,(R u113 Z2708 113),(R (R Z4426 u26 26) u90 90),Z6801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7160,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1649 u16 16) u31 31) u64 64),Z2819,Z4480⟩,⟨⟨(R u107 Z548 107),(R Z7608 u31 31),(R u107 Z548 107),(R u107 Z548 107)⟩,Z2032,(R u126 Z3185 126),(R Z4967 u87 87)⟩,⟨Z997,(R u43 Z2245 43),Z3632,(R Z5477 u86 86)⟩,⟨(R (R Z1252 u72 72) u87 87),(R u113 Z2521 113),(R Z4036 u72 72),Z5690⟩⟩,⟨⟨⟨Z161,(R (R Z7327 u16 16) u80 80),Z161,Z161⟩,(R u113 (R u65 Z1723 65) 113),Z2881,Z4656⟩,⟨(R Z616 u80 80),(R u102 Z2076 102),(R u126 Z3303 126),Z5042⟩,⟨Z1032,(R u107 Z2277 107),Z3722,(R Z5526 u87 87)⟩,⟨Z1410,(R u49 Z2579 49),(R (R Z4202 u26 26) u90 90),(R (R Z6280 u16 16) u80 80)⟩⟩,⟨⟨⟨Z320,(R (R (R Z7363 u16 16) u80 80) u94 94),Z320,Z320⟩,(R u107 Z1828 107),Z2999,(R (R Z4809 u72 72) u86 86)⟩,⟨(R Z772 u80 80),Z2155,Z3412,(R (R Z5242 u26 26) u90 90)⟩,⟨Z1106,(R u109 Z2327 109),Z3811,(R (R Z5594 u26 26) u90 90)⟩,⟨Z1448,Z2660,(R Z4352 u86 86),Z6743⟩⟩,⟨⟨⟨Z455,Z7406,Z455,Z455⟩,(R u45 Z1904 45),(R Z3075 u64 64),(R (R (R Z4833 u26 26) u72 72) u90 90)⟩,⟨Z941,(R u43 Z2224 43),Z3540,(R (R (R Z5432 u26 26) u86 86) u90 90)⟩,⟨Z1208,(R (R Z2485 u80 80) u110 110),Z3882,(R (R Z5619 u26 26) u90 90)⟩,⟨(R Z1516 u94 94),(R u113 Z2726 113),(R (R Z4434 u26 26) u90 90),(R (R Z7055 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z7301 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1660,(R (R Z2838 u87 87) u127 127),Z4532⟩,⟨⟨(R u107 Z558 107),(R Z7631 u64 64),(R u107 Z558 107),(R u107 Z558 107)⟩,Z2048,(R u126 (R Z3205 u110 110) 126),(R Z4975 u87 87)⟩,⟨Z1003,(R u43 Z2249 43),Z3642,(R Z5503 u86 86)⟩,⟨(R Z1301 u90 90),(R u49 Z2525 49),(R Z4068 u87 87),Z6148⟩⟩,⟨⟨⟨Z177,(R (R Z7332 u16 16) u80 80),Z177,Z177⟩,(R u102 Z1768 102),(R u113 Z2928 113),Z4700⟩,⟨(R u109 (R u78 Z651 78) 109),Z2081,Z3307,(R Z5213 u86 86)⟩,⟨Z1039,(R u45 Z2299 45),Z3759,(R Z5567 u87 87)⟩,⟨Z1419,(R u113 Z2604 113),Z4216,(R (R (R Z6292 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u87 87),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R (R (R Z349 u69 69) u72 72) u87 87),(R (R (R Z349 u69 69) u72 72) u87 87)⟩,Z1853,(R u63 (R u43 Z3016 43) 63),(R (R Z4815 u72 72) u87 87)⟩,⟨Z776,Z2196,Z3436,(R (R (R Z5314 u26 26) u86 86) u90 90)⟩,⟨Z1149,(R u109 (R u107 Z2419 107) 109),Z3854,(R (R Z5601 u26 26) u90 90)⟩,⟨Z1458,Z2671,(R Z4388 u87 87),(R (R (R Z6771 u16 16) u31 31) u80 80)⟩⟩,⟨⟨⟨(R (R Z484 u14 14) u26 26),(R Z7452 u64 64),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R u102 Z1975 102),Z3100,(R Z4872 u72 72)⟩,⟨Z970,(R u107 Z2228 107),Z3561,(R (R (R Z5437 u26 26) u86 86) u90 90)⟩,⟨Z1215,(R u113 Z2507 113),Z3886,(R (R Z5632 u26 26) u90 90)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R u102 Z2763 102),(R (R Z4446 u26 26) u90 90),(R (R Z7064 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1674 u80 80) u94 94),Z2859,Z4556⟩,⟨⟨(R Z588 u16 16),(R (R Z7772 u31 31) u94 94),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2056,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z4981 u26 26) u90 90)⟩,⟨Z1009,(R u107 Z2269 107),Z3680,(R (R (R Z5512 u26 26) u87 87) u90 90)⟩,⟨Z1306,(R u113 Z2551 113),Z4080,(R (R Z6245 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z7338 u16 16) u80 80),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1784,Z2960,(R (R Z4769 u72 72) u86 86)⟩,⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R u102 Z2089 102),(R Z3315 u127 127),(R (R (R Z5222 u26 26) u87 87) u90 90)⟩,⟨(R (R Z1093 u69 69) u86 86),(R u45 Z2307 45),Z3763,(R Z5578 u87 87)⟩,⟨Z1430,Z2628,Z4240,Z6428⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u16 16),(R (R (R Z7374 u16 16) u31 31) u80 80),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,Z1867,(R u107 Z3035 107),(R (R Z4822 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2203 u110 110),Z3463,(R (R Z5343 u26 26) u90 90)⟩,⟨Z1167,(R (R Z2456 u47 47) u64 64),Z3861,(R (R Z5605 u26 26) u90 90)⟩,⟨Z1466,Z2675,(R Z4408 u87 87),Z6781⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u90 90),(R Z7465 u31 31),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,(R u102 (R u70 Z1988 70) 102),Z3104,(R (R (R Z4953 u26 26) u86 86) u90 90)⟩,⟨(R Z988 u87 87),(R u107 Z2236 107),Z3601,(R Z5443 u86 86)⟩,⟨Z1219,(R u113 Z2512 113),(R (R Z3996 u72 72) u87 87),(R (R Z5638 u26 26) u90 90)⟩,⟨Z1610,Z2787,(R (R Z4452 u26 26) u90 90),Z7092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z7129 u31 31),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1625,(R u63 Z2804 63),(R (R Z4458 u26 26) u90 90)⟩,⟨⟨(R u107 Z542 107),(R Z7577 u64 64),(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z2020 u47 47),(R u126 (R u109 Z3141 109) 126),(R Z4962 u86 86)⟩,⟨Z994,Z2242,Z3618,(R Z5457 u86 86)⟩,⟨(R (R Z1249 u86 86) u87 87),(R u113 Z2517 113),(R Z4012 u72 72),(R (R Z5647 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R (R Z7323 u16 16) u80 80) u94 94),Z158,Z158⟩,(R u49 (R u1 Z1694 1) 49),Z2867,Z4604⟩,⟨⟨(R Z612 u80 80),(R (R Z7793 u64 64) u94 94),(R Z612 u80 80),(R Z612 u80 80)⟩,Z2067,(R u63 (R (R Z3237 u31 31) u47 47) 63),(R (R Z4987 u26 26) u90 90)⟩,⟨Z1026,(R u107 Z2274 107),Z3708,(R (R (R Z5518 u26 26) u87 87) u90 90)⟩,⟨Z1387,(R u113 Z2557 113),Z4112,(R (R Z6270 u16 16) u80 80)⟩⟩,⟨⟨⟨Z308,(R (R (R Z7353 u16 16) u80 80) u94 94),Z308,Z308⟩,(R u107 Z1818 107),Z2986,(R (R Z4802 u72 72) u86 86)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u109 (R u107 Z2139 107) 109),Z3392,(R (R Z5238 u26 26) u90 90)⟩,⟨Z1100,(R u109 Z2323 109),Z3794,(R (R Z5591 u26 26) u90 90)⟩,⟨Z1445,Z2651,(R (R (R Z4318 u26 26) u86 86) u90 90),(R Z6586 u94 94)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1887,Z3061,(R (R (R Z4829 u26 26) u72 72) u90 90)⟩,⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R u43 Z2214 43),Z3491,(R (R Z5420 u86 86) u87 87)⟩,⟨Z1204,(R Z2482 u110 110),Z3875,(R (R Z5613 u26 26) u90 90)⟩,⟨(R Z1513 u94 94),(R u113 Z2714 113),(R (R Z4428 u26 26) u90 90),Z6824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7294 u16 16) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z2834 u127 127),Z4496⟩,⟨⟨(R u107 Z551 107),(R Z7609 u31 31),(R u107 Z551 107),(R u107 Z551 107)⟩,Z2043,(R u126 Z3186 126),(R Z4968 u87 87)⟩,⟨Z999,(R u43 Z2246 43),Z3633,(R Z5478 u86 86)⟩,⟨(R Z1279 u26 26),Z2522,(R Z4040 u72 72),Z5695⟩⟩,⟨⟨⟨Z165,(R (R Z7328 u16 16) u80 80),Z165,Z165⟩,Z1731,Z2886,Z4676⟩,⟨(R Z617 u80 80),(R u102 Z2077 102),(R u126 Z3304 126),(R (R (R Z5209 u26 26) u86 86) u90 90)⟩,⟨Z1033,(R u107 Z2278 107),Z3724,(R Z5529 u87 87)⟩,⟨Z1411,(R u49 Z2588 49),(R (R Z4204 u26 26) u90 90),(R (R Z6284 u16 16) u80 80)⟩⟩,⟨⟨⟨Z344,(R (R (R Z7364 u16 16) u80 80) u94 94),Z344,Z344⟩,Z1837,(R u63 (R u43 Z3005 43) 63),(R (R Z4810 u72 72) u86 86)⟩,⟨(R Z773 u80 80),Z2176,Z3432,(R (R Z5243 u26 26) u90 90)⟩,⟨Z1108,(R (R u109 Z2328 109) u110 110),Z3826,(R (R Z5595 u26 26) u90 90)⟩,⟨Z1449,Z2661,(R Z4360 u86 86),(R (R Z6766 u16 16) u80 80)⟩⟩,⟨⟨⟨Z459,(R Z7415 u31 31),Z459,Z459⟩,(R u109 (R u102 Z1918 102) 109),(R Z3077 u64 64),(R (R (R Z4834 u26 26) u72 72) u90 90)⟩,⟨Z954,(R (R u43 Z2225 43) u47 47),Z3543,(R (R (R Z5433 u26 26) u86 86) u90 90)⟩,⟨Z1209,(R Z2486 u80 80),Z3883,(R (R Z5620 u26 26) u90 90)⟩,⟨(R Z1517 u94 94),Z2734,(R (R Z4436 u26 26) u90 90),(R (R Z7056 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z7303 u16 16) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1669,(R (R Z2839 u87 87) u127 127),Z4536⟩,⟨⟨Z565,(R Z7686 u64 64),Z565,Z565⟩,Z2049,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z4976 u87 87)⟩,⟨Z1004,(R u43 Z2250 43),Z3649,(R (R (R Z5509 u26 26) u87 87) u90 90)⟩,⟨(R Z1302 u90 90),(R u49 Z2528 49),(R (R Z4070 u26 26) u90 90),(R (R Z6234 u16 16) u80 80)⟩⟩,⟨⟨⟨Z187,(R (R (R Z7334 u16 16) u80 80) u94 94),Z187,Z187⟩,Z1771,(R u113 Z2937 113),Z4712⟩,⟨(R u109 (R u78 Z654 78) 109),Z2083,Z3308,(R Z5215 u86 86)⟩,⟨Z1044,(R u45 Z2300 45),Z3760,(R Z5568 u87 87)⟩,⟨Z1420,(R u113 Z2616 113),Z4220,Z6302⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u87 87),(R (R (R Z7371 u16 16) u31 31) u80 80),(R (R (R Z350 u69 69) u72 72) u87 87),(R (R (R Z350 u69 69) u72 72) u87 87)⟩,Z1859,(R u63 (R u43 Z3018 43) 63),(R (R Z4817 u72 72) u87 87)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2197,Z3437,(R (R (R Z5327 u26 26) u87 87) u90 90)⟩,⟨Z1154,(R u109 (R u107 Z2421 107) 109),Z3858,(R (R Z5602 u26 26) u90 90)⟩,⟨Z1459,Z2672,(R Z4398 u87 87),(R (R Z6773 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u78 Z486 78),(R (R Z7453 u31 31) u94 94),(R u78 Z486 78),(R u78 Z486 78)⟩,(R u102 (R u70 Z1976 70) 102),Z3101,(R Z4922 u86 86)⟩,⟨Z971,(R u107 Z2229 107),Z3572,(R (R (R Z5438 u26 26) u86 86) u90 90)⟩,⟨Z1216,(R u113 Z2509 113),(R Z3918 u87 87),(R (R Z5633 u26 26) u90 90)⟩,⟨Z1599,(R u126 Z2771 126),(R (R Z4448 u26 26) u90 90),(R (R Z7065 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z7312 u16 16) u31 31) u80 80),Z141,Z141⟩,(R (R Z1675 u80 80) u94 94),(R Z2861 u64 64),Z4568⟩,⟨⟨Z589,(R (R Z7773 u31 31) u94 94),Z589,Z589⟩,Z2057,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z4982 u26 26) u90 90)⟩,⟨Z1016,(R u107 Z2270 107),Z3683,(R (R (R Z5514 u26 26) u87 87) u90 90)⟩,⟨Z1360,(R u113 Z2553 113),Z4084,(R (R Z6246 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z7339 u16 16) u80 80),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,(R u43 Z1789 43),(R u126 Z2973 126),(R (R (R Z4771 u26 26) u72 72) u90 90)⟩,⟨Z724,Z2092,Z3325,(R Z5231 u87 87)⟩,⟨(R (R Z1094 u69 69) u87 87),(R u45 Z2308 45),Z3764,(R Z5581 u87 87)⟩,⟨Z1431,Z2645,Z4244,(R Z6458 u94 94)⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u16 16),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,Z1877,(R u107 Z3041 107),(R (R Z4823 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2204 u110 110),Z3464,(R (R Z5347 u26 26) u90 90)⟩,⟨(R Z1172 u31 31),(R (R Z2457 u16 16) u47 47),Z3863,(R (R Z5608 u26 26) u90 90)⟩,⟨Z1471,Z2676,(R Z4412 u87 87),Z6788⟩⟩,⟨⟨⟨Z512,(R Z7482 u64 64),Z512,Z512⟩,(R (R u102 Z1990 102) u110 110),Z3105,(R Z4954 u86 86)⟩,⟨Z989,(R u107 Z2238 107),Z3613,(R Z5445 u86 86)⟩,⟨Z1220,(R u113 Z2513 113),(R (R (R Z3998 u26 26) u72 72) u90 90),(R (R Z5639 u26 26) u90 90)⟩,⟨(R (R Z1620 u87 87) u127 127),(R u63 Z2795 63),(R (R Z4453 u26 26) u90 90),(R Z7099 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z7134,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1647 u31 31) u64 64),(R u63 Z2807 63),(R (R Z4460 u26 26) u90 90)⟩,⟨⟨(R u107 Z545 107),(R (R Z7597 u31 31) u94 94),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z2021 u47 47),(R u109 Z3150 109),(R Z4963 u86 86)⟩,⟨Z995,(R u43 Z2243 43),Z3619,(R Z5461 u86 86)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R u113 Z2518 113),(R Z4016 u72 72),Z5660⟩⟩,⟨⟨⟨Z159,(R (R Z7325 u16 16) u80 80),Z159,Z159⟩,(R u113 (R u65 Z1714 65) 113),Z2874,Z4608⟩,⟨⟨(R Z614 u80 80),(R Z7847 u64 64),(R Z614 u80 80),(R Z614 u80 80)⟩,Z2068,(R u126 Z3301 126),(R (R Z4988 u26 26) u90 90)⟩,⟨Z1027,(R u107 Z2275 107),Z3716,(R Z5521 u87 87)⟩,⟨Z1393,(R u113 Z2558 113),(R Z4196 u86 86),(R (R Z6272 u16 16) u80 80)⟩⟩,⟨⟨⟨Z309,(R (R (R Z7361 u16 16) u64 64) u80 80),Z309,Z309⟩,(R u107 Z1819 107),(R u126 Z2989 126),(R (R Z4804 u72 72) u86 86)⟩,⟨(R (R Z750 u31 31) u47 47),(R u109 (R u107 Z2140 107) 109),Z3395,(R (R Z5240 u26 26) u90 90)⟩,⟨Z1102,(R u109 Z2324 109),Z3799,(R (R Z5592 u26 26) u90 90)⟩,⟨Z1446,Z2652,(R (R (R Z4319 u26 26) u86 86) u90 90),(R Z6649 u64 64)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1888,Z3067,(R (R (R Z4831 u26 26) u72 72) u90 90)⟩,⟨(R (R Z931 u86 86) u90 90),(R u43 Z2222 43),Z3498,(R (R Z5424 u86 86) u87 87)⟩,⟨Z1205,(R (R Z2483 u80 80) u110 110),Z3880,(R (R Z5614 u26 26) u90 90)⟩,⟨(R Z1514 u94 94),(R u113 Z2720 113),(R (R Z4430 u26 26) u90 90),(R Z6847 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z7295 u16 16) u80 80),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1656,(R (R Z2835 u87 87) u127 127),Z4504⟩,⟨⟨(R u107 Z556 107),(R Z7622 u64 64),(R u107 Z556 107),(R u107 Z556 107)⟩,Z2044,(R u126 Z3189 126),(R Z4970 u87 87)⟩,⟨Z1001,(R u43 Z2247 43),Z3639,(R Z5490 u86 86)⟩,⟨Z1292,(R u49 Z2523 49),Z4056,Z5702⟩⟩,⟨⟨⟨Z175,(R (R Z7330 u16 16) u80 80),Z175,Z175⟩,Z1745,Z2892,Z4680⟩,⟨(R u45 Z634 45),(R u102 Z2078 102),(R u126 Z3305 126),(R Z5210 u86 86)⟩,⟨Z1035,Z2294,Z3756,(R Z5539 u87 87)⟩,⟨Z1413,(R u113 Z2602 113),Z4206,(R (R (R Z6289 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u72 72) u87 87),(R (R (R Z7365 u16 16) u80 80) u94 94),(R (R (R Z347 u69 69) u72 72) u87 87),(R (R (R Z347 u69 69) u72 72) u87 87)⟩,Z1843,(R u43 Z3009 43),(R (R (R (R Z4813 u26 26) u72 72) u87 87) u90 90)⟩,⟨(R Z774 u80 80),Z2177,Z3433,(R (R Z5244 u26 26) u90 90)⟩,⟨Z1110,(R u45 Z2330 45),Z3829,(R (R Z5598 u26 26) u90 90)⟩,⟨Z1456,Z2665,(R (R (R Z4370 u26 26) u87 87) u90 90),(R (R Z6767 u16 16) u80 80)⟩⟩,⟨⟨⟨Z463,(R Z7422 u64 64),Z463,Z463⟩,(R u109 (R u102 Z1924 102) 109),Z3094,(R (R (R Z4835 u26 26) u72 72) u90 90)⟩,⟨Z959,(R u107 Z2226 107),Z3553,(R (R (R Z5434 u26 26) u86 86) u90 90)⟩,⟨Z1210,(R u49 Z2505 49),Z3884,(R (R Z5621 u26 26) u90 90)⟩,⟨Z1521,(R (R Z2759 u38 38) u62 62),(R (R Z4442 u26 26) u90 90),(R (R (R Z7060 u16 16) u31 31) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1672 u80 80) u94 94),Z2840,Z4540⟩,⟨⟨(R Z586 u16 16),(R Z7722 u64 64),(R Z586 u16 16),(R Z586 u16 16)⟩,Z2054,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R Z4979 u26 26) u90 90)⟩,⟨Z1005,(R u43 Z2251 43),Z3654,(R (R (R Z5510 u26 26) u87 87) u90 90)⟩,⟨(R Z1304 u90 90),(R u49 Z2531 49),(R (R Z4072 u26 26) u90 90),(R (R Z6236 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R (R Z7335 u16 16) u31 31) u80 80),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,(R u102 Z1774 102),Z2942,(R (R Z4736 u72 72) u86 86)⟩,⟨(R u109 Z660 109),(R u102 Z2086 102),Z3309,(R Z5218 u86 86)⟩,⟨(R (R (R Z1089 u69 69) u86 86) u87 87),(R u45 Z2301 45),Z3761,(R Z5573 u87 87)⟩,⟨Z1421,(R u113 Z2617 113),Z4232,(R Z6314 u94 94)⟩⟩,⟨⟨⟨Z359,(R (R (R Z7372 u16 16) u31 31) u80 80),Z359,Z359⟩,Z1862,(R u107 Z3028 107),(R (R Z4819 u72 72) u87 87)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2201,Z3439,(R (R Z5341 u26 26) u90 90)⟩,⟨Z1155,Z2435,Z3859,(R (R Z5603 u26 26) u90 90)⟩,⟨(R Z1462 u90 90),Z2673,(R Z4400 u87 87),(R (R (R Z6778 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u78 Z492 78),(R (R Z7460 u64 64) u94 94),(R u78 Z492 78),(R u78 Z492 78)⟩,(R u102 (R u70 Z1979 70) 102),Z3102,(R (R Z4924 u26 26) u90 90)⟩,⟨(R Z985 u87 87),(R u107 Z2230 107),Z3575,(R (R (R Z5439 u26 26) u86 86) u90 90)⟩,⟨Z1217,(R u113 Z2510 113),(R Z3976 u72 72),(R (R Z5634 u26 26) u90 90)⟩,⟨Z1601,(R u102 Z2772 102),(R (R Z4450 u26 26) u90 90),(R (R (R Z7067 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨Z146,(R (R (R Z7319 u16 16) u64 64) u80 80),Z146,Z146⟩,(R (R Z1677 u80 80) u94 94),(R Z2864 u64 64),Z4572⟩,⟨⟨(R Z590 u16 16),(R (R (R Z7775 u31 31) u64 64) u94 94),(R Z590 u16 16),(R Z590 u16 16)⟩,Z2058,(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),(R (R Z4984 u26 26) u90 90)⟩,⟨Z1020,(R u107 Z2271 107),Z3684,(R (R (R Z5515 u26 26) u87 87) u90 90)⟩,⟨Z1362,(R u113 Z2554 113),Z4088,(R (R Z6248 u16 16) u80 80)⟩⟩,⟨⟨⟨Z300,(R (R Z7340 u16 16) u80 80),Z300,Z300⟩,(R u43 Z1802 43),(R u126 Z2978 126),(R (R (R Z4799 u72 72) u86 86) u87 87)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z2100 u72 72),Z3339,(R (R Z5235 u26 26) u90 90)⟩,⟨Z1096,(R u45 Z2309 45),Z3767,(R (R Z5587 u26 26) u90 90)⟩,⟨Z1432,Z2646,(R (R Z4262 u26 26) u90 90),(R Z6462 u31 31)⟩⟩,⟨⟨⟨(R Z378 u16 16),(R (R Z7385 u16 16) u80 80),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1878,(R u107 Z3045 107),(R (R (R Z4826 u26 26) u72 72) u90 90)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z2206 u110 110),Z3465,(R (R Z5348 u26 26) u90 90)⟩,⟨(R Z1173 u31 31),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3864,(R (R Z5610 u26 26) u90 90)⟩,⟨Z1473,Z2679,(R (R Z4422 u26 26) u90 90),(R Z6792 u64 64)⟩⟩,⟨⟨⟨(R u43 Z519 43),(R Z7485 u64 64),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1996,(R u63 (R u45 Z3121 45) 63),(R Z4955 u86 86)⟩,⟨Z990,(R u107 Z2239 107),Z3614,(R Z5447 u86 86)⟩,⟨Z1221,(R u113 Z2514 113),(R (R (R Z4000 u26 26) u72 72) u90 90),(R (R Z5640 u26 26) u90 90)⟩,⟨(R Z1621 u127 127),(R u63 Z2796 63),(R (R Z4454 u26 26) u90 90),Z7104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z7149 u31 31),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1648 u16 16) u31 31) u64 64),Z2816,Z4476⟩,⟨⟨(R u107 Z547 107),(R (R Z7604 u64 64) u94 94),(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z2022 u47 47),(R u109 Z3151 109),(R (R (R Z4966 u26 26) u87 87) u90 90)⟩,⟨Z996,(R u43 Z2244 43),Z3620,(R Z5474 u86 86)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R u113 Z2519 113),(R Z4032 u72 72),Z5677⟩⟩,⟨⟨⟨Z160,(R (R Z7326 u16 16) u80 80),Z160,Z160⟩,(R u113 (R u65 Z1720 65) 113),Z2875,Z4612⟩,⟨Z615,Z2069,(R u126 Z3302 126),Z4999⟩,⟨Z1028,(R u107 Z2276 107),Z3719,(R Z5525 u87 87)⟩,⟨Z1409,(R u49 Z2578 49),(R Z4200 u87 87),(R (R Z6278 u16 16) u80 80)⟩⟩,⟨⟨⟨Z310,(R (R (R (R Z7362 u16 16) u31 31) u80 80) u94 94),Z310,Z310⟩,(R u107 Z1827 107),(R Z2996 u90 90),(R (R Z4806 u72 72) u86 86)⟩,⟨Z767,(R u109 (R u107 Z2141 107) 109),Z3399,(R (R Z5241 u26 26) u90 90)⟩,⟨Z1104,(R u109 Z2325 109),Z3800,(R (R Z5593 u26 26) u90 90)⟩,⟨Z1447,Z2659,(R (R (R Z4320 u26 26) u86 86) u90 90),Z6664⟩⟩,⟨⟨⟨(R u65 Z440 65),Z7399,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1890,(R Z3073 u64 64),(R (R (R Z4832 u26 26) u72 72) u90 90)⟩,⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R u43 Z2223 43),Z3500,(R (R (R Z5431 u26 26) u86 86) u90 90)⟩,⟨Z1207,(R (R Z2484 u80 80) u110 110),Z3881,(R (R Z5618 u26 26) u90 90)⟩,⟨(R Z1515 u94 94),(R u113 Z2725 113),(R (R Z4432 u26 26) u90 90),(R Z6877 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1658,(R (R Z2837 u87 87) u127 127),Z4520⟩,⟨⟨(R u107 Z557 107),(R Z7629 u64 64),(R u107 Z557 107),(R u107 Z557 107)⟩,Z2046,(R u126 Z3195 126),(R Z4973 u87 87)⟩,⟨Z1002,(R u43 Z2248 43),Z3641,(R Z5491 u86 86)⟩,⟨Z1293,(R u49 Z2524 49),(R Z4064 u86 86),(R (R Z6108 u16 16) u80 80)⟩⟩,⟨⟨⟨Z176,(R (R (R Z7331 u16 16) u64 64) u80 80),Z176,Z176⟩,(R Z1754 u38 38),(R u49 Z2902 49),Z4696⟩,⟨(R u109 (R u78 Z648 78) 109),Z2080,(R u126 Z3306 126),(R Z5211 u86 86)⟩,⟨Z1038,(R u45 Z2298 45),Z3758,(R Z5552 u87 87)⟩,⟨Z1418,(R u113 Z2603 113),Z4208,(R (R (R Z6290 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R (R (R Z7366 u16 16) u80 80) u94 94),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,Z1847,(R u63 (R u43 Z3011 43) 63),(R (R Z4814 u72 72) u87 87)⟩,⟨(R Z775 u80 80),Z2178,Z3434,Z5255⟩,⟨Z1113,(R u109 (R u107 Z2409 107) 109),Z3830,(R (R Z5599 u26 26) u90 90)⟩,⟨Z1457,Z2666,(R (R (R Z4372 u26 26) u87 87) u90 90),(R (R (R Z6770 u16 16) u80 80) u94 94)⟩⟩,⟨⟨⟨Z474,Z7429,Z474,Z474⟩,(R u109 Z1930 109),Z3099,(R Z4846 u72 72)⟩,⟨Z960,(R u107 Z2227 107),Z3555,(R (R (R Z5436 u26 26) u86 86) u90 90)⟩,⟨Z1211,(R u113 Z2506 113),Z3885,(R (R Z5622 u26 26) u90 90)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R u126 Z2762 126),(R (R Z4444 u26 26) u90 90),(R (R Z7062 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z7307 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1673 u94 94),Z2847,Z4544⟩,⟨⟨(R Z587 u16 16),(R Z7762 u64 64),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2055,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z4980 u26 26) u90 90)⟩,⟨Z1008,(R u43 Z2252 43),Z3656,(R (R (R Z5511 u26 26) u87 87) u90 90)⟩,⟨(R Z1305 u90 90),(R u113 Z2550 113),Z4076,(R (R Z6242 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z7337 u16 16) u80 80),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R Z1781 u66 66),Z2946,(R (R (R Z4738 u26 26) u72 72) u90 90)⟩,⟨(R u78 (R u70 Z702 70) 78),(R u102 Z2087 102),Z3310,(R Z5219 u86 86)⟩,⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R u45 Z2306 45),Z3762,(R Z5574 u87 87)⟩,⟨Z1423,Z2626,Z4236,Z6334⟩⟩,⟨⟨⟨Z372,(R (R (R Z7373 u16 16) u31 31) u80 80),Z372,Z372⟩,Z1866,(R u107 Z3033 107),(R (R Z4821 u72 72) u87 87)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z2202 u110 110),Z3460,(R (R Z5342 u26 26) u90 90)⟩,⟨Z1164,Z2446,Z3860,(R (R Z5604 u26 26) u90 90)⟩,⟨(R Z1463 u90 90),Z2674,(R Z4404 u87 87),Z6779⟩⟩,⟨⟨⟨(R u78 Z498 78),(R Z7464 u31 31),(R u78 Z498 78),(R u78 Z498 78)⟩,(R u102 (R u70 Z1985 70) 102),Z3103,Z4934⟩,⟨Z986,(R u107 Z2232 107),Z3599,(R (R (R Z5440 u26 26) u86 86) u90 90)⟩,⟨Z1218,(R u113 Z2511 113),(R Z3984 u72 72),(R (R Z5635 u26 26) u90 90)⟩,⟨Z1604,(R u126 (R u102 Z2774 102) 126),(R (R Z4451 u26 26) u90 90),(R Z7087 u31 31)⟩⟩⟩,⟨⟨⟨⟨Z152,(R (R Z7320 u16 16) u80 80),Z152,Z152⟩,Z1678,(R Z2865 u64 64),Z4576⟩,⟨⟨(R Z591 u16 16),(R (R Z7786 u64 64) u94 94),(R Z591 u16 16),(R Z591 u16 16)⟩,Z2059,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),(R (R Z4985 u26 26) u90 90)⟩,⟨Z1021,(R u107 Z2272 107),Z3688,(R (R (R Z5516 u26 26) u87 87) u90 90)⟩,⟨(R Z1383 u31 31),(R u113 Z2555 113),Z4100,(R (R (R Z6258 u16 16) u80 80) u94 94)⟩⟩,⟨⟨⟨Z303,(R (R (R Z7342 u16 16) u64 64) u80 80),Z303,Z303⟩,Z1807,(R u126 Z2983 126),(R (R (R (R Z4800 u26 26) u72 72) u86 86) u90 90)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u45 (R u43 Z2103 43) 45),Z3357,(R (R Z5236 u26 26) u90 90)⟩,⟨Z1097,(R u45 Z2310 45),Z3773,(R (R Z5588 u26 26) u90 90)⟩,⟨Z1433,Z2648,Z4268,Z6478⟩⟩,⟨⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z7389 u16 16) u80 80),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,Z1884,(R Z3047 u127 127),(R (R (R Z4827 u26 26) u72 72) u90 90)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u43 Z2212 43),Z3467,(R (R (R (R Z5418 u26 26) u86 86) u87 87) u90 90)⟩,⟨Z1201,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3866,(R (R Z5611 u26 26) u90 90)⟩,⟨Z1475,Z2680,(R (R Z4424 u26 26) u90 90),Z6794⟩⟩,⟨⟨⟨(R u43 Z522 43),Z7507,(R u43 Z522 43),(R u43 Z522 43)⟩,(R Z2017 u47 47),(R u126 (R u109 Z3137 109) 126),(R Z4957 u86 86)⟩,⟨Z992,(R u107 Z2240 107),Z3616,(R Z5451 u86 86)⟩,⟨Z1245,(R u113 Z2515 113),(R Z4004 u72 72),(R (R Z5643 u26 26) u90 90)⟩,⟨(R (R Z1622 u87 87) u127 127),(R u63 Z2801 63),(R (R Z4455 u26 26) u90 90),Z7115⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16132 ok16132)
