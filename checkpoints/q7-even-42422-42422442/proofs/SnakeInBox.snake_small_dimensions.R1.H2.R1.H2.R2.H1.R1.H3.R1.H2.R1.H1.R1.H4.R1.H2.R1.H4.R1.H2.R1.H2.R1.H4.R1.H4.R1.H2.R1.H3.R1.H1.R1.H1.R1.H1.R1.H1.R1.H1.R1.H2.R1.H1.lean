import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s15143 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 8855392018564662329398) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 8120623145) (lf 132506789388489) (lf 123154966773776)) (node (node (lf 112159649513604) (lf 9150666034429723279432) (lf 112159649513604) (lf 112159649513604)) (lf 8560262138234951729288) (lf 1085498367650955440) (lf 109961363914776)) (node (node (lf 12282224791) (lf 127554758180906) (lf 12282224791) (lf 12282224791)) (lf 132505178579089) (lf 14093884496544902529086) (lf 139648580960286)) (node (lf 1400875) (lf 794717) (lf 3424599) (lf 139650862661696))) (node (node (node (lf 13221601413) (lf 116561923440716) (lf 13221601413) (lf 13221601413)) (lf 35738356211743) (lf 16040943819) (lf 9371765723749927010320)) (node (node (lf 44533509398541) (lf 7674476113383164837896) (lf 44533509398541) (lf 44533509398541)) (lf 100344237589254090412032012) (lf 16980418773) (lf 7527172385566955733016)) (node (node (lf 156132396138508) (lf 6494001601647080685604) (lf 156132396138508) (lf 156132396138508)) (lf 974871) (lf 3293461) (lf 9150512888952648220702)) (node (lf 1351139265060569100) (lf 193520556802136) (lf 3211625) (lf 138552290541646))) (node (node (node (lf 79791760605869319544422404) (lf 131956428636256) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12953575601) (lf 1135039063399416036) (lf 8855337954478412857360)) (node (node (lf 10403094675) (lf 129751768203276) (lf 10403094675) (lf 10403094675)) (lf 131405532717199) (lf 16712130791) (lf 7084306415907579953182)) (node (node (lf 855771350710796430) (lf 8707664940288851722288) (lf 855771350710796430) (lf 855771350710796430)) (lf 6510288921) (lf 3227955) (lf 7527172394363048755240)) (node (lf 133053122248883) (lf 7315726437) (lf 3473789) (lf 7600878312461798129716))) (node (node (node (lf 9597722763) (lf 8855355995265201438784) (lf 9597722763) (lf 9597722763)) (lf 15503843527) (lf 1080995317913796814) (lf 9297915701458217795608)) (node (node (lf 954846693886673028) (lf 6493992585651732906004) (lf 954846693886673028) (lf 954846693886673028)) (lf 53331750395921) (lf 17114816755) (lf 7379508364282998194206)) (node (lf 3288670247) (lf 761883) (lf 3375437) (lf 136351656640566)) (node (lf 4228309015) (lf 16040911047) (lf 9297843639466133225488) (lf 113261912113206)))) (node (node (node (node (lf 1138823) (lf 136352327729216) (lf 1138823) (lf 1138823)) (lf 8120606745) (lf 136905372803273) (lf 139647641436176)) (node (node (lf 43432789794827) (lf 9372081006510169096264) (lf 43432789794827) (lf 43432789794827)) (lf 13893214411) (lf 16846315699) (lf 123155503644696)) (node (node (lf 10330573011789929414664) (lf 129754184122416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 132506252353681) (lf 140204243271870) (lf 7822284265248361283614)) (node (lf 15704875146) (lf 8389369933) (lf 3391835) (lf 136352864600136))) (node (node (node (lf 2617319431) (lf 138552156323916) (lf 2617319431) (lf 2617319431)) (lf 1432213955031851062) (lf 9224444023324234301610) (lf 113259361976336)) (node (node (lf 10035389090457605734408) (lf 7674728314962298044424) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 100344827939109294114897932) (lf 1135043461781422292) (lf 9150485864056349065240)) (node (node (lf 1279072873453092876) (lf 8707628904894762926116) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 1777815) (lf 3391773) (lf 9298239963929923944478)) (node (lf 7583834161) (lf 123709823844560) (lf 3252619) (lf 139652204838996))) (node (node (node (lf 92918464454789) (lf 136355548954736) (lf 92918464454789) (lf 92918464454789)) (lf 55531042054213) (lf 1135039063399366860) (lf 9298077826646756917264)) (node (node (lf 1677893651) (lf 8707601870102859120652) (lf 1677893651) (lf 1677893651)) (lf 1071970524325265550) (lf 17114783927) (lf 9297915704756752678942)) (node (node (lf 125355601207428) (lf 114362363281476) (lf 125355601207428) (lf 125355601207428)) (lf 15101272277) (lf 3350935) (lf 9298275998224501112872)) (node (lf 3557187605) (lf 15638241477) (lf 3383707) (lf 112162266251316))) (node (node (node (lf 13624270987) (lf 9298086860234290741312) (lf 13624270987) (lf 13624270987)) (lf 57729259970569) (lf 1974385) (lf 109961363914776)) (node (node (lf 1237015) (lf 6567833605142233874452) (lf 1237015) (lf 1237015)) (lf 62127843385361) (lf 208915598884972) (lf 9297969747952281223198)) (node (lf 3288670217) (lf 1558312547454107674) (lf 3359055) (lf 1671244)) (node (lf 105015642742935) (lf 1908841) (lf 86871082516496) (lf 136351656640566)))) (node (node (node (node (lf 1089541) (lf 113263120072776) (lf 1089541) (lf 1089541)) (lf 11511308763640348606488) (lf 8855486620552901755048) (lf 7527082309176361648144)) (node (node (lf 113810124972175) (lf 9371873843126332932172) (lf 113810124972175) (lf 113810124972175)) (lf 1679437) (lf 16980533461) (lf 139648178307096)) (node (node (lf 972861642219094152) (lf 1556542) (lf 972861642219094152) (lf 972861642219094152)) (lf 12544200349672429617172) (lf 3318163) (lf 8855337962174994251806)) (node (lf 7315267627) (lf 15101305037) (lf 3408225) (lf 116561923440716))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (lf 140200551833759) (lf 8389533805) (lf 136349106503696)) (node (node (lf 114908697043081) (lf 6493920523659648335884) (lf 114908697043081) (lf 114908697043081)) (lf 8707854109071898132620) (lf 1135040162306883764) (lf 8855355973274968883224)) (node (node (lf 1288063580369010710) (lf 96768029491236) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 135254427353238) (lf 3522845) (lf 139649252048936)) (node (lf 106114751733905) (lf 1594336947366314084) (lf 3449251) (lf 139653010145376))) (node (node (node (lf 110512261243017) (lf 139654620758136) (lf 110512261243017) (lf 110512261243017)) (lf 1026937276964864197) (lf 69826438291535) (lf 9372080975723843518480)) (node (node (lf 5704425477) (lf 8707655913298387664908) (lf 5704425477) (lf 5704425477)) (lf 44535523155985) (lf 136905708339416) (lf 109961766567966)) (node (node (lf 127005875314855) (lf 129757942218856) (lf 127005875314855) (lf 127005875314855)) (lf 15101272265) (lf 3506497) (lf 112162266251316)) (node (lf 1482931) (lf 1876165) (lf 3539327) (lf 7527172400960118521908))) (node (node (node (lf 139277) (lf 9298239982621621616704) (lf 139277) (lf 139277)) (lf 99135754527527676485861384) (lf 13577312605488242360368) (lf 138548666662936)) (node (node (lf 2080563207) (lf 129753378816036) (lf 2080563207) (lf 2080563207)) (lf 123709085573321) (lf 208915598770268) (lf 9297978755151535980574)) (node (lf 128104447402121) (lf 2056395) (lf 3375445) (lf 1966192)) (node (lf 4362526773) (lf 66527500509225) (lf 8264898028930557345808) (lf 7527136373262611120182)))) (node (node (node (node (lf 11074084997) (lf 136352864600136) (lf 11074084997) (lf 11074084997)) (lf 2064576) (lf 16040960235) (lf 7084369458605781860368)) (node (node (lf 927828394254614662) (lf 9298239990318203011150) (lf 927828394254614662) (lf 927828394254614662)) (lf 44535388872717) (lf 16980582581) (lf 7822284261949826400280)) (node (node (lf 253979) (lf 129757942218856) (lf 253979) (lf 253979)) (lf 974937) (lf 3375377) (lf 7600977379558972555294)) (node (lf 3288637453) (lf 16980353229) (lf 3514795) (lf 139651667968076))) (node (node (node (lf 7305658333200028598407) (lf 123159530176596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1144019871287656606) (lf 139104396091621) (lf 7527136352371890192400)) (node (node (lf 936845489248256140) (lf 93467883945996) (lf 936845489248256140) (lf 936845489248256140)) (lf 12322785372643846045710) (lf 8121147447) (lf 9371873814539030609944)) (node (node (lf 87421510402190) (lf 6567833617236861780010) (lf 87421510402190) (lf 87421510402190)) (lf 8120901717) (lf 3490079) (lf 123156577386536)) (node (lf 131953274978448) (lf 1925351) (lf 3375485) (lf 139654620758136))) (node (node (node (lf 7379454317793297612932) (lf 7822320312737077985344) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1026937276964839556) (lf 132507192058063) (lf 7600770210677578252312)) (node (node (lf 117108257235091) (lf 93468420816916) (lf 117108257235091) (lf 117108257235091)) (lf 62128917192783) (lf 8523833451) (lf 136350046027806)) (node (lf 1035927981128999046) (lf 14564270233) (lf 3342661) (lf 1490998)) (node (lf 1482917) (lf 16040927463) (lf 7379382255796850196496) (lf 9298077846437966217268))) (node (node (node (lf 630797) (lf 9298077857433082495048) (lf 630797) (lf 630797)) (lf 128107668971721) (lf 132507057856689) (lf 7084369463003828371480)) (node (node (lf 10268893319) (lf 129753513033766) (lf 10268893319) (lf 10268893319)) (lf 123709085556937) (lf 1720444884832141422) (lf 123155906297886)) (node (lf 792726454291169416) (lf 1810525) (lf 3490133) (lf 112163071557696)) (node (lf 4362526761) (lf 132506789404841) (lf 1179664) (lf 8265042165009354391606))))) (node (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (lf 8120623129) (lf 132506789388457) (lf 131951059927056)) (node (node (lf 112159850864772) (lf 9298239987019668127816) (lf 112159850864772) (lf 112159850864772)) (lf 8560262142083443769480) (lf 1085497268139327664) (lf 112160387203096)) (node (node (lf 12282159239) (lf 129753781469226) (lf 12282159239) (lf 12282159239)) (lf 132506252353737) (lf 140204511772910) (lf 7379562407478526738462)) (node (lf 1400970) (lf 6241820749) (lf 3473751) (lf 112163608428616))) (node (node (node (lf 11074183301) (lf 123158993305676) (lf 11074183301) (lf 11074183301)) (lf 69823350956087) (lf 16040943787) (lf 105562780467216)) (node (node (lf 10035389073414974177288) (lf 93467615510536) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 100344827885064449117683724) (lf 16980418741) (lf 7600959361861928157208)) (node (node (lf 1279072873453092876) (lf 8560036937906308562980) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 1540295949652901910) (lf 3408153) (lf 9298086841542593069086)) (node (lf 1450033) (lf 193520556802128) (lf 3342697) (lf 139651802185806))) (node (node (node (lf 84122371432583) (lf 136354475212896) (lf 84122371432583) (lf 84122371432583)) (lf 12953567408) (lf 1080994218402152652) (lf 9298059812248247402512)) (node (node (lf 12013707411) (lf 1146892) (lf 12013707411) (lf 12013707411)) (lf 131405532684431) (lf 16712130743) (lf 7379454321087469649950)) (node (node (lf 1351717) (lf 8707908134668730171440) (lf 1351717) (lf 1351717)) (lf 8120901705) (lf 3309875) (lf 9298059825442386935848)) (node (lf 133052988022930) (lf 7047258181) (lf 3506557) (lf 9297978767246163886132))) (node (node (node (lf 11476770955) (lf 9298077853035035983936) (lf 11476770955) (lf 11476770955)) (lf 1035941177416278150) (lf 1144046262788374734) (lf 100065759117336)) (node (node (lf 954862087250813074) (lf 8707601874500905631764) (lf 954862087250813074) (lf 954862087250813074)) (lf 62127843418129) (lf 17114816747) (lf 7527082316872943042590)) (node (lf 7046766631) (lf 1007691) (lf 3391821) (lf 138550679928886)) (node (lf 7986470967) (lf 16040911015) (lf 86871082516496) (lf 116560447045686)))) (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 4362412057) (lf 136905372803241) (lf 6715425569931664982032)) (node (node (lf 87420906365067) (lf 8855365009061525962828) (lf 87420906365067) (lf 87420906365067)) (lf 15772262603) (lf 16980582643) (lf 131951596797976)) (node (node (lf 84122707067016) (lf 1441840) (lf 84122707067016) (lf 84122707067016)) (lf 8855378520966094717072) (lf 1148555360443678910) (lf 8855301933377975222302)) (node (lf 15704875146) (lf 761933) (lf 3440987) (lf 138551887888456))) (node (node (node (lf 9597689991) (lf 139651667968076) (lf 9597689991) (lf 9597689991)) (lf 106115691372703) (lf 1941613) (lf 116557896908816)) (node (node (lf 79724190736521) (lf 78074720927756) (lf 79724190736521) (lf 79724190736521)) (lf 130306155323533) (lf 1135043461781422260) (lf 9298059816646293913624)) (node (node (lf 156136825323532) (lf 6567833613938326896676) (lf 156136825323532) (lf 156136825323532)) (lf 2023623) (lf 3440925) (lf 9298275992726942973982)) (node (lf 7583703057) (lf 15101296856) (lf 3375481) (lf 131956428636256))) (node (node (node (lf 92919001325701) (lf 138554572243056) (lf 92919001325701) (lf 92919001325701)) (lf 46734143692805) (lf 1957999) (lf 9371864802941729341456)) (node (node (lf 3556974613) (lf 90169349013516) (lf 3556974613) (lf 3556974613)) (lf 1712209) (lf 2039929) (lf 98966650126366)) (node (node (lf 125356406513796) (lf 8707908145663846449220) (lf 125356406513796) (lf 125356406513796)) (lf 14564368585) (lf 3375425) (lf 100067638165556)) (node (lf 3557072917) (lf 15638241445) (lf 3408255) (lf 113261777895476))) (node (node (node (lf 11476885643) (lf 8855392024062220468288) (lf 11476885643) (lf 11476885643)) (lf 99135754527527676485877828) (lf 62129856946281) (lf 112160387203096)) (node (node (lf 2080579607) (lf 8707655917696434176020) (lf 2080579607) (lf 2080579607)) (lf 62128917192721) (lf 208915598884956) (lf 100066161770526)) (node (lf 7046832169) (lf 1810635) (lf 3408207) (lf 1687630)) (node (lf 1107989974220161174) (lf 66528037642313) (lf 7084261372214724771856) (lf 138550679928886)))) (node (node (node (node (lf 872488965) (lf 116561655005256) (lf 872488965) (lf 872488965)) (lf 16980123829) (lf 9150634525732254580904) (lf 8264952072126085890064)) (node (node (lf 927820697673220230) (lf 9150666036628746534988) (lf 927820697673220230) (lf 927820697673220230)) (lf 59928551710789) (lf 16980533429) (lf 7379562404179991855128)) (node (node (lf 118757524684936) (lf 129755526299716) (lf 118757524684936) (lf 118757524684936)) (lf 1531274456747122708) (lf 3178761) (lf 9150485867354883948574)) (node (lf 2885984269) (lf 16980386013) (lf 3440993) (lf 131955086458956))) (node (node (node (lf 13355835527) (lf 136353267253326) (lf 13355835527) (lf 13355835527)) (lf 105565935550622) (lf 7584194637) (lf 138548129792016)) (node (node (lf 114910844559501) (lf 8707529812508821061644) (lf 114910844559501) (lf 114910844559501)) (lf 8707854107422429315212) (lf 1135043460841767092) (lf 9298077831044803428376)) (node (node (lf 1288063580369010702) (lf 8707664933691781955620) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 1777753) (lf 3359007) (lf 98967321215016)) (node (lf 132504104607913) (lf 1892581) (lf 3506553) (lf 136355548954736))) (node (node (node (lf 6198790635083801870468) (lf 139654889193596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 954875284611965060) (lf 140203907735787) (lf 86871619387416)) (node (node (lf 5704687637) (lf 96766418878476) (lf 5704687637) (lf 5704687637)) (lf 53331750412361) (lf 2056315) (lf 112160789856286)) (node (lf 100066833784966) (lf 16711950553) (lf 3522881) (lf 123157382692916)) (node (lf 12148170917) (lf 1876133) (lf 83572547584016) (lf 8265042163909842763828))) (node (node (node (lf 5167521805) (lf 9298276011418640646208) (lf 5167521805) (lf 5167521805)) (lf 128107132035271) (lf 13577312604388730732592) (lf 139648178307096)) (node (node (lf 3691241495) (lf 1343524) (lf 3691241495) (lf 3691241495)) (lf 132506252353743) (lf 2072813) (lf 105563719991326)) (node (lf 97318121808009) (lf 1663131) (lf 3391829) (lf 2031736)) (node (lf 3691421737) (lf 108807751488355205487820840) (lf 9371702673355143708688) (lf 7600923349557583544374)))) (node (node (node (node (lf 13221568645) (lf 138551887888456) (lf 13221568645) (lf 13221568645)) (lf 2064564) (lf 16846266603) (lf 7527091316375616405520)) (node (node (lf 1187857) (lf 9372081009808703979598) (lf 1187857) (lf 1187857)) (lf 59928820162573) (lf 16711983317) (lf 8855301930079440338968)) (node (node (lf 10671579283) (lf 1900648) (lf 10671579283) (lf 10671579283)) (lf 729111) (lf 3408145) (lf 8855355976573503766558)) (node (lf 7315267621) (lf 1843297) (lf 3539297) (lf 123159127523406))) (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 139650796011678) (lf 132507057823949) (lf 7600923328666862616592)) (node (node (lf 936845489248256136) (lf 96766418878476) (lf 936845489248256136) (lf 936845489248256136)) (lf 12322920481182758551566) (lf 8523800631) (lf 9298239960631389061144)) (node (node (lf 104464276209814) (lf 8707655929791062081578) (lf 104464276209814) (lf 104464276209814)) (lf 5973385241) (lf 3522847) (lf 138549740404776)) (node (lf 1080969475564830864) (lf 1990887) (lf 3391869) (lf 139654889193596))) (node (node (node (lf 7379454317793767399558) (lf 8855337980866691924032) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1630279) (lf 140203907735759) (lf 9297870665461944008728)) (node (node (lf 99516071190661) (lf 129752305074196) (lf 99516071190661) (lf 99516071190661)) (lf 62127843434513) (lf 17114833147) (lf 138549069316126)) (node (lf 126456052375686) (lf 16711884953) (lf 3375433) (lf 105565330604086)) (node (lf 1482901) (lf 16577798375) (lf 7526956208386795044880) (lf 9298167918430513791028))) (node (node (node (lf 112709673787525) (lf 9371864833728054919240) (lf 112709673787525) (lf 112709673787525)) (lf 128107132035209) (lf 132506789224625) (lf 7379517368183718068248)) (node (node (lf 12282175639) (lf 1359910) (lf 12282175639) (lf 12282175639)) (lf 132505178579145) (lf 1720444884832141374) (lf 131951999451166)) (node (lf 1044931881915957412) (lf 6510321749) (lf 3539285) (lf 116561118134336)) (node (lf 4362526745) (lf 136904835915977) (lf 109960827043856) (lf 9298059833138968330294))))) (node (node (node (node (node (lf 1138821) (lf 116561118134336) (lf 1138821) (lf 1138821)) (lf 4362510377) (lf 136904835899593) (lf 136349106503696)) (node (node (lf 1171471) (lf 9298276015816687157320) (lf 1171471) (lf 1171471)) (lf 1663051) (lf 1990835) (lf 113259898847256)) (node (node (lf 1253401) (lf 1392682) (lf 1253401) (lf 1253401)) (lf 123709085524113) (lf 140204511772862) (lf 7527136360068471586846)) (node (lf 1917099) (lf 8389369941) (lf 3490135) (lf 113263120072776))) (node (node (node (lf 13221666949) (lf 131955086458956) (lf 13221666949) (lf 13221666949)) (lf 69823350956063) (lf 16846250155) (lf 109960827043856)) (node (node (lf 10035389090457605750796) (lf 129751499767816) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 100344827939109294114947084) (lf 16980287669) (lf 8265042148516679974936)) (node (node (lf 156136825372692) (lf 6494019616045590200356) (lf 156136825372692) (lf 156136825372692)) (lf 1777863) (lf 3424537) (lf 9298113863140357341214)) (node (lf 7583703081) (lf 193520556769360) (lf 3457393) (lf 131955623329876))) (node (node (node (lf 92918464454791) (lf 138553498501216) (lf 92918464454791) (lf 92918464454791)) (lf 1613893) (lf 1135039063399416012) (lf 8855355968876922372112)) (node (node (lf 12013756563) (lf 6272631652368769122316) (lf 12013756563) (lf 12013756563)) (lf 1071971074416656582) (lf 17114783987) (lf 8855193846986918133790)) (node (node (lf 98967322140804) (lf 129754184122416) (lf 98967322140804) (lf 98967322140804)) (lf 5973286937) (lf 3211577) (lf 8855355982071061905448)) (node (lf 1482805) (lf 7315693637) (lf 3539325) (lf 105565196386356))) (node (node (node (lf 10403045515) (lf 7822347334334842257472) (lf 10403045515) (lf 10403045515)) (lf 1646665) (lf 1144046262788341966) (lf 1245208)) (node (node (lf 954862087049461892) (lf 6494019607249497178132) (lf 954862087049461892) (lf 954862087049461892)) (lf 62128917192777) (lf 2072701) (lf 7600869293167915466782)) (node (lf 3288670245) (lf 614427) (lf 3457357) (lf 1572928)) (node (lf 34638307680295) (lf 16577781927) (lf 6641539514444890226704) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 139650862661696) (lf 1204363) (lf 1204363)) (lf 8120705065) (lf 9150666052579048063176) (lf 98965710602256)) (node (node (lf 113809185431691) (lf 9150512914241415659596) (lf 113809185431691) (lf 113809185431691)) (lf 15772278987) (lf 16712098005) (lf 136349643374616)) (node (node (lf 972861642219094152) (lf 129754318340146) (lf 972861642219094152) (lf 972861642219094152)) (lf 1744981) (lf 3162371) (lf 9298023791147809767454)) (node (lf 3288686629) (lf 1024093) (lf 3318163) (lf 139651399532616))) (node (node (node (lf 11208302727) (lf 116562057658446) (lf 11208302727) (lf 11208302727)) (lf 140200686117047) (lf 68727060930661) (lf 123154966773776)) (node (node (lf 114908697059469) (lf 81373255860236) (lf 114908697059469) (lf 114908697059469)) (lf 8707854109071898132676) (lf 1135043461781291188) (lf 9371846792941266337816)) (node (node (lf 1302559) (lf 8560081973902582349860) (lf 1302559) (lf 1302559)) (lf 1630359) (lf 3473693) (lf 1376296)) (node (lf 35737416572945) (lf 15101296848) (lf 3408249) (lf 136354475212896))) (node (node (node (lf 92919001391241) (lf 139654083887216) (lf 92919001391241) (lf 92919001391241)) (lf 11953940561512800755716) (lf 69826572574799) (lf 9298113855443775946768)) (node (node (lf 5704458261) (lf 6494019602851450667020) (lf 5704458261) (lf 5704458261)) (lf 44535523156041) (lf 8121147497) (lf 1294366)) (node (node (lf 10847144912192706764806) (lf 129755526299716) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 16711885013) (lf 3408193) (lf 1474612)) (node (lf 12148170917) (lf 1941733) (lf 3441023) (lf 123157382692916))) (node (node (node (lf 13624500363) (lf 9298113881832055013440) (lf 13624500363) (lf 13624500363)) (lf 99135164195684672269221896) (lf 13577312605488510992432) (lf 113259898847256)) (node (node (lf 3691192343) (lf 93469494558756) (lf 3691192343) (lf 3691192343)) (lf 123709085573325) (lf 1711436586065690716) (lf 7084369466302363254814)) (node (lf 97318121824421) (lf 2056413) (lf 3440975) (lf 1736788)) (node (lf 1107986125593821334) (lf 66528037642281) (lf 7379409277394614468624) (lf 139650191573046)))) (node (node (node (node (lf 9463472261) (lf 123158724870216) (lf 9463472261) (lf 9463472261)) (lf 1573044) (lf 9150666052579047833768) (lf 9297969740255699828752)) (node (node (lf 927828394321764490) (lf 9298239989218691383372) (lf 927828394321764490) (lf 927828394321764490)) (lf 42336231399437) (lf 16980582629) (lf 7527136356769936703512)) (node (node (lf 118757524668552) (lf 1605700) (lf 118757524668552) (lf 118757524668552)) (lf 14295802005) (lf 3211529) (lf 9298059819944828796958)) (node (lf 7315218469) (lf 14832804045) (lf 3473761) (lf 136353133035596))) (node (node (node (lf 11208417415) (lf 138552290541646) (lf 11208417415) (lf 11208417415)) (lf 139650863194294) (lf 8389501005) (lf 139647641436176)) (node (node (lf 792713258540826760) (lf 90169349013516) (lf 792713258540826760) (lf 792713258540826760)) (lf 8707854109071898083468) (lf 2023543) (lf 8855364980474223640600)) (node (node (lf 1288063580368977934) (lf 129753378816036) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 6510288981) (lf 3408159) (lf 8264952085320225423400)) (node (lf 132503030800529) (lf 1925349) (lf 3187075) (lf 138554572243056))) (node (node (node (lf 7379382255801213173892) (lf 7527172407557188288576) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1026932878649892996) (lf 132507192090831) (lf 7084261376612771282968)) (node (node (lf 83418980840614172431630340) (lf 114358605185036) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 62127843434569) (lf 8523849851) (lf 123155906297886)) (node (lf 126456052383911) (lf 15101272217) (lf 3547567) (lf 131953475846196)) (node (lf 12148170901) (lf 7449944167) (lf 83572547584016) (lf 7600977391653600460852))) (node (node (node (lf 5167521805) (lf 9372081002112122585152) (lf 5167521805) (lf 5167521805)) (lf 114912455598217) (lf 132507192107217) (lf 9297969744653746339864)) (node (node (lf 10268893331) (lf 93469628776486) (lf 10268893331) (lf 10268893331)) (lf 123709085573265) (lf 2072797) (lf 109961766567966)) (node (lf 128104984289445) (lf 2056347) (lf 3424597) (lf 2064508)) (node (lf 3691421721) (lf 108807456308923179341512744) (lf 98965710602256) (lf 7822284278442500816950)))) (node (node (node (node (lf 10000375941) (lf 139651399532616) (lf 10000375941) (lf 10000375941)) (lf 16913006772) (lf 15906726059) (lf 7822239221555506102288)) (node (node (lf 26939175854093) (lf 9372081028500401651824) (lf 26939175854093) (lf 26939175854093)) (lf 59928551661581) (lf 16711983285) (lf 9298023787849274884120)) (node (node (lf 10671579275) (lf 1933420) (lf 10671579275) (lf 10671579275)) (lf 974919) (lf 3457297) (lf 9298077834343338311710)) (node (lf 7315267597) (lf 1585320401323098192) (lf 3195235) (lf 131955220676686))) (node (node (node (lf 40133852274697) (lf 136353669906516) (lf 40133852274697) (lf 40133852274697)) (lf 1581121) (lf 139104396091597) (lf 9298023783451228373008)) (node (node (lf 936845489248239752) (lf 107761535320076) (lf 936845489248239752) (lf 936845489248239752)) (lf 12322920481182758518798) (lf 16712130803) (lf 9372026936926361485336)) (node (node (lf 104464276209806) (lf 8707664936990316838954) (lf 104464276209806) (lf 104464276209806)) (lf 6510288969) (lf 3162407) (lf 139649252048936)) (node (lf 1378131176279400466) (lf 1990891) (lf 3416479) (lf 100067638165556))) (node (node (node (lf 7379454317793767399556) (lf 9298059838636526469184) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 5302198343) (lf 140203773485263) (lf 92369177608216)) (node (node (lf 117110136316053) (lf 1212436) (lf 117110136316053) (lf 117110136316053)) (lf 62127843418185) (lf 16980599027) (lf 139648580960286)) (node (lf 1384489) (lf 761931) (lf 3408201) (lf 123157516910646)) (node (lf 12148056213) (lf 15638257863) (lf 7600743184681767469072) (lf 109963377180726))) (node (node (node (lf 79174300680324) (lf 9150512912042392404040) (lf 79174300680324) (lf 79174300680324)) (lf 8560262142083443769540) (lf 1085498367919587504) (lf 7527091320773662916632)) (node (node (lf 10671546515) (lf 96768432144426) (lf 10671546515) (lf 10671546515)) (lf 132506252353741) (lf 1720444884832075838) (lf 136350046027806)) (node (lf 1044931881915957384) (lf 6510321741) (lf 3359063) (lf 136352327729216)) (node (lf 8120705079) (lf 136904835915945) (lf 112159850332176) (lf 9371846809433940754486))))) (node (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 8120606761) (lf 136904835899561) (lf 138548129792016)) (node (node (lf 43432789811215) (lf 9372062992111659581512) (lf 43432789811215) (lf 43432789811215)) (lf 5302231115) (lf 16577880243) (lf 116558433779736)) (node (node (lf 1677893641) (lf 97868346441776) (lf 1677893641) (lf 1677893641)) (lf 132505178546321) (lf 140204511707326) (lf 7600923336363444011038)) (node (lf 15704875146) (lf 761941) (lf 3359067) (lf 131954818023496))) (node (node (node (lf 13221798021) (lf 136353133035596) (lf 13221798021) (lf 13221798021)) (lf 69823216672799) (lf 15772246187) (lf 112159850332176)) (node (node (lf 10035389090457605750792) (lf 1114120) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 100344827939107644646129676) (lf 15369674933) (lf 8855337958876459368472)) (node (node (lf 156136825372684) (lf 6567806592340562624548) (lf 156136825372684) (lf 156136825372684)) (lf 2023641) (lf 3375389) (lf 9150666011339979096094)) (node (lf 4362477585) (lf 123709823844560) (lf 3482023) (lf 136353669906516))) (node (node (node (lf 84122371432581) (lf 139653010145376) (lf 84122371432581) (lf 84122371432581)) (lf 46734412161093) (lf 1135037413930598604) (lf 9150503874056812068880)) (node (node (lf 1220629) (lf 6493992581253686394892) (lf 1220629) (lf 1220629)) (lf 936862535504150670) (lf 17114783975) (lf 9150341752166807830558)) (node (node (lf 125356406538405) (lf 127556100358206) (lf 125356406538405) (lf 125356406538405)) (lf 8120901657) (lf 3244351) (lf 9298239969427482083368)) (node (lf 3557187621) (lf 1908965) (lf 3359103) (lf 109963242962996))) (node (node (node (lf 11476787339) (lf 8855365002464456196160) (lf 11476787339) (lf 11476787339)) (lf 57729259987013) (lf 1144045712696983758) (lf 105563317338136)) (node (node (lf 954862087250813060) (lf 8707628896098669903892) (lf 954862087250813060) (lf 954862087250813060)) (lf 53331750363153) (lf 1711436586065690716) (lf 7822230222052832739358)) (node (lf 7046766629) (lf 1007643) (lf 3490125) (lf 1638472)) (node (lf 105015642841255) (lf 15503777959) (lf 6715326490739862650896) (lf 131953610063926)))) (node (node (node (node (lf 80273610948740) (lf 112163608428616) (lf 80273610948740) (lf 80273610948740)) (lf 8120705049) (lf 9150666052579048063144) (lf 7379508356586416799760)) (node (node (lf 87420906365063) (lf 9298086866831360507980) (lf 87420906365063) (lf 87420906365063)) (lf 1053955576194228362) (lf 16712097973) (lf 138548666662936)) (node (node (lf 118757524684948) (lf 1458226) (lf 118757524684948) (lf 118757524684948)) (lf 1531274456747122756) (lf 3293443) (lf 9371810767442782191646)) (node (lf 3288686605) (lf 15101305045) (lf 3375457) (lf 113263388508236))) (node (node (node (lf 13355786375) (lf 123159127523406) (lf 13355786375) (lf 13355786375)) (lf 140200686117023) (lf 68727060930637) (lf 131951059927056)) (node (node (lf 114908697059465) (lf 6272559594774731063308) (lf 114908697059465) (lf 114908697059465)) (lf 8707800064226900869260) (lf 1117025763797401780) (lf 7600977376260437671960)) (node (node (lf 1288046537603203086) (lf 8707655926492527198244) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 2023575) (lf 3490077) (lf 109962437656616)) (node (lf 62126769446929) (lf 15101264080) (lf 3424633) (lf 138553498501216))) (node (node (node (lf 110511187435657) (lf 138555109113976) (lf 110511187435657) (lf 110511187435657)) (lf 117111747322053) (lf 69826438324303) (lf 9298239956233342550032)) (node (node (lf 46732801155093) (lf 8707628891700623392780) (lf 46732801155093) (lf 46732801155093)) (lf 62127843434573) (lf 1693419988264484952) (lf 105563719991326)) (node (node (lf 100616656707719) (lf 129756331606096) (lf 100616656707719) (lf 100616656707719)) (lf 14564368537) (lf 3473729) (lf 105565196386356)) (node (lf 12148170901) (lf 15906676901) (lf 3506559) (lf 138550545711156))) (node (node (node (lf 1155085) (lf 9371900858127027437632) (lf 1155085) (lf 1155085)) (lf 99135754527527676485877768) (lf 13577312605488510795824) (lf 136349643374616)) (node (node (lf 2080563219) (lf 96768029491236) (lf 2080563219) (lf 2080563219)) (lf 132505178595533) (lf 1711436586065690716) (lf 7527091324072197799966)) (node (lf 97318121824393) (lf 1810587) (lf 3457359) (lf 1835104)) (node (lf 1107989974220062870) (lf 62129453998121) (lf 9297870661063897497616) (lf 7379562420672666271798)))) (node (node (node (node (lf 10000343173) (lf 131954818023496) (lf 10000343173) (lf 10000343173)) (lf 16913006772) (lf 9150666052578913616040) (lf 100065222246416)) (node (node (lf 927828394321764486) (lf 9372026965513663807564) (lf 927828394321764486) (lf 927828394321764486)) (lf 59928820162629) (lf 16980582613) (lf 7600923333064909127704)) (node (node (lf 1269787) (lf 1704016) (lf 1269787) (lf 1269787)) (lf 990910679573102740) (lf 3326217) (lf 9371846796239801221150)) (node (lf 7315218445) (lf 16980353237) (lf 3490145) (lf 138552156323916))) (node (node (node (lf 13356032135) (lf 139651802185806) (lf 13356032135) (lf 13356032135)) (lf 139650863194270) (lf 139104396091627) (lf 7379562399781945344016)) (node (node (lf 7674638247921714299016) (lf 91268860657676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12322920481182758551622) (lf 8523817079) (lf 9298086838244058185752)) (node (node (lf 10551816850382935736334) (lf 8560081975002093977638) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 5973385289) (lf 3440927) (lf 100066832859176)) (node (lf 132504104607889) (lf 1990885) (lf 3219847) (lf 139654083887216))) (node (node (node (lf 7379454313395251101828) (lf 7600959383852160712768) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1026937276696404100) (lf 140203907735783) (lf 7379409281792660979736)) (node (node (lf 99516071190675) (lf 129751768203276) (lf 99516071190675) (lf 99516071190675)) (lf 44535523123217) (lf 8523833459) (lf 131951999451166)) (node (lf 126455112851590) (lf 16711885001) (lf 3195205) (lf 139650057355316)) (node (lf 12148056213) (lf 7047274535) (lf 7084234350616960499728) (lf 8265060178308352278580))) (node (node (node (lf 106501) (lf 8855355999663247949896) (lf 106501) (lf 106501)) (lf 128106595131529) (lf 132507192074449) (lf 100065759117336)) (node (node (lf 10671562903) (lf 127554489745446) (lf 10671562903) (lf 10671562903)) (lf 132505178595473) (lf 2089087) (lf 112160789856286)) (node (lf 128104447385737) (lf 137453719077018) (lf 3473749) (lf 2080894)) (node (lf 8120623157) (lf 136905372803303) (lf 100065222246416) (lf 9298023804341949300790)))) (node (node (node (node (lf 11074117765) (lf 113263388508236) (lf 11074117765) (lf 11074117765)) (lf 1564735) (lf 16846282987) (lf 9297978747454954586128)) (node (node (lf 44531361898505) (lf 76974940848136) (lf 44531361898505) (lf 44531361898505)) (lf 100344827939109294114947140) (lf 16711852213) (lf 9371810764144247308312)) (node (node (lf 86871821664394) (lf 1949806) (lf 86871821664394) (lf 86871821664394)) (lf 581655) (lf 3522833) (lf 9371864810638310735902)) (node (lf 7315169293) (lf 1585320401323098192) (lf 3309923) (lf 136353267253326))) (node (node (node (lf 40134926016521) (lf 139652204838996) (lf 40134926016521) (lf 40134926016521)) (lf 175926223028272) (lf 9298240007368016167116) (lf 7600959357463881646096)) (node (node (lf 3422724115) (lf 127552744914956) (lf 3422724115) (lf 3422724115)) (lf 131405666967695) (lf 17114800375) (lf 92369580261406)) (node (node (lf 104464276177038) (lf 129753781469226) (lf 104464276177038) (lf 104464276177038)) (lf 8120967257) (lf 3457325) (lf 7822284270745919422504)) (node (lf 100067639189650) (lf 133056612319460) (lf 3441021) (lf 7527091336166825705524))) (node (node (node (lf 2885787659) (lf 7600977398250670227520) (lf 2885787659) (lf 2885787659)) (lf 13893181639) (lf 140203773452495) (lf 7084306412609045069848)) (node (node (lf 810731505810817156) (lf 6272631656766815633428) (lf 810731505810817156) (lf 810731505810817156)) (lf 44535388905489) (lf 16980599019) (lf 6715425577628246376478)) (node (lf 2751782949) (lf 1007709) (lf 3424585) (lf 131953610063926)) (node (lf 1499191) (lf 15638257831) (lf 8855121781696298680336) (lf 112162400469046))) (node (node (node (lf 112159850864778) (lf 9371873840927309676616) (lf 112159850864778) (lf 112159850864778)) (lf 7969930299079227113608) (lf 1085498367919390896) (lf 105563317338136)) (node (node (lf 10671546503) (lf 107763548586026) (lf 10671546503) (lf 10671546503)) (lf 123709085556881) (lf 1720444884563640382) (lf 138549069316126)) (node (lf 1044931881915941000) (lf 8389402717) (lf 3408215) (lf 138551351017536)) (node (lf 3691323417) (lf 136905372803301) (lf 116557896908816) (lf 7822338321638029361206))))))
set_option maxRecDepth 524288 in
private def p15143 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa1c15b45b1889a0ada2d7c01700360c5a017c02f0661169e167842f053e0adc2b48560891b12344d140d9869e03622d1c35b14bd167e1c389f48b3b0e345024599871a265a2c2c5990b0914be2cc852e8b1316dc2c445578b6e155a2b2c5a70ac914fe2d3853e8a3b169c28e45818b6216022c5c5b10b5d160e2de85828ac716f42b145878b92161a2a4c5490b4515662a485588a1b16d428643b18b3e0ec22c4c59d07610da62c583688b0f161c1b445838b120da2191c583064516062c083228b0b1614191457f8afe0c8a529c0f70275074e1ad8a52837f074c0df4a7181f6258a51ec4db147928b61168a2c85f30d4417c4a6f825e29b61b282b8935b131c4d640d9821e044c06c804283130914215818894d70d5c534c303075d299e08c89f694cb170c2b3c5990acd298e2bc85c28abb09744b8826d0aba158a530c0fb0221297e25f84d1091e0ffa52ec9c704d5022e045808f001d296e1a3838d146d16361c6858c94b316b42674a2b81ba28aa2afc2e508e1137626f84dd077d15562d8855e8a6315542984a578726283252ac393143126e60ed810e8b8f124c25184568b5317242e384fa8a8316a42a0431993720c6c18c896094a7130c2684a518462263a527c073024d26ce26883dd0661163606989b28a1f034c09240018002163428749fb870204644fd4a4d818e0492525c22712a929260118148948f0d6402780bd017601840408021003a09fc196810c8af316642bc451f8aaa147a2b4c5c90ad1005600a807c948b0e4c521c355075529061b3835f024928fe19c80d3070e0c4a2d2c5a70b4928f625f8504947703dc09c8113021e022c06b8042947303340924a37819a0c4a51ac3eb04dd124624883be93c70dfc26a89e28ae70e142b94a3381a628c61c389b2945f14bc2cc85c28ae7135425b83390ae5282e50584ce92c325840984a2d89922852515c0fb14530d3c0874a27871a0d1c4fa409d813a08fa512c04f12f915ce18985730af216f42cc85ad0b96170c26784f908d6139a021c0470086003a511c4b71379288619f8a1f86fe26aa50ec247061d15f62e4857d0645286e26284c7077d27661b389d894330c0c1a883a68aa715542a9456f8b4e15ba50bc43d06020ac250ac4db0a0927de11389f6942701cc4604a11867e283e1c083a093c713ec4f183a0941b0c241d6439d867a0b941ce4a0b863a09ba504c4d513b1281e1c882fd074d28160658124940700f40844a018796051a4fbc4d513ee25524ffc33d05ce0e7a4fec38113ad27ee4eb80eb0b3604c429dc5550a7527e61c882ff075114962d8852493ef04544ec45bb8b7a16ec27649ef845e04ec1ba85048a6727bc29949e789c613841df49a9803a037c00680808a7314e44f3823e8b2f16642cb45238a52148a02ec11901d62654098405b80b6000c02e43ff87fe26a24f9c4bf0916125426d89f293eb03344d949f38a06115e2298457077d27c61ad810e93df17242c749ed8456040409d49b98742163c2e485330b8e26e24f5c35b134d26ee1c689ba93d30474045813893cf16642a849e586ae102426849e38b1e27862e485c693bf12ec11184fa93bb034c4e049db8b1e255a4ecc4bb044e13ea4ddc2251375275e1a083a093ab0d344e9c38f0755274625d82231379273e2de85ba939b15d418949cb8b22255a4e4c5790b32170c27549c78ae615762de855c938b25cc4ab49c386b626ba2bac5b10ae927061c38335137f0c4c4bd8956937b13544cb84fb0b7616f42e549bb89aa265c2dd85bd0a6a172c4dcc96f026126de2b985bd0a6926d61a9899a93670c4c4d8c5750b6214ac09249af81ee043a4d6c3d90a0526ae27583a112e725cc2dd49a9897e0fdc1df84e308a6140a4d3c0fb021d269604380a69347126c4d0c981077d267e1b384ea933b122c24a83be8a5316f4294499b87260eaa2d9c5970b3216ca4ccc0fb099207aa4cbc4d509d5265609289938a6617242934991872a093c18b43e780c611921f2c3e707ca0cc24c7c4c90a0926360168156888f0074040408389e60f34223406b80d60dda03fc07f000a020a20ec41d030912ae1e884aa9317030c0ea86c69313018c0c14727878e1042388c03102b5143628680008a7b008c0eb814a8a4300dc198451187b21042213c01f02890f8601881568587002c07242b58b6a14f2019c03305860f8413142af817e06f206ac0d50a2214820c4c2b506d60aba036c42700da0622363c485038506fe0df81c1000e0edc0a54449871e0d241d44445888a0ed422446c38b9214ca04bc3230a6e16c42c04095812a002404b418b883a062a20bc4170d861c4c1f687108d8b0d4418283a8882f105c36383eb0d89105e1f783f10e4d105620b83b30829261e1a983aa930b108c2304983823a003a4c0c421083e0dda4bfc359022125f61ac811292f716444bcc5bd0ae5048e09189778aea16c429549758a5225ce2de859092e30a1c150496d86a20bc44b6836b074d25be19084fa92db097c17882c685f30be44b5c391074d25a614482ac92cf12240e144658846062a231c4650772118a4b2c4c9046d258e1ad811292c313ec08ac5390b32173a085c1150652042a4afc06b0311257607e811b028110361e3840c92b704644acc22112a9255e19a837b07412556079813086fb0df417083410739254e1da80230295) (q (ReplayFast.packedGroup 6 0x2bd24c8c3811321293e1c58a4e846f088c11b497b86f625ea4ddc1191375095e1e8825693bf13544ef41e9806a07a2033c06703052a360808a92880f0cec54643dd8692101a0eec1dd07b929f61c98a7c965703ec22c4ae381a62b8a594c4d5044a0c62593c539026513161ce82e50b2a1694239428f898e13144f384570a0d01a61bb8069051d169e14383890b4d2c9607b811313d2010a591c04d0821272619a89c889130b3c2444b21897e27e2569ca6309d1297619081308837132420d443f86f6198c56c441b81f60cc213bc277087e106c281429f84ba0e2c1a28247019a0c4452e85710ad20a7a203c38f062d095e18a825687fb0ff4203459f8676167a20fc3d9083e0efa4fac353097e2b4a278c1ab13e913a6274835f09e127d6218846e82ef0cfc4fa41598006001404c4149879605dc00c8148805b05c41ef802d02b105561f18154963f021c3ce475b844a089c3ad4153805a054a573c1150a011bce11282230dd508de11386f283d708dc0f5416f82de00b41f18156829b00a40a64ad9866a2b624fcc35b09a124ae1aa89f888b30d5408741e9865e140c28283e303d2056a1e4c1cb039224aa13bc419087d098622c82610589006e13b83c90036095a53ac33714e901960608065001d0e9619e83a48b170d0c1f5858a81c3000c00580e083cb07943ac497b866a25ea50ac51f0b35257e1e98146927301e4499c0710c4d24c65738534919714a4090466392ea049a1a5c9311196067449a4207869624e44998213145a1ef41038736869724e41098a2d0e9624e4499834b142a0c9c1978a2d0486257c0b981130412198a4afc1c711e5108e036842312be0dda49cc9391283084c3a6493d8846061249cc1f7126728f43b94927924e24e44a0818d126524e60c881951255249e49e89390336249a1a5ca2d04260d2c4874711879e051a1b0c38b00f204a2095c3e30e210486090836102552c7619f83a09637012405e49d9845e022a4e9c07f11850afe24182bf08f9258607984b9067e089c4b0899193b20e824c1c34913a5159e1b182b689130a1c22682a50ace13e2243c1ab11750d2e0e08489090e141207ec34b1321022e07e808a81ff15bc191408b811603f409f813d01fe260a58cca1b0a112c5e03080928a6714cc4aa4b15877a12ba589c4bb13c503f608d80fd027526fe1bd89be96230c1c05e45b181a62372235c3710a0d0b7616e828704ba16c214fc2dd050e11ac14f4b0587222c12587c24700e62b1a586c2f507592a4654883ab064e0ca44f74a9186de0db41178a91161708bc2824b0981962372575c39115d52c1e1a88305075d2c1617f83ac94d30d445344915848e2452581c25d012d268e12e89a294eb0e0c1238a7493930e144e48312960306ac4854aff886a13b257ec32907550eee1dd84ae87bb008c13cc3d3029509ce13c827306610f6e1ee83db06612bee1bd83128d4b0cd419d83370d4916a62d4839e95f30f3c0a54af7812204e257ac24706212bce5318996830f00140c34af18b7e13ba577c247158d2bb617983ac92c30d841af896095d70bf41d64ae985d60e8a55dc38115752b861c08ae1142125f607d897c92d310f44b44ae78a52049a4e5c4c313c916a62d4858e81cf14a44e540e381ce001c0714ae587be056a571c38712ae2b862c88529157502de18080b695bf0cdc14f4add819a0e1c113805c95b7273c27549d993b2163a12cc01b04b12b661bd839e95af116c16245338a66255a56ac3d913cd2b4e282850909a2138c27083d9078e0efa568c3cf159f007c0a54acd879a10641df4acb810e04ba22fc22d13ce141222ec45f08ba0efa525c11914952b2608c813084c7098c1984589810e162253ac30f14ea0aa2563c38312e229d418745678ace173a55fc5550b0209bc0748abe958b03cc50484bb0b021732561c5270d8615a454cca99025d09461e88250941700ec5054ac18b2e0e8203ec06100f92afe01d8112957b03ec08940d993d20362502c5910a52273c50245bd86c60a922c5c58b0aaa16f255dc11902492ae621e8301090500860108252956f0d6c5588ab5865e043a559c25d0b692ac61ad8aaf881613424b4c2ef12d12ab625f84d0955726b42084aa9809a042a553c4db154b12fc2814aa3809a044a550c4bb14e5101e20383be941715542c58a0a953f0d6c0884a9d865e044a54dc0f702252a6618f82b8952f087c28244438832110a54ac32b05912a4e118813a8b0b03b425d85850b9e13e2548c32f02752a3e12e80870b4215541374a8d870a033c1894a8b854a15942964a8986561342543c36309f1276636189e113b2292a146c3bf051a11541624a8586ca0a9a254c4b709f1015600b805481bf003406f440d878e10341dd84a884e309c4537c9c7061d119603384648b4314dc2b68a6e858312dc27d428f93020b04147458984ba0ae21f9c3f30b121682541c01b04a5282e1f58a0a950301840404a7f86a60eba53ec353074d29ee1c680cd0246296a53cc0eb023204ba53bc4d509cd0a7e1238311053e29d62b2857694bb0e0c1238a5d062128d612e8a3494e7135427d4a05948213aa259c5bf09d512b61e88254876f12cc1db84ac93eb0dec4bdc39f12f60c4a4d1c57d0ae117261f1815a8763087c0a0400180020ec2235c46b056d16f6267831d04d516de26d85028b6b) (ReplayFast.packedGroup 6 0x14029414182020af41ba8140948f06dc52345bb815e046c09c456b885e0e3426a82dd0b7615aa196c2f506590036005800d01250306060811e952f0d9c2764a158a5216441d145b3809e042a267ca1501490e7619f83eb073a16cc2674a9581ee12fc4f74a9386b60196089810f0056005c0324a899552013429e8178894312140e0449189421242543ca3f01a629b62bd8531024129760028092947714c42e28996942f171427542bb8ad2278415d426387ca098a212c42503090176065805c900315a43618800857b132428542bb857a0aec18e8a86865b024457a836b06de0b1c1968138878303dc09f401380260f0414e82690499282e1848a7e93ef28ec08d8b2492cf259c28249e780fe284a164c0cd00b904ce1128132856703a419682c88037006c1594405880a0fec4f3413393c21b0c099462b86fe0e8a2dec62b0b79269e19a8afa90770cd441d49a5866e2a4a4b7c343157d15761bf8b2884e30cdc138445f8992117a27ec2cd0ab90a7e167829e89632a542844429851610a2228c48509610c161928a88826b0c142cd4133826604d41b3896e874b0b9c1d240cf819e25ea21dc43b09050fbe36189e109fa13fc1b38a5c863f0fbc26240898ad21b0c043813502660c7c536400181121144000497f886a0a924bec0510ecd07ae07d81ea925725cc276483b86f60c3a418c43109d920b601d8110904315a4361836706c62a62239c431035611ca409c4c9045a1422400c08715310bbe14482ef15ad1ffe1cc8a16826f0fac2624115822a04da3f3c3271539171e26d85c70a051936037864c888311043b2428f851e1412220cb65088229143798aa9018e2b843b74257804a095a3f1c1a9047d1e860be81790806052a2afc3eb0abd1bce106872c8aa32b042a8464d816a02f404282cb0571088611087588c570894379461d823204ca2d7c9f70fe109b612e82cd04d916ae027897c8b170e3421a82550b1328bc2764441813a1d92172c3b908810b6616c82e505a620c216cc81105b2205a236c22d16810f762e1859707390ea62d2846c85ff0c0405e42af8c9a190c12386488097012c06d810a84df0bfc2244255871601e4093412d8f42021c303409d8eea027412a876e813b027413740d5855e02fc06a409d96ba2d9407d823d025a2b840638ab5013a07440f5409d95c2031c55a837f067e2d842c885290b36154c4e7858f0d86083427584d30e5a2aa454b809d0bf109be0fe875883130624274425596ca0d5408c81fd04de095419c8a31018e269c13a8a69075e0b2c1798aeb0c2e1f7c3ee8b0f0fc109561378b6506aa2d741d483af05fa07f45b28b5d04aa1f8a1d4c3551456269c0638b4d0a4e15a413a8a69075e0bcc5758821105a204c2c4862a84eb0d544bf426f83fa04645b2835516ba09d417c839112560ea416582ed07ba0ce451880c7134e1f9c19c81191462031c0fe86170fba1f841f5825d010e09bc074810b141616821eec35507220ea417682cb125607f42d787e70fc603741aa839107520bb4165892b05f20e340fe86170fc61f743f083dd06860fac12e8087048a16ac2c583210b4116be5158abd134e00ec0638b4d0a5a14743d2862b105a06bc4d2427583fa04645b2835504ea0ce451880c7134e1ffc2d7861c8fff07f4554820d0e6d18760fe87e68b5f1f7c5b38616860b154c11f427583fa04645b28b5d107609d4182825508910c163ff880116ce187212ac355071e03741ee83d104aa042a13ac1fd04ea11243f14275860a1f8c1aa838f01ba09d42d7810a90772d941aa8b5d1456269c0638b4d0a621714274883b085e20822a1c43500f2230206ac0d50a852dae0d3823e813b04641c68127013a04ca2d6c071024d16ae26785ab0b5a15a44e782b906c613aa5b4c43109d114e629c813095db2bb422d82f306d60db4162832b0a052d9e217838d00e60b8c093835f8a5a14c42b285c506bd2d96107866495670b345594b63867e2d825a6c11916c5271e0638741870a2d32137c38504ba0d0c0878113018e00ec5a689c704dd0fc63a0887707e21d123a0c3ed07d61d02593c1af010e2c9a5b1c38d02492d861bf83a096bf0e4452145df8bbe0b6c17486a28bbf176416a85dc89571a9c35a82d70bbd0c5e255831696bb08f410b4b5b945e049a561c5a50b812a2e04382871586049a4bfc309075d1eae0398a8b149d1e6e3d5845b0f35014607d805112fd2bfe1c48afe96b30d0c1c18a1c96af10cc4604b5594ca0a9a2c4c2df050e162213fc3b308c1097e1a8825f05e209fa5a9c28714dd2d460d487aa969f26340894b11809e2c4207fc2dd04ba03fa1b4c28704ba16041b444ad8186070a13ac4ad07b9095613a85af04a90116022814f02f10aa6219891c85470a8c1ae82a8969b0ce41894b4b888a247259fc329064e2cfc0f64b498c6a089c30b498f845a263a5a3c8db020e22924a1c1a512852d160758aca968713242844b41836e090a59fc14f001d2cf62dc89e114112cee21a8a76967310d403a82a4859304bc04282c8962b0ed458a46f384421fb22dec6f30e010d7e276835f0b792cde21784e8966b10cc21a884a96670ed41dc8412956b0c9c55a4b31838607b2537c3830b0509ae537826a965f03745544b2d81f62a8a57ec13d027e0dbc57e4af585ea0ea41928329058e0dcc09c4a938706))) (q (ReplayFast.packedGroup 6 0xc8e07583d685a701d41c48ad9087e16441b2856316710b0612e82470b4d02864fe80cb1409024605087710122090458085f8850f0a1c2c3843a8547293c3c9411384561d641178777097602843b880910bf2087c4c1876d0226266c1d783ab0eea0b2c1bc839109aa29cc3b485cb085e01cc2b1848905461dac12382f10ecd044e1aa835305a61992050c0910456028453485f90eb21d9c0898665007a0b041a982d384061dca160caeb0ed2260c3b6838314d21d9c1238337075e0bcc03984fd0ed5044e575876913061db41c18a690ece091c19b80f715320d54179811300e61dac01d84fc854303940018a5c84db00ac15e809282ef159415040a181421dbc3b9822f0eee024410f85f907022c742c7859113c214a416083670b59036606e8a2881431dbc04882410bf202843ba849704261db43a680d300e204842958575134d028604885f904561d6411787770976087c4f18aa1121619942e585cf138614a42cb80c702420284315409181b21dbc048822b045e0cb40bb82d3064603b413687b70f661e7425d89d50f4a2c1c582833b019a1e1c3c989a3134909b60db8a0b061229a457587b90f3e260c1d787890f2a12ec3d3833304d90c8e3af8a0b0ec10b4e048822b04df080c3ac417784561d641968177012208bc10f820304de2c1c3b3426f81da0d1413780cd05a61e8c14f8b050f310b4e25d8aa10b9617344bc8581134a0974582878e84df0b4c3b689d504de1e7c2b5879485a71ee44ea87a882ef024406c822f02ee1ec43dd832d1336295c3d1835106921edc582878d0f520a7c3cc426d859a09741c182470afe15f419185630ab615bc136417781b208bc3b78775065a295c3b584630ee2113448f40918122199206cc0910cca05dc06c81f50e9905de06c8091045e087c10987750cca05dc3bb41f7843e2c4a0bbc341162503661158758812308ac3ac81f70122036410f82d306f60cd40bb84bb0b521354109877482ef08bc048837305a603643dc82010e622aa4063817685a70b4c3b7437393ee07de11581f70a261d643a681f30e5907de11587590ee607dc3a640d98eda03dc06c42d381ee0d5408980431531024628a80f7144a02443b382d30ed5024616580f7012204e41b9811b058e0c9459245158ede0b2c54c417f82f22b940bf451381ee258a254c44d06390b5612e82d5089a159c254450d8986110a25ec005029512064ba812087df0fbc4ed444386a62aba21dc561054910060668572871f038c46e430380fe22f2136c26d007614e212cc35314320c0c20489e5071e0cac12c43f7868a280a012c0251506042a1fac2f5153109fe20c827f08850f5e1a2803d151d0f461c38a3884fb0e2c03981191262256212cc27d05060f4412c428d865612f414642638a42098a135c337048e0b3412e826a878b026c4f343578232167a098c1191576264c09842fd82320536525814d0a690b261cc8968858703ec4c581ec856b03ec5a7427989820fdc2684269898212f42418acd09010426291810884a7100421d41df845a07ba0eec4bf06ae101426841bf897e2a7456a850482db12fc55f89f8803b0074161414d8a52293a09ec24709f90096012825280bb0e3402e40bf860e291a02fc13f027a0cbc1ba8b0a808300fc1c1827080530bf42244027870e0b22009c38b05a1004600988f3085607640084013832a2412008c95f03ba0f4c13c8acf02ba00440138019078a23f44518ae102da004c48188db117224645a388f900be0f5c01480410a260ad4286814d017e077c0df890c8027065c46c88ff120223d41348013020e00a42ac851700810f160ae88ad1176230445e889f15c205b41e288bf116e09a41eb8029020e010428a85170aae1524126843307e9228e4528197114523b603c80710bb522e648c8269122522d647688b9031a22d2476c199031e23b24b8c07f1186242c0c7890491fb25c40ce819711f925c6481818f121122ee45d88c1032222e24b1c04d12c50fbe11283ee8e4f2acc4d2464d8e4e074a2a5c4c903dd14e612e82870c9a25c2267c1b1009a02d2190c1190a7208fc190854b0a9a27842948a4109f5069e1c08071034e133a188c0cd06212ace2b885691565299653284ec95df14c42e284e8946f09541b38afe89670e1c51b44b18aea0d9c259446b88d612c22aec1190ab928be517859895171b0c56449f786b627da416c119044a049c29386c313c22b241908a7284f7042c55a827b13f116ee5ad899686870d0c577404381ee27a42dd8042899f133c1d140a7905a029a168c11900e60b445454a49809a0442141c35705050f0607b83c0872b0f4c524424f872a093c156445183a60f1c22846e78dc2091c373422184421b32017c0f9005d2c3e58788ee924b065c49242e587660b92587c8fd032622ea57dc0fb01ee08ca57ac35516592b860ba8a0092cf08b42648967133109c616f824704e116d61e389f88a1f0e1c287403386b612fc07b8a4306da0dbc1988aa5006604e218ec56913c216d418e84f893c70d044f14831871a20c200bc9eb14e2005c0724a93952604fa56bc35b01f6130c5958a9913f229c44c58273078e0f6c0f6817108212af607281108aa3154411f43c186aa2af41e04ac1806e055a55fc3ff09c22a9255ec06502752a7625f850895330d541d742bd8012001402b40538012) (q (ReplayFast.packedGroup 6 0x53c17b8151159e2c6c0a5415187960f3c15f414f82b2052c57c83cb028e11f424180af02fa053c0a88099032a119a0a3c7111402051c23e82bf07660ed423341459502169a095c427028a016600c80b4800b26240c18067017202d40048005060e016207ac35b04f2267201ac1b70b56019c20e893d1312061423e84cf07720ad4599401d945a136c1098aa9009a03d43f381e90b6e00d409585c9069e0074267412381a60e1c0918a3e832f05141ca8114832700440cb81931211065e008890283270634478411d823a0bfc4774191853a064a0c7c191031e065c4754191916206444594195876a12f20c9c193032a067c4924195918e065446641cb833606444714143831a050a0e3c3330396071c47443338792238217fc945033e234a031c063088d06060c0818d05fd0c5e1e5853c80d701b403581828287050c0e581c70336262c49342ff83962394171c19511d50b6606283768337239c472819b11bd06660388a86823b068c1a5819b0332235a049c55b1335014e0158095012604745298052858f1d1c1f587428543170c297812083af12fc0148504822b011c08540f981ee2a4c52940f5809a06c45448179079605f2072c2c5058e112c04281150a01003600682a080472bd41aa804d154606c455480f901ea05fc011898303ae0392168c2e3085e0702141c9e508120a0a159c1b705fd069e1c085ad16d6069c08b80850761064e14e892f1276064c46842b1871a0b8c039842f0382293a152c26303d90a6e1208206841323f445d41f585e629fa0f9c97713490796008848882eb0f2c0ba840e83bb0e0450a812083830d941b38a650549043e10487ac81bf13842718457163101f603e8003162d033e293831b1515028619a858c80bb001406f40298bbe1d94014805d0ee100a61b68029130e02843b7402981420f6c3a68029020a08242ce4029871a0db406786890f4a283450c8aed02321754340868505a20ccc34180290d0d033e1b68a430edd02861ed80a10ec21dca050c0a109c212fc1a683ff09a102863a683db01421db4065838d06e2134c1b6840703ea033c1ab857b0aea0b2c29885bf024213bc037842b05360ac437b87310fbd02862698a21071a0dc41b680a101a60cd4189897b0b1a15ec2ba82cb023214c42df812109de01bc215829b05621bdc4138a950d050286270883d0a961a1a02ec74d0bbe1d94050811907b60c5c1b6810f14861e1c0e0805d0cee25542da853483830c5c087821f13e9043e18b80a1097e11a427084e30ede043c590835b0b12198c3c4840507fa104410f890f136607240748130821f02841ed8ae3062e046425f8469071a13842718371021e0d3424d85b5077e14d42c881dd091a26cc15982d90745043e0718b090d0d0286050876f062e0db44c340a189b6085c18b84e106ea02841178a9d151a017c48881c10256243c0f288fa81430c5c08783db071a0284329410f89c2138c590835b021e0ff437581f30d7d0f761ee86f4862f0f6c1c685df09a60c5c40487c509d6170c2bc8a3f100a173451088068b9b0d241b683aa862f1d341ed838d09c2136c1ba84d306da1e3c18b85171486210c37c811909d6170c2978579147e20e452685cc862f1e3c1c684d30b3a13ac2e1852f0af228fc18b82090f4b1a245488652862f16741c684e109b60db410481190d121a1c52683168b3b1a344218a910dfa04642ce852b0aea101c4c1883c8f1f0e343c7876101421a323c7c4e109b60dd4269836d0a2e1e3c1c687a389a613aa3c7c5c30a5e288437e8ae3157620f406385cc8a970ffc59044ad8a96204a087c4e1045a03ec4cc84ad021d1e2625f84e109b60704228848d02d91e1e11689f48ec3134c510473186ea2a32331c4e1153a2c842c4841e891b0dd41b6834d09a20f64246454b8a96259c4cc8243018605be0b7810a8c9b0cac284462b800e015a01ac3e50069177e26d8b5c8b9f12fc1a983c709a10c5e1a483168b9b0d3c18b45b5871a134c56d43db89b61dd20b6c4e109c603ec1ad81d303ba05b41fe83db0c9911ee23d84d0853b0a740cc819d031e24a214ec29d11920634467429d8322066c4624299866e287211cc23909a10a5e14b894f0532235a14bc297053a23522d4c965046508e626184bf0471169e45a8b0e814b06ac0524559866a1562135c38304d5017e117805e8a9703ec2a5431186760c422c4c4bf0b6912ce19d84b2889f139404e4001889e00022bfca2d042913b61c48b3a89570e244bf43df8bbe12aa0adc38315bd00d60ad80350a4105a626083df13f100b6485816909da00b445344ed9216058447d4165871605941b283630b12293a0b2c38b00e60a943d5856506ce17042764163823216b2062c1d1018a1b1a0afc16502be05840b1892c82cb15fc0b28167126d15fe490816b124515ce1cc821a830f051c0a283b5030d15be08e818285070cac141456786b62a6a2b0c3930759156e19385b6814b01c405242d58ada173416a4559819a26fa2a4cac314ed14e61c289d087e7089c25d8ae714950f0e1e183f289f3113425d84f88a47164406688ca8a2f08bc529451581ee2892244c93511ae064c49f414184620502231c4eb139e296221fc0710cc510ee233847c858708bc5a042b586b6130c4f582b505850b0622682c087af0d4c5034373818e27aa199c3370b19) (ReplayFast.packedGroup 6 0xe60478037047a00e410b40638a1e033c51940398066123c0318039097e0d6c26885cf023208f404681bf08ba087c593876a807300cc031848f097e0d6c26885cf093208f404680390db5023625f8509154a05b4119403987d20d6c25f8039043e107c2824063806608f402785f8807306bc225823f0a9e00e42d2847105960b6c4b5845d0e31013e25f835b09a2173c52189f506da26b40278a71046500ce1ad84bf01ee00cc54c833104e60c1201bc7710ede0cd40a3808f06b608f41c383a10b2a169401b808d01a206bc1758063147a2a9c225847107d208e2031c387061a02844f580170186266410f8062811b0cd41c383a10b2214a42c786c3011a018c10f8221133207544f5408d811a02642f1408d8bee256c2f140378ede051c047803701a20bac0d780f7066a0e1c1d0859b0a3e164c1ad84bf028202340a8c9dd0e9503464ee85f4806f023c3b78147066a0e1c1d08591139e17e40ab82eb093216542d2835b097e08f4031821f01a206ec0a880f7006d05460d784bf0fd61cdc0b7844b02aa11c41f481d902bd034604781470ede0e1c2fc8063043e055c0d78499038a04140ae8151042215142ab82eb066a0e1c1d08591139e14a425f87eb056203440b7c7a30a15034619a8387074216542d28591139e25e42c78569089611bc238842d093a123c4e0883b09d61174068824d04ce0d8c15b87e082af03dc19a83870742164c1ad84bf0283018c0f181e10b02096c198403783de00dc0a083e507c100de1f18157006e106a0a8c23103a226620a3c771011e1dbc0a3815082b3052c571874c82a30cd41c383a10b36154c2c8852902a20dcc0a7415184421f8a0a7cabb0d99051e4fb802916ba12540a340a1866a0e1c1d0858f0d86052c08c89590e9602843b1414b93ba1b2a0a3c51306b612fc2688515155505161b78138811f023c332414386a62ab2047c30d019a023a06bc23d0431023e46e81db01c5012e33285590edd00e62a689cf166d003e59683251552013407d89e90096035c0458b3f001e079c0478038826b0ba416a8555022b0d1c01e8a3481b7036c08a412b818e2aa2056c0fb099208b40ef8999168612b40568242823f0bc41d74113897e0f3413b410d939e14a451b410382262bf206fc38d1476058a062ca670ebd030603888c2817f037c14740bd90622b0c27840bb939e20c2005c0fb001502e6546837514a1002e24c839906b6130c07a82791562137c14582d9000707b4001800b02ad02d61c08ae880c7018c57440a7814e15fa056c1cf02dd013e0278b228157074c205835b04f20ad2053c4930946136c21e83990b8e0a3c22b8a1b0b520a2c214856f06ed02661b98aba811b08c44cc835b01ee1b1c4c5895d010a029a001c35b04f22ac40ab898d00062af2041c591141d02062d68367106101ee038812080db0694262406b82760cbc23d824280cf10c448e4063835e04d2024c2fb050501161638748806b10d421883f11125007e22684d5003b0e24217831d0b72139a00cc433128500261aa80f70219001601a81b7003e2ae421e80050602012423f83990012095c15682c9051603d400e8018806b007c0db806d006a064c031811c806b06dc002806d003e084c18b853d032e254c241847d07660bdc00ec01d08cd007e00f843d00d9007e0028aa9036e084c01a847d003e0f9c0c3811c803f06dc00f800504262aa40cb8066806b007c0028aa9036e084c5008045006a019e085806181620642022c1b7000a007c23b824302162ad4021806a803f00145548009036e120c02480610032084c50089eb0942050c4a04019878e104a004c005036e2c440048213060e094c5678067087a064a004c0bf000b2504004821300ba00140db84f30942064449380190392011200cc4f5042606dc07189a9062a0c04156804905160232004c00900ba06dc00f801905660824036c4370105007e109800900ba06dc57c82088013084c00281b7003e109c5678ad1079611f42418ab90162020400485c90f4101ae2db823a80d31a0c34382990d01019e0db8301087a01b423f83e70ffd018623f846507ce02e202cc3830531012623f83d90905001e3e487cb04d61f1a002ca2d036e084c00380050256016403080490292052c241847d07660ed417b846680c3016405d80b505ee2b3c1d983b5079610ea02ccad100b22be2002c4f3000a017621284f500d500160028b41036e084c115819100c2038c02e89a901820e5c1808ab908fe0fe44c0808c80c306dc0c88941008a072427a892703ce0314242817902f602c420183f9134211fa022c19b030200c60e588e0800b06dc00284f30325001e5a0822b000e051c0338a2d036e018404c800b008a00c408184f3032202b4241847f07b201ec23384c3077a2cc2030c06100d101ee5a0822b000e05640a38067145a06dc0558191015a01ea055c43d028901ee241819107b22a04233828b076a0ef4599824f095d001e5a0814700ce06dc00384390325001e17b8b41028e019c0db8941000e01ec5408573087a0a2423f826108aa023426e82d90285023624880e280f706dc5a0814700ce01a2003c1b71682051c0338007015601a62798190800f06dc5a082f7011a08ac003811f017a01ec27982bf08fe0f6426e84f500d1050e0e38927028607240e54147845628b40db8213028e)))) (q (q (ReplayFast.packedGroup 6 0x1e42c58aff06ca2d5200bcabb026214a418d8082801b08d41e0400b80e60b445b34009893e1db2000c0010012125c3b640098012127c5ae400980021db2003c387012d000e226872680031dcc07a80090066002c0068001002e0894031801714160f5c0018a5514fa0bcc00d81d307d2001a00dca55005204641c384bb12b603cc29a8529024e006c039860c80371f440a087d48007005c50583d7070e0c3400d8003005d006e50583d7070e006a023c28500830bcc072402f8c161f0c3df80731059006e08c895b0a6a14ec29485d1024e277c3ec80730c29005e50583d7002e006c52a80d30bd21bdc02586f48037005c186800314160f5c00d80d314160f5c29c871d0bde01cc0c082590e29006e06986f10dde05f42f3401794160f5c18685e50dc601cc00b8a5514fa1b840a382cb05e60cdc56386e4802f0e1c18686e913a21b7c001c50d08a2000a000c00d0016002407a8387002e0464112801b005e0fbc4ab83190a66163c2c884d70d8604cc4bc8ac901e203bc57187bd098627943e3883b0532092c12282490f92000416487ca805f005c11280630f99006e00d855d15c61f3a00dc22500c626ec3ed401782961be2001c35b04f203ec2618002801b002c019800901ea00341eb8a0b04b2126400b801b0a1a074c1f489bb0e7618cc40d80411051006e07a80090066002c0068499002e04641eb825914160e1c00d89bb005e07e4034401b81ea0024019800b001a126400b801b09320f5c12c804680d3187c3fd8a4f12ee0a62023c3870fd6206c414895b136e0a6200dc00b01ea0024019800d0932005c11283870036299c39b401787ae096450580170a1a074c1f480470d921c742f780410e29011e1c385990b8615e437a82990ded005e1c380170dfd006e22184b51379005e4e886ea801b00cc004801b047a005c0238009003616f424c800d0fd6126408c853310890036005855d0019011e004804709321bfa023c4e501ad00be1eb8796801b299c3ae400b8066006c07a800900160f5c50582590e02003428681d307d21cf440e882b008218d2006c3d70fda20ac13e86348017006c0048033001600343d889570b2214a404c401781f6130c0f581d513e100362de8847023214cc3f6400b80361c04004c01b01ea00cc004800d0136291407b835b061a09e424c80170016130c0e989e51562122c1f480471382031c088898d03da00bc31581c2808f0e1c02380d3102a208c025c0730301011e39a87d30fae00fc1384017803603d401980090eee12640068a45070e005c3b7833513ba011a00bc01b01ea00cc004823d046a12643bb8a4508d205742058ab1096a005c0258957128e163c2c889e112f213ec27f883b09b2135c1ea83c2809729143b74047808e1ccc0d68550808f088c3de4017844605443ae400d801a12645228387061a055400584c313ca2ac400b89571382164406989790c220a6430740178c2608142f8400d861a08f400b8046801300cc07a830d0116012c07b8a4306de04e454c82f314d2282c0068009156e09b2025c1db138500ce0af80f50096282c1eb801b02d219cc12c8a0b006614341eb8353098613441f480690bc21acc35580410cc101a61c3830d0b32170c2bc806880670f5c12c816d006619da0b6c16f02f505a607a801b02d214340b684b30aea16fc2cc820b0e7505b628683d7105605b403980cd14da12ca0b4c01b01ea05a40fd84b30aea16fc2cc87ea82d30f5c53580cd02d220aa0bdc3d704b205ea0bec073145e04820bdc3d702f605f42f086ab0cea01cc069818183e604820bdc6b30a7219f20b7c3d706a60e1c205849d09a209e40bd817d0bc21aac0398337048e0b7c563816f0d6d05f61c389d10b3219ec2e18579053105ee35989d10cf905be179828c82db082c2f9416982d201cc090852b0aea07ec4d287fc82d307ec310415f847a126410a40f581ae26d407a415982be046e11e821481eb1dc408d815f003605a40ac87530daa2d4407a41698eae1ec457186dc8237057c02580f7061a1dbc4ab85910b3614a42a9811b002e05a208dc74d03e21d6200bc0f706b62c9400b811b15ed05a62fc82eb034d034606881ec82bf126406b415785b6029422682bb0a31055630681f10c2d051e37386e282830cdc58140f5844a034c19040d186620f9456040c3870e030a067c071054220c2061c59f096212ca045c01b0eea0e1c3b789570b22273c4cb8776808f0d6c54d8047046a022a00bc0f706b6130c4fb89eb002e145406182a48143255c2c889cf0b31025e4d889a4811f2bcc189408d8976292c0798096811305a44c6404f864e0cbc524403782321bf200dc01b0ee500a63df87c10026182a00dc01b006e168c11e8029154a114c07a821c806f006c01b803900522a941a98aad08ee29fa01cc35314bd00de01b801b13e62d7201bc01b09321dd424e848f097e2794352838708ae2a9426989ab0edd00ce0fd81f90cb9006e04780370072006c05081d7043e018c3aa401b806608f42e7848f011a117425f835b09a208f4019804f014202341ec85cf08c2106421081bf043e2bec00d80890a4e1b0c58f861c81130464151401b82320d6c1c8896b0596006c29380890f39006e1c3830d024a049c063806f00362a7a050c0330dad013e019823d009e180a01cc037136a00e2031c11900c5) (q (ReplayFast.packedGroup 6 0x16402a8043022a03f209cc0010ef1045626a8001061a0724066800f03862c1c0c640438002010c4c1886c8087000402c8055061a045454c8b07031a010c0e341158002065c34e4059813618d404d8059130617fa02cc0550136189c1c5807f021e13540e484eb018e033402885c30af2016408a8445086a24e446b4135888a01fc0cf88ed11ad04562ea8355165626bc53481e0821f026c3034003800621c2081ca6905e61c5c009887e8137026c070c05502f9032e000877900ab2d7c5828054814b009c36740558722261c02a4087893e0d5c3b64063873602da02ac05507220bb41d6405580aa1a3403180550ba5018e4c1809d0eda018c05283b680c702740318a9100aa084c3478aeb0ca604cc3454063873602dc04e876d00aa084c031868f010e196406f86b8810f0be41c3868f15d60f7c329808703ce012a031c76d07220be457583ab07be0ca4347809100c61a8c35c81e30d69018e09d813f022e021403180cb07d6103448d40cb8d7a01c408740638d5a055c353405580c618144c18063013a0154548876d019a0be401b83d10a561494081887d0e4203ac1fb40639306027402a8a910eda018c0658207043e009c2f440cb813a0154031876d1522030c1ab85ee80c71db403180a583322502031c0630eda030c41a40638eda033454882f915d601c4090852b0a5a15542ba851d14b6212c16d8115014a021c38a4055813a0e44031805504260eb44c1894101c6032c3188071115a0aac4c481a8819f046407581f080ab260c031863100c60be4575876d019a23740708055114e00f4442888102aa033a081c03707a2149c3618b450db1018e04e839b00c602f610980b680c7018c4c1876d106a03341c38139106d018e2fc809d03f202f407e82d704ba07bc295856d07a20d9415c80850206018c37d81350e0102f60fc82f903f6205c22482cb1036207422684d5017907ee0fc82f90eda207440d8401102d07e650383490eda01ee06681ef0a5601ea0f7c5750965018e12e82d7068e03ac04380630b4213342c0413d8e0a1c3c38187070e120b0438640758bde1c9438a871d0e460ce403a813c8387070c2e1857903de1d02084c33b019a042409041f3886200ba0f8c33b07a2033408441ef818e05ea0f5c0010e1107a60008636803310cc00c894b048e1d0a0e5c2f5028e16e42b481ca803b21bc26a801c82b70e244d2815b0aea0d8c578401f8d3e1a7434a801f0d2d000e43a886d10ba21a40018862803b21bc3c88865089a00720f1c3eb03c5049608c85c30a5e0494066849f1009079e29385311042285a0f1c431070a152423941d78eb6075a0f0cb490bd9077e5698a5a83af08dc37641d5871a002c31141d387d60ea20dfc42f037d073e12e83371589072e419882705ba20620cbc77f019a07220c6c441031a1c0c38481970e0904f61c1813c83930ce41c2808e8253033409441c786aa2a6a0e1c38509d505fe24089fc82f31094283405782f205fc0f48520805700ac0578056823f0d4408f40f581ee03d20e0c715048e1c920dfc38914ed06ee2188435112d06be25b84d508c5066e000838b071a218a0c6c87308821c32018c0310336063417141ad8b5e218a094c3870e8215ec2ba85310b7e267c09441a98022236a0bdc355135d043e1c685ba816f043c10d8941016d043e0bd810501960e3c10d8983092e043c0bdc76f02f6086c4a08a4513061db407185b0834f01e45ab419f833e1aec21a86b0833f10c421986b2832f13b45318b5882f705ec4da821c82f705ec007419590b6091c4304193800201c403c8638830f10d446b4185886a29d20bec07113a505ee522816f93060eda0b6c119010e029428c851b100214a41ae85ac811701e421a808b03820d820b4c99514f1058e2b587f282bf19441968a0b160e226c44e829f111105764f084f882ab13544284111868a04420a8c0010ef5053e0008622803f0b3c00f414b868a1354000844d0ad609742c287f08223113412e858481df12dc1f582d504ba25ba06bc001101502de000874e814f00043be409d80021d92028c38d1445013e0008780809b0004367400f8cce0006077811101ae16542d285910a5200040078665047a052c08c8151013a05740a780c7009e013410f8221044a01443bb876702aa136c28580a708961dc40d4855e809b044402680d70b36154c3f18770809b04440a580d70b2214a408c858f0d8618740428381024e01bc332815102ba01342cd8553047e068c05b415d8296046408880d70b2214a41c081598b5a17e205bc0b702ab09543b4409d8296027400041518de600020a5c00f0d99046e043879a801f19940888001023608340fe814b0bf21cb40078758829700040fe820d01ae166c2a985910a5203dc396875900e2069c09082e7018e25f2088c1110edd051e26a883082630e1c1c58790822304445228130828b252401088d48283033400341398672023a088c7750222113c000413388622bbc025411182621b344c18159022104c6077866482230d5407b89b9076d03f64c1876c81eb051452140f1845a2662077c20f000103961c3831081af2844000409985c20b4a04bc2910789022e1c4835e810713041464069859a0d0a031c2d70645012e1c68162808b0fb4022403383b603f2017c9cf09d100a619e8818800300043b9401b886a) (ReplayFast.packedGroup 6 0x1db402a800704a2008400580030dea091c0158a0b088a0104021c43512990106394843300f229d2015c0030042001c37a8079005500861cd80b70042010c020809b0016006c02a849f0eda0cdc53f80870cd62b5c414804d05ea13543ef8ac5141209742e580bb1115013626a86450c362cf4418404780aa1b4a021c00700aa203a020c0550136006c50586268057260c3b68247000e00aa01fc9830057015412883028043015400186f6801726d400d4007803601541cd8b0700b2001c53f89b5016e04d40ed827a800f2c1c00d800714fe047c165800b0056135401081bf0b7212a4314402180160082015c00b003626d458386328017006c4da800700b22c1c02a807f088a002a010c059160e18ba00ec89900261ca2007c11902d1001e00d839b000e127c05b40078eda2c1c02a807b0c4d000e00d8003000e003c00e8672800f006c4c1876d000600840158007160e033453f82cb086a056c3c640078036000c010802b06a6266c02a800700fe111421a8a130c1100ae4c3837913061db41a9899b02be033419d80730242273429540218006007e02a8798803b29fc2b380af01e9000e031800f065a006c5058003130e0dbc58389ed13061db41bc8a7f05960d4c4cd805504a2111400e801f0cd619a4123819f1299007e5838a7f01b6159c07a85130055007600e80cd0116033403c878b048e26940a0857706ca05da00ec7970f0613543ef88250222207a007c39b016e006c00780e100aa007402185d2803b261c4c1876d06f20d4c4cd80cd0c6617f42fd8247134a15dc2bd85650a6203f2007c0e114d2006c1a9899b00aa01fc222800f0a86189a007c01b06a6266c087400d833e235a005cb351425001e00d800306a6261c1b78a7f012201aa001c01b136a013c1cd80b700aa066c000801b001e000c24f800d000e002c54c83f5160e0b2c00f8021007e21b400e886a807f0464000803f09aa010425d80f30106216c0238866808300043f781630ebd00fe42e88710fee21a419b84bb01e603fa010c13d0e15007e42a88630fe21c143c881cf10bd002e00d800f0006003400380550336022402d800b0042046409385270a621b0c2e28a4b007d002e000870d0bd6002c3854007893e01545058a6b003e001c02680410041011e19b83688083135408c8001008e12ec0798227029a292c0f485350a6e0cdc5a98a6f0b0218ec142825b0081011e00086190fde01cc009824705be1fcc179814480430464000863d029a1fda003c19b0002215443187f10e0a0cdc26a84bb149603cc08c8227011a14d4581825b0b06011c42f4003801e000400d80550006001c010869d0caa19e434a869b01072cf40df40218036003c00180010042127c041408980021c1408c81ac810707ac4368a670fe9008600780030002075c052400780020d4c02a83ab13060dac010830914d6001c34e86550cf21a54349869909aa0464525833707e614d4046844b16a6096c1628696800f000400387f5014e07fc39f400780020334041800715ba07fc05386c0800f000437680070fdd020e00087f115ba1c12010c9830002015400f80890caa19e42eb82fd0d29007e00081eb0bfe1e4417e87f48007003c000801b00aa0084041832d160e29fc4c182cb0006007c34d40038002023c001886510b221b42b5886a8007023c00080cd00061354058842f037e056c2dc87ef02ba215a058c33b00021d7c0ca885b10ce12ec07689a301c9023e000886110aa218c0a5885e8107000433f8055017a006a02dc00100e6188a01fc1bf0ebd008602a819b0002006c1a98a0b093e016404786930d32175c34a8247066e01cc16f8021081612742688ac70d2e0bcc04140218d261a542eb82df0d320cdc123805b0cbe00fc27e869705e6228401088a8811f127c505815101130154259857b0a6203340c98120801f006c1a984c309a207440ed800f01f629840f681710111003e0008667001e01540cd80b100020cec1ab80cd011e1c32058c01b093e07ac000886d00aa066c0928996801f006c261835303a204040f6800f065a2c1c131400f8036074402a80b1001e02f605e849f0002034443681d510d5034606180d6817b127c000886301861e42058c4c302020d4c28680d0814f0c2420581b504d2110a02cca6b0035010e0ed817a80370e6c02180bd003500d603c8184803703bc05880a700aa01644c18035109e055408a876d0262091c00d4115960e221c354888103962a62077c0a700aa01644c181310eda2c1c01a80ee81fb01e421a8a8506c103be03c80cd1032091c0a089a506ca15dc4278565086a0a9a058c05904ea029c58380350cde260c3b68819019a26942ba85bf02820d9c57f884e814f015401a879480b300d404d8630808700d405340078232001a01ac39b016e00d4109809b00aa010c09c8059094a1db202cc3930d8a290c000866700f2033400081811005010e109814e806b015402c803513061db4429882b008609d421a8b4a80a302c446b40438d2210d40ef403580b201540218b0713061db4098833901de13540d784eb00a2170c2e0821f0af214fc12181a3036e06c41f8803500f22d640d081670e5d03be02a805913061db458380fd06aa09d454c83f5004a0b2c0778915103503be43c889501de223a07ec9830eda2c1c3cb867100f203340c0881a8087))) (q (q (ReplayFast.packedGroup 6 0xc3444019803218cc21880130032006e00186008027004c4fe4019835601c400c838106820bac1cf859b0a3e077408380a880330064038843100360bac48e88c30556245a00dc43100e2000c3d6800301862474461876d05ca0aac019891704060ba43fc84a708bd006600187ae802700bc2c8400790920e34003800d96c6164429485ad06ce2882003c00310810016414844500fe019c06086448007001c1a9899b0436015400380050006044c009848f0b9e0032009c007013a0d4c00181d90b9e050c25f8005160e261c53f89f506da09041168aa50a2224f40308056801b261c53f800d06da0c2c22e8aa4801b001c001809d130e0db455289f50482015403f81d90286001408f83fb130a0642003c09d000a000c02a800713061db400683930426291414d8093161a09fc0718941127a034c0188b1507a60eec230400d82de1dcc006809d000e260c3b68055160e000c002801315320b2c00c87b5006a205a00cc005013a001c5838055000600340098023082a260c0128a99088a1db400d81a7008a02cc00c401b953210bc0ed807900a2042a009c44513061db454882a90d160d5c37d400d80aa1e5404e800713061db458380031522001402a8339001a0fd405680130e36225443b888b0ebe097425c80f30afa15c4100874102561d12009c0550f2e10c4006800500aa11140038b071306076c2068aa907e22542006c09d13061db40018a91000a0154006871b06ae1ac2006c09d000e260c3b68b0700062a4400280550f2e00ac22286a107d610c42068950800f000c04e8055000e0e4c26d829b0126108c4b840078436001c1aa83af0596260c3b6800500aa111403f801305e2009400681a70036193c01a8640803701e404b88bd086a091c441400d800a01543c980550bfa000c04e800714860db402a807f000a111400682410372141428387e7127a05cc0f24013813a001402a807f088a000c548801300f2235c21a8433003a193a009c00500aa209402a8627013a001c02a8a4306da000c00682410a0a003e0ed8ab4801b01c403f8486800f260c3b68055000e004c006800f0035003602a800500fe0032007c131009a0334007808512da030c3c540138026006e0038055013a01fc002844500062a440d386fa8027001c0028055088a1db4009801b007e1a3200dc055000a0c2c08c807f0eda0f442958575052e0392009c00700aa01fc00284450026003622280790019004e1a8811900aa027403f876d000a000c01380cf07a2087c01d85270a5615d4072824500261414283832b098e0a041218175127a0792009c11900aa04c4269858705260a5446b4007813a1db402a800315221bdc08c8683019e0f4401d852b0aea0394122800704be007a003c09d0eda015400280031522001c37b8683019e04c4066800f0036004c04f86470406186a00fc119019a0f4429585250aea039400f82af144e191a00fc0eb07ee1e0a00dc09d0006263c1b68055000a2a443b680070dee006c18583ac80370d441d382cb0026176c0b686ae802704641e8852b0aea004c3238a5b0c91004e08c816d00e2223c53d888c800f1ac40618894800b001c00283531336086a002c007003601e410d8003000e004c02a8a450ac200144a0829b1306024c23a807f0eda038c49e80d3031e22ba00dc05500361e54003801300aa00840028983003d0086003821a803f1db408c893302461d4200dc0030082004e10a80078042001c01b801b003e000c576868d04ea1e7c0098630800f008400d800700062a4437e403793061db41ab80210036001c4c1876d00062a4400f803714d20504389401b800e260c3b68213003e01e40018aed00aa29a400d803900860d5413a83af00fe0b2c023843514ea1e140098624808f000c5768a91012a084c09688aa808701e4576866900d219b201fc0790d1e00fc2ee86a305be00d201fc0690026176201cc76d00362a4403c8aed00720d5413a83af004a01fc165803f086a29d4368403f838222f201cc65900d2195a00dc01b02320134513878a80372a441c58aed019a006c506830906da0ebc1938503089600e421a8a5b0af615d429885bf152e0d8201cc7230e4e1c5200dc30d020a132c03c81290035001e00180070431007e00f800300aa00e4413401f8196260c3b68055007e007c2fe82750cd5007e00f80cb13061db401f804302320ce40018aed00aa012c5188527018e1b0c341881f08b203a456540438196000c020ca91008d00fe0018a9100aa00ae1ab86f6804300e4001401f8196015410987968037196c2f787150e5600f403a400b927a05e2003c39307560c9c2e340038006099400d89830eda015453f82cb000e002c128802114160bd4222801f048e010c1238337113601e456340218036000c4c1876d14fe0b2c003800b003e008401a86508043260c3b68003003e091c1328073007d000e0038003160e2072001c0070c6a008402a8007003629fc00580030206111404b81bb08662272010c01b14fe0b2c003800300aa1c7c325887b00b2047c44b816d1121007e00f8007873602dc010809b000e002c00d8055093e09443b6802b122a0102026c1190281010608c8a7f05960e2c03c8041009a0bd440d84d5086a0a1c408404d888a01fc0c386428083282c0fa86430c7e135421a82868057006c53f82cb093e) (ReplayFast.packedGroup 5 0x28941ce881c802f005c018c9fd12e6051a00bc7ed04062142002c00100061dbc3b28017000a168c3b28017093e1dd40168770805f1bec2f4801f0dfd00b621884e9138a1db2015c37b086224ac4ab4005800e0864002849f0eda1564332402781ee0362012c33903120c3a00bc775002e1dca010c0c701ba2aec073876c803f0e3400f4019818e03744e4876c802f001400b801900420b0c3664021800600842f4800d0df10086117851701ee04fc4f7824306ea1f9c0d9850708b6014a00cc0050032036c4ec8003002e006400280db00420e3437d8431015a1bac25c80250eda037459785b30d7e105c03686f4804b13a41ce85c30dea15e44e385b28043276437c4019802e0e340028021003208bc28b80f7027e045c05c80230c2e18bc03284b906b20e743124023871a10fc5b1402180061be43168841045e145c07b813f086206ac1ba8065064e0d64274850b102a170422581d2802f00140108023036e11b45a0821f000e005c48580c71552042c3968153005a05ac0b088f6804711a408c838d0006008c0128a110b2214a40ac4025823218b43f2804b01e6149c3618955025e2b2c10f8085023611ac417402383a203c2010c38d000a00840118a110b2214a455d80c70b662aa4056872d004a08043af4025886208040d281370fb9008e0028003108210c401187e5004a1db459782010e71009600184e90402170c39c8579138e2aa2011c0ad0009008608c838d004228442c88529139e16b45b4862e8043000c3168133108100760f98590800b00143324011886224ac5b14005800a1dd2005c01112390016002800700161dcc0db84f7003a2d04116822f04061baa005c00b0ee5007611e801c80172d8c2c889cf00420904005801109d1008611e84f7003a006405c826e803b2d8c2c889cf0a520e340e2811913f62aec09380c9040608a42a38541037a13a400dc06f0856067408e81cd120d00665b18591139e2da437d4005800a00643464005800a0064427860500f2000c3d682e106fa16442948563149e0d942554019800a006431980030c5a2d8c086859080331dd421a800705c20592002c01b0baa006c00286830d1a0074347807116c6230c2c885290096194c117805f003201f200dc0050042006c3028023043e08b411789fb0406179a011c633017e030c253876c8043001c3b48773070201c4010802305ce0e9401e85910b3614a428f812701460d9c08c808500be288437f4023801a1e2a010c07100661db4066817e8033116c32682ee800f000c3b74005800a18bc00387b4801b0e340064005800a00642ea868f071a007400fc0b50b2214a44e78080803b)) (q (ReplayFast.packedGroup 4 0x135400e86648013001c0028009001a2142004c07106fe00643f680ed001201c404c8109105600ec01e8049103900664e5849f103a20fc29189fe8027004c00287768027004c013801909aa00761a08a1e8033005426a8a210d19005624f801381421db2007c013001e102c2048149057a005400c84790306079200cc5a70316047200bc007036e090c002823a801f003c4fc401383b6042a008c5a7083a0472003c0070eea1dc4008801f002d00460098017002213540158a2b0ed9004626a837f002200c43464017802e001442640178026001400b8a2b0059005e348801d13f9004e00280170026006400f80c50df5007e26a849f00561db200cc37f109a1c04218801f0c6a00643488021155216cc39e881d034a0c7a009c0130ee200bc0a3801f0b86185c2cb89f713fa19da017c02f093e1db419a81f701f100be0a385c30b2e27f43324013909a10c400f863513ee004c34840198232275c2c8852907a2002200bc37f000a00cc01a84d5006e005c008875e802f001401a8037067e005c4c886fa802f001401a8037002e258426a837f0ca600bc0a380190b660f7201bc7e914ce1bf201ac7ed10a221343808017003e1a44100863500422aa439e4033800a1dc41bf801700661354008877280670dfc3f688510d2212e400f80f70c6a) (ReplayFast.packedGroup 3 0x10006002a000c4f30001000e02e80018436000400182130ec9000e3ba80030ede0004002800d0f020014009800d0e020024082837f000e071408c800f10a22d8c01180210b2218d42948979139e04340db8aa91576049c415873d00de01dc1808201004a13a406a801a801f0024003800f000e00240558013002d00260068013000a1a44380801510a2113c006800500261c0400a885116c61644294837f000e20340048635036e0464093806f03b2004200ac00d000a004c0438700801b00340098019002a1354010801d01be2884318401d8b6628840148a1e8033135451086fd093e1db419a8a1e801b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15143 : (runProg 6 (evenMask 217) (s15143,get4 s15143 0) p15143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h64 h78 h80 h86 h87 h92 h93 h122 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u17 := (R (R (R (R Z4377 u23 23) u29 29) u87 87) u93 93)
  have u81 := (R (R (R (R Z4378 u23 23) u29 29) u87 87) u93 93)
  have u33 := (R (R (R (R Z4379 u23 23) u29 29) u87 87) u93 93)
  have u97 := (R (R (R (R Z4380 u23 23) u29 29) u87 87) u93 93)
  have u14 := (R (R (R (R (R Z5104 u23 23) u29 29) u78 78) u87 87) u93 93)
  have u22 := (R (R (R (R (R Z5420 u23 23) u29 29) u86 86) u87 87) u93 93)
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u111 := (R (R (R (R Z6292 u16 16) u64 64) u80 80) u128 128)
  have u28 := (R (R (R (R (R Z7361 u16 16) u64 64) u80 80) u92 92) u128 128)
  have u94 := (R (R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80) u128 128)
  have good : Claims4 f s15143 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5694,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u28 Z1422 28),Z2666,(R (R Z4821 u23 23) u87 87)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z5811,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z1887,(R Z2891 u128 128),(R (R Z5003 u29 29) u93 93)⟩,⟨⟨(R u107 Z557 107),(R (R Z7327 u16 16) u80 80),(R u107 Z557 107),(R u107 Z557 107)⟩,Z2091,(R Z3237 u47 47),(R (R Z5267 u29 29) u93 93)⟩,⟨Z1042,(R u45 (R u14 Z2333 14) 45),Z3719,(R (R Z5550 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5726 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1578,(R u113 Z2719 113),Z4848⟩,⟨⟨Z369,Z6725,Z369,Z369⟩,Z1965,(R u122 Z2989 122),Z5021⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z7399,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,(R u43 Z2224 43),Z3418,Z5295⟩,⟨(R (R u22 Z1121 22) u30 30),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3794,(R (R Z5570 u23 23) u87 87)⟩⟩,⟨⟨⟨Z165,(R (R Z5743 u29 29) u93 93),Z165,Z165⟩,(R u94 Z1653 94),(R Z2782 u86 86),Z4872⟩,⟨⟨(R u65 Z437 65),(R (R Z6928 u16 16) u80 80),(R u65 Z437 65),(R u65 Z437 65)⟩,Z2038,(R u107 Z3033 107),Z5198⟩,⟨⟨(R Z776 u111 111),Z7639,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u43 Z2249 43),Z3557,Z5382⟩,⟨(R (R Z1302 u81 81) u93 93),(R u49 Z2523 49),Z3877,Z5591⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5764,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u107 Z1827 107),(R Z2836 u87 87),Z4950⟩,⟨⟨(R Z507 u78 78),Z7190,(R Z507 u78 78),(R Z507 u78 78)⟩,Z2064,(R u109 Z3143 109),Z5238⟩,⟨(R u28 Z994 28),(R u45 Z2301 45),Z3671,(R (R Z5529 u23 23) u87 87)⟩,⟨(R u28 Z1366 28),(R u113 Z2613 113),Z4749,(R (R Z5656 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5714 u29 29) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u28 Z1429 28),Z2671,(R (R Z4825 u23 23) u87 87)⟩,⟨⟨Z315,Z5816,Z315,Z315⟩,(R u109 Z1918 109),(R u113 Z2937 113),(R (R Z5007 u29 29) u93 93)⟩,⟨⟨(R Z587 u16 16),(R (R Z7339 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2095,(R (R Z3262 u111 111) u128 128),Z5271⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R u45 Z2337 45),Z3735,(R (R Z5556 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5730 u29 29) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1594 u23 23) u29 29),Z2731,(R (R Z4852 u29 29) u93 93)⟩,⟨⟨(R Z379 u16 16),Z6863,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1969,(R u122 Z2993 122),Z5026⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z7419,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,(R u107 Z2230 107),Z3452,Z5308⟩,⟨(R u22 Z1216 22),(R (R Z2483 u80 80) u111 111),Z3854,(R (R Z5576 u23 23) u87 87)⟩⟩,⟨⟨⟨Z179,(R (R Z5747 u29 29) u93 93),Z179,Z179⟩,Z1745,(R Z2786 u86 86),Z4881⟩,⟨⟨(R u14 Z460 14),Z6942,(R u14 Z460 14),(R u14 Z460 14)⟩,(R Z2048 u111 111),(R u107 Z3044 107),Z5206⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (R Z7822 u64 64) u128 128),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,(R u107 Z2269 107),Z3613,Z5415⟩,⟨(R u28 Z1310 28),(R u113 Z2551 113),Z3881,(R (R Z5600 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5772,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1853,Z2840,(R (R Z4970 u23 23) u87 87)⟩,⟨⟨Z512,Z7227,Z512,Z512⟩,Z2068,(R (R (R Z3180 u30 30) u58 58) u64 64),Z5245⟩,⟨(R u28 Z1006 28),(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3680,(R (R (R (R Z5534 u23 23) u29 29) u87 87) u93 93)⟩,⟨Z1403,Z2628,(R (R Z4773 u29 29) u93 93),(R (R Z5660 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5718 u29 29) u93 93),Z35,Z35⟩,(R u28 Z1437 28),Z2677,Z4830⟩,⟨⟨Z335,Z5822,Z335,Z335⟩,Z1943,(R u122 Z2978 122),(R (R Z5011 u29 29) u93 93)⟩,⟨⟨(R Z615 u92 92),(R (R (R (R Z7376 u16 16) u64 64) u80 80) u128 128),(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z2177 u41 41),Z3326,Z5281⟩,⟨(R u22 Z1099 22),(R u109 Z2357 109),Z3759,(R (R Z5560 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5734 u29 29) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1617,(R u22 Z2749 22),(R (R Z4856 u29 29) u93 93)⟩,⟨⟨Z392,Z6905,Z392,Z392⟩,Z1993,(R u122 Z2997 122),Z5032⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z7433 u64 64) u128 128),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3458,(R (R Z5339 u23 23) u87 87)⟩,⟨Z1244,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3861,(R (R Z5580 u23 23) u87 87)⟩⟩,⟨⟨⟨Z187,(R (R Z5751 u29 29) u93 93),Z187,Z187⟩,(R Z1778 u97 97),Z2804,Z4903⟩,⟨⟨(R u14 Z477 14),Z6978,(R u14 Z477 14),(R u14 Z477 14)⟩,Z2053,(R (R Z3103 u92 92) u128 128),(R (R Z5226 u23 23) u87 87)⟩,⟨⟨Z971,(R (R Z7845 u64 64) u128 128),Z971,Z971⟩,(R u107 Z2273 107),Z3618,(R (R Z5513 u23 23) u87 87)⟩,⟨(R u122 (R u94 Z1340 94) 122),(R u122 (R u113 Z2556 113) 122),Z3886,Z5617⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z5784,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,Z1863,(R Z2865 u64 64),(R (R Z4977 u23 23) u87 87)⟩,⟨⟨(R u43 Z530 43),(R (R Z7303 u16 16) u80 80),(R u43 Z530 43),(R u43 Z530 43)⟩,Z2080,(R (R (R Z3184 u30 30) u58 58) u64 64),Z5256⟩,⟨Z1025,(R u109 Z2325 109),Z3707,(R (R (R (R Z5538 u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u28 Z1414 28),Z2648,Z4794,Z5664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5722 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94),(R u113 Z2708 113),Z4839⟩,⟨⟨(R Z352 u87 87),Z5848,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1956,(R u122 Z2985 122),Z5015⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z7388 u16 16) u80 80),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R u43 Z2213 43),Z3392,Z5285⟩,⟨(R u22 Z1107 22),(R u109 Z2363 109),Z3763,(R (R Z5565 u23 23) u87 87)⟩⟩,⟨⟨⟨Z139,(R (R Z5738 u29 29) u93 93),Z139,Z139⟩,(R Z1623 u87 87),Z2771,Z4860⟩,⟨⟨(R Z403 u80 80),(R (R Z6919 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z2018 u47 47),(R u43 Z3009 43),Z5041⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7567,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u43 Z2245 43),Z3465,(R (R Z5368 u29 29) u93 93)⟩,⟨(R (R Z1250 u86 86) u87 87),(R u113 Z2511 113),Z3873,(R (R Z5585 u23 23) u87 87)⟩⟩,⟨⟨⟨Z191,Z5755,Z191,Z191⟩,(R Z1782 u97 97),Z2819,Z4930⟩,⟨⟨Z489,(R (R Z7175 u16 16) u80 80),Z489,Z489⟩,Z2057,(R u45 Z3119 45),(R (R Z5232 u23 23) u87 87)⟩,⟨(R Z986 u81 81),(R u107 Z2277 107),Z3641,(R (R (R (R Z5521 u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u122 (R u94 Z1351 94) 122),(R u113 Z2602 113),Z4742,Z5630⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z5794,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,Z1880,Z2879,Z4992⟩,⟨⟨(R u107 Z547 107),(R (R Z7316 u16 16) u80 80),(R u107 Z547 107),(R u107 Z547 107)⟩,Z2086,(R (R Z3232 u47 47) u64 64),(R (R Z5263 u29 29) u93 93)⟩,⟨(R Z1036 u92 92),Z2329,Z3713,(R (R Z5543 u23 23) u87 87)⟩,⟨(R u28 Z1418 28),Z2661,(R (R (R (R Z4815 u23 23) u29 29) u87 87) u93 93),Z5675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5708 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u28 Z1423 28),Z2667,(R (R Z4822 u23 23) u87 87)⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z5812,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,Z1888,(R Z2892 u128 128),(R (R Z5004 u29 29) u93 93)⟩,⟨⟨(R u107 Z558 107),(R (R Z7328 u16 16) u80 80),(R u107 Z558 107),(R u107 Z558 107)⟩,Z2092,(R (R Z3258 u111 111) u128 128),Z5268⟩,⟨(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R u45 Z2334 45),Z3721,(R (R Z5551 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5727 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1579,(R u113 Z2720 113),(R (R Z4849 u29 29) u93 93)⟩,⟨⟨(R Z375 u16 16),(R (R Z6766 u16 16) u80 80),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1966,(R u122 Z2990 122),Z5022⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z7406,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3433,Z5296⟩,⟨Z1201,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3800,(R (R Z5571 u23 23) u87 87)⟩⟩,⟨⟨⟨Z172,(R (R Z5744 u29 29) u93 93),Z172,Z172⟩,(R (R (R Z1676 u80 80) u92 92) u128 128),(R Z2783 u86 86),Z4874⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z6931 u16 16) u64 64) u80 80) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2041,(R u107 Z3035 107),Z5199⟩,⟨⟨Z883,Z7678,Z883,Z883⟩,(R u43 Z2250 43),Z3560,Z5388⟩,⟨(R (R Z1305 u81 81) u93 93),(R u49 Z2525 49),Z3878,Z5596⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5766,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1833 u97 97),(R Z2837 u87 87),(R (R Z4967 u23 23) u87 87)⟩,⟨⟨(R Z508 u78 78),Z7198,(R Z508 u78 78),(R Z508 u78 78)⟩,Z2065,(R u109 Z3145 109),Z5239⟩,⟨(R u28 Z998 28),(R u45 Z2309 45),Z3672,(R (R Z5530 u23 23) u87 87)⟩,⟨(R u28 Z1367 28),(R u113 Z2614 113),(R (R Z4770 u23 23) u87 87),(R (R Z5657 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5715 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z1430 28),Z2672,Z4826⟩,⟨⟨Z328,Z5819,Z328,Z328⟩,(R u109 Z1924 109),(R u122 Z2973 122),(R (R Z5008 u29 29) u93 93)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R (R Z7342 u16 16) u64 64) u80 80) u128 128),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z2098,(R Z3263 u111 111),Z5273⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R u45 (R u14 Z2338 14) 45),Z3737,(R (R Z5557 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5731 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1604,Z2734,(R (R Z4853 u29 29) u93 93)⟩,⟨⟨Z380,(R (R Z6885 u16 16) u80 80),Z380,Z380⟩,Z1985,(R u122 Z2994 122),Z5027⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z7423,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,(R u107 Z2238 107),Z3454,Z5310⟩,⟨(R u22 Z1217 22),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3858,(R (R Z5577 u23 23) u87 87)⟩⟩,⟨⟨⟨Z181,(R (R Z5748 u29 29) u93 93),Z181,Z181⟩,Z1746,Z2787,Z4882⟩,⟨⟨(R u14 Z471 14),(R (R Z6945 u64 64) u128 128),(R u14 Z471 14),(R u14 Z471 14)⟩,Z2049,Z3052,(R (R Z5222 u23 23) u87 87)⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z7823,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,(R u107 Z2270 107),Z3614,(R (R Z5509 u23 23) u87 87)⟩,⟨(R u28 Z1321 28),(R u113 Z2552 113),Z3882,(R (R Z5601 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5775,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1858,Z2841,(R (R Z4971 u23 23) u87 87)⟩,⟨⟨(R u43 Z519 43),Z7234,(R u43 Z519 43),(R u43 Z519 43)⟩,Z2069,(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R Z5247 u29 29) u93 93)⟩,⟨(R u28 Z1007 28),(R u109 Z2315 109),Z3682,(R (R (R (R Z5535 u23 23) u29 29) u87 87) u93 93)⟩,⟨(R Z1409 u92 92),Z2645,Z4774,(R (R Z5661 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5719 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u94 Z1558 94),Z2678,Z4833⟩,⟨⟨(R Z349 u87 87),Z5832,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1949,(R u122 Z2979 122),Z5012⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z7379 u16 16) u80 80),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R (R Z2178 u41 41) u58 58),Z3351,Z5282⟩,⟨(R u22 Z1101 22),(R u109 Z2358 109),Z3760,(R (R Z5562 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5735 u29 29) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1619 u87 87) u93 93),(R u22 Z2750 22),(R (R Z4857 u29 29) u93 93)⟩,⟨⟨Z395,Z6913,Z395,Z395⟩,Z1994,(R u122 Z2998 122),Z5034⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z7440,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z2242,Z3460,(R (R Z5341 u29 29) u93 93)⟩,⟨Z1245,(R u113 Z2506 113),Z3863,(R (R Z5581 u23 23) u87 87)⟩⟩,⟨⟨⟨Z188,(R (R Z5752 u29 29) u93 93),Z188,Z188⟩,(R Z1779 u97 97),Z2815,(R (R Z4926 u29 29) u93 93)⟩,⟨⟨(R u14 Z478 14),(R (R Z6981 u64 64) u128 128),(R u14 Z478 14),(R u14 Z478 14)⟩,Z2054,Z3105,(R (R Z5227 u23 23) u87 87)⟩,⟨(R (R Z983 u81 81) u87 87),(R u107 Z2274 107),Z3619,(R (R Z5516 u23 23) u87 87)⟩,⟨(R u122 Z1342 122),(R u122 (R u113 Z2557 113) 122),(R (R Z4737 u23 23) u87 87),Z5620⟩⟩,⟨⟨⟨(R u14 Z262 14),Z5786,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1869,(R Z2866 u64 64),(R (R Z4978 u23 23) u87 87)⟩,⟨⟨(R u43 Z531 43),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,Z2083,(R u122 (R u94 Z3202 94) 122),(R (R Z5258 u29 29) u93 93)⟩,⟨Z1027,(R u109 Z2326 109),Z3708,(R (R (R (R Z5539 u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u28 Z1415 28),Z2650,Z4798,Z5665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z5723 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94),(R u113 Z2712 113),Z4841⟩,⟨⟨Z353,Z5852,Z353,Z353⟩,Z1959,(R u122 Z2986 122),Z5017⟩,⟨⟨(R u109 Z657 109),(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u43 Z2214 43),Z3393,Z5288⟩,⟨(R u22 Z1108 22),Z2435,Z3764,(R (R Z5567 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z5739 u29 29) u93 93),Z141,Z141⟩,(R (R Z1624 u87 87) u93 93),Z2772,Z4861⟩,⟨⟨(R Z404 u80 80),(R (R Z6920 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z2020 u47 47),(R u43 Z3018 43),Z5052⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7574,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u43 Z2246 43),Z3467,(R (R Z5371 u29 29) u93 93)⟩,⟨(R Z1252 u87 87),(R u113 Z2512 113),Z3874,(R (R Z5586 u23 23) u87 87)⟩⟩,⟨⟨⟨Z192,Z5757,Z192,Z192⟩,Z1784,Z2821,Z4935⟩,⟨⟨Z499,(R (R Z7184 u16 16) u80 80),Z499,Z499⟩,Z2059,(R u109 Z3134 109),(R (R Z5233 u23 23) u87 87)⟩,⟨(R (R Z988 u81 81) u87 87),(R u107 Z2278 107),Z3652,(R (R Z5522 u23 23) u87 87)⟩,⟨(R u122 (R u94 Z1352 94) 122),(R u113 Z2603 113),Z4743,Z5645⟩⟩,⟨⟨⟨Z286,Z5795,Z286,Z286⟩,Z1882,Z2885,Z4993⟩,⟨⟨(R u107 Z548 107),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),(R u107 Z548 107),(R u107 Z548 107)⟩,Z2087,(R (R Z3234 u47 47) u64 64),(R (R Z5264 u29 29) u93 93)⟩,⟨(R Z1037 u92 92),(R u45 Z2330 45),Z3715,(R (R Z5545 u23 23) u87 87)⟩,⟨(R u28 Z1419 28),Z2662,(R (R Z4817 u23 23) u87 87),Z5678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5711 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u28 Z1424 28),Z2668,(R (R Z4823 u23 23) u87 87)⟩,⟨⟨Z300,Z5814,Z300,Z300⟩,Z1890,(R u122 (R u113 Z2928 113) 122),(R (R Z5005 u29 29) u93 93)⟩,⟨⟨Z565,(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),Z565,Z565⟩,Z2093,(R (R Z3260 u111 111) u128 128),Z5269⟩,⟨(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R u45 Z2335 45),Z3722,(R (R Z5552 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5728 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1582,(R u113 Z2725 113),(R (R Z4850 u29 29) u93 93)⟩,⟨⟨(R Z377 u16 16),(R (R Z6775 u16 16) u80 80),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1967,(R u122 Z2991 122),Z5024⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z7411,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,(R u107 Z2228 107),Z3434,Z5301⟩,⟨(R u22 Z1214 22),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3829,(R (R Z5573 u23 23) u87 87)⟩⟩,⟨⟨⟨Z173,(R (R Z5745 u29 29) u93 93),Z173,Z173⟩,Z1731,(R Z2784 u86 86),Z4879⟩,⟨⟨(R u65 Z449 65),Z6933,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z2043 u111 111),(R u107 Z3037 107),Z5204⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R (R Z7684 u64 64) u128 128),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,(R u43 Z2251 43),Z3582,Z5393⟩,⟨Z1307,(R u49 Z2528 49),Z3879,(R (R Z5598 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5768,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1837,(R Z2838 u87 87),(R (R (R (R Z4968 u23 23) u29 29) u87 87) u93 93)⟩,⟨⟨(R Z510 u78 78),Z7215,(R Z510 u78 78),(R Z510 u78 78)⟩,Z2066,Z3158,Z5240⟩,⟨(R u28 Z1000 28),(R u45 Z2310 45),Z3675,(R (R (R (R Z5532 u23 23) u29 29) u87 87) u93 93)⟩,⟨Z1371,(R u113 Z2616 113),Z4771,(R (R Z5658 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5716 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u28 Z1431 28),Z2675,(R (R Z4827 u29 29) u93 93)⟩,⟨⟨Z330,Z5820,Z330,Z330⟩,(R u109 Z1930 109),(R u122 Z2975 122),(R (R Z5009 u29 29) u93 93)⟩,⟨⟨(R Z613 u80 80),(R (R Z7349 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,Z2155,Z3317,Z5275⟩,⟨(R u22 Z1096 22),(R u45 (R u14 Z2339 14) 45),Z3756,(R (R Z5558 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5732 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1605,Z2745,(R (R Z4854 u29 29) u93 93)⟩,⟨⟨Z383,(R (R Z6901 u16 16) u80 80),Z383,Z383⟩,Z1990,(R u122 Z2995 122),Z5028⟩,⟨⟨Z724,Z7429,Z724,Z724⟩,(R u107 Z2239 107),Z3455,(R (R (R (R Z5329 u23 23) u29 29) u87 87) u93 93)⟩,⟨Z1218,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3859,(R (R Z5578 u23 23) u87 87)⟩⟩,⟨⟨⟨Z184,(R (R Z5749 u29 29) u93 93),Z184,Z184⟩,(R Z1754 u33 33),Z2795,Z4892⟩,⟨⟨(R u14 Z472 14),Z6959,(R u14 Z472 14),(R u14 Z472 14)⟩,Z2050,(R u28 Z3061 28),(R (R (R (R Z5224 u23 23) u29 29) u87 87) u93 93)⟩,⟨⟨(R Z960 u17 17),(R (R Z7829 u64 64) u128 128),(R Z960 u17 17),(R Z960 u17 17)⟩,(R u107 Z2271 107),Z3615,(R (R (R (R Z5510 u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u94 Z1338 94),(R u122 (R u113 Z2553 113) 122),Z3883,(R (R Z5603 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5777,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1859,(R Z2862 u64 64),(R (R Z4972 u23 23) u87 87)⟩,⟨⟨(R u43 Z522 43),(R (R Z7294 u16 16) u80 80),(R u43 Z522 43),(R u43 Z522 43)⟩,Z2077,(R (R Z3182 u30 30) u64 64),Z5248⟩,⟨Z1016,(R u109 Z2316 109),Z3683,(R (R (R (R Z5536 u23 23) u29 29) u87 87) u93 93)⟩,⟨(R Z1410 u92 92),Z2646,Z4775,(R (R Z5662 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5720 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94),Z2679,Z4836⟩,⟨⟨(R Z350 u87 87),Z5833,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1950,(R u122 Z2983 122),Z5013⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R u122 Z2201 122),Z3352,Z5283⟩,⟨(R u22 Z1102 22),(R u109 Z2360 109),Z3761,(R (R Z5563 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5736 u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1620 u87 87) u93 93),(R u22 Z2754 22),(R (R Z4858 u29 29) u93 93)⟩,⟨⟨(R Z400 u80 80),(R (R Z6917 u16 16) u80 80),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1995,Z2999,Z5038⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z7485 u64 64) u128 128),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,(R u43 Z2243 43),Z3462,Z5347⟩,⟨Z1246,(R u113 Z2507 113),Z3866,(R (R Z5582 u23 23) u87 87)⟩⟩,⟨⟨⟨Z189,Z5753,Z189,Z189⟩,(R Z1780 u97 97),Z2816,Z4927⟩,⟨⟨Z483,(R (R Z7026 u64 64) u128 128),Z483,Z483⟩,Z2055,(R u45 Z3108 45),(R (R Z5230 u23 23) u87 87)⟩,⟨(R (R Z984 u81 81) u87 87),(R u107 Z2275 107),Z3620,(R (R Z5517 u23 23) u87 87)⟩,⟨(R u122 Z1343 122),(R u49 Z2576 49),(R (R Z4740 u29 29) u93 93),Z5625⟩⟩,⟨⟨⟨(R u22 Z263 22),Z5788,(R u22 Z263 22),(R u22 Z263 22)⟩,Z1876,Z2869,Z4989⟩,⟨⟨(R u107 Z542 107),(R (R Z7307 u16 16) u80 80),(R u107 Z542 107),(R u107 Z542 107)⟩,Z2084,(R u122 (R u94 Z3203 94) 122),(R (R Z5259 u29 29) u93 93)⟩,⟨Z1028,(R u109 Z2327 109),Z3710,(R (R (R (R Z5540 u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u28 Z1416 28),Z2651,(R (R Z4813 u23 23) u87 87),Z5666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z5724 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 (R (R Z1571 u78 78) u86 86) 94),(R u113 Z2714 113),Z4843⟩,⟨⟨Z356,Z5871,Z356,Z356⟩,Z1962,(R u122 Z2987 122),Z5019⟩,⟨⟨(R u109 Z659 109),(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u43 Z2222 43),Z3395,Z5290⟩,⟨(R u22 Z1111 22),(R (R Z2456 u47 47) u64 64),Z3767,(R (R Z5568 u23 23) u87 87)⟩⟩,⟨⟨⟨Z159,(R (R Z5740 u29 29) u93 93),Z159,Z159⟩,Z1625,Z2774,Z4866⟩,⟨⟨(R Z405 u80 80),(R (R Z6925 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z2021 u47 47),(R u107 Z3028 107),Z5053⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7584,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u43 Z2247 43),Z3498,(R (R Z5372 u29 29) u93 93)⟩,⟨(R (R Z1275 u17 17) u29 29),(R u113 Z2515 113),Z3875,(R (R Z5587 u29 29) u93 93)⟩⟩,⟨⟨⟨Z193,Z5759,Z193,Z193⟩,(R u43 Z1789 43),Z2827,(R (R Z4941 u29 29) u93 93)⟩,⟨⟨Z501,(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),Z501,Z501⟩,Z2061,(R u109 Z3137 109),(R (R Z5234 u23 23) u87 87)⟩,⟨Z989,(R u45 Z2299 45),Z3653,(R (R Z5527 u23 23) u87 87)⟩,⟨(R u122 Z1353 122),(R u113 Z2604 113),Z4744,(R (R Z5654 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),Z5799,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,Z1884,(R Z2888 u128 128),Z4994⟩,⟨⟨(R u107 Z551 107),(R (R Z7320 u16 16) u80 80),(R u107 Z551 107),(R u107 Z551 107)⟩,Z2089,(R (R Z3235 u47 47) u64 64),(R (R Z5265 u29 29) u93 93)⟩,⟨(R Z1040 u92 92),(R u45 Z2331 45),Z3716,(R (R Z5548 u23 23) u87 87)⟩,⟨(R u28 Z1420 28),Z2663,(R (R Z4818 u23 23) u87 87),Z5679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5712 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z1428 28),Z2669,(R (R Z4824 u23 23) u87 87)⟩,⟨⟨Z309,Z5815,Z309,Z309⟩,(R u45 Z1892 45),(R u113 Z2934 113),(R (R Z5006 u29 29) u93 93)⟩,⟨⟨(R u28 Z579 28),(R (R Z7332 u16 16) u80 80),(R u28 Z579 28),(R u28 Z579 28)⟩,Z2094,(R (R Z3261 u111 111) u128 128),Z5270⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),(R u45 (R u14 Z2336 14) 45),Z3733,(R (R Z5555 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5729 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1591,(R u113 Z2726 113),(R (R Z4851 u29 29) u93 93)⟩,⟨⟨(R Z378 u16 16),(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1968,(R u122 Z2992 122),Z5025⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z7412,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,(R u107 Z2229 107),Z3451,Z5307⟩,⟨(R u22 Z1215 22),(R (R Z2482 u111 111) u128 128),Z3830,(R (R Z5574 u23 23) u87 87)⟩⟩,⟨⟨⟨Z178,(R (R Z5746 u29 29) u93 93),Z178,Z178⟩,Z1742,(R Z2785 u86 86),Z4880⟩,⟨⟨Z459,Z6934,Z459,Z459⟩,(R Z2044 u111 111),(R u107 Z3042 107),Z5205⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (R Z7811 u64 64) u128 128),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,(R u43 Z2252 43),Z3609,Z5413⟩,⟨(R u28 Z1309 28),(R u122 (R u113 Z2550 113) 122),Z3880,(R (R Z5599 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5770,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1840,(R Z2839 u87 87),(R (R Z4969 u23 23) u87 87)⟩,⟨⟨(R Z511 u78 78),Z7223,(R Z511 u78 78),(R Z511 u78 78)⟩,Z2067,(R (R Z3179 u58 58) u64 64),Z5241⟩,⟨(R u28 Z1004 28),(R u45 Z2311 45),Z3677,(R (R (R (R Z5533 u23 23) u29 29) u87 87) u93 93)⟩,⟨Z1397,(R u113 Z2617 113),Z4772,(R (R Z5659 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5717 u29 29) u93 93),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u28 Z1432 28),Z2676,Z4829⟩,⟨⟨Z331,Z5821,Z331,Z331⟩,(R Z1939 u97 97),(R u122 Z2976 122),(R (R Z5010 u29 29) u93 93)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R (R Z2176 u41 41) u58 58),Z3325,Z5276⟩,⟨(R u22 Z1098 22),(R u109 Z2356 109),Z3758,(R (R Z5559 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5733 u29 29) u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1608,Z2748,(R (R Z4855 u29 29) u93 93)⟩,⟨⟨Z386,Z6904,Z386,Z386⟩,Z1992,(R u122 Z2996 122),Z5029⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z7430,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R u107 Z2240 107),Z3456,(R (R Z5331 u23 23) u87 87)⟩,⟨Z1221,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3860,(R (R Z5579 u23 23) u87 87)⟩⟩,⟨⟨⟨Z185,(R (R Z5750 u29 29) u93 93),Z185,Z185⟩,Z1768,Z2801,Z4899⟩,⟨⟨Z475,Z6967,Z475,Z475⟩,Z2052,(R (R Z3073 u58 58) u64 64),(R (R Z5225 u23 23) u87 87)⟩,⟨⟨Z970,(R (R Z7839 u64 64) u128 128),Z970,Z970⟩,(R u107 Z2272 107),Z3617,(R (R Z5511 u23 23) u87 87)⟩,⟨(R u94 Z1339 94),(R u113 Z2555 113),Z3885,(R (R Z5606 u29 29) u93 93)⟩⟩,⟨⟨⟨Z247,Z5778,Z247,Z247⟩,Z1862,(R Z2864 u64 64),(R (R Z4976 u23 23) u87 87)⟩,⟨⟨(R u43 Z525 43),(R (R Z7295 u16 16) u80 80),(R u43 Z525 43),(R u43 Z525 43)⟩,Z2078,(R (R Z3183 u30 30) u58 58),Z5250⟩,⟨Z1021,(R u109 Z2317 109),Z3684,(R (R (R (R Z5537 u23 23) u29 29) u87 87) u93 93)⟩,⟨(R Z1411 u92 92),Z2647,Z4782,Z5663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5721 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 (R (R Z1568 u78 78) u93 93) 94),Z2680,(R (R Z4838 u29 29) u93 93)⟩,⟨⟨(R Z351 u87 87),Z5834,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1955,(R u122 Z2984 122),Z5014⟩,⟨⟨Z618,(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),Z618,Z618⟩,(R Z2203 u105 105),Z3359,Z5284⟩,⟨(R u22 Z1105 22),(R u109 Z2361 109),Z3762,(R (R Z5564 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5737 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1622 u87 87) u93 93),Z2762,Z4859⟩,⟨⟨Z402,(R (R Z6918 u16 16) u80 80),Z402,Z402⟩,(R Z2017 u47 47),(R u43 Z3005 43),Z5040⟩,⟨⟨(R Z750 u47 47),Z7507,(R Z750 u47 47),(R Z750 u47 47)⟩,(R u43 Z2244 43),Z3463,(R (R Z5352 u29 29) u93 93)⟩,⟨Z1247,(R u113 Z2508 113),Z3868,(R (R Z5583 u23 23) u87 87)⟩⟩,⟨⟨⟨Z190,Z5754,Z190,Z190⟩,(R Z1781 u97 97),Z2818,Z4928⟩,⟨⟨Z488,(R (R Z7033 u64 64) u128 128),Z488,Z488⟩,Z2056,(R u45 Z3117 45),(R (R Z5231 u23 23) u87 87)⟩,⟨(R (R Z985 u81 81) u87 87),(R u107 Z2276 107),Z3633,(R (R Z5520 u23 23) u87 87)⟩,⟨(R u94 Z1350 94),(R u49 Z2579 49),Z4741,Z5627⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z5792,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,Z1879,Z2872,(R (R Z4991 u29 29) u93 93)⟩,⟨⟨(R u107 Z545 107),(R (R Z7315 u16 16) u80 80),(R u107 Z545 107),(R u107 Z545 107)⟩,Z2085,Z3211,(R (R Z5260 u29 29) u93 93)⟩,⟨Z1031,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3712,(R (R (R (R Z5541 u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u28 Z1417 28),Z2659,(R (R Z4814 u23 23) u87 87),Z5670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z5725 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1572,(R u113 Z2718 113),Z4847⟩,⟨⟨Z360,(R (R Z6715 u16 16) u80 80),Z360,Z360⟩,Z1964,(R u122 Z2988 122),Z5020⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,(R u43 Z2223 43),Z3399,Z5291⟩,⟨(R u22 Z1114 22),(R (R Z2457 u16 16) u47 47),Z3773,(R (R Z5569 u23 23) u87 87)⟩⟩,⟨⟨⟨Z160,(R (R Z5742 u29 29) u93 93),Z160,Z160⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2781,Z4869⟩,⟨⟨(R u1 Z414 1),(R (R Z6927 u16 16) u80 80),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2032,(R u107 Z3031 107),(R (R Z5197 u29 29) u93 93)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z7629 u64 64) u128 128),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u43 Z2248 43),Z3531,Z5376⟩,⟨(R (R Z1301 u81 81) u93 93),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3876,Z5590⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5761,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u107 Z1815 107),Z2830,Z4942⟩,⟨⟨(R Z506 u78 78),Z7189,(R Z506 u78 78),(R Z506 u78 78)⟩,Z2062,(R u109 Z3139 109),Z5235⟩,⟨(R u28 Z991 28),(R u45 Z2300 45),Z3654,(R (R Z5528 u23 23) u87 87)⟩,⟨Z1360,(R u113 Z2605 113),Z4747,(R (R Z5655 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),Z5801,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,Z1885,(R Z2890 u128 128),(R (R Z5002 u29 29) u93 93)⟩,⟨⟨(R u107 Z556 107),(R (R Z7325 u16 16) u80 80),(R u107 Z556 107),(R u107 Z556 107)⟩,Z2090,(R (R Z3236 u47 47) u64 64),(R (R Z5266 u29 29) u93 93)⟩,⟨(R Z1041 u92 92),(R u45 Z2332 45),Z3718,(R (R Z5549 u23 23) u87 87)⟩,⟨(R u28 Z1421 28),Z2665,(R (R Z4820 u23 23) u87 87),Z5681⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15143 ok15143)
