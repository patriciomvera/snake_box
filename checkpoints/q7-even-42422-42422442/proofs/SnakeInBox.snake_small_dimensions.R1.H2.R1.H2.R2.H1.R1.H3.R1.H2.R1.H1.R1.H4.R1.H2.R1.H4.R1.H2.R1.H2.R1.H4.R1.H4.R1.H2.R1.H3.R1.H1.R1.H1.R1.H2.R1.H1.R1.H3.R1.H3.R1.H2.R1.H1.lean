import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s16566 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 9002758786880050085908) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 26941055082509) (lf 12544200349672429617172) (lf 3391803)) (node (node (lf 1140957195) (lf 127554758180906) (lf 1140957195) (lf 1140957195)) (lf 105015642841255) (lf 1843297) (lf 3408255)) (node (lf 801725406134829203) (lf 140200551866527) (lf 130307833233612) (lf 112160789856286)) (node (lf 12550627467) (lf 100344827939109294114947140) (lf 8523833403) (lf 116560447045686))) (node (node (node (lf 11074117765) (lf 101166881374256) (lf 11074117765) (lf 11074117765)) (lf 3288702993) (lf 2023641) (lf 3408201)) (node (node (lf 918828891648401546) (lf 134152767569976) (lf 918828891648401546) (lf 918828891648401546)) (lf 4362543157) (lf 133056612319460) (lf 7527091316375616405520)) (node (lf 810731505810817156) (lf 11953940561512800755716) (lf 7449976881) (lf 102266795671606)) (node (lf 104464276177038) (lf 8707800064226900869260) (lf 1148555360443678910) (lf 123158724870216))) (node (node (node (lf 1122313) (lf 1556542) (lf 1122313) (lf 1122313)) (lf 1089971177462849682) (lf 729113) (lf 3359063)) (node (lf 927820697673220230) (lf 32439015923739) (lf 7047274535) (lf 1245208)) (node (lf 12282175639) (lf 13490512007) (lf 7852679253) (lf 116561655005256)) (node (lf 126456052375686) (lf 936862535504150670) (lf 3391763) (lf 78074720927756))) (node (node (node (lf 110511187435657) (lf 8707628904894762926116) (lf 110511187435657) (lf 110511187435657)) (lf 134702322573477) (lf 2056413) (lf 3441009)) (node (lf 114908697059465) (lf 35738356244535) (lf 16040960235) (lf 139648178307096)) (node (lf 101715094462613) (lf 128107132035269) (lf 8523800631) (lf 7600878312461798129716)) (node (lf 1044931881714614408) (lf 6510223377) (lf 3473695) (lf 96766418878476)))) (node (node (node (node (lf 1138823) (lf 9002812830075578630164) (lf 1138823) (lf 1138823)) (lf 97318390292621) (lf 1098999269854716100) (lf 3408193)) (node (node (lf 5167521805) (lf 9002812845468741419056) (lf 5167521805) (lf 5167521805)) (lf 7010591510958326464662) (lf 193520556802128) (lf 3539327)) (node (lf 5704458261) (lf 1144019321196298398) (lf 1067481769849749676) (lf 139648580960286)) (node (lf 156136825372692) (lf 130305886871693) (lf 16846315707) (lf 112162668904506))) (node (node (node (lf 13221798021) (lf 130853695766576) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 2023575) (lf 3490125)) (node (node (lf 17043571204107) (lf 130855843250256) (lf 17043571204107) (lf 17043571204107)) (lf 12416639157) (lf 6778560549) (lf 112159850332176)) (node (lf 954862087250813060) (lf 117111478853765) (lf 7315726385) (lf 123157516910646)) (node (lf 1315106070263537668) (lf 1695823) (lf 1835200) (lf 116561923440716))) (node (node (node (lf 84122371432583) (lf 1933420) (lf 84122371432583) (lf 84122371432583)) (lf 31339638579237) (lf 15101272265) (lf 3318163)) (node (lf 9346855575561) (lf 138001528610995) (lf 15638257831) (lf 8264961083723387158552)) (node (lf 12282224791) (lf 40136939708425) (lf 7852433461) (lf 1671244)) (node (lf 15637733541) (lf 53331750412365) (lf 3473689) (lf 96766418878476))) (node (node (node (lf 1006739467) (lf 8707655926492527198244) (lf 1006739467) (lf 1006739467)) (lf 828761849185206420) (lf 2056347) (lf 3375481)) (node (lf 114910844559497) (lf 34638576148511) (lf 16846282987) (lf 105563719991326)) (node (lf 972878684850667668) (lf 8560262138234951729288) (lf 17114783927) (lf 7600959377255090946100)) (node (lf 102815948431499) (lf 123709085573321) (lf 3326245) (lf 134149814779916)))) (node (node (node (node (lf 872488965) (lf 134150351650836) (lf 872488965) (lf 872488965)) (lf 130304007577765) (lf 1098999269653250196) (lf 3522881)) (node (node (lf 112711552835723) (lf 127555160834096) (lf 112711552835723) (lf 112711552835723)) (lf 9076653869361651826838) (lf 123709823844560) (lf 86871082516496)) (node (lf 5704687637) (lf 1441187619047669808) (lf 8523735119) (lf 6863008545114027376684)) (node (lf 1288046537603203086) (lf 130306960662733) (lf 1720444884832141422) (lf 139650460008506))) (node (node (node (lf 4765048839) (lf 1507384) (lf 4765048839) (lf 4765048839)) (lf 32439284441139) (lf 5973385289) (lf 3457359)) (node (node (lf 113809185431691) (lf 8707800059272789360708) (lf 113809185431691) (lf 113809185431691)) (lf 12416639129) (lf 15638241445) (lf 86871619387416)) (node (lf 1677910023) (lf 1026932878649892996) (lf 1657385142991847472) (lf 109963645616186)) (node (lf 99517413499013) (lf 12322920481182758518798) (lf 3514795) (lf 123159530176596))) (node (node (node (lf 110511187370119) (lf 134154378182736) (lf 110511187370119) (lf 110511187370119)) (lf 31339638464533) (lf 761931) (lf 3473761)) (node (lf 26939175837705) (lf 138001260109995) (lf 15503777959) (lf 7822320290746845429784)) (node (lf 31337759301641) (lf 57729796874249) (lf 134706416615604) (lf 123159530176596)) (node (lf 15637815461) (lf 5436465169) (lf 3391773) (lf 134149814779916))) (node (node (node (lf 13624254603) (lf 114360215797796) (lf 13624254603) (lf 13624254603)) (lf 1499191) (lf 794717) (lf 3473785)) (node (lf 936845489248256136) (lf 106115691405495) (lf 15772246187) (lf 123155906297886)) (node (lf 1269787) (lf 13893214411) (lf 7852597305) (lf 116560312827956)) (node (lf 128655344099466) (lf 114912724066449) (lf 3162419) (lf 1163278)))) (node (node (node (node (lf 9463472261) (lf 1343524) (lf 9463472261) (lf 9463472261)) (lf 1062946280693907620) (lf 581655) (lf 3342661)) (node (node (lf 112711552835717) (lf 101167015591986) (lf 112711552835717) (lf 112711552835717)) (lf 3825655861) (lf 1990885) (lf 1179664)) (node (lf 99516071190661) (lf 12953526449) (lf 139654017663182) (lf 116560312827956)) (node (lf 87421577519247) (lf 130305886822541) (lf 17114816759) (lf 112163608428616))) (node (node (node (lf 13355786375) (lf 127555697705016) (lf 13355786375) (lf 13355786375)) (lf 102816485367955) (lf 794713) (lf 3391829)) (node (lf 113810124955787) (lf 12953526425) (lf 16443547845) (lf 102264782405656)) (node (lf 3691241495) (lf 6912811079) (lf 16443662515) (lf 123157785346106)) (node (lf 161635054706694) (lf 131405666967695) (lf 3326217) (lf 78074452492296))) (node (node (node (lf 110510650499205) (lf 130857722298476) (lf 110510650499205) (lf 110510650499205)) (lf 11363716797751741530132) (lf 614427) (lf 3195235)) (node (lf 10035389090457605750796) (lf 1126004372998013082) (lf 15638257865) (lf 113259898847256)) (node (lf 10330573028832560988180) (lf 99135754527527676485861384) (lf 134705476960436) (lf 139653010145376)) (node (lf 12416589961) (lf 53331750395921) (lf 3522845) (lf 8707601870102859120652))) (node (node (node (lf 11476885643) (lf 96768432144426) (lf 11476885643) (lf 11476885643)) (lf 93696104730989123407855638) (lf 15101305045) (lf 3219847)) (node (lf 10403094675) (lf 140200686117047) (lf 7315693645) (lf 100066161770526)) (node (lf 10671579283) (lf 1053955576194228362) (lf 1693418338057388088) (lf 102266795671606)) (node (lf 59926672416811) (lf 941365585509941392) (lf 3424567) (lf 91269397528596))))) (node (node (node (node (node (lf 1106053) (lf 93468420816916) (lf 1106053) (lf 1106053)) (lf 59926672416805) (lf 12544308438262711230484) (lf 3506491)) (node (node (lf 5167489035) (lf 129753781469226) (lf 5167489035) (lf 5167489035)) (lf 105015642841239) (lf 1585320401323098192) (lf 3441023)) (node (lf 1220629) (lf 140200551833759) (lf 130307833233580) (lf 113260301500446)) (node (lf 837756402512576650) (lf 100344237589254090412032012) (lf 17114816755) (lf 123157516910646))) (node (node (node (lf 13221601413) (lf 1441840) (lf 13221601413) (lf 13221601413)) (lf 4362477585) (lf 1777815) (lf 3424585)) (node (node (lf 918828891447050372) (lf 129755123646526) (lf 918828891447050372) (lf 918828891447050372)) (lf 3825639449) (lf 7047258181) (lf 100065222246416)) (node (lf 954846693886673028) (lf 11953940565910847266820) (lf 7449944145) (lf 105565330604086)) (node (lf 855771350710796430) (lf 8707854109071898132620) (lf 17114603713) (lf 139651399532616))) (node (node (node (lf 40133852274697) (lf 1605700) (lf 40133852274697) (lf 40133852274697)) (lf 1089973376486105234) (lf 15101272277) (lf 3424599)) (node (lf 927828394321764490) (lf 11585104751532957909018) (lf 16040927463) (lf 139648178307096)) (node (lf 10671546515) (lf 15503843527) (lf 7852679221) (lf 123158724870216)) (node (lf 11879637157) (lf 1071971074416656526) (lf 3375385) (lf 78074720927756))) (node (node (node (lf 13490069641) (lf 6567833613938326896676) (lf 13490069641) (lf 13490069641)) (lf 134702322573461) (lf 1810587) (lf 3457393)) (node (lf 114910844559503) (lf 35738356244511) (lf 16846266603) (lf 98966650126366)) (node (lf 101715094446217) (lf 114912455598217) (lf 17114783987) (lf 100067638165556)) (node (lf 1044936279761125512) (lf 114912858317001) (lf 3490079) (lf 8707655913298387664908)))) (node (node (node (node (lf 1204359) (lf 101165002326036) (lf 1204359) (lf 1204359)) (lf 95119232770189) (lf 990910679573102740) (lf 3440961)) (node (node (lf 5167751181) (lf 9002839867066505691184) (lf 5167751181) (lf 5167751181)) (lf 9076653869361651925158) (lf 193520556769360) (lf 6715299469142098378768)) (node (lf 46732801155093) (lf 1581121) (lf 130307430383788) (lf 98967589650476)) (node (lf 156136825372684) (lf 121510062301381) (lf 16846250171) (lf 113262180548666))) (node (node (node (lf 7231862348606289805445) (lf 134152230699056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12953460881) (lf 135254427353238) (lf 3359055)) (node (node (lf 17043571204103) (lf 129757942218856) (lf 17043571204103) (lf 17043571204103)) (lf 101717107974297) (lf 15906709733) (lf 113259361976336)) (node (lf 1237015) (lf 125908377247941) (lf 7315529777) (lf 1490998)) (node (lf 12148121765) (lf 12322920481182758551622) (lf 3162371) (lf 139651667968076))) (node (node (node (lf 9731907719) (lf 1949806) (lf 9731907719) (lf 9731907719)) (lf 64325255864371) (lf 15101272217) (lf 3375457)) (node (lf 26939175854093) (lf 105015911211163) (lf 16040911047) (lf 100065759117336)) (node (lf 12282159239) (lf 57729796874309) (lf 134706483601589) (lf 123159127523406)) (node (lf 12416589991) (lf 5436465229) (lf 3490073) (lf 1146892))) (node (node (node (lf 9597722763) (lf 9002803831672416895012) (lf 9597722763) (lf 9597722763)) (lf 1098979476296319140) (lf 137453719077018) (lf 3408249)) (node (lf 792713258540826760) (lf 69823216705591) (lf 16040943819) (lf 109961766567966)) (node (lf 7969822186296669536392) (lf 8560262142083443769480) (lf 16577781943) (lf 109963242962996)) (node (lf 102266125508746) (lf 114912858284177) (lf 3162407) (lf 8707800028486463782924)))) (node (node (node (node (lf 4630585349) (lf 9002866873271107174420) (lf 4630585349) (lf 4630585349)) (lf 130304007577741) (lf 974937) (lf 3547567)) (node (node (lf 95117487743109) (lf 129754184122416) (lf 95117487743109) (lf 95117487743109)) (lf 9076653868811560468630) (lf 1594336947366314084) (lf 98965710602256)) (node (lf 99516071190675) (lf 175926222979120) (lf 1144045712696983758) (lf 100067638165556)) (node (lf 1288063580369010710) (lf 121510062301325) (lf 1720444884832141374) (lf 116561118134336))) (node (node (node (lf 9597689991) (lf 104465953177656) (lf 9597689991) (lf 9597689991)) (lf 11289920815357227335731) (lf 729173) (lf 3490127)) (node (lf 87420906365063) (lf 12953526453) (lf 16443613413) (lf 86871619387416)) (node (lf 3691192343) (lf 1026937276696404100) (lf 1657384043480219696) (lf 112162668904506)) (node (lf 1026919682631049348) (lf 12322920480632667160590) (lf 3547567) (lf 139652204838996))) (node (node (node (lf 13490004103) (lf 129757942218856) (lf 13490004103) (lf 13490004103)) (lf 64325255864357) (lf 1007709) (lf 3490145)) (node (lf 44531361882121) (lf 855786745484361882) (lf 1908841) (lf 109961363914776)) (node (lf 31337759285257) (lf 99135754527527676485877828) (lf 134706416484532) (lf 1736788)) (node (lf 12416491657) (lf 53331750395977) (lf 3440925) (lf 6272631652368769122316))) (node (node (node (lf 10403045515) (lf 127554355527716) (lf 10403045515) (lf 10403045515)) (lf 31339772796967) (lf 6241820749) (lf 3506553)) (node (lf 936845489248239752) (lf 106115691405471) (lf 1941613) (lf 1294366)) (node (lf 253979) (lf 15772262603) (lf 1693418338862825560) (lf 123157382692916)) (node (lf 1417261) (lf 123709085556881) (lf 3391797) (lf 90169483231246)))) (node (node (node (node (lf 10000343173) (lf 101166210285606) (lf 10000343173) (lf 10000343173)) (lf 8707655931444491223180) (lf 974871) (lf 3293511)) (node (node (lf 774698310208405636) (lf 114361155321906) (lf 774698310208405636) (lf 774698310208405636)) (lf 35737953558553) (lf 1925351) (lf 7527082309176361648144)) (node (lf 117108257235077) (lf 106115624272048) (lf 139654017630414) (lf 123157382692916)) (node (lf 87421510402190) (lf 130306960629901) (lf 17114816751) (lf 8265069196502723313736))) (node (node (node (lf 11208351879) (lf 129754720993336) (lf 11208351879) (lf 11208351879)) (lf 102816619585683) (lf 6510288921) (lf 3424597)) (node (lf 113810124955783) (lf 864792845495992472) (lf 16443547813) (lf 105563317338136)) (node (lf 10268893331) (lf 12027736546106405347334) (lf 16846315699) (lf 1523770)) (node (lf 1324114369164140550) (lf 131405532717199) (lf 3375377) (lf 96766150443016))) (node (node (node (lf 10268778629) (lf 134156257230956) (lf 10268778629) (lf 10268778629)) (lf 11363716797751741415444) (lf 1007643) (lf 3309923)) (node (lf 10035389090457605750792) (lf 1126002723126591642) (lf 15638241481) (lf 8265096191712208519192)) (node (lf 10330573028832560988168) (lf 114912455614661) (lf 2023543) (lf 2080894)) (node (lf 15637881009) (lf 5436448785) (lf 3359007) (lf 6494019602851450667020))) (node (node (node (lf 13624500363) (lf 8707655929791062081578) (lf 13624500363) (lf 13624500363)) (lf 93696104703966975552176150) (lf 15101305037) (lf 3416479)) (node (lf 12013707411) (lf 140200686117023) (lf 7315497005) (lf 102265185058846)) (node (lf 10671579275) (lf 1679437) (lf 1693417238545760312) (lf 109963377180726)) (node (lf 24741897609229) (lf 1008921229322158224) (lf 3506487) (lf 1212436))))) (node (node (node (node (node (lf 1138821) (lf 96766955749396) (lf 1138821) (lf 1138821)) (lf 59926672416781) (lf 134705007206549) (lf 3350935)) (node (node (lf 1140957189) (lf 134151828045866) (lf 1140957189) (lf 1140957189)) (lf 135802505322675) (lf 1585320401323098192) (lf 3473791)) (node (lf 5704425491) (lf 864796144299327646) (lf 1067481769849749676) (lf 116558836432926)) (node (lf 156132396138508) (lf 114912724082829) (lf 17114816747) (lf 139650191573046))) (node (node (node (lf 11074183301) (lf 127555160834096) (lf 11074183301) (lf 11074183301)) (lf 12953460909) (lf 2023623) (lf 3457353)) (node (node (lf 918828891648401540) (lf 127557308317776) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362543129) (lf 7047258149) (lf 102264245534736)) (node (lf 954862087250813074) (lf 117111747322053) (lf 7449944113) (lf 113261912113206)) (node (lf 1351717) (lf 8707854107422429315212) (lf 2080992) (lf 8265069198701746569292))) (node (node (node (lf 79791760533807327459983364) (lf 1704016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1089973376620322962) (lf 14564368585) (lf 3490135)) (node (lf 927828394321764486) (lf 105015911276715) (lf 16577798375) (lf 98966247473176)) (node (lf 12282159251) (lf 13893165191) (lf 7852564565) (lf 1638472)) (node (lf 12416508069) (lf 1071970524325265550) (lf 3408153) (lf 81373255860236))) (node (node (node (lf 13490135177) (lf 6789194542823244169252) (lf 13490135177) (lf 13490135177)) (lf 101716973625493) (lf 2056395) (lf 3482023)) (node (lf 114908697043081) (lf 35738356211743) (lf 15906726091) (lf 100066161770526)) (node (lf 828746454143238280) (lf 8560262142083443769540) (lf 16577880247) (lf 102266661453876)) (node (lf 1044936280432230536) (lf 123709085573325) (lf 3522847) (lf 107761535320076)))) (node (node (node (node (lf 1204363) (lf 9002839851673342902292) (lf 1204363) (lf 1204363)) (lf 130303739125925) (lf 1098999269854716052) (lf 3473729)) (node (node (lf 95117487743115) (lf 107763951239216) (lf 95117487743115) (lf 95117487743115)) (lf 9076653869361651925142) (lf 15101305041) (lf 7526956208386795044880)) (node (lf 3556941829) (lf 175926223028280) (lf 1957999) (lf 1409068)) (node (lf 156136825323532) (lf 130306155323589) (lf 1144052310303654074) (lf 116560715481146))) (node (node (node (lf 1006706695) (lf 101167015591986) (lf 1006706695) (lf 1006706695)) (lf 105564995944592) (lf 1777753) (lf 3408207)) (node (node (lf 43432789811215) (lf 130857453863016) (lf 43432789811215) (lf 43432789811215)) (lf 12953526455) (lf 16443580645) (lf 116557896908816)) (node (lf 1677910035) (lf 117111747289221) (lf 7047094321) (lf 139650191573046)) (node (lf 12148056197) (lf 12322785372643846045710) (lf 3293443) (lf 116562057658446))) (node (node (node (lf 110510650499207) (lf 1998964) (lf 110510650499207) (lf 110510650499207)) (lf 64324987412517) (lf 14564270233) (lf 3408225)) (node (lf 26939175854089) (lf 138001528610987) (lf 16040911015) (lf 9371765728147973521432)) (node (lf 6715326495144419672198) (lf 44535120437257) (lf 134705544077493) (lf 1687630)) (node (lf 11879637129) (lf 5436465225) (lf 3522841) (lf 107761535320076))) (node (node (node (lf 10403029131) (lf 97867541135396) (lf 10403029131) (lf 10403029131)) (lf 1098979476296319124) (lf 6510321749) (lf 3424633)) (node (lf 936828446616682632) (lf 69823216705567) (lf 16040943787) (lf 112160789856286)) (node (lf 972878684850667656) (lf 5302231115) (lf 1144050111280365750) (lf 112162266251316)) (node (lf 128655344107691) (lf 123709085573265) (lf 3211559) (lf 9003074034455920082956)))) (node (node (node (node (lf 4630618117) (lf 9003074038853966594068) (lf 4630618117) (lf 4630618117)) (lf 130303739076749) (lf 729111) (lf 3178821)) (node (node (lf 112709673787525) (lf 130853695766576) (lf 112709673787525) (lf 112709673787525)) (lf 1515577) (lf 1892581) (lf 102264245534736)) (node (lf 117108257235091) (lf 12953575609) (lf 139654017663206) (lf 102266661453876)) (node (lf 1288063580369010702) (lf 130306155323533) (lf 1720444884563640382) (lf 7600977402648716738632))) (node (node (node (lf 10134560903) (lf 107764488110136) (lf 10134560903) (lf 10134560903)) (lf 102816619602099) (lf 5973385241) (lf 3539279)) (node (lf 113809185431687) (lf 106115288703129) (lf 15906676933) (lf 98966247473176)) (node (lf 2080563219) (lf 1026937276964839556) (lf 16577896691) (lf 113262180548666)) (node (lf 1368103) (lf 131405666967751) (lf 3178761) (lf 76974940848136))) (node (node (node (lf 84122371432581) (lf 130857453863016) (lf 84122371432581) (lf 84122371432581)) (lf 64325255864341) (lf 761883) (lf 3514795)) (node (lf 44533509398537) (lf 1126004372998078634) (lf 860263) (lf 7600977376260437671960)) (node (lf 10330428896601853558792) (lf 99135164195684672269221896) (lf 1103514964915290292) (lf 139652204838996)) (node (lf 15637880997) (lf 5436448841) (lf 3473693) (lf 6493992581253686394892))) (node (node (node (lf 11476787339) (lf 129753378816036) (lf 11476787339) (lf 11476787339)) (lf 34638441930791) (lf 761941) (lf 3539321)) (node (lf 10109040946669330530323) (lf 140200686117051) (lf 7315742797) (lf 139648580960286)) (node (lf 483355) (lf 13758980235) (lf 1693418338862825528) (lf 139650057355316)) (node (lf 26941055131685) (lf 123709085524113) (lf 3506485) (lf 93468018163726)))) (node (node (node (node (lf 13221568645) (lf 1359910) (lf 13221568645) (lf 13221568645)) (lf 1062946280693858444) (lf 1540295949652901910) (lf 3342663)) (node (node (lf 918813498284261508) (lf 127555295051826) (lf 918813498284261508) (lf 918813498284261508)) (lf 4362543159) (lf 1990887) (lf 98965710602256)) (node (lf 117110136316053) (lf 1613893) (lf 7449976937) (lf 1474612)) (node (lf 104464276209814) (lf 8707854109071898132676) (lf 17114816703) (lf 113263120072776))) (node (node (node (lf 13355835527) (lf 130854232637496) (lf 13355835527) (lf 13355835527)) (lf 133603213631667) (lf 729161) (lf 3490133)) (node (lf 711647915559436422) (lf 1531963) (lf 15369543845) (lf 116558433779736)) (node (lf 10671562903) (lf 13893181639) (lf 1126035163149394098) (lf 1572928)) (node (lf 12282290311) (lf 131405532684431) (lf 3408145) (lf 1114120))) (node (node (node (lf 13490004101) (lf 6494019616045590200356) (lf 13490004101) (lf 13490004101)) (lf 101716973740197) (lf 1558312547454107674) (lf 3457387)) (node (lf 10035389090457605734408) (lf 9224227823600260169882) (lf 128108541542600) (lf 116558433779736)) (node (lf 10330573028832560971784) (lf 114912455614601) (lf 1040503) (lf 6863008549512073887796)) (node (lf 828759099600830600) (lf 6510223433) (lf 3408159) (lf 93467883945996))) (node (node (node (lf 7453250302387237781643) (lf 107763548586026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 93696104730989123407757334) (lf 14832804045) (lf 3359103)) (node (lf 12013723795) (lf 105015911309471) (lf 130307900154029) (lf 105563719991326)) (node (lf 12550660251) (lf 59928820162629) (lf 2056315) (lf 112162400469046)) (node (lf 59926403964965) (lf 1744981) (lf 3522871) (lf 129752305074196))))) (node (node (node (node (node (lf 1204357) (lf 9002803822876323872788) (lf 1204357) (lf 1204357)) (lf 59926403915789) (lf 134704470204565) (lf 3375425)) (node (node (lf 3020038157) (lf 6789203556619568693296) (lf 3020038157) (lf 3020038157)) (lf 135802505322663) (lf 193520556802136) (lf 3506559)) (node (lf 3556974613) (lf 1144019871287689398) (lf 130307833036972) (lf 123155906297886)) (node (lf 1279072873453092876) (lf 130305886871749) (lf 17114816699) (lf 109963645616186))) (node (node (node (lf 13221666949) (lf 129754184122416) (lf 13221666949) (lf 13221666949)) (lf 11879686289) (lf 1630359) (lf 3391821)) (node (node (lf 1171471) (lf 129756331606096) (lf 1171471) (lf 1171471)) (lf 106115288719541) (lf 7315693637) (lf 109960827043856)) (node (lf 954862087049461892) (lf 112713432342661) (lf 7315726417) (lf 116560447045686)) (node (lf 1315106070263595045) (lf 8707854109071898083468) (lf 2080960) (lf 113263388508236))) (node (node (node (lf 9740205138888510980100) (lf 1900648) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1482805) (lf 14564368537) (lf 3391835)) (node (lf 1187857) (lf 105015911276699) (lf 15638257863) (lf 7600878297068635340824)) (node (lf 10671546503) (lf 1035941177416278150) (lf 7852564533) (lf 123158993305676)) (node (lf 11208532105) (lf 1712209) (lf 3424537) (lf 81373255860236))) (node (node (node (lf 7379382255801213173892) (lf 96768029491236) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 134702322458773) (lf 1663131) (lf 3506545)) (node (lf 114910844559501) (lf 69823350956063) (lf 15906726059) (lf 102265185058846)) (node (lf 972861642219094152) (lf 7969930299079227113608) (lf 17114783975) (lf 7527172400960118521908)) (node (lf 1044936280432214152) (lf 114912858316945) (lf 3178789) (lf 129751768203276)))) (node (node (node (node (lf 80273610948740) (lf 129752305074196) (lf 80273610948740) (lf 80273610948740)) (lf 130303739125901) (lf 1098997070629994644) (lf 3506497)) (node (node (lf 112709673787531) (lf 114361021104176) (lf 112709673787531) (lf 112709673787531)) (lf 9076626847213796245654) (lf 15101272273) (lf 83572547584016)) (node (lf 5704425477) (lf 175926223028272) (lf 7449960527) (lf 98967589650476)) (node (lf 1302559) (lf 114912724033677) (lf 2089087) (lf 123157785346106))) (node (node (node (lf 2617319431) (lf 1458226) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 6510288981) (lf 3440975)) (node (node (lf 87420906365067) (lf 130857722298476) (lf 87420906365067) (lf 87420906365067)) (lf 106115288719513) (lf 15638241477) (lf 139647641436176)) (node (lf 2080579607) (lf 954875284611965060) (lf 1657385143260479568) (lf 105565599039546)) (node (lf 15369412773) (lf 12322920481182758551566) (lf 3326211) (lf 139651802185806))) (node (node (node (lf 10268778631) (lf 134153572876356) (lf 10268778631) (lf 10268778631)) (lf 64324987412501) (lf 1008925627771322520) (lf 3440993)) (node (lf 44531361898505) (lf 102816351084699) (lf 16577781927) (lf 102264782405656)) (node (lf 1253401) (lf 57729259970569) (lf 134706416615636) (lf 139651802185806)) (node (lf 11879620745) (lf 6510223439) (lf 3375389) (lf 129751768203276))) (node (node (node (lf 11476770955) (lf 101166076067876) (lf 11476770955) (lf 11476770955)) (lf 1098979476296204436) (lf 6510321741) (lf 3449251)) (node (lf 7674638247921714299016) (lf 69823216672799) (lf 16846250155) (lf 113260301500446)) (node (lf 972878684850651272) (lf 7181295691) (lf 7986913337) (lf 113261777895476)) (node (lf 128654404575370) (lf 123709085556937) (lf 3309863) (lf 96766553096206)))) (node (node (node (node (lf 4630814725) (lf 101166076067876) (lf 4630814725) (lf 4630814725)) (lf 792728653582860428) (lf 974919) (lf 3195205)) (node (node (lf 112711552868493) (lf 134152230699056) (lf 112711552868493) (lf 112711552868493)) (lf 31339772813337) (lf 1925349) (lf 116557896908816)) (node (lf 117110136283283) (lf 12953575601) (lf 131407344877774) (lf 105565196386356)) (node (lf 1288063580368977934) (lf 130306960629957) (lf 14093884496544902529086) (lf 8265060189303468556360))) (node (node (node (lf 11208302727) (lf 114361557975096) (lf 11208302727) (lf 11208302727)) (lf 133602945179827) (lf 6510288969) (lf 3375445)) (node (lf 113810124972175) (lf 12416622745) (lf 15906676901) (lf 100065759117336)) (node (lf 2080563207) (lf 5302198343) (lf 16846332147) (lf 116560715481146)) (node (lf 161631833481222) (lf 114912858267791) (lf 3293449) (lf 76974940848136))) (node (node (node (lf 9731907717) (lf 134155988795496) (lf 9731907717) (lf 9731907717)) (lf 64324987297813) (lf 1007691) (lf 3539297)) (node (lf 10035244958226898321416) (lf 1126004372998078618) (lf 860233) (lf 112160387203096)) (node (lf 10330573011789929414664) (lf 99135754527527676485877768) (lf 1103514964915290292) (lf 1835104)) (node (lf 15637717129) (lf 6510223437) (lf 3490077) (lf 90169349013516))) (node (node (node (lf 13624270987) (lf 134151425392676) (lf 13624270987) (lf 13624270987)) (lf 34638307680295) (lf 761933) (lf 3187075)) (node (lf 10134659219) (lf 106115691372703) (lf 7315742765) (lf 98966650126366)) (node (lf 3959676955) (lf 13893197963) (lf 1693418338862694456) (lf 7600896327959819272246)) (node (lf 26941055131661) (lf 1008921229322191048) (lf 3359031) (lf 129751902421006)))) (node (node (node (node (lf 10000375941) (lf 1392682) (lf 10000375941) (lf 10000375941)) (lf 1450033) (lf 1777863) (lf 3375433)) (node (node (lf 7527046280383705464964) (lf 134152364916786) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 3825655833) (lf 1990891) (lf 6863008529720864587792)) (node (lf 117110136283269) (lf 46734412161093) (lf 7449976913) (lf 139650057355316)) (node (lf 104464276209806) (lf 8117504253868195217548) (lf 17114718399) (lf 116561655005256))) (node (node (node (lf 13356032135) (lf 134152767569976) (lf 13356032135) (lf 13356032135)) (lf 837769598330101906) (lf 5973286937) (lf 3539285)) (node (lf 7600770206283894702214) (lf 67624193450035) (lf 7449944167) (lf 123155503644696)) (node (lf 10268893319) (lf 15503794375) (lf 2007157) (lf 113263120072776)) (node (lf 15503646887) (lf 1071971074416656582) (lf 3522833) (lf 129751499767816))) (node (node (node (lf 10268844169) (lf 93469494558756) (lf 10268844169) (lf 10268844169)) (lf 99517816152213) (lf 1810635) (lf 3375473)) (node (lf 114908697059469) (lf 1564735) (lf 109412288176133265261412394) (lf 123155503644696)) (node (lf 84122774184073) (lf 128106595147913) (lf 974903) (lf 7527091336166825705524)) (node (lf 1044936280432230564) (lf 5436416017) (lf 3440927) (lf 8707628891700623392780))) (node (node (node (lf 1155085) (lf 114360618450986) (lf 1155085) (lf 1155085)) (lf 105015777091763) (lf 123160135106764) (lf 3383707)) (node (lf 12013756563) (lf 140200551866551) (lf 130307497500845) (lf 109961766567966)) (node (lf 12550627475) (lf 59928551661581) (lf 8523833451) (lf 113261912113206)) (node (lf 59926403964941) (lf 64327135043605) (lf 3359035) (lf 90169885884436))))))
set_option maxRecDepth 524288 in
private def p16566 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12ec47e4a118892284250dc13b02cd0cfe19f842a9433064422c83ac942f0dc41d14a158606259212bc25504ae21ba509c16902da04540244a1188f60fbc24846298caa18a24a5c94b0c4d283e18e853f081102be05780b3001d283609e899a94170c74081840a94130aac08e89ba940f04bc0c94a0588ea04244ba4623820610322edc2e3130a10542ed46138cde188a2ecc65712ea184c2ec4a038af219a433ec67f0cfa164a500c93b0af127fe2c082eb0ac2164a4b1c4710b0205d41768963082a233620988cc93fb160417582d492ff0cf41f5897e93f7157c2bc49f9812a003a4fbc089031527664ec831293eb041c23a85491289176e18886070c1619fc33785db0cda064c4f9c41b0af127c62e8860893df0cdc1ab49c388ee270a4a1c111128527b6088818893d7093c0c445ad800219242d6493385fe24ca4c6c47102e626324f4c1811201279e097815893cb040c0c449e385de22e24f0c1030805277e226806101e603c403580a30046007c1b3842702cd27762e885bc8b9318942e4463d8caa18f22dfc6130b7d18d601e80c08c5719fc315415d8032026a0aac15d082a05522e6c5cd075e184c31a49db88b6114c0c449d982b2171c30549d7886604442a484750805275630883128ca7268c32988c68cc7199433149d38266261a499c2351265267e2b4899f1301269621a89a4939304f40cd816d02d202bc089804892670aac499493585c604bc1868935129d267e2c382ff02fa267c4e449d185da23324dfc441137d273e20189cd935e15da4e5c11f022e003a4e4c149138f05f40d1499382ea264a4e2c427084a0a324e1c089030d27061b8846a937f056449485768517044423a854912850a261448429051526f64ca8572919b23340c949bb828226e62238168936f118423182d6936b064c4d9c93506212596231896492b30bfc4ac49b180c2237a4d7c8db0cd5012602a8049001d180633d86008bef19fc2fb46418cfe190420e49ad8ac6159c250495788b6255a4d5c5250af11846309861093531a14318c6650c61269e021815a934b04240ac48c18abe0a6446049a3887226862388486933f240c16c499d85c20c3216ac23105a9266e18088c2933304742064997887a135c2bc4483886e0f742414995882e0d5a4c9c1070311264617b8991006606824c8c2f712ce24bc0bc800e8d0f1a1c45c498f85e6230a4aac47112a926364aa812f0cae064c2f2c6130bc9262e418884d04a620624c4c47b07e612422fcc66f0bf1261e238843b12aa056432785c78cde171a343c68712ad261649b819293070ee428b45858b0a160c250495f803e048400680a28bc7178c4af830e9303161c18085a092ff02dc1e0497d88fa10324bdc325081125e6255850292ef03ec11f497582ea06224b9c18912e317442e2493182e604bc498819292df233c0ac496d828e0d04215496b846a0b4a4b4c29704f1259e17b8965829206724b1c4870c9619fc2ed867d11a525860bd80af0335251621a89448bfb184c2fe46538ca6257e32a860e92bb192c4adc67f0cf9256611a828c92af1584177859285fb0bf40a488c292ab10ec24349538b2619f433f86070619177609c823105d20b0c300867b0bba064a4a8c8dd0805253e17181770325253632688bc929719ec310463b8cde18ea4a4c42f128f100c46e88bc928b100c0ac86398c7219ec2e248d391a6064a4a1c4030c7619bc2e98188928305040b4493f8caa178a49ec8d50311174633d85d09277194c32a867292730b944628937861a24d62ed867f0c0d24ce0a08569051924c60c485db0cfe173a497c17b033924b623e8325081513460378900899f1344267842a9257007c05149298ce6172e32a85ca814b01e423540a181420014052492789ce07b2492c4b90aa1248e23c840c924301d40f745e78bd6179a1c4c389073611aa48fc341001d2476222842a923713842814919830205fc00749178076070248ac0fb024116ae2d58000922712dc281491189de11aa1c3c397070e11aa2f8c6770be116ce2d985cc921f00fc21545eb8cee17aa486c03d077a132c1a3490b8a02139627184e508d524262708514920f139c0f74905805212f419843a788460a421d0c3a708be0e82481c075120313b40f7450b88f2110c24845078a0e125c28548ff8cfe176a062c4af09b9030e0618009018923f629c82610aa923ee01784c1037123e60f281dd0962137247bc07b08d523d629c84ad0a9d23ce2bc83110cda19bc30548f18ce21896332862491df11241fa849091db110c21548eb86e20f02474c06f0412026a473c4ed0a2d239627781ee85b70b6c471c58b0b121282275c17b001d13a627584e908d52386226816a91bf11340b648dd8c9a236e33d863891b3061c31d866f0ba5235e2388187090a23562e8867b0c9918ce1b683828b6316c431948d38836164a37ac33d06e20f8c1e0451b85ea1bd228cc51b09361462468c15b119f176c33f85c2919b164c343c5e30caa1a1a16ac175058505be278846a82cb05bc211816485a70b5423482d29197050c0bc81a2919312b426e48c785420c32462c1731155230e0be819c918308c413c48bf88820a7c2bb48ab85ca22e228fc5230a3e22aa45ec42f08da121a45dc19d02f2048245cc139032501c6036807108d522de24b88b5804a06ca459c0fb0481) (q (ReplayFast.packedGroup 6 0x133c0e04ad7888a24b238cc46303391b3600f8023081502be54c80af09d72a640d0819f028e13aa025c0570096003a10ac02104291af635e86cd05661c643b94ad580d6030238cc6bd05660a5456a8719055a2b5a38cc2b30e312b5e3b18133152d2b5615986bd05721b12569c17d033d0da6211842706d12b4645f893b12a91c6635e8718816b0d1405a83c0959f018c1b34ac389720da22aac49f0aa92a660bc81430339251e23689468bd317a419048c185e6067a403c143131d1b260978a988103021404046bd91822b0c14a82ad05660ae446086cd06321af436d854908ea275c08889cf11b6157c335864d0d9215ec24285530a5a201a12cc9d7022208c412c4acd8d9608c43674acb8c9a2552564c3c9158f0db41d749cd88662732562ca6d0bbd17ee2fa85fb14992b0e08387fa958314ec12049f3828e27ca32ec3d506da0cdc32e46cd85720ab414a8abf15821af42a4847502221b324fec9fd0c021a044ff46cd8866168c36689ce8da310cc21e86d095832b043a945c18b8215e2560cabf11820acc2a481070aa6204255fc2b30e3917d609c85f4957b0de423545fb927e17ea460c2b9056604922fac2e9118109662fa82589577157c2ae8784956b2ad455e8abb10f12af60fa82010fb92aee0fd87e0956b219c55a885e957307d41018882956f07f44494ab583ee1f5a0a6c0f702992ace0128ab1897606ca36dc4390db525be097896f140d25762ca895d09091b6e21984410db5131e26384c5085519f633e8484842b12dc10a81b2955f04cc0ac4aad863e1002555c5490d392aa62bb893b09091b362ae855f0d992a9e220861d0b8e15e420d8158954b0b5c47282d2841f083c4834aa3844a08722fec5fd0d1118f609989be8beb18f42fa47ef8a921b723e0c42303391ee63e087b901a21fba550c3e109112a7e238843914e5298e2388a62953b11c44d188d514c52a6e03282b10282237a54cc107130d0a5e08382968cfb19f4325494d91ba275a094c5d11299049609480070249235e1ec808911ad2a5e0848986952b13240e049e3800a019a467ca47119e278a549c1070546261a040c08901020c8430c80009503008404d49e9846a161c540856905a627a42d0491389ce244a548c8d512a90a5e14b8158951f01bc0f74a8d9242192a545c4bb0a9d2a262368484950f13c403d81ee950b12dc01081b2950715742bb44db89b2136c2504a81846a161c16b4a4b815a292c1d7427b8c9e171c32585f7026605640ad8103008209b40f2822f036a09ea2f4c6190bd102e60bd80b9033529fe26b843d0aba0db419b8511075629a431749e382e6278a53ec347085526be4d7857294d31874309841d0af20d5c095829514d117062e0867294f723fc3158a4f949e064253cc4ad119229de24e855094eb298c539c8d5090d29c6035809a94df0a642bb4a6d8c3a15da535c5870b4129a6020816c94cf05040b6497d867a0efa33cc47d12fa102c29f831d0cf1299630e86130cf1298e0b98188865f008c1974667885205a21e9c46d085e0f4c18f866694c302d40074a5f8ae220ea52ec05f02c9296e02f816c94b308f429e416b883e109c0b54a5786e20f1247ac26911ea09ba52ac42902d9294e318865094a304f40b64a4f88320eb2526c2e902ee22e2525c4590321292601b81de948f04cc14f89a4948b0c0c0ce4a438c621a142ca45cd825e02b42e681589483008c1984591875626a42c84a278cb6079a1aac43f0a7e104418e8359144e0d52232c4650749007600e8066947f15a418185a0946b157451a4a19815a286251ec0671477002c09049e18a7e278251cc2a302b228de20d8576946b14442c8439d873a008c199438388b20e0a519c01f013527364eb85491399255e22b8590924323fc4ad895713c5162e16b82d30b162482518c55d0b2128be00d8066945b00340904a2b895a2324514c49d0a9d289e20c857102b528962c085938aba164a311c53f0c450eee27483bb06f127ee14f89fa94470dd41cf4a2182660a7c0ad49bd89ae26f250fc4b30a0519261b9846a8297052c3244a13825e05cc0c8494b88e2121c0b9864b11fe06422d6c46d0a9216b2333c40111b61934242452f875614bc2d8c5b10ccd0e061a9894b070127ce0a1800e9323066c0be830692a312e4198455986e20efa2a9c5590932154a2d6c9510909124e2d68492929312bc19849438b8e187422089f3134919ee4e283668cf319ec2b946778c3a19dc33c831d0a7e104233fc029097a06ca33dc41706a519e626b857a8cef184c30e84d706a6105c2bc466f86da0eaa147c25f03920a3a336c2350511199601383308cbb14441d5465b8036007420546598a7e040c2074655804a103a324c145001d191e2238a128c8b11d44a1464382922642313c46d1291146e179851a8b8319542e045d78caa175a30dc6790c35185e33c861689bf199426f441d8cde107230ec66f0cd9117633d845c81eb19ec07a46058cf6189a2f9c67b0be517fe33f85fe8b5f18142d746198c0a186219dc649067516de32485b68b5719dc2d544df8cba137a249c65b0925186e32c849288bb191c22e441d8c8610722e0c64508390cee30d833a8b5f187419d40f58b8203d2000c5af000127462ae84c18b0205dc4e841bb898206ea4bdc44508fa25ea50ec13d033922fe2af88be91fb) (ReplayFast.packedGroup 6 0x18045cac4151309180617181770542231c4c28ba70c150b0e2ae817705da16045ca85930d021a0c300861d0ae6092c1614bab89f61f3a1bcc4f106f12ea61118312974f187451b4ba589ae27ea5d1c60b0625248e22189229743110c36689508c1b18341894a0f8aba2d1a2bdc61d0c2615ec50783529253088c3534359820614fc491415b86b2056c18e853f165d056e220804309ae056c4948412895712ac26e424f85ca04bc186855f0882181c30585f70c3a171c13c88bf049e05625cfc4d707aa14c20dbc1b70b692e7607983b901d529de24a8a76899b0a9449a434383820d0c26683c496db12545b64b9b898e13724e7c433139d2e6614882890aca090a5cbc2a3053e1d8a5cac55d0b020bb45014b9389f614ca5c8c06303c92e3e0128a60971b06ac1374883910609aa5c5c06b01792e2624b84990b192e1e07d824280a7292402981e6970b2acc5c1c905165d154659785350aa212542b64949929229e459749518886248c4a88b1c86630d8c32d833086830d0448e4b8192b6164a5bfc1e703ba13244644b7d858a08625bdc31b05ea16925bcc1ab15452dde18d82f90b4925261b0894896eb2d7c3394b7381f60b5a0dbc5eb036d2dc627185a08a03139c2804b6f895613745b6c49b0a012dae27381f096d31084211828c96c3125c24f8550937f2d84570483b825e0a8c2ae89be8f7f1efc41d47fd892e127c2a747bf8ffa054c3df42118422141a414c829043100de0ef803703cd20a624b882896bb2d845ae4b678426141a5b2c539169d2d8e25984b508212d8624c849f0a012d660f48b5894c312dc0d9409f80de027a058c0b114c12d7e2e589e696bb12cc2a7422f853e157c30e85f9117e09e429f822f04d913062ae84c096b7056c1a8883696b306f40074a499492079a1d3c421074d2d5e3cb81ab149329240334b5585660c6a5a9c49503812d4621c84870c9e18742e38a3886ef02dc0cf433d867a0dda537c55f14dd2d3e25d855091ef161c47b82d8806f00dc0e04555892e15525a6c44102b615e402084d303c92d2e32d81669693088c34c460d8cc61832260c12f098126ce4d981968bb705dc2ed4b4785ce261422d8952936b05dc17189b489f3090c14944f589f213d430d4b3588820a942bc4a1b82ee0b8c59a459186da0cdc2c8408d811a024c007488d888e045450d42398472040609d81008ccf1084333436b911a225c1ff8804866b0dac1b384af06692d16340860105852d06239845c961f04745a0457582822c3a209c575082615ea5a1c14100be0ac40b64b41856e297259fc26f04d214e412245918aba160428885908ac715a42b18240967b11241f484909677107c24848f1881a2c7429f831d0af623c41a94b3987da124420f84230782119c0cd4aad88e62ab259bc471125917760bb85dc964711dc4fb429782660a5a03bc45f00ed16b621c85ac8f2f0acc5914255879e1e5a0a1c1430335069e25281a682bf09540af4ab783ea2ada4fdc44113f528862208a20829b00d40a6489180de2242368c4410da12ca603a81ea948b0524522498f827a263a58ec44316392ace1338ab294eb0abc0a08b0892730a7449c493f822229d2301c2c30c06180449f868116512cd62f18194963f08d40d781ad163d0eee235807780ee0eea4acc56912b12c5e58b826e966704f40b68b3192c2012253ac46d085e29d2597c44308f21022596c46d0cf92cae1b488de965305dc469c2ed11a50b2e165846a964f20a410c4b258ad205042154b23835608940f34b21854a2b8a58fc289037a06fc48c88e305ad0dde058837707812c7623c840a9637000c0904b1984de12cc58bc2690a72153a58ac25f05ad083e037820e962707341484b1180de07aa503c177140d2c3e155816c89fb13f42504b0d82e611c40c34a89885e2a220afc25110ed05360af814c9307138426689829617112c4c44b09889605a23cac3d70f291e5e1e583cd0f2d1e561e783dd0f2901ce07c8073001d1cd601d85668e4b1c944ff873495ff052417b81a0912710f426b8a6490b3111c02a811b02cd21563f08867040e224a414c1ed03e201bc10e450589ce12dc10685048a532164414852910a922461058021014522060f8821690e7220443981f51121220e13780fb04891f764418aff0fba07f43eb4aff83fe2bfa441c7e710ea07ec4414b07800a00340914b058006002c0914b03830611aa580c5bf0cad1a8604580870d412bfe103885e80e301c45194afd8b8a17440c24afb91aa062a49ec93d090d2be627681ec95ef016c027800e95eb2a444c94af3801a049a578c0710d9a026a145c4330515245e05b851688ab007c093418d899a245a0c2c18508aa06322c5c17d0b152bbe17d80ae95db11bc1eb848495d708944114ae98632208a573c06f01392b9601284108f83118c3e0840e951b0094014840a9403280424245678382159c26685a0925b2a3424346238c3a171c311463d888a25ec496853f020618f2387c76d09f61c3a2e4cae50bbd0d6622084d70086056c2e4835895cb0cdc20e4ae388820562311c4410c4622fa22bc457075522ce30e89968b830cdc2e046238c46056225cc44308f22b7429c88b3097118f62af863c8b17162c0cf4ae18966154256fc44308f22b6e2048adb081912e62a884b908152b76206840901f62b6e013812095b3))) (q (q (ReplayFast.packedGroup 6 0x26d4410813700be07340e7822d1036205c0f981a70bce06ea329c477031118fe17181771536017c494830d130a182c20d88b28c07156449a86c08ab3156414e86030e5518b602f822702da079c0ee813f1529184602d860d82320592301c559054a1d6c01f86030d8115662ac89390e55180e499873a8c030fcc28545e388ee022c0c545d585c605dc4558a070d95173615286c08b931d3405686988b8305dc301454b8656104229ec54b0a7916c60818aa68b530aac4a0458f8b1e12fa2bfc087031515ee15489588ab300fc15488308a8f1b3404e402b8652196c3668a8d005514ae2f18192807f00fc25f404d864a111448f804d06cd00fe01f871c86b7040c54e431188f60f9459d8558849f0f9424841db87ea142a0adc32b165d043603580f2807f00fc041406388722aa201fc2a100c600fc0ed8a1108f6056c2258b0b09220f9412783110aa60d6c5d3878d0f1615242a3810d0ef10d6e35686a50a921802188c03f00c6076c508815b161611ec225849107ca093c1e382a10a86182c5d68ba90d49093e3c389290d4e1e740568a1a82b72844150824f087a135c0ad83110c02104c367878d0ce6042c5af4311854215243f789350f19056e1508a11049e11ec2858443078e0fcc2a1860b175a1a940ad86ce849f1e1c49a86d283b70a843c481db02ee0b8c30085fb175a14fc2a4877d130a182c3d485690282106c30e850b165e23b44cb835b0f31076e3c489350dad00fe0ed844b049e2844585847b09220f1c1f2803f0aa614ac150857b09ae0c442bf860b044618744798549082514ae15082ff0ad229ac28685a909ae04342a486ad0f5a088c19b80ad0a5516a6150879f0a92043201fc2a1007e15ec2a1860b0623135c150857f04460c44172872a8aff10f435186ab0abe04e42e0457b92521a9c3ce89b30ef500fe17f8569028229ac21584cb068e00fc1588290849f076c15080630afe112c2858479049e0fd41f486a90f4e088c0568a9b171a1df2295c5310b620ec2127c3c70f32093c2ea877c849f0bfc13f8b4307f1076e150830b0b5217242a981db057620fc2a487ef049e1e020edc5a9142217242a982ff0ad229ac286857b0e8a135c150860d0b9a20fc42b84c303b612ac415852b10b518362a988510b9b15243a9457b8da20a841e383f307ca173426b857b04461834298457b8d5a15ec34745cd8da21b4c353879d0f3e04bc2a4810b128a11442e645c988f62844150850b078e0fcc1f285c90c22093c34786d30a8e1b62308c77b0d461b2c0adc12f02b5172628583c708860a8417f856914d614343a284d70a8619845a485308b53018c3a4457f8c8a1ea22bdc54902162dd42094547815a10f42af82e5027217240cb43b593aa19d21d5c6110c7d0d6620a8a3685cf150c1118ba284ff15a40a08a6b076a10aa031c0630e3904d615289e680c7018c1d5813502e611dc13f8439090e194c32682e30ba227dc352406380c60eac150813502e611dc1ac82e70d4914be171873a88e7102c492840c84ff0a84418893902e61e3c3c182e30c02231c13f884087570c2c2d480630a160fb41fa813500c6142c1e382a102e611dc1d5835985c62e541ac43ab8f161e1c19b84d7087a11e4221857b0a8d0dfe5b08516826b2edc18585a700c611cc3b9850b078e11dc0b98479088615fc3b5843d09ae17543b182ff0ad229ac28681350d3a0fb43b7836d066e14bc1d5862d0c5e1744309818b06fe0d4a2eac29d118a150c2ef457f878e05cc47783e90d3a1dbc044822306da02b406c8a7b0b7511ce15080630eae142c2218479078e05cc23b8939097e11cc17386a307ea0fb43bd877f087a135c2a183370a8f23c42e989e485cf11dc17344bf8616169a1acc17308860a8446389850c12182c20d85d10c3a15dc1ac818888e7018c28582ff0ad229ac23984bf0a8e0fb434c454780c6142c239847702e60f1c23c844305421d1421e84d70a86174c0c48103020e10344788a7711920cdc41c82b10db1150e26b843d0c3a15ec20b8996897f14340b981350e8911ce23c82a111de1a6423b817305cf02240c585d10c122ea2031c0630dba1e343b882a105c605dc23b8939175e180442088310f0209fe304827f0ba227ac4174063976e018a041c30b0b51018e36e80630f621e7c3b88473089610f40b989390f02020c3d982ff0ad229ac286813516861ab209ac4770112088c0c58b9f0cc61752086c2b1107d020e23b8173054215741738a6d141e231c4a985430a8e04d409b86070c12182c2bf895b0ba218742ca8189031615e425f810d0106124a36ec6450e39018e562806308e71b743b8812f020e05cc23b89731641018e562806281db042435a406388e619143b986c5021205cc0978b210b86171447f85d10322270c0c380a70d3a01fc1fa806301d9191621985490c892b16562893915361e02562cbb108662a6c5dc8763118a157c14e8ac4977310cc322c1730c892ede1858bb5890216a25d9c29d054a1b2a5d8c5490e392ebe3c68771175b0b8c46348f38f3e1e0421e84d70abe23ca4d9c2e5027202b44d94b8d85ca04e44d94ac3856e2e3219fc56b067d027e105809e82d7113403282b7035605ac58b826f11ea2b0a5a3c56905fe29aa536c2e70aba2d1c186841514da182a479c2e511e52e9e11184d70bb51806150817705c6) (ReplayFast.packedGroup 6 0x27d640f81fb10311a3604580870d19216e42d8a5f10a507fe42481ff103d25de41187cb03ee207a344c1f30a0d18c60f980a086af0d5c4bb45e58266188a2f0c47102ea021c57d8488875f179434485e10c6202b428883ae93e300a457249ed948a11a451f49eb93e610aa319c2af0ad20a421d6c33706da0eb431940eb8456017c075499d853a2672200c1090801279e016813102ad26be4cd83010b0e10a44d7819e8c6f0a941ac8b20894b11d4084818686ab0d54081815502ae15c444f439f88960ad408e84a502c90c9e08189c281c304f44b080e1009109c65c08636809b0254233846307e22b5c138802b01f2165c047804d13950256233846307e20c9c04a839e935704f44d549e582fa161c18082d891bf0f541e5873e915f0adc456c06511bd22a611a82f10cda09ac0e1831a8f9303240ab409d80da027231fc63f0ded1eee26b877a8e0b059c0ec81688c7f152438246198f9203243dd45b98c7e1b9417086e6808b18642dc804490bb07fc42e42ab892a0aaa453c7fd143d1a5e5558696914b0d7401c834690f32ec43a948758e5e1ba4174872290cf050409e83048a3f219c28f88a50a3a229a433c8a9115a149c457485f90be2ae455b887890bf219c43a81f910bd226605b8afe90df04ec122480b85e60bdc122425784ae202a436c86f0496094c436486f90de093444c425784ae22824eac47513d90ef61de80c2939311ec12749bd853e265a4dac421006526ce1188b4513fd192632484a0935f0eec2d049ab889626a64d48940876f112c0a48569060628544a0892f092210ac1db8634935300cc0ce4051827e014446f49a782660a7c0ac44a588f2196c4a8409981220264007437d96c610442068399088a2902190c37d069a0c820d4c4a50351266614d8aae92ef10fc4d34945827a11360b68b3301c303840bc819a87670fb41d9402b80c2113423e832515ae0fc40158367022a247c0478a22911b002c00680c08bcf161c2d2433587960cd207ec23f12ee03f40b3408d811a018422686bd1686237c0b2813b128a024c2f38126811b01844468945011a04fc15c89b0932310e450049858ba2193424449458572018411480f307ea0f1c0b2894502061bcc3ab86038872180a4c1c439129525f658080d8927710e426b8483127615ca019c16d02d200cc00d807292b30e7c1d2898312af16842d24953888e046c5a547e1827a25840cd80f102f2012233bc02d002203240234617894623ec19086170bd9159e03a81f0882b1f8433b4357882a10641ab41a38ace1cd40a381a2913f10fc20c815182a20d5a43bc447133121561788b1e8787227c43b824911410d1622082a50aed02f61df83c3068a02f23f0c7e110aa08043f347e1840e080c3f0467790ea19dc42a494f899e29f213ec56104f9253627781ec928b04f446f48178c5623fc40b43d988de0f64244459781f2048222fc13d1322250222dcabf057511662b485a0875f0ec41d7841712ad0ece05b8b3908be118c1e084270335065e0cb81950832106c22c845b076626a42cb4941827a068249bc20d14c124a624e81c085cb0b9409c81730a5524964e48179166523ce084896e847708ec13648f182da073418d48eb8206054c1aa48e1821224c241cc62b11fe20e2469c6bd057501de2338076820305fc08048d18aca2962463c4311559050e0bc8142918b10f45344679887a19e2311c29f0c4522ce1e58a7e8faf110451c463d853e18f23a7c43d14c915662ac839e8aaf02b43a7417782ee256c47f858111a512ee25d85568cef08143eb44b1896222d2203c4070ced152e558854b036519de50f83a487d70adc33b433d87d60cf204fc021013d01f61ba807c915704bc15289b484772a2c13441018476040242bc371078521462a48a6e8c7f0b8c31f467780ca23822d8c32d0815122e21c84d709160f7432785b10ced20e60568838907f08845c9483d808626f241cca4b08320ec2299c2210a6509ee269827a90570dc41f1897c9037238c2354817815a293a301c4710c0612123d9c47114e62c323d6c9af0805184615b86108f53253445e43358a22290c3374027884e0cd401383668f4f108452a479f825e1e7a1d6c07f07591e7e15189f48cbb197419b841d0c5d1dce236810b0a922d4236ec1fd103d1b462af899689170f74245428f83ca0a3c0ee46ad820625d2330c55d140504de08981368bcf0adc2f3402b889a046c01543ad81d603cc05383c7075918fe17287208927043c24946038c9a174453145e7835618b22edc44b1685175625a84b30811167e00f81228aeb25c44f34559896a140a187c3e711d50c3601f873c8557126c2814191825e23440c8427187e20c941cf4239854e2dda116c2290635062e18789f1031506ee09781390d95069e09c872a826f05fc11c403f8b1e12fc09b8559010600fc0d3844b037608b414e82b705c605dc18786070c1223fc2e8894f025605a4081811d031211d43c0422d856e0b8c15e830b031e0c1441941bb826e06ec14e872a8377069c2ac82e302ee00fc15b88330b3e20f418689850c16105420d861d1355069e09b855905c62ecc49b85d4826f1564041803f026e112c50485a90206069c1718177061e18242e8818908ea1d4a0d3c44b0aea017c5a441378b9a09c42ac8083007e091c185860308960aac2ba863f0bb6)) (q (ReplayFast.packedGroup 6 0x12be37e85a30e0d0d6e1ad86f2895b12bc256840886b713cc38e85830b0e11841ad859d0bba15a40a082af051a2e1c3308439134219342e881730e41177654f85830b0e15f4230817314c6275408186610f1a17743c0435b8c2e1c74279858308c224fc3c9835b0cc113ce39684f30d821c74151858708e2041c4aa89870c9a04bc2e889930df51cb6396872489e7185c39e871d0d8213cc396c5a30ead13ce2c3846908e22b2c2e8899312aa193c2e384f3148a1de2393c78f0e0e17743c147258c2e1cf2390c9d50ea51c6e1518ae28d0b11c457a468387c21a8a30bc6170e391a0615286c48cfb110c2394661888e11ca28ac30b0a29185e2c3873b0c2e0b8c2ce88408c2f185c3794659842e2ad438645598ab2141a30bc469148a0c2c150859d033a04f428ac2bb10610e761f28371073a285a10dc4e1143d03a607480e504350c7e1a78616859b138428b41f983f2080410281f710c107e60fc87d903ea1f7a0fcc1f904061f4a12bc495092e14520afc25702be1ffc129881085971dc418f876a81a70b3416540118022034c023464781f6048a319c22b0635036611080d886470d3c19145b98b7221d230bc0130c2d10c621784308c5f11044d3462d828218ca200c43508010836106891286f313844bc407b80f60de2311c43d107910fe21f8b5a845f04cc117461b844a2d5a147c2a9051d17f65a1862c8bf310cc3d6427f85fe09fa029c00300a516461e585908bdb0aa458f454b88fa152a2f0c3db107d16c60c088f68b2b11e45d04593827a216405745758b122342183c30700620c222a8c47d0b6114a6002807509d5143e594850e8a4b14a42a885210a4a214a2a8c8270a3a2092287c19f02f607aa27ac1491731049e17980b715a5043e093800f027e191a042c475010a043c0c344df835623d2236c22b16f5101e23e840681b3021c06c444d8c5e1a0c22b42678812099c205443784be098420844318212251a20ec8bf0cb2269a20cc9810852266a1e8c2b914b5065e1e88196878704244cc436f82fa23021b1c58114690d7617d8a1c85c304f44d8418b85c2062a19dca9114090cd64a185d285832c745598b2e84fb21b41e1427993ee2062127c97d090906e62ba818481c313944bc403180620bec2d2406187c21782018c2f705f60b7c21b806101c2093c3ad8abb0e921cac51286830c3a0cd43a9843310a21c7415980310d8204f44564031944a1a0c30e84330bf21a14340858102660a7c45f89fb04fa09e420e85450a82135401881b90bda17bc30d84f506760dbc28784df05822d0219ac2df086e093c22482fb0eb6289434182f70e5603843a48abb0a1611e41f483150e9a0d7419a86c10832188a1aec50b089204f452881b506ba0d8c2a8891c849f01843a240e180c228443a2406185f61d6c17b872b086e27fc341861d0ac226f421b89ff0d06184c30e868111b61584030843101c2135c4cb82950d8204f42258b0914a21a64081804107be231c3a489ef08f6093c3a640618ea60bec3ad8479086e0bdc16f85810e5615844ff843d09ae1a0c330861d05320a7c2b9871d00c21b0221bc2f30e7509c606587b4836b04744dc419b862a20c2070c2fb0eb60bcc39d858101c20bdc16f855d0b261a0c30e85f9062a1cac099829f13f609f44cb84d3036a22ec3a240e181c21b020bcc4810b49038617982f705f60b7c21b8271056a05e407087210e5a16042ae8433124a112c596872881c309c415a813d086e25840cd846d089a1584070822b11aa02cc3f0444d85f61d6a0cdc19b0ead09c6179873b086e0bdc17d82df089a1cb4389858104e2275a226c71d04b210de18a844d027a258417982f705f60b7c0bc8595086e17f439387550e6e15842c084710cf917f609e844714b516564d886470e81113609e896105e60bdc17d82df03361d6439487390ea2191c15a85fd0e35066e18a813d0896296a0bcc44d02f204f44d883dd079e1cfa0bcc3c7027a02dc0cd846702f20f0420f8b32889b0f1c22680b7062e1f82226c13d136211343a183cd0e95113609e89b11616237c3a440e1889a04f44d88961078e0bcc17b82df0cfa12142c0864b0e62256c07086470b2a059439b851102060f4c39283e70e65113609e842d089927a63fd81530f7926ce55281ef0483127c120496983ba2a540f348d594ba1844089800e8ce708ac5aa45fd82ea16044d945cb85d615842fe89fe88af0cdc1e6851108ae28c21abc04309ae0f7c4cb86710ce618942e583568b8316042e045fd8bfa04cc1188968847b159411e828c87b323541ec49df855e299a4b8c2f513d1018629f8876804f076c508844b07ea277c030831902da009c0b243af88ba1a020cbc511075e02b40cb48a9854e22a24a7ca8d15611b7615286dc921f243c4a748d591aa2c8a0b7c16f05b925be24e856b04860a32479c01b147909662a4829904b123865028971134922ee1158b908dbb05cc21a88f289e710ec14b44a7888a1024206832911750e3e23a88e0864305cc4b740cf817a030a022c6dd1032280c40f81f909e607cc0ff88431046074442380450a4e2112022c0e7071e0282016c02d0026129c1a68321019e0112503c4470811280e40f81f90dba206441181cf03a2070c3de8847103a0d3c00984fb0c2d27c623e89f09403002404d41ff83fe1f2a4fbc6dd1091) (ReplayFast.packedGroup 6 0xb8c295416f91c605bc25045b982060c822cac88d119516062c086c08913238c32443c98792122456445918baa242a244ca5309111606342871c8af719fc32a416789ca140a024c0b3027a2584024800f0232059a21ac43504d509a608c81b104d1148610387ca873b11ec1ce443593c209a21e1c43507850d4e22582b706a513f627f84fc8a0311ec1f28a1689a305242bd44cf88ea269431c8400891f1fec42183ff109911fe180817d05b90e161c2839308d51156005813b14f911362688414877712741dd429b82660a6c470873a8777127c28b430f816e0c3a05dc47f077502e605c80bb001d104e225830312ca27b44a088ef121a2c921d7c47b075e12420c5c175031510261dc863487eb170c2e2895b0ba2276c51a43ef9336108c4c443af860605242b483ef13da0684486848f08550eb62b2828c873f2b9c10c413f827e05b2086c10d01e10e0624c84dc80ab015415a860c86a706ac2fe4027811a009a198c1750bc50b6e16f867281d7029c07542c385ee0a9c18d40dd94ea277c0818041030a277406e424d8aba135c126426788e22a8212cc879109907e615783f483e3040c3a041e182ea15fa0edc2250471023e04789f882c704cc2af829f1699058622589df0c86006c53a411b843a085c2ea850080f701ec06940e996221052072c2f7015d024e08d84790a16180422181db04562afc04980e902c2058c3328495092e12b439280e503c222a42ea8b270a0e07b40fc870c83c308ac01b416381d215341988b7e82c3076c22184790c02024c074822b02362afc2858b2f16fe039412c850705b503a648282668127076c23c822b02362afc0b1850b07da1804221815103c2254416181db0c02110c23c811b157e08ac0a881e112a211540b1850b07da03940b084f30b2e0d4c04980e900f624440f8435388f2115416dc4150e19058628581db0c02110c23c811b157e08ac0a881e112a2058c1f681608587079c0b0c90502c2133a0b1c11b0c02110c0ed839f02a208ac55f8b4307a2017c392813f02c509362268337118907865468a2682c7079449484ce82a311e42218a79095a199208dc47903b6110c30085a30a160f1c1f6816302a2091c08d8601049a11e40ed84550456024c38681e10b2a10520f0c95f0829024e1158601049a11e40ed84550a160fb42218aa30432024c2ca80e500f6034c4a481210636078400580f7055a2b62126c50b07da11e422181db120a2a342678b1d02c32cbc24f85370b71046e23c81db088618042d1850b078e0fb40b18151048e0f443a0822b049a10a408d81811292058448284cf170a281c24c849d0a7207a416d424d87a20ae43a0813b0236043a0b1c2bd08f2058c2d1860103b6110c23c850b07da0f1c2c0416391de110c30085a30a160f1c1f6815102ea0ebc47784430a16168c30083c707da054421e84d705861ebc3d586e108ee197438481630a7e093420986690ce217dc31285f513de1e1402089de849b0a645a1878482c70db419b82470a160f1c300844311de248c2048665063a241424c838106a62e1c27d861f0c421c343158605045219bc1d6852102c60932161c4d7087a0b0c329865d0dae164436c465d8b260c544a246538e021644381458182ea194c1d7c7a30f321e741b1c58108ee0d8c1b683ae8ca7041c15181750a86174c32e86530f551976226874c82a31e443c3878b0f12157421e84d7089a22cc19b865d0c26150c0a886ce88ab110c4df85d50cc903ce11580f282cf112c09e8166800f001c22a47398e7221c229ac5350ad91d0615c8a5c8e7f0acc10a473990fe07d44474737903e07d441140a3912e1fa40fb8884800f003400380a289f312742b584f883f7044423a88d913ad07e60fc81fa8e67253c204473185da0e3a0fdc1fb0e62081c42e47318faa07f43ed472d801a001c04d4727800a2bca0dcc2a3020e11040dc4725957e079a316c495145116e627985971579100e38682210d390fd6112831a87970bd442043b385f218b20b4c16902762cfa183c29f10610c161698ac105b10946418881904a21fea12cc21d042e12cc28042318222100a06fc5db01be0c1c2d1844b0bb6017c06f830514a20adc07e83b310ce2c2c39d871d0e921cac3a682310796096444d875307ea12344a989490e8a135c44e40df8e4a037c071c30d0de5037e07185db00be112c09e8a1d12820f440b3846308d223bc24880df015e00942d3873503c2131c2558227882a087438640e38896089c50e894108c6038c2484227844e1c3411585db161616e41138507114613ec3a447258bb60ae411585a3060e0c6a314c003157e08ac0d689688baf24bc15c8af702c907ee0fc886910f607ec3f143838112175c31483831645176623885d911790ed614e83b50af1191e092864704d5094e0f78a8703da0604235424d849a094c444824910d5094e129824b10c509364458865049a221a332cb2f0cca248a390c07501811bf6238898503090dde17d83768df70f74475848a8c2f110c56d45dd94e2000c56a4583800628ea2bec1bf052113ce0028a2c82c3017c0f081e702c2243a267cb4f17050a4e4878292895f133c149410b8546042c2a4880c86b711a4279835b06ba1c921adc35b0c2e1c7427984af0e7a05cc2c185870afa11842cc859d0b461c9c0a082af051a2e1c330828b0f61)))) (q (q (q (ReplayFast.packedGroup 6 0xd5c3c385cb0ef5088e08387850f4618bc2d98675174907e6179836f06561fea0fac0930ea5076625c844308f20bcc0be880705ae1fec30b85890242009457086cd154506fe01e873c831715240aac4d70bf104d621e899709ae092c2b94131888e0504330840d0aca14e414640df81be04c42d24033888e00ca098c6c10b4e0584379412d85e207e206fc0df0eb61cac38e89fd0e7503be35b86b513fa1ae2071c2991399037e2d386f3131e1b02066c03d0dd102fe01e86ba816b15ac2be408386e20f9c05a80ee810307cc0fa81f710322a143e54077814211f4578403d807a020a024c257073900fe1e684d7017d00f62c780cd007e00f406f403f81c600f401f852f0dba1b0201fc75b007e033401e80e30de6285447786c1054a1cec3a28a0509ae0cd201fc03d01c604b4395403d807e00f403b804905fa1c2449986f6809301dc040803d0616012450686f280931abc38487750092117a03bc07702e6038c23a86c1021225cc2198109026901de03b82fd0de501de25f80810d321b0439586f30abe038c1e185b30cea2cd426982a50266133c18e8587060205f41f7841913362b4c03b8423084e11ac2468365174a1d12066c0810d31012609b8048810300fc07184bf019a1bcc1118081027a076423a8433007a04c4395855f076a062c26b80890e8a28443a441318ef21d942af83b509ae22bc3c3408181021b02096c29b0d81033637980c71692283401e80cd09a2020436240cd941a033414e83130c16171c52386c0819b1b2c040c2a5021211d421989d90626106c09681310c12182c4e785d111b6171c4a18545030a05fc0aa834f010100f601e80cd01fb19143a940cd807a1d4c15089cd0abe03f40df80cd0d22176c37c40cd848e154c1858277019a037a13bc5490542228415886a2837f091c01e85530ea615240888125102103f6150803d0ea62ea41d589d681c700f43a940bf8a2214c432f862b12b6115a01ec30b01c600f42d380fd061a104c379403d81c60c2c2d3803d061a1bcc2b4844308f20524295842a807b038c18580bf007a142c2d3856908861a3c35282a5126a1a440a481be84e30aa442a41d988260eda0e5c4a3064506f62c3847e833f09845b2417f88ea10020b7c43d06a9056e220841c828f0f7c31141018566186a071c03d01c6037c07ec0bf0d31038e360872b007a153439d403d8616038c185803d019b28342d3403d88f20c2c01e83db0b4d00f6285844313920fcc2d3803d028d02fe05f80cd14120dd405f80cd056220c2066c101017e033414a829d05421de43b1817504460adc0da86f902560b8a066c15b019a056c08080bf018e110c15b813d02de20c45a483131046181c30481cb03b21c142ff85d1103a03f4081818513b620bc04482770f120b543b6415b9422142c1e382e70e89040605f830b0b4e142c2218101052a056c0a08b25168e05b413f84cb1149045650889c9121d040618585a7017e031c2858479088604540ad8141020209fc59282ff12a60fe42d8891e82b70c2c2d380bf141a0b92066c0cd127205ba08ac4431392284418585a7017e283428583c702fe24e408a8b470a1a0b9c5d4879d1072181a08ac50b078e0b9c3bd40bf8b9a0c2c2d381bd0ad2067c0ad80bf018e142c1e384790886088c17381150f121e644558b3d019a0524181896d034224bc06041bd833e056c05f8479088605bc08a854d0f11067e0ad84790886045436b415b817e0c2c2d384431422056c0cf83af0a160f1c0bf84cd05ce1e1a0cfc50b078e11e42218ba905ce182c2f2877a817f173405f416f88f2110c08a877c82b7142c1e382e70da502fe05f8479088604543a440bf8616169c05f816f018e2d240ad416f895a110c08f858708f20a7415286cb046a15a417f853d02dd056e22189c9017e284418580c70b4e06f428583c708f20c4c303860b11fe056c0bf85c9142505fe28583c705ce1bfa0adc5430da502fe18585a708f2056c05f83db019a11dc36040cd88f2110c08a8700817f11e4221830b0b4e031c50889c9028e067c0bf856905fe05141498a7709e6160c47980bf068e23b40a586cd0f721864066827082ff056c18582bb02fd067e10f830b018e169c22189c9028e28440ad850b078e0c4c303860b11fe18ac30e85c7033e0bfc0a282930a7e040c1a283590c6e105c36c8a190d65067e0ad8514828f161c0be82fd13360c040cf84b9028e1c8416e440988f2110c10e821900de151a1bac2a10e390ade09e82b7036906fe4f68a45060610ac0bd8409034106f623c803d07b505fe111882082df08d41548289037e06f448c848882b70a84340414588f2110c56e86170aea056c0bf814502dd0d161a28577087a1b4a195c4f30b2a2c6c060429388f22c744918293065629dc1ba416f82de15ac257437583020dd440d429388f2110c491867d0aa2159429c814b05250b9e23c844305cd0b9611186f305ca1caa2a6c47908861794305899c858319fc160403d860205f42c38479007a27042ca4477825e05cc38e8749020e1c6c23b8972807b11e40be858708d60dcc1ba83010886047c4f9800f138e00f447689ad095b15340ad43db82fa26ba1c1c4ad09b9047e08f855081df023c077411581120f6c23b8ba90c12183c2e8838314160612080c115020114ae181814911de27b448681a085c7) (ReplayFast.packedGroup 6 0x29c0c3815301ad08b6238808707c2093a111c831108209d440e4213821205fc320834902ad082e09e89a880af091c02b86288183030401d89b50521082617b80af80aa02ba103c13d03690806226885e83fb10e44d0864b028f23fc0a341298206047453181290ea505be05b830f084e06820a3ca4d0e55031637c8ba50dfd010e1ef80430c3a184c2e380c481c71bec0a98995127503160b7814680cf157c071403996fe031201ac067006a00e447641f9972e1b1414c86ca83eb112c52841ef92062b4a062c0c5165d07b6543846a818b079c0ee8361099203120ecca770a2d02861ca80a08397004c0e541b98e5a060a096c7950259069600489e2833727d43e5418b83161ef20cbc003140106460f981ee831f01bc1058a808267130c099418b8f9603243f8409b83e6026a0c2c46108c905de2e486f282c31fcc0fe87f482b307cc0f641558d7a0acc2a540198032079a06ac0d51089051640c82031091050e0698b10826b13b4073c209151d02860738213014104ce1dc88e6825b09543cd83d50f49022e043808b0d5103f63e287cd07fe1f42079ca7510de2c22077c499093e140a06ec4ef0b190366090859716e502260228848807f080440c40279092148440c401980322922003c089000e16940a78027007e024c06c403f829e00fc06cc1250ea604243fd403f83e6053c01f84f314660b04221847903e620643e5820713ea212427385d50a0500fe0f982c1088611e4491847316c214dc50f8af104a61f72013c03d0e2e053c0838027024a1fea013c14f03e611e422182c1037e024c06c85070142105418c803f029e041c0f982c10a0e024c05080ef09e6009c3ee40d9829e041c0df809303e60b0428580d909e628cc07981f30582110c23c8b2f15ba0372079c14f03e613cc5198b61143e101c54387dc81df1ffc40782070f8d037613e838d0632105206cc443163a0e343ff880f0aa2080c10381fd100a1f1c474880281970bdc18d402796c207ba003c5a50eb602242d3800701de112c0f980cb01ba036407980270a0e1c3c3b6876b01160b2c1ea88b30ede0fb43f5832f116103ce0f980a10e1e141c0a281f30142154c34d869701161fb206cc1f30126028406c869c81bb032c225847b1422272424883c70ed609343b740cb81fa032c0f980930142141c06c86a901162eaa06cc0870f95032e225847b09220f1c4e48a111616032c355824d0d4d032e225847b09220f1c4e4808701b2088406580dd0efd03be35a80ef01e61d4c0928553025903ce07781f301260284346850702161f9a077c173034a110c049847b092227241e3868f01961b6201fcadd04f9001e077803f000e1bdc0f985070e1e263c0b087630eca0bac01888a2800f00fc09981f30a0e1d4c088855301e618fc380808b09f6205400387ec81e707cc0b08135018e021c2a480a10fd100fe099844b03e62c2c50889c9007e28443a98475022203cc31f86ff0aba0552079c111142211d44c7816101e615740c5413383e60b0404981330142141c0a186910e0213ec0a2c0870fcd050e0f9898f082a1f7418b850e8267024c22581f314222724099803f88061dac01f876e8267112c4e48a110a160f1c09986ff049a1c0a099c44b1392284428583c7131e0584079824d0efe27f43c540f38ef627f43c340ef81de03ca096c1f30a0e04443f78815021713ec36b40f382861b12077c09301e607cc28380a10d6207cc16080ef0fba0bdc17e814916520682079c09301e61a3a077c4b901de0bcc2c540f3810e07cc1608443012611e43588a111392042c53b8b6114f2287c28985250f9609e436688e881b305cc49081330b9e114c2bf40d180be03ca065c173015a03642dd85bd102e1744228857e81131c3438e8089025a06fc065875701a20614049810702b204bc0a78173054620ec38d81770a7e171416f85d10d321cac59181450e910616260873a81971c7c044812d037e1d6406580d18f3e1d4a065c0930d5e0a8c5758173088206e406580d1032105de097817312620c8422988cc81d701fc075412d825a1d5a0acc173026624842e789da82670bbc343412d8b4e04cc360812d0aa6096209ac11108ea157407185490d4617e401387ba825b0224049870d0d32112c0ac847902e604b439d82ed02ee17042ae81970cd2173c3a68b2313922cf43cc81350e39056638e872b05de0a640cd884082a30bc418d41438ea6154c09281110fde2042099c71f0b4e1b0c099844b03b22d0c3574133811205cc0d280890286142c09983e902a2211c26b87a28287112c4e48133818e063c06185570fe1037e018822c8113037c0df87570de6022438e410b812611e4491861709e6160c06081428113053c38681850112259c0b881a505ee259459e88ef029224bc0d080c106560d042b2867c8113061450880891422041c0a7810b08f2024c59e81f9026605d42e5877d06c61dfa099c441020e1de43c583f5052d0226083878503b21eac22082a30266022457e815883b31e143578abb01c607d20c2c1d912ce05c40c281a585161d4a0c2c75b03b20bdc54c89650292068417e814f0c2e2d842b3853f020e11041518a830cd617442f9818504b601fc0d282250cb10766083814f0446042c04981d904961a8c4fe86a48217053c3a981250aa6234c085424b820e053c0ec855d0546)) (q (ReplayFast.packedGroup 6 0x2d405c80be818300cc37140bf82ea1d4c01986910dee04440fd85ad00fe0f1c06840bb80661acc34286f6817302d405b80730d3102de01986f2816b1d4c19d86c0815f0cec35940958f521c5200ac8bd0c9e171c32688db0ba2192c47f8173085e0424218812f142612940bf862f002901a626b8431049615bc4a140158a82055c4f380690cee00542da85f10b5608cc07a407382521d02033c0330dcd00f60828492806700cc5da403b873e0872019c07302f200ec01e898f012a02bc0338753027a0d7417d81a1057200ca033c11100ce16b41f0869e815f01cc01e898f0eca00f409e817905f606841ae846900760ad4057820b084216840c682b5044502be01e817905f60ad418d821f08720254039813d0342029c01d898f0d3e08b41128710812b01cc01e817905f6025405780670b261d4a057c98f015e1d9204ac03d027a05e417d81a1016e01cc01d898f0eee02bc2c983cf0eba1d4c08885ac80e700f415c803d027a05e417d81a106ba01cc38e806300661d4a039c179007a04f417d81a106ba11a401d80730e6a088a039c03d027a06d43a988bd0cae16fc0bc82fb0636087c0d080a706ba05c401d809507c2036c0208072812b02bc3514073807a04f4238816d02ca10b4081893c8017000c005810e80b312743168882807700ec01e82f712ca04f405a8953011d00ee01e813d05ee06844b28a99055e259c4c7809509ea00ec02c89bb12a601ca02cc471007a025402c82f7055e259c0b88753117a19342e880b90206061c18d8225010e1c2a05cc13d05ee2a642eb405980b21a4a04ac03d016a04f417b82c30232025205ac05912ce04f417b892f03422a6415780b90181025615786671626059202cc2f715320abc4c7813d05c2082459880e512de05b40b2802504562da40f38381048500f601e8059017602544aa80b508760a2a05ac05905fa02ec04a803d04fd025605f80598d82016421d89550c9e171c14b80950e55016636080b502f20d6c02c8955012a1c4c32785c705f6116c30e817d0346035c0b1409585fa016605a86c100b2255432685d10176041c13b8685012a04843c489c302e2259a090c7730ea6255432785c7020e1a1430e847d0fae14fc4bd80430f0d02ee05a871c816719fc0f340958d4a1a1434e408f8f521d4a031c1110bb101665da817900b2023c03182770526266a031c0b5011e05e417d845b00b22a641ad848112aa192c327862b0c3a171c04a817d0832266c0938ad30796068c28684230256029c57780b3033a02ec4fd829f02b60ca409683f700c610fc3b440bb8ebe09343b040b38ea604940848a970ff209d43b14095816a023c0bc8059012a0ddc233897f12aa193c30e8763174a1daa04ac095011e02d40bc82fb153208fc02c89550c9a1dbc22d84710eca1db40fc817506da20b441982bf08b902560bc82fb02de02d402c89550c9e1874047845b0ec61dbc0fc8ba5079e20dc1f8876a811f02d40bc805905f60d6c2408569148a28544f682fd15fe2264286808f014e0254342878b049a1e2204ac76f049a1db2031c24d07620cdc3b3405982920a4405a817905f62a641ad8471090202cc031817d0832266c0938ad30846109c57780bb0d960a74194805906d20d9c26181330a2e09040de406382920a4405a817905f62a6411f823100c60ddc05b846308ce05ec0d08423084e10a44f583c50d9a196c1158b9c80c702d40bc82fb0522052454c823f046202cc04a82a10d960a4405a817908e2111417d8a9915de0a642af832900b2264403184d30a7e0da438c8ada8167052414880b502f20bec54c835b02de04840be84191336068c211819d0ea604942a988d301660444127880d0536204c13a8800833b11f427481d915b504860bc82fb02920a4405a8a99047e08c41508ad7064a11141f8812100360d9c026842703390a860a486cb052211c414ec6d30906193c30e82990da10a6e1e786c684631d4c09285530222093c566880882930a4405a817905f60d6c24081490ad2291450a89ed15fe2264047809501661b5c1188445094e0cfc1bf4231814e1434238890d085610b4242864b0c562b1c36c40b38ea608c446e8a88812b0f5c1e786d4811f05240728aff0166119c17e8a99011e0254486842b089e0cb41d2895909c213e448b428b8c9e171c145429382562a4a118c47109021d4c36d824f04610a4605a86b485170a5c391427f8d0a1cba13dc3dd09ae264213bc9550c9e171c21d82970d0a1de212cc9b3060902d605a8bb4844308dc1d640d785f608940f740b582f2035c12c80b509a208941104259848e2afa05ac0d704b205e411280b504430884360425b945e25a2110c2550e5502d617d82670c9a17440d582250ad205241468237016a1cec12d8175092e2c9c27f84b30e920c9c13740d782f2096417d847104ce09dc13d80d703de0acc183877881af0acc386822101ad09ee17d81ef0d9d09de12c80610e19096e250858508b213b4270821884ab255421d855f15a214fc12a425982f20bec339869883df10640f789e484ab193c30e829f04f627ea0dcc06d0371093e1fe87ee821f043c09041698b5205a2126c46f0791092e4aa864f0b8e184c30e864d11b6192c21d83dd09ae265c44f821282a706c4137801f042d035e043814905ee195c2df864d0ba2259c0d0883102e2) (ReplayFast.packedGroup 6 0x2160428068810f06ac112803304de021c58386470b3e054c5b58b788037006c3fe8b2716322d745828a11145e2dfa00dc26f04d6191c14282830502006c147406780660c6c0a0844b050e0a0413587fd164e04545ae40538066054201ec033044a019a015c479088600ac002803c806b00dc26e84ab105100660d582250066025400c844308f2010c0808383098a132401a81dc803306ac1128033013a1e5c0298019145e2c645bc409d8356137c582825a812b06ac112844900ba010c508802b88f21024015811a80bb06ac1128033012a1e5c02e8037013312543168647162d02560d58033044a168c26f8b0512d21364224835f00ba191c091853501ee10aa01dcb6f0075023e0d581370c2225a4032800f03d2086410b809916de2db401b404f809e04fa041c22501060052043c26f01f609aa042c225010700cc5bd40738eb20bbc3784069802a1d5a033c31b0b460c22031c58712320b62030c0010e0d01565be826a8083168c0204043836200142218479023e00f2020c481000d00ce01982b30082168c00340418eae00ce15c8abf055a0a5401982b9157e0a5436486c0806700cc359810713a61be201ec547023500ae04e8590802b1cec0ba8015006611c4015803d0e021be42af843915da193c30e80410572010c37b829907b215e413d869109a61bfc115805f011a02cc5954043806600f421c802b002a1c045768041057219342e886f90abe1cec0008471023a0cc438681ab15862cfc29f813b12760fac37f4041806600f421c802b002a1c04576864d0ba21be439d80bb0d660acc198806104a900f601581fd0e7500ae01986f300021cec0158447168605d400a874907b21a62015c02b0d8204bc549871c80571cec00a84810472268c32685d10e920cc403040158e7600040218447016e00ac00a84710e3a010401e8ad7020625d42e8864d04cd00f606389a30bf6193c3bd86830c3a184c26b803d0c05010601580410086000423e8471055e0be40988103153e25d2021c02b0b01010605b89630eb500ae00a800108fa010c2238877023a102c29f8ad7063a00ac0208786805711c401980150002010c23e88770a7e047456b844708160c7401580c71412268c325864f11fe293434188930ef500ae37f802b00c5010e39d8015000211f402a804315ae040c03381bb130610e44d180a7015a1ecc32786f50192171c3bf8a210db1019e240823908721ecc04380608087000403389a30c96193c47f8a4d0d96010c3bd4067890211c411c89a30c9a17440f08061844a1c3202ac4810066000423e86b312aa0184327870d00861bfc112863d04721be2020c9a300570f8426b874f0c9d005639d8001002a10e423880b712c62684325864d11fe1744526802b08fa1abc35182f9055e28243568130805710e44d0864b11fe293432786130c3a19342e88001088e11c40158b430ef6135c1ee8975007b040c33c40158e7610e402089a10c961b0434281470e3a01043608699054e263416f812f0872268432785c7000200f42228ad7064a25ec1f88103002900f621c89a10c9e171c309864d0ba2000423e84710e8a00f4531404182f2000401986b301761a444d1864f0c3a010437c863d01890106000847d05f20a9c020844515ae0c944bd83f104c6271456740419346193c2e386130c9a17440198175000211c437f8189007b0f7426b848b0872038a00ac15704c6010433d40018ea61ea438e8753085e0054033806900aa24cc05b8073075205cc23884870c96193432885d10cc6021404181391296029c05580a90abe190401e87450dea1d2446b8103020a05ac000870d0b5e13542f0403d82721d4c2178471002a121c325855f0c82252c05480ab00aa135c49d83390a7e15142a0803d0e1a04a4561403d87c210bc23884870ca2198c04385330f6613dc01e408380ce015403489330e5501ce06385c9034e252a034c753085e01a401984710de61cac496875a80d3015415a8067046a0bc40a082210476040c3a986270a7e22a2033c71d0e7602dc3a9842f08e20054243864d0ba2078438682250ea610bc23884870c9623fc526872b090208e202ac753085e005402a88bd0d82193c2e3864d0ba2192c47f8173021204bc50987c90949015602a80330dc61d4c217847100cd01563a98033015e1b9a00ac7530f52015400a869280ab01543a9893f0ea6005403481f1002a1d4c076806990f2189a031c4830dfd015600a808f0181005634c801500c61d4c2178055117a192c47f806902e6020a034c063002a01cc3a98055117a192c47f817300d20b6c45c40698ea622f43278247057a01a435b40558a3619ca00ac0630ea610bc02a8173117a192c47f801501071d04339810305be1ecc0758194802b01cc3a98247057a10bc59b86b7002a1574125405580c601cc3a9803308e2025409b86e50ac2015415a805f0e8208ac339810305be10bc04186eb00a2003c19e810d0dde0f1c288895c810710bc1ee83d312ba1bb428886ef0162020a04ac753085e11c4031806780e6121c32785c700661ac4523806680e71d4c2178471046a0a9c45e864d11b609c421a406780661b92031c75300c6025403180b500ce01cc34a40b5816a018c3a98247117a193c367806980d2005205ac06700c71d4c05c80b5017e018c45e864d0ba21a740f88a62817f))) (q (q (ReplayFast.packedGroup 6 0x8340c781d10a02146401d400d84560064006847d021a00640e883170122023c03940918b621692039c019019200ee42488470a3a212a014c8c30a5227ca006c019062e0c6404880290076003454c88c30a5205f417e89f3035a03b201dc1cf0f4e29ac2d240298122006418b81cf063202a405f800d0f4e255a006c019062e063c0e781c3063200a4039808b160e00341448102801b01cc0068159093e091401d85a480531d4c00c8317031e029c01480cd024a02b41d289b711fa123a014c019062e06b4014825f160e2c1448c809c80530c5c00c85ed035e06b43a98029031e073c05381c3041a024c07b88fd05a211ac1c5848e81ef0c5c00c80f70205024e00c80a708c60e9419983e30186040a048c019062e063c0478079000a024c0488029039e070c18c820d0226146412b83e300f60ccc2f68185162a05940814113801a00140e783170632166c16b811302ca097c3934113833e1d4c0918113097a123a089c019039e0c5c03d85ed02070c5c18c821f0446062c081868a805300640c781d10632044c23e820d074212f40148333022a024437a83bb0a9e216c4228527108d0456106851e8227029c10683a2820f041c00c410393d2040a088c1610fed043e31881fe813718c404d839b00da032a046c01900820232086c0a701520294039410981d212aa083ca110d1104162738100819b03240028936808b168c022406180c2033206cc0d90031040e574883081bb14ec06e41018322006207ec25f012d03ee0af827d024a03ec56f40dd85a2037205ec0a7011e02f201fc823007e1f2a07bc075013a022a07ac0a708d503ae18080ea80d3139425a806881df12dc033405f896e03ba018c5a7006208ac00c805f063503be0f9891a807707cc01d401980321c32076c1f304b103ae0f981ee81d307cc15540e383e60572070c1f3032d037e0f981b881b707cc07740d983e6055206bc1f3146503460f9814280ef07cc03b40cb83e6059a064c1f3120d01c60f98070818f07cc54040c583e6094a060c1f30e5902fe0f9850e817707cc4bc40b983e62c4205bc1f3043502d60f98558816707cc2ee40b183e60382057c1f306f102b60f9867e815707cc45340a983e62532053c1f3150d028e0f98a1e813b07cc552409983e6298204bc1f3171d02560f98926812707cc57c409183e6240a047c1f3120102360f9870e811707cc594408783e62aca042c1f31255020e0f988e4810307cc45b407b83e606ca039c1f303d501a60f9850880cf07cc281405f83aa074c0e282b30d7a07cc33f88470f7a0ff442181cb0c2a17ac47d881c80bb028c1b580fd03ee200c1ff887c80b30064386805790922064101882280a71694022c22b008a024c35e404586360b7c04987530016011406582f100a61b0439d87310de5014e370838f0e11011600580450f0a0c1c370404581261d4c18d8031008a1bcc467872a808b1b04005c2b90456002c18d804500a6168c034405380be0c240fa85a4808b0ae4115804480170ae402f822b00321c34029844b1616176c18d804f07a2141c00580570276003c08683ed091a01ec0444053857211b2022c5db16ed00e600c80390e1901061238040807b006413c870c802f12a400b834b0bd206a201bc47d15c2104201acad308d60664461403389f61c02016c21910be1c32005c019057208ac3a0805f001600b44b48b531169002e004800a805b079425881dc80370114424881f0102208a00ac01500360bc4156863280370bc400c817912e2006c156800100a600b40e183a7006500b600080190e1a20c401e871c803705e400c870d168e25c415783b300b2006c0e681c302ca299c13c84470e4e240200dc179168e00d402c80190e1a0ecc17882af028208f42c38971006e19fc5a781c7029e00643868001088e01dc00d840f164a022c08183bd0059016600c85070436138428184b50036000202ac48f0ea500b637e87e50f6e1f9c01687c2807b262c128881909e610141248a33105e00f40cd40358032267a019c67f0066118401a4043828a2ba201ec2d1059e07b201dcaf9129a116201cc0e910bd00de00c8200806b26dc0cf840f0af60362019c67f0e6500ae0398728803711f45034019803200cc06f8095003208a4019802b01260c6c00d82f1006e00641148033006900de015809506a6006201ac1ab010e1ff45938b1916ba2c1c04b8880803700d400c822900660c6c00d8308806b0064114803300560c6c049809505e206ac1a9805700ba026401b88c909560152015c5a50037025400d85a303b5006e04a85a3006a00e400d87830e0e0a7c22080330f1e0ba42dc802a803700e401a80950b461b7c00c82290066023400d4039803200cc11485a316f500d62d18082803706ac587801a80570ba4526822f0bbd006e02c80348033021401d8033044a006404a81ab0036110c01580430a1628442568a4900722e6c0d2814a8037006404a8033044a0c6c01e803b010a06ac00d403d806608940a88018807700cc1128085003202540d58a750282112c04e811d0232044c456804f00ce077c0078a2b007602441358b79046e131c27e4019807a021400c8094807b02540d58225006600f44c78207027a01644568034807b021401e80850066089404a844b009e023a04ec033026e0bc411a896b0cda09a45ac40958082) (ReplayFast.packedGroup 6 0x4001801900ae224401080d900320014000806f0006015c010831b0202125c03d800d04da0b1405c400d803200140018057000201bc18d810109e213bc24f88910036118c068400980320414080808100ad001e00080050006006400a8001000a000c037810103ae083c2768524800300140018019011200d40008399072a208c39b8819108a20bc421873f106200243de81d7000d002642280d500260d34004881d005e09cc0db804680130724003c52d108d0016001801912ee00640018005041a00fa002c849104608143e54001801203fc0028007004201b4007801908d205c401a800d01fa0e6c1be83950732085403f875301c20114005804b002e00740c182c7003e000435f84a50b9e23fc378812f0056064a00fc7530032017c2d08421084a156c1b380010db61afc030812f094a173c2e985c70c76084c3d0401d95de00c200bc0ff046a03940c14009800e006400284b70045001e0128019000a007c01a8397000e097c12e800301de036c07484e3002e03fc163880b048a060c11c8281001201140798107003a23e2012c005000e0974001831a803f001c002825f003200d4006801f000600643a9820d00b9007e23e8436800f00d40028019001a02644f88097015a000c00380cd00310036043853904c212ec0568036800b000c00c800d000a196411384e701450016002800300b1006e1b9849708d611f42a74015841e015a006c015006a006c1cd800c8037000c00c801b0cb2007c16880a8803f0054014801b802a00161078004802b00640218003005a006c16782d1044e01bc00c8015003e035c042800b0c8e11f407a401b800600e200bc38700d10046092806f010a11f400f859706b603d2006c003007e0062003c05d0ea5001601e80050966000c00c86590d1203a40118007001a232402680aa801b000c32c803d000a006434483950e7202dc00640078006006432c803d000a1a241ca87390146138c0748007016e01c40558ad7119200360068872800b000c00c8005007a196400380110636005c03884690b3a008c5c482c904d6006a011c0070195005e137801a800b0acc002401584de00ca008c00500220c5413580030cb2006401e8689002a0b241638388802b000c0088315003200f4002804501b608e444140118ce60012006c5230a5a2252002c0050e39001e1cd8688800b000c00c82470035000e1158017000a003418b8319003218c40708371000e01bc09a80b901ce020c071882b092e126c0018b8b017a295c1c98427084a11ac167828d068613740f140038172004456983930005001e0038017000a00643188371004602841cd8399002a0f0442b841f016e166c03b807100a9005600280190c620e6418b80e10182003418c806b1716035c0758073002a0152011c019001a09e200bc005001a0c5c18c8019000e008c13c801906320c5c0068005000e02cc01180250c6203a4050839b07320b3401385a108d20d6c058824706f621144218819002e211a013c631085216641c481a101bd009607080c10c620b4c031801f04f203a41668a6b0842158c2a88b1880470064318806f026a039c47480d7004a125c01184210aa21d4c58b8555091d001e2d28005001a0c6400c84810b4600ec06080b30082012402780270896110c2cf8b19000d013e059817702210126240806f01ce23a406b849700462c7458b80068083003418b831909d62b4c57f801f167e001a01dc019007618c450883e50622142c024403b96ce03a448483108067057c38e402796ce11ec1ca8490800b009c00280190066139c0518319001a168c344847b008200ec135871c80670014019844b004e006407481070d12272406d85a306320c5c00680510ada115402781090382078c02d800f068e26ac061848100fa0604003842b029a05a2028c01908961a2423d814111e20a240cd803b89ce03740624033804e001400c800d063200cc01d805109ce028c45480fb0e3901460cd8018807700340138019012a066a019c027003200140838109001a0c6401d81e3034a00ca01dc0e903820024019c0c90335001601980270032003418b831901b603a4002805100ca2a6c3d381c103c602bc26d8b710b49001601380330076003418c80190336139c06480670146001425a897b0ea6191c247403380320034019819a80e702dc05180ab16c227b44e58b3e806700ec01383190032139c039839708fa02ec0518075108e00cc1a580010f4101d6013803b00e60e444224073804e006404a85e7004e139c00c80a7016a0fec0648079138200ee01380358d120062014c0190336029c05280c8804f00640068026804b168453580a88023029c05f8529010600d2001c0a7011601d406780291186000c21383bf0e4100360088019001a0222008c0250386073c0e8822b003200ec42387cb0f7a20741bd831f005e210c47d838d0bde21142db8351002100ee25b8021013500ce41a8571109d0096108822b001a043c00c40158f821042006c22b0032073c006809f0a0a070c18b831900760a241d389df002a00943df868d0f9d0096012825f1229005600c8317007601cc0e18319074e073c4ef8015001a00cc27d8746806700642d1808d0066042c27d8271025e1eac4e8878880e70bf405f403b801a027c0e187cb062e0c6400c82230d41003600685a3008a)) (q (ReplayFast.packedGroup 1 0x74006800f0636040400484ef09e200442cf80f9070a03c404582f500a5004623e811701a62c0a007c01900de031c005804504ca00442d2400d800a) (ReplayFast.packedGroup 0 0xdf80050002083c0038005000201bc001801900ae008444880c70016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16566 : (runProg 6 (evenMask 217) (s16566,get4 s16566 0) p16566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h60 h62 h64 h78 h80 h84 h87 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4413 u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R Z4414 u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R Z4415 u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R Z4416 u23 23) u62 62) u87 87) u126 126)
  have u14 := (R (R (R (R (R Z5113 u23 23) u62 62) u78 78) u87 87) u126 126)
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have good : Claims4 f s16566 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z7213,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1107,(R Z2177 u41 41),Z3591⟩,⟨⟨(R u14 Z249 14),(R (R Z7600 u30 30) u94 94),(R u14 Z249 14),(R u14 Z249 14)⟩,Z1397,Z2435,Z3882⟩,⟨(R Z455 u105 105),Z1614,(R (R Z2781 u120 120) u126 126),(R (R Z5290 u62 62) u126 126)⟩,⟨(R u109 Z664 109),Z1964,(R u45 Z3121 45),(R (R Z5696 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7333 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u56 Z1217 56),(R u107 Z2229 107),Z3653⟩,⟨⟨(R Z297 u78 78),(R (R Z7739 u30 30) u94 94),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u60 Z1426 60),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4841⟩,⟨(R Z506 u78 78),(R Z1754 u33 33),(R u56 Z2844 56),(R (R Z5521 u23 23) u87 87)⟩,⟨(R (R Z775 u80 80) u111 111),Z1992,(R Z3263 u111 111),(R (R Z5809 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),Z141,Z141⟩,(R Z1304 u81 81),(R u60 (R u43 Z2252 43) 60),Z3716⟩,⟨(R Z349 u87 87),Z1483,(R u49 Z2579 49),(R (R (R (R Z4977 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u107 Z548 107),(R u107 Z1819 107),(R u60 Z2949 60),(R (R Z5553 u23 23) u87 87)⟩,⟨(R (R Z988 u81 81) u87 87),(R Z2044 u111 111),Z3403,(R (R Z6885 u16 16) u80 80)⟩⟩,⟨⟨⟨Z185,Z7419,Z185,Z185⟩,Z1342,(R u109 Z2316 109),Z3828⟩,⟨Z386,Z1573,(R u113 Z2708 113),(R (R Z5056 u62 62) u126 126)⟩,⟨Z594,Z1875,(R u43 Z3018 43),Z5591⟩,⟨(R u84 Z1038 84),(R u56 Z2069 56),Z3464,(R (R Z6973 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7246,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1124,(R Z2202 u105 105),Z3615⟩,⟨⟨(R u14 Z262 14),Z7641,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1407,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3886⟩,⟨(R u14 Z472 14),(R Z1624 u87 87),(R Z2785 u126 126),(R (R Z5312 u62 62) u126 126)⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z1979,(R u109 Z3150 109),(R (R Z5730 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7340 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1241,(R u107 Z2240 107),Z3677⟩,⟨⟨Z302,(R (R Z7784 u30 30) u94 94),Z302,Z302⟩,(R u84 Z1441 84),(R u49 Z2532 49),(R (R Z4881 u62 62) u126 126)⟩,⟨(R Z511 u78 78),Z1772,(R u56 Z2853 56),(R (R Z5527 u23 23) u87 87)⟩,⟨(R (R Z907 u17 17) u20 20),Z1996,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),(R (R Z5826 u62 62) u126 126)⟩⟩,⟨⟨⟨Z172,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z172,Z172⟩,Z1309,(R u107 Z2273 107),Z3756⟩,⟨Z354,Z1505,(R u113 Z2605 113),Z4997⟩,⟨(R u107 Z557 107),Z1841,(R u60 Z2962 60),(R (R (R (R Z5564 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u84 Z1019 84),Z2051,Z3436,(R (R Z6920 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7430,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1354 u94 94),(R u109 Z2327 109),Z3858⟩,⟨Z398,Z1584,(R u113 Z2718 113),(R (R Z5225 u23 23) u87 87)⟩,⟨(R Z614 u80 80),Z1887,(R u107 Z3044 107),Z5618⟩,⟨Z1076,Z2080,Z3496,(R (R Z7007 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7263 u30 30) u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1134,(R Z2206 u105 105),Z3619⟩,⟨⟨Z283,(R (R Z7655 u30 30) u94 94),Z283,Z283⟩,Z1411,(R (R Z2483 u80 80) u111 111),(R (R Z4782 u62 62) u126 126)⟩,⟨(R u14 Z478 14),(R (R Z1650 u16 16) u64 64),(R u56 Z2795 56),Z5443⟩,⟨(R (R Z746 u16 16) u47 47),Z1983,(R (R Z3232 u47 47) u64 64),(R (R Z5752 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z7353 u16 16) u30 30) u80 80) u94 94),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1255,(R u43 Z2244 43),Z3684⟩,⟨⟨Z330,Z7819,Z330,Z330⟩,(R u84 Z1447 84),(R u113 Z2552 113),(R (R Z4923 u23 23) u87 87)⟩,⟨(R u43 Z521 43),(R Z1780 u97 97),(R (R u56 Z2865 56) u64 64),(R (R Z5533 u23 23) u87 87)⟩,⟨Z926,(R Z2021 u47 47),Z3337,(R (R Z5855 u62 62) u126 126)⟩⟩,⟨⟨⟨Z176,(R (R Z7386 u16 16) u80 80),Z176,Z176⟩,Z1321,(R u45 Z2299 45),Z3761⟩,⟨Z365,Z1510,(R u113 Z2617 113),Z5023⟩,⟨Z573,Z1856,(R (R Z2994 u124 124) u126 126),(R (R Z5572 u23 23) u87 87)⟩,⟨(R u84 Z1028 84),(R u56 Z2059 56),Z3452,(R (R Z6930 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7455 u30 30) u94 94),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1360,(R u45 (R u14 Z2333 14) 45),Z3862⟩,⟨(R Z404 u80 80),Z1599,(R u113 Z2726 113),(R (R Z5230 u23 23) u87 87)⟩,⟨Z618,(R u109 Z1918 109),(R u60 Z3067 60),(R (R Z5641 u62 62) u126 126)⟩,⟨(R (R Z1094 u81 81) u87 87),Z2088,Z3553,(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1143 u94 94),(R u43 Z2223 43),Z3641⟩,⟨⟨Z292,(R (R Z7688 u30 30) u94 94),Z292,Z292⟩,(R u60 Z1417 60),(R u113 Z2508 113),(R (R (R (R Z4824 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z499,(R u128 Z1669 128),(R (R Z2837 u87 87) u120 120),(R (R Z5515 u23 23) u87 87)⟩,⟨Z761,Z1988,(R u128 Z3238 128),(R (R Z5794 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7357 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1286,(R u60 (R u43 Z2248 43) 60),Z3708⟩,⟨Z341,(R u84 Z1456 84),(R u113 Z2556 113),(R (R Z4968 u23 23) u87 87)⟩,⟨(R u43 Z531 43),(R u43 Z1792 43),(R u113 Z2928 113),(R (R Z5537 u23 23) u87 87)⟩,⟨(R (R (R Z959 u17 17) u20 20) u23 23),Z2032,Z3359,(R (R Z6732 u16 16) u80 80)⟩⟩,⟨⟨⟨Z180,(R (R Z7392 u16 16) u80 80),Z180,Z180⟩,(R Z1330 u30 30),(R u45 Z2310 45),Z3767⟩,⟨(R Z377 u16 16),(R Z1516 u94 94),(R u84 Z2664 84),(R (R Z5040 u62 62) u126 126)⟩,⟨(R Z588 u16 16),Z1863,(R (R Z2998 u124 124) u126 126),(R (R Z5580 u23 23) u87 87)⟩,⟨(R u84 Z1032 84),Z2064,Z3458,Z6942⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7569 u30 30) u94 94),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1383,(R u109 Z2356 109),Z3868⟩,⟨(R u65 Z437 65),Z1605,(R u56 Z2746 56),(R (R Z5256 u62 62) u126 126)⟩,⟨(R u109 Z657 109),(R Z1939 u97 97),(R (R u60 Z3077 60) u64 64),(R (R Z5661 u62 62) u126 126)⟩,⟨Z1099,(R Z2098 u120 120),Z3575,(R (R Z7174 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7218 u30 30) u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1108,(R Z2178 u41 41),Z3595⟩,⟨⟨(R u14 Z256 14),(R (R Z7601 u30 30) u94 94),(R u14 Z256 14),(R u14 Z256 14)⟩,Z1398,(R (R Z2456 u47 47) u64 64),Z3883⟩,⟨Z459,Z1617,(R (R Z2782 u120 120) u126 126),(R (R Z5296 u62 62) u126 126)⟩,⟨(R Z665 u78 78),Z1965,(R u109 Z3143 109),(R (R Z5700 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u56 Z1221 56),(R u107 Z2230 107),Z3654⟩,⟨⟨(R Z298 u78 78),(R (R Z7772 u30 30) u94 94),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u60 Z1429 60),(R u49 Z2525 49),(R (R Z4847 u62 62) u126 126)⟩,⟨(R Z507 u78 78),(R Z1755 u33 33),(R u56 Z2846 56),(R (R Z5522 u23 23) u87 87)⟩,⟨(R Z776 u111 111),Z1993,(R u128 Z3300 128),(R (R Z5816 u62 62) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),Z159,Z159⟩,(R Z1305 u81 81),(R u107 Z2269 107),Z3719⟩,⟨(R Z350 u87 87),(R Z1489 u30 30),(R u113 Z2602 113),(R (R Z4978 u23 23) u87 87)⟩,⟨(R u107 Z551 107),(R u107 Z1827 107),(R u60 Z2950 60),(R (R Z5554 u23 23) u87 87)⟩,⟨(R u84 Z1016 84),(R Z2046 u111 111),Z3432,(R (R Z6892 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z7423,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1343,(R u109 Z2317 109),Z3829⟩,⟨Z389,Z1575,(R u113 Z2712 113),(R (R Z5222 u23 23) u87 87)⟩,⟨Z605,Z1876,(R u107 Z3037 107),(R (R Z5596 u62 62) u126 126)⟩,⟨(R u84 Z1039 84),Z2076,Z3465,Z6978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7248 u30 30) u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1127,(R Z2203 u105 105),Z3616⟩,⟨⟨(R u14 Z267 14),Z7650,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1408,(R (R (R Z2460 u16 16) u47 47) u64 64),Z4739⟩,⟨Z475,Z1625,(R (R Z2786 u120 120) u126 126),(R (R Z5418 u23 23) u87 87)⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z1980,(R u109 Z3151 109),(R (R Z5736 u62 62) u126 126)⟩⟩,⟨⟨⟨Z87,(R (R Z7341 u16 16) u80 80),Z87,Z87⟩,(R u84 Z1244 84),(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3680⟩,⟨⟨Z305,(R (R Z7787 u30 30) u94 94),Z305,Z305⟩,Z1442,(R u113 Z2549 113),(R (R Z4887 u62 62) u126 126)⟩,⟨Z512,Z1774,(R u56 Z2856 56),(R (R (R (R Z5530 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u84 Z920 84),(R Z2017 u47 47),Z3317,(R (R Z5837 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R u84 Z173 84),(R u84 Z173 84)⟩,Z1311,(R u107 Z2275 107),Z3758⟩,⟨Z356,Z1506,(R u113 Z2613 113),(R (R Z5000 u62 62) u126 126)⟩,⟨(R u107 Z558 107),Z1849,Z2982,(R (R Z5567 u23 23) u87 87)⟩,⟨(R u84 Z1020 84),(R u56 Z2052 56),Z3437,(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7432,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1355 u94 94),(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3859⟩,⟨(R Z400 u80 80),Z1585,(R u113 Z2719 113),(R (R Z5226 u23 23) u87 87)⟩,⟨Z615,Z1888,(R u107 Z3045 107),(R (R Z5623 u62 62) u126 126)⟩,⟨(R (R Z1089 u81 81) u87 87),Z2082,Z3498,Z7023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7270,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1137,(R u43 Z2213 43),Z3620⟩,⟨⟨Z285,(R (R Z7656 u30 30) u94 94),Z285,Z285⟩,Z1412,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4813 u23 23) u87 87)⟩,⟨Z488,(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z2834 u120 120),(R (R Z5509 u23 23) u87 87)⟩,⟨(R (R Z747 u16 16) u47 47),Z1984,(R (R Z3234 u47 47) u64 64),(R (R Z5777 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7354 u16 16) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1276 u17 17),(R u60 (R u43 Z2245 43) 60),Z3686⟩,⟨Z331,(R u84 Z1450 84),(R u113 Z2553 113),(R (R Z4935 u62 62) u126 126)⟩,⟨(R u43 Z522 43),(R Z1781 u97 97),(R (R u56 Z2866 56) u64 64),(R (R Z5534 u23 23) u87 87)⟩,⟨(R Z934 u81 81),(R Z2022 u47 47),Z3339,(R (R Z5862 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z7388 u16 16) u80 80),(R u84 Z177 84),(R u84 Z177 84)⟩,Z1322,(R u45 Z2300 45),Z3762⟩,⟨Z366,(R Z1513 u94 94),Z2628,(R (R Z5027 u62 62) u126 126)⟩,⟨Z579,Z1858,(R (R Z2995 u124 124) u126 126),(R (R (R (R Z5575 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u84 Z1029 84),Z2060,Z3454,Z6933⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7456 u30 30) u94 94),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1362,(R u45 Z2334 45),Z3863⟩,⟨(R Z405 u80 80),Z1601,Z2734,(R (R (R (R Z5233 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u45 (R u14 Z622 14) 45),(R u109 Z1924 109),(R (R u60 Z3073 60) u64 64),(R (R Z5645 u62 62) u126 126)⟩,⟨Z1095,Z2090,Z3564,(R (R Z7073 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z7310 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1144,(R u43 Z2224 43),Z3649⟩,⟨⟨(R Z294 u78 78),(R (R Z7699 u30 30) u94 94),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1419,(R u113 Z2511 113),Z4830⟩,⟨Z500,(R (R Z1672 u80 80) u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z5516 u23 23) u87 87)⟩,⟨(R (R Z772 u80 80) u111 111),Z1989,(R u128 Z3239 128),Z5797⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7358 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1292,(R u43 Z2249 43),Z3710⟩,⟨Z344,(R Z1462 u124 124),(R u113 Z2557 113),(R (R Z4969 u23 23) u87 87)⟩,⟨(R u107 Z542 107),(R Z1807 u33 33),(R u113 Z2937 113),(R (R (R (R Z5540 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R (R Z960 u17 17) u20 20),Z2038,Z3392,(R (R Z6767 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z7393 u16 16) u80 80),(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1333 u30 30),(R u45 Z2311 45),Z3773⟩,⟨(R Z378 u16 16),(R Z1517 u94 94),(R u84 Z2670 84),Z5042⟩,⟨(R Z590 u16 16),Z1864,Z2999,(R (R (R (R Z5586 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u84 Z1033 84),(R u56 Z2065 56),Z3460,Z6959⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7574,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1384,(R u109 Z2357 109),Z3875⟩,⟨(R u65 Z440 65),Z1608,(R u56 Z2750 56),(R (R Z5266 u62 62) u126 126)⟩,⟨(R u109 Z659 109),Z1943,(R (R u60 Z3078 60) u64 64),(R (R Z5678 u62 62) u126 126)⟩,⟨Z1101,(R Z2100 u120 120),Z3578,(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7229 u30 30) u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1111,Z2200,Z3613⟩,⟨⟨(R u14 Z258 14),(R (R Z7603 u30 30) u94 94),(R u14 Z258 14),(R u14 Z258 14)⟩,Z1399,(R (R Z2457 u16 16) u47 47),Z3884⟩,⟨(R u14 Z466 14),(R Z1619 u87 87),(R Z2783 u120 120),(R (R Z5301 u62 62) u126 126)⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z1973,(R u109 Z3145 109),(R (R Z5707 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7338 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1238 84),(R u107 Z2238 107),Z3656⟩,⟨⟨(R Z299 u78 78),(R (R Z7782 u30 30) u94 94),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u60 Z1432 60),(R u49 Z2526 49),(R (R Z4857 u62 62) u126 126)⟩,⟨(R Z508 u78 78),Z1768,(R u56 Z2847 56),(R (R Z5525 u23 23) u87 87)⟩,⟨Z883,Z1994,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),Z5818⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),Z163,Z163⟩,(R Z1306 u81 81),(R u107 Z2270 107),Z3722⟩,⟨(R Z351 u87 87),Z1503,(R u113 Z2603 113),(R (R Z4989 u62 62) u126 126)⟩,⟨(R u107 Z554 107),(R u107 Z1828 107),(R u60 Z2960 60),(R (R (R (R Z5557 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u84 Z1017 84),(R Z2048 u111 111),Z3433,(R (R Z6901 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z7424,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1347,(R u109 Z2325 109),Z3830⟩,⟨Z392,Z1578,(R u113 Z2713 113),(R (R Z5223 u23 23) u87 87)⟩,⟨(R Z612 u80 80),Z1884,(R u107 Z3041 107),(R (R Z5606 u62 62) u126 126)⟩,⟨(R u84 Z1040 84),Z2077,Z3467,(R (R Z7002 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7255,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1128,(R Z2204 u105 105),Z3617⟩,⟨⟨Z276,(R (R Z7653 u30 30) u94 94),Z276,Z276⟩,Z1409,(R u128 Z2475 128),Z4743⟩,⟨(R u14 Z476 14),(R (R (R Z1648 u16 16) u30 30) u64 64),Z2787,(R (R (R (R Z5429 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z1981,(R Z3153 u126 126),(R (R Z5741 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7343 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1251 u87 87) u120 120),Z2242,Z3682⟩,⟨⟨Z309,(R (R Z7788 u30 30) u94 94),Z309,Z309⟩,(R u84 Z1444 84),(R u113 Z2550 113),(R (R Z4892 u62 62) u126 126)⟩,⟨(R u43 Z516 43),Z1775,(R u56 Z2859 56),(R (R Z5531 u23 23) u87 87)⟩,⟨(R u84 Z923 84),(R Z2018 u47 47),Z3325,(R (R Z5841 u62 62) u126 126)⟩⟩,⟨⟨⟨Z174,(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),Z174,Z174⟩,Z1316,(R u107 Z2277 107),Z3759⟩,⟨Z359,Z1507,(R u113 Z2614 113),Z5001⟩,⟨Z559,Z1850,Z2992,(R (R (R (R Z5570 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u84 Z1021 84),(R u56 Z2055 56),Z3439,(R (R Z6925 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7435 u30 30) u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1356 u94 94),(R u45 Z2330 45),Z3860⟩,⟨(R Z401 u80 80),Z1588,(R u113 Z2720 113),(R (R Z5227 u23 23) u87 87)⟩,⟨(R Z616 u80 80),(R u45 Z1892 45),(R Z3047 u124 124),(R (R Z5630 u62 62) u126 126)⟩,⟨(R (R Z1090 u81 81) u87 87),Z2084,Z3500,Z7032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7288,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1140,(R u43 Z2214 43),Z3632⟩,⟨⟨Z286,(R (R Z7657 u30 30) u94 94),Z286,Z286⟩,Z1413,(R u113 Z2506 113),(R (R Z4815 u23 23) u87 87)⟩,⟨Z489,(R u128 Z1658 128),(R (R Z2835 u87 87) u120 120),(R (R Z5510 u23 23) u87 87)⟩,⟨(R (R Z748 u16 16) u47 47),Z1985,(R (R Z3236 u47 47) u64 64),Z5789⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7355 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1281,(R u43 Z2246 43),Z3688⟩,⟨Z333,Z1451,(R u113 Z2554 113),(R (R Z4966 u23 23) u87 87)⟩,⟨(R u43 Z525 43),(R Z1782 u97 97),(R u113 Z2921 113),(R (R Z5535 u23 23) u87 87)⟩,⟨Z936,Z2028,Z3351,(R (R Z6715 u16 16) u80 80)⟩⟩,⟨⟨⟨Z178,(R (R Z7389 u16 16) u80 80),Z178,Z178⟩,Z1323,(R u45 Z2301 45),Z3763⟩,⟨Z372,(R Z1514 u94 94),(R u60 (R u56 Z2633 56) 60),Z5029⟩,⟨(R Z586 u16 16),Z1859,(R Z2996 u124 124),(R (R Z5576 u23 23) u87 87)⟩,⟨(R u84 Z1030 84),(R u56 Z2061 56),Z3455,Z6934⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7457 u30 30) u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1365,(R u45 (R u14 Z2336 14) 45),Z3864⟩,⟨(R Z429 u41 41),Z1602,(R u56 Z2737 56),(R (R Z5234 u23 23) u87 87)⟩,⟨(R u45 (R u14 Z628 14) 45),(R u109 Z1925 109),(R (R u60 Z3074 60) u64 64),(R (R Z5652 u62 62) u126 126)⟩,⟨Z1096,Z2093,Z3569,(R (R Z7098 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1147 u94 94),(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3651⟩,⟨⟨(R Z295 u78 78),(R (R Z7700 u30 30) u94 94),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u60 Z1420 60),(R u113 Z2512 113),(R (R Z4836 u62 62) u126 126)⟩,⟨Z501,Z1731,(R u56 Z2841 56),(R (R (R (R Z5519 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R (R Z773 u80 80) u111 111),Z1990,(R u128 Z3241 128),(R (R Z5800 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7359 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1293,(R u60 (R u43 Z2250 43) 60),Z3713⟩,⟨(R Z347 u87 87),Z1466,(R u113 Z2558 113),(R (R Z4973 u23 23) u87 87)⟩,⟨(R u107 Z545 107),(R u107 Z1815 107),(R Z2942 u105 105),(R (R (R (R Z5549 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u84 Z970 84),Z2041,Z3393,(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z7411,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1335,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3806⟩,⟨(R Z379 u16 16),Z1518,(R (R Z2675 u120 120) u124 124),(R (R Z5045 u62 62) u126 126)⟩,⟨(R Z591 u16 16),Z1870,(R u60 (R u43 Z3005 43) 60),Z5587⟩,⟨(R u84 Z1036 84),(R u56 Z2066 56),Z3462,(R (R Z6962 u30 30) u94 94)⟩⟩,⟨⟨⟨Z244,(R (R Z7598 u30 30) u94 94),Z244,Z244⟩,Z1385,(R u109 Z2360 109),Z3880⟩,⟨(R u65 Z446 65),Z1610,Z2770,(R (R Z5275 u62 62) u126 126)⟩,⟨(R u109 Z660 109),Z1955,Z3105,(R (R Z5685 u62 62) u126 126)⟩,⟨Z1102,Z2155,Z3579,(R (R Z7184 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7236,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1114,Z2201,Z3614⟩,⟨⟨(R u14 Z261 14),Z7633,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1404,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3885⟩,⟨(R u14 Z471 14),(R Z1620 u87 87),(R (R Z2784 u120 120) u126 126),(R (R Z5305 u62 62) u126 126)⟩,⟨(R (R u14 Z693 14) u16 16),Z1975,(R u109 Z3147 109),(R (R Z5723 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7339 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1239 84),(R u107 Z2239 107),Z3672⟩,⟨⟨Z300,(R (R Z7783 u30 30) u94 94),Z300,Z300⟩,Z1440,(R u49 Z2528 49),(R (R Z4874 u62 62) u126 126)⟩,⟨(R Z510 u78 78),Z1770,(R u56 Z2852 56),(R (R Z5526 u23 23) u87 87)⟩,⟨(R (R Z905 u17 17) u20 20),Z1995,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),(R (R Z5821 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1307,(R u107 Z2272 107),Z3735⟩,⟨Z353,Z1504,(R u113 Z2604 113),Z4995⟩,⟨(R u107 Z556 107),(R Z1833 u97 97),(R u60 Z2961 60),(R (R Z5561 u23 23) u87 87)⟩,⟨(R u84 Z1018 84),Z2049,Z3434,(R (R Z6908 u30 30) u94 94)⟩⟩,⟨⟨⟨Z189,(R (R Z7425 u30 30) u94 94),Z189,Z189⟩,Z1353,(R u109 Z2326 109),Z3831⟩,⟨Z395,Z1582,(R u113 Z2714 113),(R (R Z5224 u23 23) u87 87)⟩,⟨(R Z613 u80 80),Z1885,(R u107 Z3042 107),Z5617⟩,⟨(R u84 Z1041 84),Z2079,Z3488,(R (R Z7005 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z7261 u30 30) u94 94),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1131,(R Z2205 u105 105),Z3618⟩,⟨⟨Z277,(R (R Z7654 u30 30) u94 94),Z277,Z277⟩,Z1410,(R u128 Z2478 128),(R (R Z4749 u62 62) u126 126)⟩,⟨(R u14 Z477 14),(R (R (R Z1649 u16 16) u30 30) u64 64),(R u56 Z2790 56),(R (R Z5441 u62 62) u126 126)⟩,⟨Z724,Z1982,Z3211,(R (R Z5745 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1254,(R u43 Z2243 43),Z3683⟩,⟨⟨Z328,(R (R Z7791 u30 30) u94 94),Z328,Z328⟩,Z1445,(R u113 Z2551 113),(R (R Z4903 u62 62) u126 126)⟩,⟨(R u43 Z519 43),(R Z1779 u97 97),(R (R u56 Z2861 56) u64 64),(R (R Z5532 u23 23) u87 87)⟩,⟨(R u84 Z924 84),(R Z2020 u47 47),Z3327,(R (R Z5852 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z7381 u16 16) u80 80),(R u84 Z175 84),(R u84 Z175 84)⟩,Z1317,(R Z2294 u124 124),Z3760⟩,⟨Z360,Z1509,(R u113 Z2616 113),(R (R Z5010 u62 62) u126 126)⟩,⟨Z565,Z1853,(R (R Z2993 u124 124) u126 126),(R (R Z5571 u23 23) u87 87)⟩,⟨(R u84 Z1027 84),(R u56 Z2057 56),Z3451,(R (R Z6928 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7444 u30 30) u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1359 u94 94),(R u45 Z2331 45),Z3861⟩,⟨Z402,Z1591,(R u113 Z2725 113),(R (R Z5228 u23 23) u87 87)⟩,⟨(R Z617 u80 80),(R u45 Z1904 45),(R u60 Z3056 60),(R (R Z5636 u62 62) u126 126)⟩,⟨(R (R Z1091 u81 81) u87 87),Z2086,Z3505,(R (R Z7056 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7297 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1142 u94 94),(R u43 Z2222 43),Z3633⟩,⟨⟨Z289,(R (R Z7658 u30 30) u94 94),Z289,Z289⟩,Z1416,(R u113 Z2507 113),(R (R Z4820 u23 23) u87 87)⟩,⟨Z495,(R u128 Z1660 128),(R (R Z2836 u87 87) u120 120),(R (R Z5511 u23 23) u87 87)⟩,⟨(R (R Z749 u16 16) u47 47),Z1986,(R Z3237 u47 47),Z5791⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7356 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1284,(R u43 Z2247 43),Z3707⟩,⟨Z335,(R u84 Z1453 84),(R u113 Z2555 113),(R (R Z4967 u23 23) u87 87)⟩,⟨(R u43 Z530 43),(R u43 Z1789 43),(R u113 Z2924 113),(R (R Z5536 u23 23) u87 87)⟩,⟨(R (R (R Z957 u17 17) u20 20) u23 23),Z2029,Z3357,(R (R Z6722 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z7390 u16 16) u80 80),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1327,(R u45 Z2309 45),Z3764⟩,⟨(R Z374 u16 16),(R Z1515 u94 94),(R u60 (R u56 Z2645 56) 60),(R (R Z5034 u62 62) u126 126)⟩,⟨(R Z587 u16 16),Z1862,(R Z2997 u126 126),(R (R (R (R Z5579 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u84 Z1031 84),(R u56 Z2063 56),Z3456,(R (R Z6937 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7459 u30 30) u94 94),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1371,(R u45 (R u14 Z2338 14) 45),Z3866⟩,⟨(R u65 Z434 65),Z1604,(R u56 Z2738 56),(R (R Z5245 u62 62) u126 126)⟩,⟨(R u45 Z634 45),(R u109 Z1931 109),(R (R u60 Z3075 60) u64 64),Z5656⟩,⟨Z1098,(R Z2096 u120 120),Z3572,(R (R Z7141 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1201,(R u107 Z2228 107),Z3652⟩,⟨⟨Z296,(R (R Z7703 u30 30) u94 94),Z296,Z296⟩,(R u60 Z1423 60),(R u113 Z2515 113),Z4838⟩,⟨Z505,Z1742,(R u56 Z2843 56),(R (R Z5520 u23 23) u87 87)⟩,⟨(R (R Z774 u80 80) u111 111),Z1991,(R u128 Z3246 128),(R (R Z5805 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7360 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1301 u81 81),(R u43 Z2251 43),Z3715⟩,⟨Z348,Z1479,(R u49 Z2576 49),(R (R Z4974 u23 23) u87 87)⟩,⟨(R u107 Z547 107),(R u107 Z1818 107),Z2946,(R (R Z5552 u23 23) u87 87)⟩,⟨(R u84 Z971 84),(R Z2043 u111 111),Z3399,(R (R Z6775 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z7414 u30 30) u94 94),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1341,(R u109 Z2315 109),Z3826⟩,⟨Z383,Z1572,Z2705,(R (R Z5049 u62 62) u126 126)⟩,⟨Z593,Z1873,(R u60 (R u43 Z3009 43) 60),Z5590⟩,⟨(R u84 Z1037 84),(R u56 Z2068 56),Z3463,Z6967⟩⟩,⟨⟨⟨Z247,(R (R Z7599 u30 30) u94 94),Z247,Z247⟩,Z1387,(R (R Z2381 u78 78) u126 126),Z3881⟩,⟨(R u65 Z449 65),Z1611,Z2779,(R (R Z5283 u62 62) u126 126)⟩,⟨(R u109 Z663 109),Z1962,(R u45 Z3119 45),(R (R Z5691 u62 62) u126 126)⟩,⟨Z1105,Z2175,Z3589,(R (R Z7193 u30 30) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16566 ok16566)
