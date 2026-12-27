import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s32568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964249595932) (lf 57349) (lf 57349)) (node (lf 128104447402121) (lf 7379508369780556333096) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644899552838074382) (lf 846764700003172360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144046262788341966) (lf 11006312484) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1138699) (lf 83565836730392) (lf 1138699) (lf 1138699)) (node (lf 64325524299827) (lf 9298023803242437673012) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023647) (lf 93467883945996) (lf 2023647) (lf 2023647)) (node (lf 16980599027) (lf 127555160834104) (lf 16980599027) (lf 16980599027))) (node (node (lf 954846693886673028) (lf 9298239960631389061144) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723570745373) (lf 8855365002464456196160) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843423) (lf 1071944682177413140) (lf 1843423) (lf 1843423)) (node (lf 3522841) (lf 936853183882985534) (lf 3522841) (lf 3522841))) (node (node (lf 88521357615247) (lf 1008919572671741980) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 950362886474530852) (lf 5302198343) (lf 5302198343)) (node (lf 7584161895) (lf 93469226729514) (lf 7584161895) (lf 7584161895)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 1335340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128654337392778) (lf 8855392010868080934952) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223439) (lf 8560136001704948105224) (lf 6510223439) (lf 6510223439)) (node (lf 132507057856689) (lf 96768163774502) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1946263557) (lf 9297870665461944008728) (lf 1946263557) (lf 1946263557)) (node (lf 99517816152213) (lf 109963377180726) (lf 99517816152213) (lf 99517816152213)) (node (lf 729113) (lf 8560136003903971360780) (lf 729113) (lf 729113)) (node (lf 139105000063164) (lf 13154779204) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10671546515) (lf 819747494782369820) (lf 10671546515) (lf 10671546515)) (node (lf 8523341879) (lf 9298239990318203011150) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976446263456) (lf 96766955814932) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162407)) (node (node (lf 1008911880453079192) (lf 900806791724892190) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135164195684672269221896) (lf 14161362986) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8855486620552901755048) (lf 103364830920760) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244397))) (node (node (node (lf 11074183301) (lf 12885426211) (lf 11074183301) (lf 11074183301)) (node (lf 7449600043) (lf 14227767340) (lf 7449600043) (lf 7449600043)) (node (lf 1080987069898670280) (lf 6567707499954620760076) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8389566549) (lf 1062946280492073002) (lf 8389566549) (lf 8389566549))) (node (node (lf 1006739465) (lf 7084360455804573614104) (lf 1006739465) (lf 1006739465)) (node (lf 855784546461073558) (lf 113262583201856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608356753915930) (lf 8560054940210190172174) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555359906676926) (lf 103361878130744) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 84122774184073) (lf 900818886352863260) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028284) (lf 950362884863918092) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 103364025614356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)) (node (node (lf 125906229469349) (lf 7822239229252087496734) (lf 125906229469349) (lf 125906229469349)) (node (lf 7181295691) (lf 950367286131720252) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930605) (lf 1044949473497514064) (lf 68727060930605) (lf 68727060930605)) (lf 3424633))) (node (node (node (lf 2751668233) (lf 16912449571) (lf 2751668233) (lf 2751668233)) (node (lf 92487031301390908245950482) (lf 8264961099116549947444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990909030104334484) (lf 10738565132) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 8707718980185845383210) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496389) (lf 138548666662936) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825639465) (lf 139651802185806) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 8781587005880947834894) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 104466221613116) (lf 3326217) (lf 3326217))) (node (node (lf 10671579275) (lf 14227767324) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 116009483894820) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 11007164452) (lf 15369543845) (lf 15369543845)) (lf 3359055)) (node (node (lf 1384489) (lf 9371810767442782191646) (lf 1384489) (lf 1384489)) (node (lf 15906611397) (lf 15839420524) (lf 15906611397) (lf 15906611397)) (node (lf 8523751535) (lf 93469494558756) (lf 8523751535) (lf 8523751535)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 139648916504604) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 100066832859176) (lf 128104984289417) (lf 128104984289417)) (node (lf 131405532717199) (lf 6936714436824497684488) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913489) (lf 8560136017098110894116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9597722763) (lf 900803493189877784) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286629) (lf 9298059832039456702516) (lf 33538930286629) (lf 33538930286629)) (node (lf 2023575) (lf 855780695619387404) (lf 2023575) (lf 2023575)) (node (lf 1144052860663513322) (lf 855787295105073212) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 954862087250813060) (lf 810734797835190300) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138551351550132) (lf 9298113881832055013440) (lf 138551351550132) (lf 138551351550132)) (node (lf 1843297) (lf 6567779561946705330196) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 12751634494) (lf 3473693) (lf 3473693))) (node (node (lf 105014032031887) (lf 1080980466318344220) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490512007) (lf 14966620196) (lf 13490512007) (lf 13490512007)) (node (lf 7584161833) (lf 103365905481788) (lf 7584161833) (lf 7584161833)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 123158389325868) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898317) (lf 954862082686615596) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965257) (lf 8560145008904202862600) (lf 7583965257) (lf 7583965257)) (node (lf 1085498367919587504) (lf 11812519974) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1171471) (lf 7084306412609045069848) (lf 1171471) (lf 1171471)) (node (lf 103366241173652) (lf 131953610063926) (lf 103366241173652) (lf 103366241173652)) (node (lf 15101272265) (lf 8707718963693170966540) (lf 15101272265) (lf 15101272265)) (node (lf 139104060407996) (lf 129754184188012) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 12282159239) (lf 1080956277062172700) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117047) (lf 9372081028500401651824) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925349) (lf 96766956306452) (lf 1925349) (lf 1925349)) (lf 3162419)) (node (node (lf 319523) (lf 1134993975837818910) (lf 319523) (lf 319523)) (node (lf 128107132035271) (lf 116011631509572) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 10738368568) (lf 7315742763) (lf 7315742763)) (lf 3375473))) (node (node (node (lf 2617319431) (lf 13423108168) (lf 2617319431) (lf 2617319431)) (node (lf 7449403407) (lf 17046683692) (lf 7449403407) (lf 7449403407)) (node (lf 1728707) (lf 738678309214519308) (lf 1728707) (lf 1728707)) (node (lf 68727329169461) (lf 801734199945347114) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 149534520999944) (lf 9297969744653746339864) (lf 149534520999944) (lf 149534520999944)) (node (lf 1107989974220062870) (lf 138551351017536) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 882802293517877262) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 13153894456) (lf 3187075) (lf 3187075))) (node (node (lf 720660063086346376) (lf 1135006070465789980) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691421857) (lf 122606285078542) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258149) (lf 1062930883705405460) (lf 7047258149) (lf 7047258149)) (lf 3178821)) (node (node (lf 8412526037914533249156) (lf 109961766567966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663115) (lf 116011094147132) (lf 1663115) (lf 1663115)) (node (lf 13429788191944845590572) (lf 127554087190632) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539321))) (node (node (node (lf 79791760605869319544422404) (lf 17047249022) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 819754100241744018) (lf 109963242962996) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 778263) (lf 7010501415318493364236) (lf 778263) (lf 778263)) (node (lf 1693418338862825560) (lf 8707908131370195288106) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 46732801155093) (lf 7822284261949826400280) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543129) (lf 139652204838996) (lf 4362543129) (lf 4362543129)) (node (lf 6241820701) (lf 127552879132686) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 107764756545596) (lf 3375377) (lf 3375377))) (node (node (lf 10478020865789331144716) (lf 17046683676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681115941660810297348) (lf 14161412256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 855775199403425830) (lf 7047274535) (lf 7047274535)) (lf 3539279)) (node (node (lf 31338833174537) (lf 9298059819944828796958) (lf 31338833174537) (lf 31338833174537)) (node (lf 990906280788394124) (lf 1826932) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8523735119) (lf 855780697230000164) (lf 8523735119) (lf 8523735119)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 878301993499017246) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957384) (lf 113260972589096) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8781650092566125297806) (lf 93467615510536) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657386792662138960) (lf 8707718976887310499876) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10403045515) (lf 1143997876691763224) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864357) (lf 9298086853637220974644) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 1071953477733564428) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675347516) (lf 1062952877964492860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677910023) (lf 900806791724777500) (lf 1677910023) (lf 1677910023)) (node (lf 1564735) (lf 9298239982621621616704) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 90169885884436) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408159) (lf 129757942218856) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627843072142) (lf 1144046255204073500) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 1071979318001647654) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 129754184548460) (lf 132506789404841) (lf 132506789404841)) (lf 3228003))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 900819985864507436) (lf 59927477723173) (lf 59927477723173)) (node (lf 16174948559) (lf 8707908112678497615880) (lf 16174948559) (lf 16174948559)) (node (lf 7852679219) (lf 7010609516003201613862) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301854223) (lf 10200907800) (lf 5301854223) (lf 5301854223)) (node (lf 34638441930803) (lf 8265006136212335362102) (lf 34638441930803) (lf 34638441930803)) (node (lf 1007709) (lf 129751768203276) (lf 1007709) (lf 1007709)) (node (lf 14093884496544365527102) (lf 1062947375842525234) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31337759285257) (lf 360476) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019871287656606) (lf 122604673761288) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925351) (lf 801722105317441556) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 1400995) (lf 7379508364282998194206) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 1728688) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 936852087324147772) (lf 15906726091) (lf 15906726091)) (lf 3506545))) (node (node (node (lf 13355786375) (lf 14228414548) (lf 13355786375) (lf 13355786375)) (node (lf 12886352040) (lf 1135017065582231596) (lf 12886352040) (lf 12886352040)) (node (lf 64327135043605) (lf 801728703997820940) (lf 64327135043605) (lf 64327135043605)) (node (lf 1040503) (lf 93466273447978) (lf 1040503) (lf 1040503))) (node (node (lf 149538950184968) (lf 9297978751853001097240) (lf 149538950184968) (lf 149538950184968)) (node (lf 35737953558553) (lf 123158724870216) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 11812323342) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 129750157590584) (lf 3293443) (lf 3293443))) (node (node (lf 972865490711134344) (lf 900819985864507420) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115624304816) (lf 122605076414478) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564549) (lf 747687708834709540) (lf 7852564549) (lf 7852564549)) (lf 3293509)) (node (node (lf 88859811120682653817520134) (lf 131951999451166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027415693) (lf 14161526846) (lf 14027415693) (lf 14027415693)) (node (lf 139104396091621) (lf 1310836) (lf 139104396091621) (lf 139104396091621)) (lf 3391869))) (node (node (node (lf 92919001325701) (lf 1008922877850550356) (lf 92919001325701) (lf 92919001325701)) (node (lf 1089971177395601554) (lf 131953475846196) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038938879508502) (lf 792724803277864972) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693417238545760312) (lf 11409457194) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 83418980840614172431630340) (lf 8855337958876459368472) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738221977629) (lf 138554572243056) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980386013) (lf 738678309751390228) (lf 16980386013) (lf 16980386013)) (node (lf 3522833) (lf 127555966140476) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663780156267462668) (lf 1080969471201902620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490495621) (lf 116012436684880) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 11141382182) (lf 15638257863) (lf 15638257863)) (lf 3473749)) (node (node (lf 57728185999397) (lf 9371873817837565493278) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472298741900) (lf 76974940848136) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 132507192058063) (lf 96768030048292) (lf 132507192058063) (lf 132507192058063)) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 954852741804097566) (lf 1335435) (lf 1335435)) (node (lf 11476942986) (lf 138549740404776) (lf 11476942986) (lf 11476942986)) (node (lf 53331750412361) (lf 11812274184) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107185) (lf 127554355527716) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13624500363) (lf 7084261376612771282968) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299797) (lf 9298239976024551850036) (lf 64325524299797) (lf 64325524299797)) (node (lf 794713) (lf 9395699724) (lf 794713) (lf 794713)) (node (lf 14020088509751603462204) (lf 1062953977476120638) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3691241495) (lf 1080950779503951900) (lf 3691241495) (lf 3691241495)) (node (lf 4362592287) (lf 9372026963314640552008) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764496) (lf 6936741465019331723284) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522847)) (node (node (lf 123708011454623) (lf 8264898036627138740254) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 1004407181917274154) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 97867272749106) (lf 128108474212521) (lf 128108474212521)) (lf 3178857))) (node (node (node (lf 13221568645) (lf 12214255651) (lf 13221568645) (lf 13221568645)) (node (lf 4228210727) (lf 1144014369366392876) (lf 4228210727) (lf 4228210727)) (node (lf 15101206729) (lf 720654015100207116) (lf 15101206729) (lf 15101206729)) (node (lf 1126035163082014898) (lf 846773498377895978) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 927828394254614662) (lf 1080947480969183256) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638307680279) (lf 9298167919530025418806) (lf 34638307680279) (lf 34638307680279)) (node (lf 679963) (lf 1044923084010487822) (lf 679963) (lf 679963)) (node (lf 140204578889919) (lf 1062947376379822130) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 84628054252196339615170568) (lf 139646432804892) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1581121) (lf 1004380791624548364) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 81371645542420) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 88255274414894044227608610) (lf 9297969747952281223198) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8560262138234951729288) (lf 127558314950712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 12617777212) (lf 16040943787) (lf 16040943787)) (lf 3342709))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (node (lf 131954281685160) (lf 1144037459110920236) (lf 131954281685160) (lf 131954281685160)) (node (lf 990910679573217476) (lf 1044923083876270092) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17114783987) (lf 7674692304856976687146) (lf 17114783987) (lf 17114783987))) (node (node (lf 12013707411) (lf 113259898847256) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 116562057658446) (lf 3825655833) (lf 3825655833)) (node (lf 1663131) (lf 8560136005003482988558) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 8560145037491505184828) (lf 3514795) (lf 3514795))) (node (node (lf 1946378251) (lf 1144014369366392860) (lf 1946378251) (lf 1946378251)) (node (lf 1597507) (lf 116010289102868) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 90170691354660) (lf 15638241477) (lf 15638241477)) (lf 3424585)) (node (node (lf 1035927981128999074) (lf 7822284265248361283614) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15906513093) (lf 1062977069569114216) (lf 15906513093) (lf 15906513093)) (node (lf 1135039063399416036) (lf 6936741473815424745508) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506557))) (node (node (node (lf 900803497552822404) (lf 1135039055815114819) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638579221) (lf 7600923348458071916596) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777815) (lf 7010528436916257636364) (lf 1777815) (lf 1777815)) (node (lf 8389615723) (lf 11946819634) (lf 8389615723) (lf 8389615723))) (node (node (lf 117108257235077) (lf 9371873814539030609944) (lf 117108257235077) (lf 117108257235077)) (node (lf 68723839311901) (lf 8855337980866691924032) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 87970862792724) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 7674728344649111994430) (lf 3408153) (lf 3408153))) (node (node (lf 10551960982613777399830) (lf 954873077803057180) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14295801989) (lf 1004393987374891044) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 846770199171924010) (lf 16577781927) (lf 16577781927)) (lf 3408215)) (node (node (lf 92919941079177) (lf 9372080983420424912926) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465414) (lf 81372987424776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762366017742) (lf 97867541135396) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 286748))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 8264952085320225423400) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858267791) (lf 1044923083607834632) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696983758) (lf 7010609514903689986084) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1006739467) (lf 810731499300290584) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 9371810779537410097204) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826967) (lf 801737500090843148) (lf 1826967) (lf 1826967)) (node (lf 16980599019) (lf 129754184122424) (lf 16980599019) (lf 16980599019))) (node (node (lf 954862087250813074) (lf 9372026936926361485336) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11658900736126696718380) (lf 9298086860234290741312) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1827023) (lf 87970863284244) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 127556100358206) (lf 3375389) (lf 3375389))) (node (node (lf 88521357582479) (lf 1080977167783411740) (lf 88521357582479) (lf 88521357582479)) (node (lf 98531217785703672605851654) (lf 1044957720103157796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161893) (lf 11409817642) (lf 7584161893) (lf 7584161893)) (lf 3408225))) (node (node (node (lf 872488965) (lf 548908) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 9298239969427482083368) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965263) (lf 846751504521461768) (lf 7583965263) (lf 7583965263)) (node (lf 132507057660081) (lf 846773498109460518) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3020136461) (lf 9371657641756916432920) (lf 3020136461) (lf 3020136461)) (node (lf 103915996881045) (lf 113261912113206) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272277) (lf 8707709956493916209164) (lf 15101272277) (lf 15101272277)) (node (lf 139104999932092) (lf 13960085584) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 12282159251) (lf 11274616860) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672799) (lf 9372081009808703979598) (lf 69823216672799) (lf 69823216672799)) (node (lf 942183) (lf 846773496901500948) (lf 942183) (lf 942183)) (lf 3211559)) (node (node (lf 123158188531870) (lf 927828389891768350) (lf 123158188531870) (lf 123158188531870)) (node (lf 99135754527527676485877768) (lf 14966669354) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110232232) (lf 104464342564920) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3309933))) (node (node (node (lf 13221666949) (lf 12886237248) (lf 13221666949) (lf 13221666949)) (node (lf 7449436175) (lf 15033172012) (lf 7449436175) (lf 7449436175)) (node (lf 696403) (lf 666609714423037964) (lf 696403) (lf 696403)) (node (lf 8389566517) (lf 96768432701482) (lf 8389566517) (lf 8389566517))) (node (node (lf 5435940877) (lf 7379508360984463310872) (lf 5435940877) (lf 5435940877)) (node (lf 1107989974220161190) (lf 116561118134336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 93468018163726) (lf 1827037) (lf 1827037)) (node (lf 1148553160883421374) (lf 12616958008) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88520954912905) (lf 927840484519739420) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028280) (lf 1071979316256817164) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 104463537258516) (lf 7315726437) (lf 7315726437)) (lf 3506497)) (node (node (lf 810740302977712260) (lf 8264961087021922041886) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5302214667) (lf 1044951124644003900) (lf 5302214667) (lf 5302214667)) (node (lf 68726792429613) (lf 114359947657296) (lf 68726792429613) (lf 68726792429613)) (lf 3449251))) (node (node (node (lf 4899151881) (lf 16912769148) (lf 4899151881) (lf 4899151881)) (node (lf 11289920812058490978322) (lf 9297978767246163886132) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729159) (lf 6272631652368769122316) (lf 729159) (lf 729159)) (node (lf 1144050111280365750) (lf 104465013653546) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 123159530176596) (lf 3825639449) (lf 3825639449)) (node (lf 8389402717) (lf 936826795603918862) (lf 8389402717) (lf 8389402717)) (node (lf 3391755) (lf 7674728343549600366652) (lf 3391755) (lf 3391755))) (node (node (lf 86871821664394) (lf 15033171996) (lf 86871821664394) (lf 86871821664394)) (node (lf 1663171) (lf 122606553661476) (lf 1663171) (lf 1663171)) (node (lf 1062977070777794724) (lf 96768164626470) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3440975)) (node (node (lf 31338833174565) (lf 7600959365160463040542) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906414733) (lf 15839518828) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 801737501701455908) (lf 7584211023) (lf 7584211023)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 139651063988252) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 8264961092519480180776) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131405532684431) (lf 792724803009429512) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722695761) (lf 8707709969688055742500) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403029131) (lf 927825091356753944) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286613) (lf 9371846808334429126708) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002143725928598) (lf 882802293383659532) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2072701) (lf 882808892869345340) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 819741997224149020) (lf 1237015) (lf 1237015)) (node (lf 16913006781) (lf 9371900858127027437632) (lf 16913006781) (lf 16913006781)) (node (lf 12986944728738600517712) (lf 738671706507608084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 130855037943876) (lf 3490077) (lf 3490077))) (node (node (lf 8191075032088930599054) (lf 1080987063388209180) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503843527) (lf 122606687027238) (lf 15503843527) (lf 15503843527)) (node (lf 7047028777) (lf 104465417109566) (lf 7047028777) (lf 7047028777)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 12080021539) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723179) (lf 1008905279020367916) (lf 59927477723179) (lf 59927477723179)) (node (lf 7584096337) (lf 104462731952136) (lf 7584096337) (lf 7584096337)) (node (lf 1085498367919390896) (lf 846767993437749286) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 253967) (lf 8264898033328603856920) (lf 253967) (lf 253967)) (node (lf 99517749035156) (lf 138550679928886) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101272217) (lf 104463000387596) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 15839133804) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 1144006672784883740) (lf 1253401) (lf 1253401)) (node (lf 140200686117023) (lf 1004380791356112904) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990885) (lf 11812372500) (lf 1990885) (lf 1990885)) (lf 3277107)) (node (node (lf 417827) (lf 1144001175226777630) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 116012436815952) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960523) (lf 1310776) (lf 7449960523) (lf 7449960523)) (lf 3441009))) (node (node (node (lf 4764852231) (lf 13423370312) (lf 4764852231) (lf 4764852231)) (node (lf 7449600015) (lf 927851479636181036) (lf 7449600015) (lf 7449600015)) (node (lf 1990867) (lf 747685508469276684) (lf 1990867) (lf 1990867)) (node (lf 112434676543674628493180980) (lf 846770192461004842) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1225023080049508360) (lf 9371756720948718764056) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653868811560468630) (lf 139650862661696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 936845489046421518) (lf 1810587) (lf 1810587)) (node (lf 3252619) (lf 13959299128) (lf 3252619) (lf 3252619))) (node (node (lf 7969714099905612644488) (lf 1144013269854748700) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691323553) (lf 1004392886386851854) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852630117) (lf 129752305074196) (lf 7852630117) (lf 7852630117)) (lf 3195205)) (node (node (lf 1026919682161262724) (lf 113260301500446) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772278987) (lf 14161510460) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091627) (lf 15570567272) (lf 139104396091627) (lf 139104396091627)) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 1008913531800387648) (lf 92919001325703) (lf 92919001325703)) (node (lf 1089971177462849698) (lf 113261777895476) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 974919) (lf 8560027917512914272268) (lf 974919) (lf 974919)) (node (lf 1693418338862825528) (lf 127554758180906) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 46731190509573) (lf 9298023787849274884120) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825541145) (lf 131956428636256) (lf 3825541145) (lf 3825541145)) (node (lf 8389369885) (lf 129751902421006) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 8560226102284798001212) (lf 3408145) (lf 3408145))) (node (node (lf 10478164980977407000588) (lf 900825483422728220) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940565910645915652) (lf 14966718624) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 1044926383753330726) (lf 6912794663) (lf 6912794663)) (lf 3375445)) (node (node (lf 57728185999399) (lf 9371846796239801221150) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062963874826322060) (lf 720652915320127496) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 140203907735787) (lf 936845490522816548) (lf 140203907735787) (lf 140203907735787)) (lf 107214463729699)))) (node (node (node (node (lf 1335431) (lf 10940039198) (lf 1335431) (lf 1335431)) (node (lf 1044931881915941000) (lf 116559507521576) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8781650092566125265038) (lf 96766150508552) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657386792527921232) (lf 8781505953182282924068) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 11476787339) (lf 711652306961285144) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 9371873829932193398836) (lf 64325255864341) (lf 64325255864341)) (node (lf 729173) (lf 96766419435532) (lf 729173) (lf 729173)) (node (lf 14020088513050675216444) (lf 1071960077219250236) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3691192343) (lf 927828389891653660) (lf 3691192343) (lf 3691192343)) (node (lf 4362592311) (lf 9372081002112122585152) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 792727002838024212) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440927) (lf 15570206824) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140077751713934) (lf 1144052852273938460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 14966636582) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 130853696176238) (lf 128108608430249) (lf 128108608430249)) (lf 3260771))) (node (node (node (lf 9463472261) (lf 1008913530995081268) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 927841584031383596) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573321) (lf 129751499767816) (lf 123709085573321) (lf 123709085573321)) (node (lf 111830139851395719213236274) (lf 103365233573926) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 113810124955787) (lf 927825091356885016) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 9371810780636921724982) (lf 31339772796967) (lf 31339772796967)) (node (lf 761883) (lf 9396191244) (lf 761883) (lf 761883)) (node (lf 14093884494345342271550) (lf 11945836594) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10330428896601853558792) (lf 109955994976284) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139650863194270) (lf 950362884595482632) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990887) (lf 97866467393556) (lf 1990887) (lf 1990887)) (lf 3424567)) (node (node (lf 1466531) (lf 7600869293167915466782) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769540) (lf 1826992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 1044938478381236284) (lf 15906726059) (lf 15906726059)) (lf 3539313))) (node (node (node (lf 11208351879) (lf 14227767363) (lf 11208351879) (lf 11208351879)) (node (lf 131954281685160) (lf 1144024264971190316) (lf 131954281685160) (lf 131954281685160)) (node (lf 102762974726248130400632900) (lf 87970325921804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974951) (lf 11408965674) (lf 974951) (lf 974951))) (node (node (lf 3422724115) (lf 9371765728147973521432) (lf 3422724115) (lf 3422724115)) (node (lf 4362543159) (lf 131954818023496) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 846754799298215950) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 15838576696) (lf 3326211) (lf 3326211))) (node (node (lf 972865490711117960) (lf 954863182198259740) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115624304800) (lf 1004407180038225934) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564517) (lf 765702107344224292) (lf 7852564517) (lf 7852564517)) (lf 3342661)) (node (node (lf 100616656707719) (lf 138549069316126) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906463941) (lf 14966833214) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 792724804888477732) (lf 16175177957) (lf 16175177957)) (lf 3416479))) (node (node (node (lf 110511187370117) (lf 1135030262339436640) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 91268860657676) (lf 1777875) (lf 1777875)) (node (lf 2056315) (lf 97868346490930) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190675) (lf 9371846792941266337816) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723839311925) (lf 139654083887216) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810645) (lf 765699907515662356) (lf 1810645) (lf 1810645)) (node (lf 3178773) (lf 129754989428796) (lf 3178773) (lf 3178773))) (node (node (lf 10478164998020038557708) (lf 1135012667535654940) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 125908377215173) (lf 129756533358700) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 96768433061930) (lf 15638257831) (lf 15638257831)) (lf 3490133)) (node (node (lf 57727112224777) (lf 9371900839435329765406) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 792711608869699592) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 11812503588) (lf 140203907735759) (lf 140203907735759)) (lf 10201096216)))) (node (node (node (node (lf 1597579) (lf 954870333990141982) (lf 1597579) (lf 1597579)) (node (lf 15704875170) (lf 139649252048936) (lf 15704875170) (lf 15704875170)) (node (lf 62127843434569) (lf 9127264264) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074449) (lf 129753378816036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7453250302387237781643) (lf 7379409281792660979736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 9372026952319524274228) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288921) (lf 7010609501709550452748) (lf 6510288921) (lf 6510288921)) (node (lf 139105067180221) (lf 104465416749118) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671562903) (lf 1134993975837704220) (lf 10671562903) (lf 10671562903)) (node (lf 8523358271) (lf 9372081006510169096264) (lf 8523358271) (lf 8523358271)) (node (lf 8302034753247350751392) (lf 765693308298412052) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227941)) (node (node (lf 123708011454617) (lf 810734797835304990) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259970569) (lf 1044957720505810986) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 846774597218435122) (lf 132506789159081) (lf 132506789159081)) (lf 3211625))) (node (node (node (lf 10000375941) (lf 12215148598) (lf 10000375941) (lf 10000375941)) (node (lf 2886000655) (lf 12885426220) (lf 2886000655) (lf 2886000655)) (node (lf 16174948553) (lf 792711609138135052) (lf 16174948553) (lf 16174948553)) (node (lf 8389566579) (lf 855780697632653354) (lf 8389566579) (lf 8389566579))) (node (node (lf 113259295359110) (lf 1143997876691894296) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407855638) (lf 9371954895824997842998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007691) (lf 10738581518) (lf 1007691) (lf 1007691)) (node (lf 140204578824383) (lf 11946328114) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10330573028832560988168) (lf 819754091852234780) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356260921) (lf 950349690724188172) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925315) (lf 9932570644) (lf 1925315) (lf 1925315)) (lf 3375425)) (node (node (lf 88255274378863047984037892) (lf 9371756724247253647390) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769480) (lf 129756532932664) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 1062953976402378814) (lf 16846250155) (lf 16846250155)) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 16107044899) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131954281685160) (lf 1144046255204073516) (lf 131954281685160) (lf 131954281685160)) (node (lf 8117540287063797563540) (lf 1062937482385784844) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 8560136020396645777450) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 116558433779736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 123159127523406) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056347) (lf 846754803056345102) (lf 2056347) (lf 2056347)) (node (lf 3547567) (lf 8707718990081450033212) (lf 3547567) (lf 3547567))) (node (node (lf 2080595987) (lf 12885426204) (lf 2080595987) (lf 2080595987)) (node (lf 565315) (lf 950362885400789012) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 846766900637040676) (lf 15638241445) (lf 15638241445)) (lf 3457353)) (node (node (lf 1035920284480454790) (lf 8265006123018195828766) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027366541) (lf 15570985064) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 7010528450110397169700) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 900812293645844612) (lf 1144052852273938467) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64325255864371) (lf 7822284277342989189172) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728711) (lf 7231889365801174908940) (lf 1728711) (lf 1728711)) (node (lf 8523833459) (lf 103365904662584) (lf 8523833459) (lf 8523833459))) (node (node (lf 117110136316053) (lf 8855392002071987912728) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661785629) (lf 9298059838636526469184) (lf 33538661785629) (lf 33538661785629)) (node (lf 778319) (lf 846764700808478740) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 8560172060188781084734) (lf 3424537) (lf 3424537))) (node (node (lf 10551960982613777399822) (lf 1080973869248479260) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15369543813) (lf 1004396186398179364) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 882798996190953514) (lf 15503777959) (lf 15503777959)) (lf 3424599)) (node (node (lf 128104447402149) (lf 11274649640) (lf 128104447402149) (lf 128104447402149)) (node (lf 100948774286038799349235726) (lf 765699906710355976) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788374758) (lf 846766893926121508) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1335324))))) (node (node (node (node (node (lf 1106053) (lf 131954482479132) (lf 1106053) (lf 1106053)) (node (lf 128104984289445) (lf 8855247895680004816936) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405666967695) (lf 87970057977864) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 7231970443788607258660) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 10200776728) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 8265042163909842763828) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023623) (lf 96766418944012) (lf 2023623) (lf 2023623)) (node (lf 17114816755) (lf 11812110392) (lf 17114816755) (lf 17114816755))) (node (node (lf 7822230218758660702340) (lf 9372080980121890029592) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 139101174472885) (lf 9371873836529263165504) (lf 139101174472885) (lf 139101174472885)) (node (lf 2089183) (lf 10738630676) (lf 2089183) (lf 2089183)) (node (lf 3391773) (lf 129755123646526) (lf 3391773) (lf 3391773))) (node (node (lf 105014166282391) (lf 1135020364117164060) (lf 105014166282391) (lf 105014166282391)) (node (lf 13893181639) (lf 1071979317867429924) (lf 13893181639) (lf 13893181639)) (node (lf 62129454227529) (lf 97868347342898) (lf 62129454227529) (lf 62129454227529)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 1597484) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 819754091852234796) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 103363220307976) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506789224625) (lf 1044931881714122790) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887652997285959254020) (lf 6641584554839210524696) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 846776247694688404) (lf 116560447045686) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564368585) (lf 8781496932788888633356) (lf 14564368585) (lf 14564368585)) (node (lf 1139548160517701820) (lf 15570698344) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10671546503) (lf 900812289282998300) (lf 10671546503) (lf 10671546503)) (node (lf 8523341855) (lf 9298239993616737894484) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 855780696156258324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391789)) (node (node (lf 123158188531864) (lf 1008893184392396830) (lf 123158188531864) (lf 123158188531864)) (node (lf 99135754527527676485861384) (lf 14161412152) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992018976014504) (lf 114359947362360) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342701))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (node (lf 4228177935) (lf 16107044908) (lf 4228177935) (lf 4228177935)) (node (lf 942163) (lf 666609718449569804) (lf 942163) (lf 942163)) (node (lf 7852564565) (lf 11812552746) (lf 7852564565) (lf 7852564565))) (node (node (lf 5435940873) (lf 7600869289869380583448) (lf 5435940873) (lf 5435940873)) (node (lf 1107989974220161174) (lf 123158187999296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 846773496498847758) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 1062953972912341048) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119307817394325) (lf 1008905279020367900) (lf 119307817394325) (lf 119307817394325)) (node (lf 175926223011896) (lf 14161117196) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852597349) (lf 1044916485195890708) (lf 7852597349) (lf 7852597349)) (lf 3522881)) (node (node (lf 1026919682362613922) (lf 9297978755151535980574) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1695947) (lf 1062972120223285308) (lf 1695947) (lf 1695947)) (node (lf 13429788193594314408036) (lf 13959954512) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473785))) (node (node (node (lf 4899282953) (lf 16912449603) (lf 4899282953) (lf 4899282953)) (node (lf 100617462112403) (lf 9371765743541136310324) (lf 100617462112403) (lf 100617462112403)) (node (lf 974937) (lf 792723703766220812) (lf 974937) (lf 974937)) (node (lf 7986815033) (lf 107763548586026) (lf 7986815033) (lf 7986815033))) (node (node (lf 46731190542357) (lf 7379562404179991855128) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 131955623329876) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321693) (lf 114358739402766) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 8560172059089269456956) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025429) (lf 16107044892) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 116009618112550) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 91270202982438) (lf 7449944167) (lf 7449944167)) (lf 3457359)) (node (node (lf 22542605918217) (lf 7822320294045380313118) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611341) (lf 15973736558) (lf 15906611341) (lf 15906611341)) (node (lf 8523735147) (lf 96768029556772) (lf 8523735147) (lf 8523735147)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 89620801224734) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957412) (lf 105564391079976) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8781650092566125297862) (lf 6936741458422261956616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792662171752) (lf 846766897684250660) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476770955) (lf 1080947480969052184) (lf 11476770955) (lf 11476770955)) (node (lf 64325524332597) (lf 8265069185507607035956) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777753) (lf 936845488912203788) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 936852088397889596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910035) (lf 10603446300) (lf 1677910035) (lf 1677910035)) (node (lf 16912982196) (lf 8855446067257749012544) (lf 16912982196) (lf 16912982196)) (node (lf 12986944728738600517712) (lf 6936714443421567451156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 127557308317776) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627843104918) (lf 1135030259721961500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893165191) (lf 950362886608748582) (lf 13893165191) (lf 13893165191)) (node (lf 108807456308923179341512744) (lf 114361021759568) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 12080930868) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 1144013269854748716) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448521) (lf 107761266884616) (lf 14027448521) (lf 14027448521)) (node (lf 1085498367650955440) (lf 1062940778772758566) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5301854223) (lf 810731499300421656) (lf 5301854223) (lf 5301854223)) (node (lf 103366241058964) (lf 139650191573046) (lf 103366241058964) (lf 103366241058964)) (node (lf 14564270233) (lf 107761535320076) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544902529118) (lf 15973351534) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31337759301653) (lf 98959536521244) (lf 31337759301653) (lf 31337759301653)) (node (lf 140200551833759) (lf 1004392885984198664) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 6936777493816350752788) (lf 1876163) (lf 1876163)) (lf 3309875)) (node (node (lf 1351843) (lf 98966650126366) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 129756533489772) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 855787294031331388) (lf 16040960235) (lf 16040960235)) (lf 3457393))) (node (node (node (lf 9597689991) (lf 13826023502) (lf 9597689991) (lf 9597689991)) (node (lf 1360147564766478350) (lf 1008916274136809516) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1728659) (lf 765699906978791436) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 855777391849963562) (lf 2023543) (lf 2023543))) (node (node (lf 149538950201356) (lf 100065759117336) (lf 149538950201356) (lf 149538950201356)) (node (lf 31339772813337) (lf 113263120072776) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 1062946278613024782) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 127551134302264) (lf 3260675) (lf 3260675))) (node (node (lf 972865490711134356) (lf 12214255644) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115557105825) (lf 1004393985898496014) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693637) (lf 130851816718356) (lf 7315693637) (lf 7315693637)) (lf 3227973)) (node (node (lf 1368103) (lf 116558836432926) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 14966816828) (lf 13893197963) (lf 13893197963)) (node (lf 16175177963) (lf 15839002732) (lf 16175177963) (lf 16175177963)) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 1135014321366990912) (lf 110511187370119) (lf 110511187370119)) (node (lf 8929043885775664726162) (lf 116560312827956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 581655) (lf 8707601870102859120652) (lf 581655) (lf 581655)) (node (lf 1693418338862694456) (lf 1062942978333311018) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 46732801187861) (lf 9371810764144247308312) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 130851414065166) (lf 15101305045) (lf 15101305045)) (node (lf 3440913) (lf 8707800054874742849596) (lf 3440913) (lf 3440913))) (node (node (lf 10478164998020038606868) (lf 927847081589604380) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14295834821) (lf 116011094507580) (lf 14295834821) (lf 14295834821)) (node (lf 16040927463) (lf 1062940782262845478) (lf 16040927463) (lf 16040927463)) (lf 3391829)) (node (node (lf 57727112241161) (lf 7822347315643144585246) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298791052) (lf 792710509358055432) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 132507192090831) (lf 1044931881579905060) (lf 132507192090831) (lf 132507192090831)) (lf 878288798956634136)))) (node (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 846773496096194568) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 104464611000356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624270987) (lf 6641539518842936737816) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 8855392017465150701620) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385241) (lf 11812306956) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050138345532) (lf 103365905121340) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2080563219) (lf 954849988058529820) (lf 2080563219) (lf 2080563219)) (node (lf 35738356211743) (lf 9298086864632337252424) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709890896033) (lf 6567806583544469602324) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473695) (lf 15838642284) (lf 3473695) (lf 3473695))) (node (node (lf 106113677910169) (lf 92369580261406) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259986953) (lf 122606955462698) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 11812470900) (lf 132506789388489) (lf 132506789388489)) (lf 3309923))) (node (node (node (lf 10000343173) (lf 1080971125033140276) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723149) (lf 1008906378532012076) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178595529) (lf 130851011411976) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577880243) (lf 104464745218086) (lf 16577880243) (lf 16577880243))) (node (node (lf 113810124955783) (lf 954846689523761176) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638441930791) (lf 9298059833138968330294) (lf 34638441930791) (lf 34638441930791)) (node (lf 680011) (lf 792714907807285262) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 846774594265645106) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10330573011789929414664) (lf 113254932512796) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019871287656606) (lf 1044957718224109576) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892547) (lf 846758097833099284) (lf 1892547) (lf 1892547)) (lf 3178813)) (node (node (lf 1351717) (lf 8264952079822667284510) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 116011093688376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 1062952876890751036) (lf 16846282987) (lf 16846282987)) (lf 3391859))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (node (lf 16107577512) (lf 1144027563506122796) (lf 16107577512) (lf 16107577512)) (node (lf 102762089264516544363790356) (lf 846764700271607820) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974903) (lf 7010609518202224869418) (lf 974903) (lf 974903))) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 138551887888456) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728667) (lf 78073110659086) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 950328) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1008906378532012060) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 1044957718626762766) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778560549) (lf 96768030408740) (lf 6778560549) (lf 6778560549)) (lf 3293511)) (node (node (lf 127005875314855) (lf 139648580960286) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906463885) (lf 1062965523690389572) (lf 15906463885) (lf 15906463885)) (node (lf 16980517101) (lf 7010510435711887654948) (lf 16980517101) (lf 16980517101)) (lf 3441021))) (node (node (node (lf 110512261243017) (lf 1135030264486920288) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538930286643) (lf 139650057355316) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777863) (lf 792727002301153292) (lf 1777863) (lf 1777863)) (node (lf 8523849851) (lf 855781797546934322) (lf 8523849851) (lf 8523849851))) (node (node (lf 117108257235091) (lf 8855364980474223640600) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738221912093) (lf 139654889193596) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980353237) (lf 96767761874964) (lf 16980353237) (lf 16980353237)) (node (lf 3277077) (lf 130854501072956) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 1144019866924613660) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 1728672) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 801734202898137130) (lf 16040911047) (lf 16040911047)) (lf 3539285)) (node (node (lf 57728185999369) (lf 9298239963929923944478) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806791) (lf 78074452492296) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773485263) (lf 6936777502612443775012) (lf 140203773485263) (lf 140203773485263)) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 98959536521251) (lf 1335443) (lf 1335443)) (node (lf 128654337392778) (lf 7379562412976084877352) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436465225) (lf 7231970428395444469768) (lf 5436465225) (lf 5436465225)) (node (lf 132507192074417) (lf 11006804004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1155085) (lf 7600770210677578252312) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 9372080995515052818484) (lf 103915996995749) (lf 103915996995749)) (node (lf 729161) (lf 7231970430594467725324) (lf 729161) (lf 729161)) (node (lf 139104127525053) (lf 12752126014) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893319) (lf 1144001175226662940) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956063) (lf 8855392031758801862734) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764448) (lf 93468420816916) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309861)) (node (node (lf 105563922088088) (lf 819741997224263710) (lf 105563922088088) (lf 105563922088088)) (node (lf 57729796874249) (lf 1062972119015325738) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 1044932980823097394) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309929))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (node (lf 7449436199) (lf 13422362668) (lf 7449436199) (lf 7449436199)) (node (lf 16175079633) (lf 720657313635139596) (lf 16175079633) (lf 16175079633)) (node (lf 7852679253) (lf 882802295396925482) (lf 7852679253) (lf 7852679253))) (node (node (lf 113260302033034) (lf 6715425574329711493144) (lf 113260302033034) (lf 113260302033034)) (node (lf 93696104703966975552176150) (lf 9298239977124063477814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 614427) (lf 7010501416418004992014) (lf 614427) (lf 614427)) (node (lf 1148555360443678942) (lf 855787287454646328) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10330573028832560971784) (lf 12080021532) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047702584) (lf 1004393985764278284) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 8707709960891962720276) (lf 1925283) (lf 1925283)) (lf 3408193)) (node (node (lf 88255274414891845003001860) (lf 100066161770526) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262142083443753096) (lf 1728568) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 12751994942) (lf 15772246187) (lf 15772246187)) (lf 3375481))) (node (node (node (lf 1122313) (lf 16107462768) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1144052852273938476) (lf 1466419) (lf 1466419)) (node (lf 990910679573217428) (lf 1071944681640542220) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17114783975) (lf 8707709972986590625834) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 131955220676686) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 103363622961166) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 8781505966376422457404) (lf 3178761) (lf 3178761))) (node (node (lf 2080595979) (lf 13422362652) (lf 2080595979) (lf 2080595979)) (node (lf 581699) (lf 1062965520469164052) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1062939682751217700) (lf 15906676933) (lf 15906676933)) (lf 3490121)) (node (node (lf 8486322021408760414342) (lf 8855301933377975222302) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832771213) (lf 15571083368) (lf 14832771213) (lf 14832771213)) (node (lf 69826572574827) (lf 8560054952304818077732) (lf 69826572574827) (lf 69826572574827)) (lf 3359103))) (node (node (node (lf 900812294652502150) (lf 711652306021744664) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33538661834789) (lf 8265006135112823734324) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023635) (lf 8560054939110678544396) (lf 2023635) (lf 2023635)) (node (lf 8523833451) (lf 104465416306744) (lf 8523833451) (lf 8523833451))) (node (node (lf 117110136283269) (lf 9298113859841822457880) (lf 117110136283269) (lf 117110136283269)) (node (lf 68723570810925) (lf 7822347334334842257472) (lf 68723570810925) (lf 68723570810925)) (node (lf 1040479) (lf 1044923084413141012) (lf 1040479) (lf 1040479)) (node (lf 3473689) (lf 107764890763326) (lf 3473689) (lf 3473689))) (node (node (lf 10551960982613777367054) (lf 1135017065582231580) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670170696942895236) (lf 116010289233956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 1044928582776586282) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067)) (node (node (lf 97318121824393) (lf 98967321215016) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929465358) (lf 96767761776648) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796814) (lf 855774093315080228) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1597468))))) (node (node (node (node (node (lf 1138821) (lf 138551552344092) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 9297969753449839362088) (lf 128104447385737) (lf 128104447385737)) (node (lf 113813078204559) (lf 10738532360) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 7674692301558441803812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 80396297311661228071944203) (lf 864774695634042904) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 64324987412501) (lf 8855337974269622157364) (lf 64324987412501) (lf 64324987412501)) (node (lf 1630359) (lf 846773496364630028) (lf 1630359) (lf 1630359)) (node (lf 17114816747) (lf 1441848) (lf 17114816747) (lf 17114816747))) (node (node (lf 954862087049461892) (lf 86864371630108) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12886450356) (lf 8855392024062220468288) (lf 12886450356) (lf 12886450356)) (node (lf 1826975) (lf 792723704303091732) (lf 1826975) (lf 1826975)) (node (lf 3440925) (lf 130854635290686) (lf 3440925) (lf 3440925))) (node (node (lf 105014166282383) (lf 1144027563506122780) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503794375) (lf 14161313828) (lf 15503794375) (lf 15503794375)) (node (lf 7584161865) (lf 11812470840) (lf 7584161865) (lf 7584161865)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 123156241842220) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 12080021548) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223433) (lf 7231979435594699227144) (lf 6510223433) (lf 6510223433)) (node (lf 1085498367919587536) (lf 1062946280223637542) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9463480452) (lf 92369177608216) (lf 9463480452) (lf 9463480452)) (node (lf 103366241173668) (lf 123157516910646) (lf 103366241173668) (lf 103366241173668)) (node (lf 14564368537) (lf 103363488743436) (lf 14564368537) (lf 14564368537)) (node (lf 1139548160517701820) (lf 1071986465498316908) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12282224791) (lf 1008898681950502940) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 9372026969911710318676) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 1062946279015677972) (lf 1892581) (lf 1892581)) (lf 3457327)) (node (node (lf 303139) (lf 1080950779504066590) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 116011094638652) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 127554087092280) (lf 7449976939) (lf 7449976939)) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 13087801408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449600039) (lf 16912449580) (lf 7449600039) (lf 7449600039)) (node (lf 1745107) (lf 81373255860236) (lf 1745107) (lf 1745107)) (node (lf 7852433461) (lf 801734195918815274) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435924489) (lf 8855247886883911794712) (lf 5435924489) (lf 5435924489)) (node (lf 1107986125593821334) (lf 131954281152576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 855780695753605134) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 12751192120) (lf 3162371) (lf 3162371))) (node (node (lf 119307280490633) (lf 1080962874132037660) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691421873) (lf 116009215311886) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258181) (lf 127553281785876) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 1026913085091496068) (lf 105563719991326) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1925323) (lf 1071979319478042684) (lf 1925323) (lf 1925323)) (node (lf 13429734148749317144620) (lf 1071984265401319528) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 16913031292) (lf 40134926082057) (lf 40134926082057)) (node (lf 133602945179827) (lf 105565196386356) (lf 133602945179827) (lf 133602945179827)) (node (lf 729111) (lf 6936714439023520940044) (lf 729111) (lf 729111)) (node (lf 7852597305) (lf 114360618450986) (lf 7852597305) (lf 7852597305))) (node (node (lf 46730922074117) (lf 7600923333064909127704) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362543145) (lf 138552693194836) (lf 4362543145) (lf 4362543145)) (node (lf 8389369941) (lf 8707908115977032499214) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 8707746011679214305340) (lf 3293453) (lf 3293453))) (node (node (lf 33537050976269) (lf 16912449564) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940559313576148996) (lf 122606956314666) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 846768000148668454) (lf 7047274567) (lf 7047274567)) (lf 3490127)) (node (node (lf 57727112241189) (lf 8855337962174994251806) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298791108) (lf 1728628) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 8523735143) (lf 846773497975242788) (lf 8523735143) (lf 8523735143)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 107212987269150) (lf 1138823) (lf 1138823)) (node (lf 1044928033423917192) (lf 109962437656616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8191291231262545068174) (lf 8560054936911655288840) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657386792662171728) (lf 103365099356196) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13624254603) (lf 1134990677302804504) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 8855364995867386429492) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 1062946278478807052) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675347548) (lf 1044938479454978108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2080579607) (lf 864777994168942620) (lf 2080579607) (lf 2080579607)) (node (lf 138551351550132) (lf 9371954901322555981888) (lf 138551351550132) (lf 138551351550132)) (node (lf 1585320401457348696) (lf 738671710534139924) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359007) (lf 13959594064) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140627843104910) (lf 1135039055815114780) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486430125394151096454) (lf 1044957720237375526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 127555161292904) (lf 132506789404873) (lf 132506789404873)) (lf 3162467))) (node (node (node (lf 4630683653) (lf 12080144436) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 12214255660) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206735) (lf 114358336749576) (lf 15101206735) (lf 15101206735)) (node (lf 1085497268139327664) (lf 11140530214) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 647183) (lf 819738698689380376) (lf 647183) (lf 647183)) (node (lf 1499191) (lf 7600923349557583544374) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 127552744914956) (lf 761931) (lf 761931)) (node (lf 14093884496544902398014) (lf 1441908) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31337759301641) (lf 100059182366748) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565935550622) (lf 1004396184519131144) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876131) (lf 8707664924895688933396) (lf 1876131) (lf 1876131)) (lf 3326259)) (node (node (lf 1368227) (lf 7084360459103108497438) (lf 1368227) (lf 1368227)) (node (lf 128107668971721) (lf 14161412212) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 882808891795603516) (lf 16846266603) (lf 16846266603)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 14227767331) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607913) (lf 1080973869248479276) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 96767761809420) (lf 1744981) (lf 1744981)) (node (lf 974963) (lf 1062942977796014122) (lf 974963) (lf 974963))) (node (node (lf 149538950201352) (lf 7084369463003828371480) (lf 149538950201352) (lf 149538950201352)) (node (lf 3825655861) (lf 116561655005256) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 96766553653262) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 15570108472) (lf 3285391) (lf 3285391))) (node (node (lf 972861642219094152) (lf 864791188308672540) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 869299194305052832) (lf 1004396184921784334) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315693605) (lf 9933062164) (lf 7315693605) (lf 7315693605)) (lf 3260741)) (node (node (lf 3691323431) (lf 123155906297886) (lf 3691323431) (lf 3691323431)) (node (lf 14027415749) (lf 950373883335802942) (lf 14027415749) (lf 14027415749)) (node (lf 16980484331) (lf 15973220462) (lf 16980484331) (lf 16980484331)) (lf 3375485))) (node (node (node (lf 110512261111943) (lf 1135020366734786638) (lf 110512261111943) (lf 110512261111943)) (node (lf 1089970077883973778) (lf 123157382692916) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974871) (lf 90169349013516) (lf 974871) (lf 974871)) (node (lf 1693418338057388088) (lf 129753781469226) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 83417800140907063963435012) (lf 7600959361861928157208) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738221977645) (lf 139653010145376) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843421) (lf 9530408974) (lf 1843421) (lf 1843421)) (node (lf 3457297) (lf 114361826410556) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020038606860) (lf 954868679756480540) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15369576645) (lf 116011228725310) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 91270203473958) (lf 16577798375) (lf 16577798375)) (lf 3424597)) (node (node (lf 31338833158153) (lf 9298086841542593069086) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970471896088716) (lf 6936606350433440595976) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140203907735783) (lf 1062946280089419812) (lf 140203907735783) (lf 140203907735783)) (lf 10200834072)))) (node (node (node (node (lf 1204363) (lf 864780749256523806) (lf 1204363) (lf 1204363)) (node (lf 7181000715) (lf 131952670539816) (lf 7181000715) (lf 7181000715)) (node (lf 1712209) (lf 1044931879700856840) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 114360215797796) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11476885643) (lf 86871619387416) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299813) (lf 9371900851529957670964) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288969) (lf 97865930522636) (lf 6510288969) (lf 6510288969)) (node (lf 114852565098911132447113276) (lf 12617908284) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2080563207) (lf 1008893184392282140) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956087) (lf 9298239987019668127816) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709622460577) (lf 765693304271880212) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490079) (lf 15972860014) (lf 3490079) (lf 3490079))) (node (node (lf 123705863954585) (lf 7822176178857304195102) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874309) (lf 1004406082405629994) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 1441952) (lf 132506789388457) (lf 132506789388457)) (lf 3342691))) (node (node (node (lf 11074084997) (lf 1144021519816441908) (lf 11074084997) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 1135007169977434156) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 132506252353743) (lf 9127755784) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315699) (lf 96768432209962) (lf 16846315699) (lf 16846315699))) (node (node (lf 86871016292486) (lf 1008889885857513496) (lf 86871016292486) (lf 86871016292486)) (node (lf 34638307680295) (lf 9298086854736732602422) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007699) (lf 96767761825806) (lf 1007699) (lf 1007699)) (node (lf 140204578889967) (lf 103366038880306) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10330573028832560988180) (lf 116553870049308) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 139650796011678) (lf 1062965519663857672) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892515) (lf 1062930883168108564) (lf 1892515) (lf 1892515)) (lf 3277117)) (node (node (lf 29140078370853) (lf 8855247890182446678046) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560226109437932765320) (lf 127557509644344) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 103364831379516) (lf 16040943819) (lf 16040943819)) (lf 3424627))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (node (lf 16107700401) (lf 1008922871206674476) (lf 16107700401) (lf 16107700401)) (node (lf 102762974726248130400632852) (lf 882793497290637324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 7231970447087142141994) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 109961363914776) (lf 10403094675) (lf 10403094675)) (node (lf 3825655849) (lf 139651399532616) (lf 3825655849) (lf 3825655849)) (node (lf 2056395) (lf 7010609502809062080526) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 7674701321951836094524) (lf 3482023) (lf 3482023))) (node (node (lf 2080612379) (lf 1135007169977434140) (lf 2080612379) (lf 2080612379)) (node (lf 106115489988768) (lf 1071979316391034894) (lf 106115489988768) (lf 106115489988768)) (node (lf 15906709733) (lf 801730904363253796) (lf 15906709733) (lf 15906709733)) (lf 3408201)) (node (node (lf 819747502366670982) (lf 7600923336363444011038) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14832771269) (lf 14161576004) (lf 14832771269) (lf 14832771269)) (node (lf 16980484325) (lf 792727003911766052) (lf 16980484325) (lf 16980484325)) (lf 3473789))) (node (node (node (lf 756688309476966532) (lf 1135039055815114787) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 31339638579237) (lf 7379562419573154644020) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023641) (lf 6936741460621285212172) (lf 2023641) (lf 2023641)) (node (lf 8389615731) (lf 97868346982450) (lf 8389615731) (lf 8389615731))) (node (node (lf 99516071190661) (lf 9298086838244058185752) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723839311917) (lf 8265042170506912530496) (lf 68723839311917) (lf 68723839311917)) (node (lf 2072797) (lf 801728704534691860) (lf 2072797) (lf 2072797)) (node (lf 3375385) (lf 12617416764) (lf 3375385) (lf 3375385))) (node (node (lf 10551960965571011592206) (lf 927851479636181020) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15369674949) (lf 1826976) (lf 15369674949) (lf 15369674949)) (node (lf 16040911015) (lf 93469226237994) (lf 16040911015) (lf 16040911015)) (lf 3359063)) (node (node (lf 97318121824421) (lf 9372026940224896368670) (lf 97318121824421) (lf 97318121824421)) (node (lf 61028197523471) (lf 666607515399782408) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452495) (lf 801730901410463780) (lf 140203773452495) (lf 140203773452495)) (lf 107214597963804)))) (node (node (node (node (lf 1597587) (lf 360483) (lf 1597587) (lf 1597587)) (node (lf 128654337392778) (lf 9298059825442386935848) (lf 128654337392778) (lf 128654337392778)) (node (lf 62128917192783) (lf 7674692286165279014920) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 93469628776486) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1946263563) (lf 8855148807692109463576) (lf 1946263563) (lf 1946263563)) (node (lf 103915996995733) (lf 105565330604086) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973286937) (lf 7674692288364302270476) (lf 5973286937) (lf 5973286937)) (node (lf 139105000063196) (lf 1062957276011003972) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12282175639) (lf 810740295393411100) (lf 12282175639) (lf 12282175639)) (node (lf 4228309023) (lf 9371900865823608832078) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714698912) (lf 801737500627714068) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326245)) (node (node (lf 123156108132504) (lf 10603560990) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135754527527676485877828) (lf 1071979318270083114) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461608) (lf 11946688562) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178861))) (node (node (node (lf 13221601413) (lf 864791194952532022) (lf 13221601413) (lf 13221601413)) (node (lf 4228210703) (lf 13825065004) (lf 4228210703) (lf 4228210703)) (node (lf 132506252353737) (lf 792714907673067532) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566565) (lf 1044931881982558250) (lf 8389566565) (lf 8389566565))) (node (node (lf 113260302033030) (lf 98966247473176) (lf 113260302033030) (lf 113260302033030)) (node (lf 93696104730989123407757334) (lf 109964048269376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007643) (lf 91268994875406) (lf 1007643) (lf 1007643)) (node (lf 1148555360443547838) (lf 1062952873400696888) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88520954929301) (lf 864790088797028380) (lf 88520954929301) (lf 88520954929301)) (node (lf 1441187619047702584) (lf 116010289037324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 846758101591228436) (lf 1990851) (lf 1990851)) (lf 3440961)) (node (node (lf 99517145063557) (lf 7084369466302363254814) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663051) (lf 1826872) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 13154648132) (lf 1941613) (lf 1941613)) (lf 3408249))) (node (node (node (lf 1677795335) (lf 16107724912) (lf 1677795335) (lf 1677795335)) (node (lf 11289650596080848748562) (lf 100067638165556) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 972894631594852500) (lf 87970326413324) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783927) (lf 103365502009386) (lf 17114783927) (lf 17114783927))) (node (node (lf 15944596496403) (lf 131951596797976) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638497305) (lf 138552290541646) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 104463134605326) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 855787291078541372) (lf 3293449) (lf 3293449))) (node (node (lf 10671579283) (lf 13825064988) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 14161182740) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 90170691846180) (lf 15906676901) (lf 15906676901)) (lf 3539273)) (node (node (lf 1035927981061849222) (lf 9298023791147809767454) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906513037) (lf 1071986468652433516) (lf 15906513037) (lf 15906513037)) (node (lf 69826572574799) (lf 8707628904894762926116) (lf 69826572574799) (lf 69826572574799)) (lf 3383707))) (node (node (node (lf 900812294652502148) (lf 756688302966538264) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538661834773) (lf 8855301945472603127860) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728663) (lf 8707628891700623392780) (lf 1728663) (lf 1728663)) (node (lf 17114833147) (lf 107763951239224) (lf 17114833147) (lf 17114833147))) (node (node (lf 810731505810817156) (lf 9298167903037351002136) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810909) (lf 8265069192104676802624) (lf 68723570810909) (lf 68723570810909)) (node (lf 778271) (lf 1062937482922655764) (lf 778271) (lf 778271)) (node (lf 3490073) (lf 8560226103384309628990) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572064459407374) (lf 1144024264971190300) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 122606552809508) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1062942981286101034) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 128104984289447) (lf 7084360464600666636328) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929432590) (lf 87970057486344) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788374734) (lf 90167738564644) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 107215269134364))))))
set_option maxRecDepth 524288 in
private def p32568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425e280843f095214623a2c7470e8942563f287658f5e1d92849c67f0d7d4246031813aa11f13d4351508d86260cfa844c15709fe4222845c0e5026d415627f832320a94226272850f0f021f7c3879087863e3c8a842c30506ad420e24c84e50a1d420635790170a1d41fe07d845ca0fb127483dc5870cdd142e24b84250a1541e634086a2a0ef11ac1d1507589de10f428c507381c60bfc0b6507180c604d2837c55b038941b6283832720da01340c8506d8a0e0c9c8118fcb02be008282ac67520aa3c8a835c497084e1432834c4e52015419e2f086109f57111c7d55065a016043c3c681790e331d1c38c50639b4236dc1488d5aa0c3136c351505f852e37e282ec7c30e65416e272849b201604dc82cc78520af1f0c37d505582a640327edcfdb02f1414e39d87430fbe1e2c387878902f212cc2874fd79fae1f72828c5f30819413e282832b031a136c35f5025a04a1c3a826c4050bf9412e34386850a81406622586850c711c5e38b90190681412622384f308b9411e223845ca08b0db422c50439b2635cc11e8d62a0831d0c7f2817aa07f155c2ec503d888e116281dc78b0f1140e606c8268a06f05b481ac7050df13f3e0ab810f1f9e05e203fcf37026d01f603e800500fd40ce27886a2a0630b441a147b98ada155c3dc502f89fe02ac0be502d8bb61842815ceb71c1e09dc761502981ca3fbe2218feea04f17ac2f785409fe313f47f850258fbe1e02811c507064e4086093818c9fe3143c3c087df0e1e1f747f8501f8f161c2c0b64ff5892a110c7fa501d867e406e3c490198f161d0a7fbcff70ed9405e3c090158fbe1f72809c0c102d5404627b85d50d49403e27e8657062e1aba806c4fd0cae0c8c357500b8936143a804c6af0fba1f7c39d833ea00f0e141dd50059e861a4a801c7d30fa140063ea876f08ad3ffe3c18f249ffb1db43e987568edf1f0c3b74ffb8886123c22b8f4f1e493fe627e86751fa21abc3e88ff78fa61f827fac457026e3fce3b687d30df13fc60bc846f0d5d3fbe22b876f0f861c1c0b64fed8ada1af27f5c6930a1e3d0e7a187d09fd3047c0a64fe7815a033a7f2c78b0e2d3f8e7a2816c8e0b1f4c3824fe189e214727efc66d1fbb1e243c587c69e570c547958fdb867e3f663878fd78fbe1cea7eac11f1fa7197c1624fd18cea1a4a7e7c16d1f9b1c3c3ef87029ee714047b94fcb82c206320ddc03103753f26279836d08b53f1e17484a102753f1604682209f8715ec2bc848a9f8316e42fd4fbf8cbe1afa7dec53d0a62013c0ed4fbb8f8e1bfe3c586fe9f73155c2cf421f8b66023410f4f9b8ae63e6a7dbc5770bf53ed604b84dc9ef315dc2dc8f7903bd3ece2d9821a9f6315cc0ff8f828daf11d423b86d68e6f1e9c39b4faf8cfe1a8a7d6c56d0bf53eae276845c9f53024c10e436b86b60daa3a8c77f0ea13e9e1ea83e509b93e9606c8fa3807603fa1c4c38900413e8604280a486d30d6c22883689f3f129424547b98c2a168236ac6d50f713e762d685d89f37014c0ef4f9989ee1a8a7cbc5390bf51b1e36380029f2b157c2ec4f938b7613723ddc7bb0f413e4634e869b1e393e3e1ad855108a20daa7c6c1ad00820a8c0e54729894a11721e9c3e107a61372380c7cb0e511b6e36d87009f17135c1f64f898a4a1e7c3e5878e8d431a8426486a89f0f016424546cf8ada167a364c0d30c6206ac3a4874f0d921b3c39486f504c20b640784f85835a00f40e14f8380a6076a7bac1ad1ee91e9636a87a48e431f2c39041c9835a01142b081c88f2f1e7c2e345b18a4a1b543cb440b86c201542058575071d16be2d785b109b93e0609482c89ef707dc0d68f81038e149c2948f7a9f03001400381db0a6208727bfc5b30439097e069825e8e571b3c3954f7d86be01142b0837c9ef7076c7bcc00f04390fc623c82c887d70fc426383ea8dcf1dfc3734f778f761d323c8c1ad008a15840e3471b8f4216f63dd871a813316f404c821e8d971b2c3c885249eeb09a413580090a56072a7b9c4ed0946146a7b8c6e91edf1f7c3874f6d8ada167205fc55d0d3d02f605e800f017d3dae7b58f129443288c3208a209ed73c543038f169ed30844105855b0b393d9e60d8667186d3d962bb85ad0c053d8e1a186d98f821f0c39f46d78a02145c35e84d7081904e63e287c70dae1b643ad86ff074611b409c45a58f5e1d6a2d1c5a50a4e168a7b0c501088e128c2454f5f8a0210bc1e2840e8827140c2094f5d811a029a7adc5b90bf93d662dd821c9eaf16dc2fc4f319e62064c1dec16100410ede1de8475076d3d4e0558f528b6f16dc2da84dc9eab12b40a74f53815e22727a8c4ad02a13d3e3c18f4d8fa61db27a5c16b1e931dbc3e187069e8f13940b5850d1e8b1c147a1c7d30f051d9e36c876688d311bc23486ae9e83140c1c283c5085a103a209c38508253cfe1c285010866103a79ec501087213bc28c4f3b878a0f9a605c63704dd18066058c1303d6305a110c5b9044117fe30085310bfd3ce609d8f378e1e1f7c37b4f358d5e054e38b878b0fcd05260a9847902913cce04b821e9e6304840af81929e5f173c2eb85409e5b258c17a8a429e5713fc0ab8f269e53128416c866c9e4f0c547914f2589f2123c270850e9e4704640bc4f2189f210ac24d85129e3f126c2854f1d8116023c26e4f1b81b209b278cc1a70375) (ReplayFast.packedGroup 6 0x1b1a319c7b70c651de63da86328a4b1e4c29247558f1e1492371c7950a4913063be84c088e31dec23846d38ef211c21c1c7550705021e371808680071b4c00146cd8d9a000a8cfc56903a306a40e8450b89f2142a8cec11902f313fc0bc519b8936143627c850ca333464c29c8219232f005c1375195894a13cc82246b389fa1aca794c6551e513c9e27f8f2686e713d41b94fed8a0a3fb27e5c5071f9540e60d990389fc314147f04f8f805e3e3a7cdc1af1f353ea60d88fa89f0706bc7c14fc583623f127acc1b11eb1302e0d98c0a839706b40e5437d86be0df231cc44b0c713cce0d88f3281b7113406d41c5835a07120e3c1ad038d070e0d681c283bb06bc0ee41df835e077a10cc1b10431147e280851e8a3b140428e451b8a02146a28cc5010a31076e0d781da83b306bc0ec41d7835e075a230c44708c1116e223845a88bf111c22f440f8a06103a290c5010a410e3e1b0838ea32706c410d421d83620872208c50308211036281840c882b140c20a46c58a0a1b1235ec5050d791b0628286c084df06cc1374271836609c2136c1b304d909a60d9826884d706cc1354f1b83663c6a0c8c5070321062e283818a831b141c0c6418f8a0e063a35fc5050d7d1b0e28286c2a2f312a48bc5191865242da80cc6592031087e0d8821e9f6306bc7d840998362026279ec4a91e79463e04e80d08327141c0c94387870e122a8c6c177097a0fea78fc49b09f204ec82c8f1ea3170f141f6509da13a19b28c4c03300ed461e27186faa30b0cb42614373888e0dca7f6c65d1fd9460e33f8fbe8b97172c84d46a98ba21aa28c0c503070a122a8bfc321210145f6149829b1bf545ee09382c4877f0efc04e83ec975f11445d747898c921e228bcc50109de10e428d47bb8b8e1d363dd874ca2eb19248ba505582ae41523c4c44309d60bfc3c451778ee61f6283ac50120e9402e2ad85a0a003047c0a747898d2603b480046fb89f2402c3c487850f161f0c3e386fb229541a627c90688eb71ebc235875b074542be25084eb215d452e25082eb00ce162c8a5470f8fbe1c3c843517589d60bfc88f450f89f2143a8b9c157210d45c616b86550cd945be81b8132a2db0c9479a516b82763eec3375169878a459e277842f07cd4596328867509d60bfc32187d10d25458e3df8668a2c303ec85a515f89fe043c0bc515d884a1842837c1ad20dd456e7eb8342a2b3037482351578d061a042a050db8b7e436a8aac4cb09b61a9a3acc7c30eb1454e82c8132a29317448a447478cfe43a2386c7470e1945460308132a29f059c064514d85da1a8a8a5d12b027545262e58540a28f0c4c1a1514589e2425a8a1c66f0f7a1f763ef84fd0fba1aba8a0c5011fc144fe7ee866ea27b17543504ff19fe2119c2328f34a2770b5c89cc6550cdd44de21d8626a26b073c6b1507f894e41fa7dfc507065a3efa22ac44308a944ce87d8344a263038c27486471fe944be27480e51fe944b603280d0a15b13fc856512b88de19ba894c7050e791cce38987c30e664372893c2ed02d944961c083a2a2471d8437451218c261f043e187aa9fdf13a47f7511f81da3fba88ec0ed02d9446e17690108da3000c3bf86d0a23313940ab906589fe4192110c1b10441445e087813688bb111c27a845ca22b018409d511381ba05b2791c4ff06463c8a843c4ff210d41461c29050a2231c14375510f8b4a1bf2886c66f0bbe43ac3e247738f161dca378c7470de1442e82b86eca213015405d47618fbe1d82883c033014d440e27e865122053dfe8808610827b06c47bf4133827a119c099510589e2429e2808197214d440e2f086110d66440680a87a8a1ff1cc439d50fd897e12c40b650fb826e43e682b873ea1ef119c23282bea1eb110c24980ed0c8e13a422b5045888e41127e4c4471f9143ce2c5849d00ca0e0420e83a2a1e31e34877c745068943b618b833ea18713e4841901b218543ae30887ad8f5e1eb2874c4f70baa1a7a873c4f70d3d1c9e2c4866e88b313e4393437386e61162394c44709ea1ca2872c31b0685422e24a908aa1c70924668507f888e13d483f46019c4a07d430050e185ce0d0a86fc05d077543760e782be882710d42094727a132420a126c24d0fca1ebc39350db89ee1a9a86cc0e502d93f6e27f8fdaa1af111c83f50d58ca219d418d90088fa319b4161c2c30fa1410627f80ab20820d02869c4eb01c641cc81a81369e6b13f479a50bf894242fa868d0a30cd9402627e9008a19f19d486650af8886039485750cd85fe190c7f550cb8b0e0e8a864c4f50d4d431e1e284dca18b126479286471fbd430e16e82f1067d420627c84e30cea4202860c4e70ed942fe09b8fbb0cd942f607684e90c8e3fba161c7d30f7d0b061608489058542ee385878b0fb11db633a86510886124c320876ca17341dc3344f359e6a05e285bc65f212542d608f90b3894e0532849c505212542c622190af8c82115a856c1791fb33f641a150ab8a02429a854c4050179429e255851ca14b3f5c1a05021894e4122261c4cb098640823b6c4570eda1dcc3e9878b0f7e1f843ec86690d5a181c34750a39e9a1efa850c151029a00d48364ff98ca23fe27f5c4f90932138c7f547318fbe1cc284fc7bf0cd9427680a87bc8eef1f7c3bb8470a137196432e8540a133406c1a1500d897e403222ec4a708b9)) (q (ReplayFast.packedGroup 6 0x16cc7ca52e385b2427a970c32514914b7e0ab90871ede1e0483452dd8dee3dbc95c52db85c6431296cc2cd026d44561759114a5af023410e52d5a40e1e02969c43108214b460279188a59f043c81752cd86c61372925c64324954b2e1278350a347468c7ee8f24a5931e34963c6f1019d4b16192902ea587138428652c18be6103295fcf6f0f021e4a95ec0ab019d45fe32b917ea577043c188902e9f77018c2c38fbaa01b40547b7900d14914ae618f902ea56f412c35e52b5807a072a959c6510cd94ac62c985990a814abe7ee8f28a55b1b8c3a883668bef197c2fb92a4a55716641b783b2a4b702b492d83fca0b719d482d52a9815a2952953c0ad02ed07363c290570f021cc408981370276037402e82a9042209740e682bca54b0ca482586be94af071c00281da916b4a9445a849b14ad4a9624a848f116d4a8e39c871ea5433a842288d2aa53f17dc2fa8540a53b0584059818a9e47055c79152598bbe19d480a92590d6202a41888190a537055c0bc5299871e122a94bc0ed1a81428e85186688da7400c36952838eb211c41d1810b250549869308176a52b02ac0bd529380ba42e2948c0ab19a14a3e93d928d9e8a143a945d03b0a1d4a2608e807aa50f02240535285859e19b2941c05d02a14a0608f8150a4ff0e14206527d9e5e455c34f51c78e0a400c8e3527b82ae05b293cd03b0a2149de2f986bc8b9717442e55275891205328ebd1d708ad49ce1be855d07d949c602981dea4df162c89d526d815e0fea79dc4311e751e5e3aa8796a4d740942864f899f121722934c475090e053a933c0a9205a105285cc7590ef242e2932c5db0d85498e2448150a4c311b41fd525f8bbe49761ff83fd08da496e25e8176a4b340543b086750bbe1ab423583fea053128c8145257809e0832290c4a9087e148292ac3652079494e382816aa4a3121420a524f82260b64845524d865a0632925c2e30cd949262ea843b07ce135c3535247a1a2115a8f9c06323e549161fc90950d59490e08780ad026a490682b8f78a47f12240c6523d870202b491e8f789f033e0422b523d8eb20e8a91dc4e701d2192422b47378e6e1b3291cc1270cbe0cb416251f5893e11841b283a523ea0e8291bc46d027548d626b83eea46700e403c52318cbe0cb4362522f8152064a916c0ab02ed48ae0268078a45319d490ec6512439489e3b28714a44b126c07491d4a44719d4356522185c604dc90fc46f0cd948762ef86aca43700e401983eaa43312848f586f91e9a1a7c22a84d706ca0f9a90bc3e7007e0df290ad14d02d9484e2788518a42300ec053520f9fe604ca905c761202a482a906d0f50c8e434231cc65b04ce18e2905c3f9241312ec35652079ede4054806d00d1e4542fe171864701d242fa901c4a1240548162779096a4070b8c8b252018cea47fe32886aca3fb02ac192817d02a61aba7ddd1eb1f7644e28fdc01701fd47e601983e8a3ef024c1104f798e261d8c7bc51f588da199c09d51f38b0e0e941d1836508da04d406e8460a3e316fc30751ef8ca21aba89cc2d9227147b61e483e8a3d7044c16c813aa3d3194484051e787020fea85cc6411f67161c85c412982523eca8edd1db0ed53d2e27580e51e9642ba8f2c3252231478e087815702ed478627086411e4a3d3c22951df8d3613728eec4e50a1e055c3c091db9ede05da8eccfcd02ed475e7a687830a1d47562708647236d474e1ff90950d6147463c1850c8ecf1d9c3d851cf8702432a8e6c1311b55472e32891c98cea1aba8e3d0fd0d25471624d8512a3871f5434943939e9a11c41c98454a383176c8dfc3c5081946f6278851ea13f125432084e708ae3fd47a6846f213d46ee25e83faa373138432091b78a1a3d3c22b40db8242036a8dacffd074146ce2bb81dea36316dc2fe51af8622064a8d6c5e10d6546ae32f86be872b0e543bb512ba0ae1de4250912b211546a625080e5215e3e067f9813483a7074c7c0518da31a19a28d3c4ed094614628d2c6510cea45b2876d0ed06ca11828d1c6411e51468602285610395466e7ee8512a31b11ac1cf517d8b0e19c288fc7810a2543b63ac87790b0e0e7c235866ea10717cc839c67f0d7941b638287aea0d713948cd505b8bc21ab2829c5e106421aca828c4ef0a3140a6276851c9ff700d401c845a9f9f010422f4fb3824600827bcc4fb23193d1e274911e9e63049c83647df89f2416a3e9c4f920a51f3627f8fce8f9713a481446c984f61b2209cc49f02711f0e2838f308f8313e47a347b789c23fea3dac2d321d91ebe27590728f4f0a648be4795886a41423c9c4f920d506ee2aa81ba8f1f13e4841478b835e3eca3bfc1b11f651df62a6836a8ef706c47bc425f8356097a10dc1af043505ee27f817a8a2713e4289426183560982131c1ab04c50d9e1ad83668373069c0dc43fb89f60fea22bc44308ad114e22184528a2313e428846af89fa1aba0bfc4ff02fd05de27f817682fb13fc0be46b189fa1ac2356c4fd0d591ad627e86b4880313ec20043ff89f60ffa1fcc4fb07f10ff627d83fc837b069c0de470b8f161c2a3aec78b0eb91d2e3e6874a8ddf1ebc37746338f8618ca238c7c308e11de63e187c08ea71f4c3bc40878fa6021a392c7d30e4913063ef84c08e731ce43a943838efe0e0a36fc77f0dbd1bd63d386f48eab1f2c3aa46c78f96) (ReplayFast.packedGroup 6 0x166c9575059816a02cc01045678936109c031851320b247aa1c1c35d0ace0e0c3ce858ca6bf010423052f58082011422d52d58a6a14ec2fe519b8232195424c832325ea456696a850ea17f10ec85f42bda0ae45620d5c499084a466c83d41a9835206ac15e535d8f5a183a9adc30102dd4d5e38a87650e2613fc9ab53598942161c031813b221e0e929abc0ad070211c49aac4b507f5494e9298710a6a7128409b4fbb89423eea8acc4a122b14d4625d83f8a2b3456409b534f894613b4021d03d0086411a31ac26b0c6e18d435f4043808603fa7e4c4a51f914d3601d803f08b53e4e10e80991f2504960908191031e04941de534ba1361b0a9a4c03d26114d1e04480ba9e3f109c78f53458936143a9a1c4d707cd4d0623c848707714cfe1f384d721d14cf67948fdd20d14cee32b90808243057c090818ca67319243db51d789c2475a951d2a306cd036e0af80daa66f09ac31b86a2a66b005c10e4fdf9fbe143a4d4c10f1351000e0508002a667044c3ef520d892648327fac0e91fe94cc626b86c0a65f02ac066532d8caa19444ac4b1f8bc62c7a995d23f0a3a4ca623b8479209d48fe26584c9065648fc993c32b0d7d434632090d0a5db13bc97653258c823742991c0e51a094c860ab915ea63f128403191eaa1a343442294ff589ce3fd2921c38124854c7610c9316a63716f4372531988f2147298bd317263238e41178c74a633088c1128c86a62f379c63282291bad4c5611182271d214c4e74a8c930452390a988d30d064a26f2987c5e11e0d440e2c39102a61b0c7c19089d480ff043c03f915e9e3f018c78f524380c6490a80bc4b10a1d0ebe35990170a190ea61d783a9091515be2b8856f09154c2e2708456a5e3088c722505fa5e24c2c82f8eb6a6170a041428e0ea5e338749788ef69e9f3d3c2864f659eca18b2984c55f03954c1e2838505066d4c162709246a2ef45dc7e853038c86427633a909d0d5d4c0633692ff9fba143297ec4a10ef2415c337846f026d28c62508a30a5f7001c10e52f7886e147a97ac4b309623cd2978c27d1d754bbe249864109ce491a976c43d0a3d4b8e254851ca5bb191c32188fca5b311e40c652b98c82298a957c385086a0eea90cc42b0a2146a624c87c0a29b1264946501389ca1e3c7a2927a9e9701d408f8f509463138c32192af0a1d04260848a409353038c3ef499b8d7e172c350480f81c64b62084c109116120362ea8f3a8d53046495c45518e0a05ba084ca3b0212066449884e90aa2039424a8a451e9613c48a28a31232226a44d5880d101e268432880630baa404c22b876b0eea405436d813305c60bac4cd89fb060a1aa412792cb0d4a455c18886730b221ad42ed8628a027191c8a686a0935326a43238a27201b0c1489e4a31a28a13c4072819909d24034518899d1342018c21e85d5243140362788199201a1d1c4d5500d9352191c8068a39144a19fc8d44f4b933e3d2c5234109821222c27a7c7dd0f0129767a790f4821329744988a3b0212404a95dc2eb22a1042689e83050206476c0844fff8e0a3ffa90ac4f70baa0f9a084c0e51a75040e08480090205476e1718a26a1d70b644ce50bf8baa18ba809c55114892976976893094a3190433648b586de174c1f3476d8ae6077a2a8c55114811cde00380788aa328ec2a889310eda22c439b819909e2267c328810f217e289c18286a30ce647f239bc7372322066445d89ab01ca12544d48647145a0c140cc91911356043c3028f3d116a294c23b84790a2e10a403185871e1a04d452886f71ede4aea528d2f105911db64588a3b1262154439b819914a213f407284e90eda291a4d4c10f02ae125407284e9135129464cf8a3b021e12540728f4b14ba197c19486c30bb63cf4528842900c6161c09a90eb0df926a67c084570ed61dd47b7870d202605da39bc19913521cdc457889323b622ec7918fe50fce0c8c32b91aca3b726a439b88af0caa124c27491db115a03b432382cf248d476e33f84f123514536182899aa01b055c07284e9249e1be4382816d14920bb47d7473783321cdc4cf8a3189e228bc087815701ca13a432b83231e6a1f34339914c8e6f06644cf87370cfe28e497a900d0ded1cde0878157092a039427884e923b61cdc51880631f02191c351830514491cde2548736a3b70394274924f0df21c1490a51a9860a1a8a4d4c9a9116128de8018692935303940cc8a3713513cde79b8f22935326a4971899c946f043c7a58a3725ba493a7a5c10f02ae3d2c85791a90182476a39bc4ef1e7a14645188417085e018c39b8a32916b13bc79e851914a6105c217806314aa1cde1c092428aa31544520463d81c60b8c3ef45dd81c60b343ef45519162290c51d8931116a4bdc97791910d1613a40728f250f063d3422b84550aa218f42ee866714923c943c387ad0856419a2eecf250f063d3487a878520ae1c143c080e50fbe04cc895846f021a0444014858106b640542748a49103e17740b6816b0606027c39b45dd897e056435686d10bb9000e04f83670e72000a97cc03d014d4bde97b893080df01bc01052f7948622c4792878520ae493c51752f5a49e28e2979c67f1f314bc62b986a106a2155c0ff85a0a5df24c452092ed94863c943c18a4725d722c47a690aea5d3039497146e38cea1e222eec5dd0dc54b9e3878780a5cb))) (q (q (ReplayFast.packedGroup 6 0x1c340b84b7b8a0a11241b08b538cbe2d4a5bcc43106be0d8c90a4b7789c24db49614b57840a4fd25a9c11f09152d4609382c8969f0ba49a94b4d8ca24b6a5a5c4ed08b51f2e24a87ca8d3315b42da85408d231a442588698969317043074b43893246e259ec1571fe12ce60ab93d6965f194408791fd165b12c425f9064965709145d94481a79e2dac122c5030a0a091459693cd2792120412785ff169d1206596824506224c449f693c9035e120424182c504ce4b849de8b39165608fc5ca8b7b03de2e5c0f88b2f17363ef49ec4b39965a0914188931127da4f2459c8b4e965b2cb459e93c50696140c28380bd16912cf62818507017a2d4a596cb2d048a2d0c59e824317322d449e24b43965a09149e18b7e967b2e7c5e3823b0452088c1158b9116862e145ef81f727f52cb61228b8b14762cb45f282431745295e2b981f70ab6295a596c5030a0a17fc127861d13f62cb459e823b172a07ac5cd4b2d96f24f4c5964b3d97262ce628185050aee076c301800527f109163bf8bcd17c64f245bb92e1046a08c41228b4b16723dec7e28b4d048e2d5a122c24b048a2f4c7e28b3c97a72e147bd8b9096ef2ddc5e952e18a0a141c97093b513554b8628292e0978b08648c9800727f12dde282850716ee0d2c1994b9d815602bc4f74b97973a2e5c1138bc4973b088c1188b9c9faf013c03b4bb98a6208725c7c3431fae1aca3e9c7d306852e2e19c85050a0e0ccc9ed4b838362087429d802096ff2f345d1822b17c52de65bf8b791706078c5c74b7983d607c45bc4b7f97162ee40f38b7ea7f700f49c653f98a52071a9fbc08d04314fd62ad93f3807a071a9f8c63104c54f662b9855727b14fbe2ad8207166300dc0e341dd84020772596cb2d16fe2cc40f98bb883bb15cc02781dca6231414283930d26222ab28b5c10f22d52d9e59485e916412d562bb81d896a30d2c5b34b2b83c22d445a581f103de2d549f18b2aa7db120424182c8a7d7014c0eb53cda79a141428389c7064a2b2a59ac5a70b8d2cb659681f503de2e0a596cb3503e22cb29f4c03500f54f9e02781daa7cb013c0eb53e3809e4f862b981daa77b14149de93df864a286a5a7d3df169e092c5cf53df848208fc5ab53dd863a0c5c4de53dba79a2f4a9ecc1db002a15029ebc6751fe14f560fe93d3809e4f462bb81daa79f140428381a2a79b141428393cb86360c644ea53bb8092074259ed3bb16794f26281850701794f1e2b2858ca78b14142838332a787140c28286190bfd4c46282850726214f0604480b8a777140c28285b927754efe0ab84e502d54b0e24792c2a77b141c4ca53bb8aee180a9dcc5771f054ede145828f1c194ed6192899ea767009c78c53b180b2014c20753af8b663ea29d6c54f27561c6e38d85c6a09b16b42bb861720994eae0158f18a7531ce437053a78bc6107c1fe53a58956066c0a64de3851e09e46f153a39a0a35841478daaa74313d481e539f8be20e2c206539d89e60f1421885d327370ddc1f35399875a156401c837ca72f03ec824535d892e1064286409181ae0244010526b892e144a905c497070210642f4851324161e02747cc871bce08cc7484e3f893238fc2894e5d8f5a1e1a71fd35d0f0d382e0058019014d377e2ae86a0940b25ec2c48924925324a42c38924940328142c38a0099473a5c6f9822f192931fe7478ded044638fa63bcc771bc232041178e5e98ef31dc114822318dd31de9358e0e98cf0ab406c82708c6b31fc31a8c77044e319a31ac22d0c6931fe6518e0b044a3972636cc6d045208bc6ef4c6d98fe088c6365395800e005c0805393907620f484d4edb8302024405b4ca99db64e4c730822919514e4e115823518f13b6e76d8e55045a326a9c8c16309b937a671d8de904463a229c7cde91d3208c4744538d8abe071a8dbc48f236d4e2e378878ca71306540c6538785ae44fa9c2c42f0a3149ae65382251cbd48960cd91409bb331341118c488c6b08cc6ec404380864bca2a8c5510e21010e9128043069a464418286351d0d39e693581768c6b18d474e82b11cf14e0e78e9210a44b0c148c8863500860d34912937f9cf23a1c13d8eae817f13d405f903ca6f7124c7a3536d9e8a05ba8e8c70523a13f8e7f1850ea44b46441828a5e8087010c9b6937b060a19fc36091912702297c9128f8526d64dbe6308dcd045a360a912ca09036e0b847004043a6da0c148c88a5f26da4dbc849847722820c14244919126f20d549bf820302a2010c5548aa7119a2a942159224a6ff36ac13b8d609e673ccc26e404389ea11dc97a81cb0a52010a9bcc24f06a94db69b7909308ee0c14244919126fe0d549c18ec705664db49bc8e34a7070ac46d5537fa6de424c32e919126fd4bfe97f866ea6ff07649c18e3505664dfa9c1c2b7056238ba9c0c5b923254dfe76382b71c5d4df6038806b0041010e27a867f00861a7a9bdc3052322289c51782cf1b5544fe24c8589227e143a9bcc1fd02a14dde10181c2a6eb055c93d870f8e1e1c0a9b9c017020d4dc678e934d014d4db69b682e305b2297a9b6c8bf059e2332021c477008640f42ae936ca17b124c85e536fa3220c1431a8d9ea6db007400f909aa6d7157c0e253698076041a938c57724e105ce0518a4282d305a42598172a6cf1264287536587fa12bc28653638d821b0c32e904aa6c3) (ReplayFast.packedGroup 6 0x2ac2f183810ecd525621392bca803406c98050c3885e146a7edc37717a505767ed815d15da0c648618966a6b313ac0b6530189c6143a7b9c499260105767ed935909de42ac0ae456b85e2259a0aed17905ba2b5424e858702ba3dcc33588e115ce1f1c074856a9ee7191c573415d85ba45e456a8f73082e05744705359a8023f6c9ac47678c221d9c1ff415d821e0572a00c4ef21554d668bc84ef0a3e105c21e842f12022c5c590810f26b13f6e18c8fda91eb43bc3e448ef884610a447748f191e2107447a4ff5821e3fd27edc2f30c860b7419f873f0ef2487ca0084b31fb5487e233921ea8c75234a31548385a6520aa49d0bb02dd52463d687d6a91f44a41a2548d8b0e12743bc839f08d641f2a45c157208152260ab831902f1521e3d68708917b0b4c16e82e91179521616982e911a1520e18a8342a903161c32a9120a6c301d49b0547f8b7e18aa1c3c661070d282e17382d3141551f67fd814e874f141408f865f1f3e0e9c7aa4771893a1dc2a3dc67f065e1afaa3cc11f28ef01d47aa5475886e469aa39c4a9231b10cc28c477188a61dc47a685a50f7e4632a38c5890cd53d8e7b1866c97c719045f1546f8b0e44e2a31c73f06893eae2518faa952b518c54a8a98a4ab12a41c2843307690e261b08388952f190c54b50df86fe15fc86f439f8eb249541cf546d8e7e0d0a9acc063015a0e049208fc6a5ef0ba40878fd8a2d73dc4066475ba2d61d6c37e46d78be610dc97b86d70a311b3632f86bc82bb4d641b28bd282b719d456540ef8096056c0ae86cd0dea03baa35c65505a619b22cec5570b3951a63208692a8cf0c948e553d99ede40549ec54658ec21002760c65509421cec39f87310ef2415c15d8f29050e04da033c067027537fe76082951bfd518e54a86471649518629a853f0cc62812a2fc52d0a6a167254bc641152d2e6e29a83610a760d8c5cd545d8a5e14dc0d781ad0b3a0832923c493248d516e16482c10cb609baa2cc6170d79515e03e8c06a8ab0b8c16c8a62a8a7442c06754518762168aa27c0412611319e63382a6a89b022405b544b81b209ba8fec10f23f951260eb81d900ae3f0aa23c7bd288b40548295443a02a47baa20caef06462a9aa1fc27f1d6546e68dc87d6a16318142c48a0094cb124c85848d391a6232c16c8a6491a70b8c16788d2915b0bac456543d88ee11e416243fb815a0feaa1dc04d00ed2f8e33a8be2a873161c46b51ab865246aaa1bc2eb1b55048e16082c9024609baa1ac20d281a084aa19c10f254d50c632f86c297c72f8c8e5542f8c86504aa04c651064a5022957c0b7009a4abaa16c32515dd4c0e32893028ad71bfc88b45258c8233ba15fcf6f0d51098e15d82bf04c615ac292542b85b2195482e82bb04ba0aa2a14c38d0829509e33f86a4a84b162c50a54238a060e147cf5421849e3342734ce690425507e0318aa0a83b4b74464525786520d421f8c47707e139a692b80789c9f393c734541b86520d4aa0cc0ad15c1505e2f9867f0d7a172c35254158622010aa09c4990a1e1e143bc905724413d3e33a8f4ea50b19549424fdf8ca23f7aa08c06323e92a5632086431529503e16c9116a81b013c0ef540b835a0a92822c4a52089502659686aea80f07041565405897e05ea0a5cffb0295500e18a8aaca7bb4f744ea540185e60cfc7ed873d097e400c9ffc2f30c861a4a9fec31b22b6472a9fcc6510bc22e3e18d8b8ea7db001400380b6a7b712a421990069fb302ac18c8fd902f94486890866ea1ff0d0c87f82ba80df194418e8343215a1cec25f87dc80734ac42548433070a0ecc1dd803900dd4f668f784bf22bd4f5e25082e90cdd45ae250916aa5534aa44d542c385861a3a9e9c5910b2e412a736cdef262a3902584cb090c86190453d4b099502191c5844e4f9c9e199c7364a0586c211242454929940a162c49453cf9be23aa41138e42a79b324c2288c3ea7933a7c1168e3ca4eb11dc93a53c3823a016a745c1b3035e0b1a691ce8b1d2a1144691510d9daa34ec2288ec88e570134019807a8ce3194488645258e561492335c66b08ca19c29dec07502914c660c7819109964c629dbc4a90866146a9d6c4fd202a1ddc25b91eea74b08cc9d653938cbe4e4a9c4c4e522b14e1e32a93869feb19247fa480f8226203a88ac4a1222941ee24b907aa49313dc92451d5893247528bec49722f9410618c9040a0a7195c82951b789c246da93dc293276d478624791e0a273128489c51eb894247aa319c4e524f5111622286328ea711143a952d183fa4b429c2c4ef27094dde08d9388a6db00dc9bb524d8126086291dc12724991e5624a923a837714143ca41a7834e06ea3bec02d0ef9430627e90c09697128c5a5522589564892995c19926550dce2528372a6233d848d38403081615d421f85fca5c3047c9d24f2b85a63caa96dc4930f11362e0768d8aa42b142c212878723731eb43095175833640a28b3c65d0cb2412c81386c09f3f111c7cf506588320e041fc47d18ca21f447e84789a2ea12fc3c44ff180c6033a6c5c4e1091e4a3a5f2cd8b0676361a5f1c7e120061a3a5efc35f06c6459a5e9c4a309da40f25e3c4ef0a392e8e1af8b9f894e40f20a0c14109152e6e2fd84149733080c0e34b97a6823d425cac46f02f12e4e1278356972306d431a823118d92e161138e8296ff)) (q (ReplayFast.packedGroup 6 0x19d434a426d889a112c13654298cea1ac28acc38b081d3f961e2942885ab018416a4b2d864a178459686b10fce40ec7f293450966457a79ac49b021e0c8c32b9159165a12cc79a552d8cae3cd2a95c5c10d2949e693c87e6aa53176ca7642d585aa04eaa93c01500360d8405b840ea3771d847b780ad02fa05ec23691baaa4b043c0be552389364c02a4fc503078a10c4a4f91be8fa70c643e9534180ea4d02767cec907363b3a2c7c5950b1d4d062569341029d163e2c78540a59b1124966552184523912a8fc5f325a551c61739470aa3b2b5ca3c8a1aaa3710ac2894af9884e10ac57c55198aea17f2a8bc3ef07d60f14220551589c63f42a05c1b32815544e0368f54aa230f14208550f8c8e4a127a1c2e911991d3e7a186948deb1bd43a7550d89c2114aa85c5c11de5542633986a6aa0f0f1421883ecaa0b0bdc1a2550380ba053aa80c59b07654b4e1e292d2a18f140c86354ff884202b4930c7611ede12fc25d926086f30de422d54f59d863b4c1158e52a823109ca088feaa4bf02b492f50ed8932161ca6384250f0a3ff4876525ba9ea496aa7ec58d06ce1e6e3a5879aa4b7108492d54fb815a4972a7cc24b0c213ece0318fb28247075409151f1878a10b4a7683ed0bb647c2a7bc0ab0bc64972a7ac46d07fd53ce0558ff0a9e3170430954ef8c8219a2a76c3c5085a49faa75c6a9119953a615f8780a9cf197c19486c2a9cb02b493054e38e2a3dbc3b2878126c94b061e28431258153861e281baa9bf10c48df528f89ca4a3a973d2e70a1948562c39214a51b139494693bea147428c22b54dd8716122a52eca5d1e49498e23b9262a277162489d50dd8caa0b5c86e54db8cfe4042a6cc0e508ad44c608782e32261535e06e8728a2cf459c35f54d586f21182a69c4e101d2191ca0949ff93fe22a417088c093ff0b8c17589fea9a30024a67c52b04dd53361138d78a97352e419f54cb81b201040834fed9fda167434f54c984663642a63c4250a2545762c3915ca5174a2c3a151438ca2450aa62c0410385530e31c8f2f0d4d530611d8d82a97f0b7417382e91149248624c8920a97b444c82349218e761d0c80a903b124152ee0d981af059552e639e870521f9500e18e9402a96f3f8423b9092a96b0cec6c454b381523d02a58c5890c2152be5f28daca95b3d0453554ab85ea0d12a44c10f2911525e0b38c60a90b12649739300a77b0c940bd47bd85ae162432a913b0f7a1cc486ec119063e4372399c119063e1ccc8435397807604023b4c7690e3205da9acc55d0bb1469608791a4a2db19448b6527385b236aa0d5c655035549be29885d8a3db47b4212841915b947b6566841f15a546e68dc87c69fef472c7fb94a0a37340eca51453d8a7a17628b8cc85045a38da79cc10f1e7205da7fdc2fd1ff518363d6860ca2d701340104a5189262942894d1b90d21434624e926ea02f124c3209170957b161c4444ab5868244a40b74333804e06f2077c33301dd248680b91ee82bb49cc1f440ef924203bc6d582d302ba5214255895702ae0c647938abd015605ec38a87ad22f213bc55a851b0b0e10a421786110bc62ada856c07101ee05220aecdab05d20b9c49080ef12ce2bd40ab80ef02ba197c47084ab22c2047c7f4928116f62b9c7458a1901ba03dc079805d00d6124c274802101560c640bd87110e2a1c147a686ef02d61154067809d06ca105c27791ec8dab0c5408c90ac8c971cbc36a864a924303bc5768921205f1e3c3c08f6f1fb3055c532c3192529254e8b5817a924303bc4b343338d560c746de833902ea0cca077d4a901de43449ac94a902ba3f6424c93010f063d34271892101ba03ec53289529fb31264980878d0e8a520a490c49926021e343788fd905ce052402e8921277a52544a84fd9a05e126498087850ef2254c320921f1fb140be24c93010f023dbc253814d02160c648175359a95243440ae916109324c043c686f10f063d342718dab05ce25844918a651e9603744ae814900ba5252977c42701a1434697b90d081df03bc4b1529386ee1182868d4a911093ff606e92fc9fdf37447f3cdcb1e57199c6d540efa5da3caca4b812b02ba09cc7f380ef129a12ac08f896522f213bc4ae851b0b0e10a42178ffd12bd3f9e795902912c13cae795949709563c9a795c2f91e56055ca4b84ab02ba45e4277851b082e10bc7f384930c823fbc06e8fe91552124c32082f902ae3fbc06e8f2b15422a8c2c38381015a3ff4085814925263de27f3c4ab09de146c217841705f23cac7f3939715493f9e8b092811fd2017406e93590e121bbc7f38ad89e4f13bc21e851a81df19042738493088613fc32a82d3062a0464a3590d125de1ef41ad802f1ede1cc43bb8f2702fa06a40775497a5da525aa54c15705f24102a52c0bd1975525e97b902911b6190446f9179292e529446b549791be45e420b842f11ae23642c39496a94f178c3b354a58852370a97ac0a302dd3fee2e0869086eb0ba46d5404786ea3fec9a692f5008d1c5e38b81788daf1b5c2f98437098e132420684850d79528e24c9300a6b3055c17c9358a943139c5324ffd89ce0e0424e814d02a2037402e8a651ffa0e8aa4fc47b09b9526e1b683b682bb526c0ae8a72a9370574a4d8a6f09324c043c6874506320d04a4ec2f91279526e0ae90291ba252663208a6ca92f) (q (ReplayFast.packedGroup 6 0x12fc8e150f981c60b6c87c948fa91e05a287cc0c7068a43e409955db897e05ba998c2f9068949469989250a31b13b4251918c86d7027c363874906d548b67b7922cabb313a4072816aabaf06648a051e7883a479aaeac0af019d47d626d818a825f47d406e8133026a199c09755d380e2053a9dec0ab277943c63c782e721e157462918510ab9f028c5328f71265d4d6e051935aab9b028c068529586224a52977c06325dd01be08782e900dd572e04e80c8a8db415ca3655c9880a17fa9efd3df1329442608d9108ab8f06cc0d782c09a6b151c69a55c582ae02b479c55c38ca21acaae0c4f306da0f9aadfcef51cbe56f611e8e329e37139c3208ff884db09b478d863709b956ee03a8f50a2a7454c28755b98c8e0b8c9234f33813216cc79955b7860a469c5e995b587b21a8280ed01d20d156ce06081348ce3108c33846d582ae1b52009c013003202eaad8c11f059205440a695af809e4fa2ad6c11b0315529e05794a682ff4d5c0bf4095812a02eaad5cc4f01822ff2ad4c319062626f25a9c50516a5154e2a98d54aa3308b46eb526f8a4e49ba2a9cd73044a313a199c553066516de24585b72a314c56aaa93810d79379e6f393151c7115460518550ab4f3b0c70781e31c6537fe27b8f1c9a173bdc3338ef08f4f342c3d38dfeab4b081483755a38652197c7ea8c0b0d7d17b62f6927ea23b13a488e55a1830e02f2acfc54f04664eaa840c49b21011cce16b8732a18713bc861552b89d60c04a95559d862247baacdc32b032a046c9bb8191209e566623b9570ab2f041c0a7559586523b82ac7cec7068e3a1aa22d4450f01552e328954ea3d312648f4528ba5160d02846c2d3211954461699146a30b10bca885109832e12acac7954a8807065c25581270a02197c196923b230a552c7e584d50a36122c2019108ab270ba49fc559180b2076aac7d57103192e562f08b94ab1b044c16c8136ab1719441749008a96b3bcc70794af844e397a956c47f08e6053a7dcc5d30a813ad61ad92ac97cb52bc5f294b51b4138362ac837c9bef0e641b343a98c4a0ea42d14df5850634c61438d5e9a5b047c25683869a1318847dc42999b2632dc1248d62852b029c140c08b031509fe007800700f509f613f82951a5a0a5c13e8d3084ff0a0413f8e0d050e37d213fc27f053237da140cd091a1a0a046874d2d852a34b41428d3e852b0a6c14a82831d6931b6007800700ed318e17c8a468c6b18d463682350456318a0dec549037909861598260ab1336e46de9587868e365aac2c1272a7e424626d81928713127c848406d895a0e24010806d0769515e0319456ab070cac021415f864e049c9bb819502be55c4a2d84771f060b14299826eab03066c855520f81d2483c3ca5289829a4a240a4557f8c42168a37ac0f10dea0daaabec2831b3d55ee612839b1dd155e6008801701754b569388577017a4b542ff85fd1f7e14a48254b7f96fe1dd2abbc0d702c54bfe24c92fea3b3055c8ec93beaaeb12fc34a55738e0a1e0c2884e7982ae12642728e78a3a3126427291d10c654eee24c91dc8a474e2c06642618e421c049dd852304c13f7624c85870a163f74334557182a2053402680350121477e2268447020d42c634e91de940342c4500858b150d55be75286671d5d55b675286091d45052e25380f9029555ae27a869eaad3150c2b4839d0c161632ab3d0f501da1dd43868168aacb013403c9559800e02ea747ce8f2ab10e8e233846d074504be24f846d025e0e8a86bc4a721ad011e2528046aac7066c08455618fb61a4a3eec675063a055c17c8717068211bc3ee555f8ec240545c7555d89420ba4336555b81ba3eaa208c32706a50e362068411071a02da747d55b191e08bc747555b846208cc64355599bde319411a8e8ea5333f0c94c55578cfe40caaaac5bb23251f3607187cca9cb1d847b794e4a80b3d040549404aaa713d433f869eaaa3353c76a828f1c39553e18d91ac9fe310a47f8554d884e3fc2a9fc65f0d892e3e1ff83fd08d6482235ac5e9171d144e21087690f0254fc289440182fa05ec236846f097a12fc20090950d69552e08d8197032149e601185431a6b0e6c1b34af9a4f2414a57bcaf915ee10a45864d0b9a6a34e414b8d0aaa9343c490c554781ca01faaa2c195023e3d440398f30aa87139428754fb8c823faaa71c0dd026247d23b4c7611ede53ea231c71529c61d9423183fe8a27144428984af0ed1500e2718510a4bb02b47b7876123760c4436185db24b90fee21091bb0f020fea9eed40327b94c2e247930aaa1b123ca865283893a4a0a15ec2d90579499e0629266a6e3111c9b850b9892242e2910c4a124414d5e20e9356a60b124c98252a58cbe4a927c0c4951f014d669ac83e8a4a3494436146298c5a0f6431455418f0211a61928468aa770184507552d846a0342a02c0cd013a47c2913c1192a5911a67b7940508d10fee05684212a76144c25984af08c605ec91383fa8ed3119c3b4540581565012a9fc4b30a211da6056876907f9496e05684212a76144418887810d8a3dbc3b085db24b554f6213926aaa77108428891bb0f014b162e9862e8fbb1f7439d4b959ede405435886b3097e2e52234d0151ede0c9423492c4aa7319247fd55378f021442a9ac6a9204a1442a99c04103954a4e94981caaa630d8c1af83eeaa5f) (ReplayFast.packedGroup 6 0x4a961ba88b09b6736cc458529982a64ef26d9c931244a28ec25584f11b66065c6e4851b082e45b45224db3a44a28ec4cf865102ae4ef438c87e92a9e29121baca4706ea36ca891c5ff1d590dd6891812b1f5e0dd26d9ca47224604ac51d8db32b6e0c1408483531b920c4494c4c1b85d6306a94cc99f021e4f6437b8a411262476e0728da09b6728ec0958db302121bd419293d90dee476c250955b222d36ce81481d1825607446d95123a24628ec0cc9029248207444988a41144e13a432895b8a4830c142085123a24629144989145147a018c18d865105d21ad41a18a3f0e7e51d482b8a4101ca04ca91ec4f10a3e360c65d82431b9e46d630f8d96a247448c8da8199064e4c62891c5e10c0a1aac89191b5ab2628ea8b6c31b2205448e27881990a3e57246e750d3800e072a844c19920513d167a28168a0e303ec22f50358c8e195416793048dab0b4c36a4fcd893242227c4c0ab23b91c5621187148cf7183c33d867d1f113ebe19c819c8e2b0c742ef8715015a10027ccc42f0a3d3e3e85286b09eaf0ba4af84dc9a2f228f26e1c5e1240137060ab810f22d936fe07290c09b67040c68245c589d2127c8da95de83a317140e8417f815a05fa6d8d35708e212e49534da7833a0ce40844da1893e41c26cec32d2861366e056841d0702043c92083889b3313bcac04d7d893e018c91e4d77934e161c4d04261822609826bac4f10956146433f94590d3d35be27490d89ad73e1c94c417982ae18cc7e68178901b13dc40646978d2e176ca3f4d678d023e626a9c5330cc209bc1624cf589ca055c9734c59a06a422a629c329286217bc9524c518b2a4b12626c329059130160318381015e1074067912307fd300e0bb87811803119c2864bff8816064a5fdc157092a551a0e8c1d112592fae24d880e85ab126c08982d48f9b13ac17f87cc972f06440c7848909b64c9a3ccc01b003e058c9664739886a49fa2e2c0e30b891bd60cc899e8de74d7c0e146df8936018421080af019e1ba437787610f0e4d9236ec43d234d17160728a2887bb055c08790d280ff055c03f438d80c6514c1c4436989ea3eba130c063071202bca2941d181d2038c49b40f1871a02f2069c4dd0cfe3d5a012c7391ac21bd40128dbe80d300f415183dc804b2fac1b48d970f2208b4102802500d20f6c6298c590cce317a034cdc11b4a199c6e140258f2207dc1028561173201140e5829d04e607847c685a903a233f46e48d9d1806369c6b58131004a034c2a5826100921e7c36e86f300d203c421486410b8907463c88561173201140e5829d04e63e345cb81e103a22ffc3338c0483a315a41ce80492ad21e643ce87210e021b7c0e88bfb056633e49f88da897f736643a58cf697d71bd41b4822b0b7e57fc6d78d891b4215843c88b99256a078410281f7180236cc6b3856900920f6c6d8839d2ad21e643ce87210dbe07441598d9b054233ec3a5c131004a01a237ac7391ac23fbc5f580290e9615341b4822d0ab63e345fd8c4f18a630f4ad2813104e60a7462f86f518a12fee2ad8f8d005215349fa92b5040a09cc14e8d8719ea36546c281310deb114406986f497d7354c3a58369045a2fec6268bfd17d62d5c6014c4da7de363c6d3936d1b920a8c14e8cfd189a36721eec0a707ba005c0838b9f01fd359627984609aa715fc7f74bfb8e7235825cbc1f71aca199c6b7477d807a4a1a3a5c369045636e21b4cd770efa35ec2a6874b07221ce46a98d751b023e3c1b481c3038a010401b855b19e62fec5cb8d7d052607d409888a49f1f16fc39c8d531aea3604aff93f52bf935d639c8d531ae60814afe8d8086d30da4151802f19e51df66bb877d1b01098606982608efb1ce46a987911ae60814afe474b8e72354c6b9877d040a35d46be46c98e9634d21b4c2a319e6360436483688efb35cc3be8bfb0e72354c2df87911af600a46ba8d7d0ab656949fa81c72bfe01046798d810d923e3ab00c0490ad207b40e846c99b0211443644d75ac023602364c29d1aea1b246bb4d35805234d23bec77d1ae5313601784510d923e3a3bec7391aa600dc2df936d1732080c2b08d811af6581caff8c4d053a0a8c3be560b80f2582600780a6ac0f09fc05353f181a64fc239cc2271b051b8639c86e100d157feaff8c55189a08ac62d56059aa635741158d5aac0711446df54cdac0608c4a6656039afe088c6da477d99e635d46bb8451005a1b243be4b99806e2e626bcd6031aa608bc6bc5603845208946ad56018cce35daaffd5ff1afe08a46da55ff846a08b46bc55fd8cce35f2afdc29d181557e66c8822d1ae51d6e08784a105d2161c21480630eb60e22afbc06305d210a42c383432beb1cfc3ac905707470e8c1c44ec182263b02af9c39b1f8d57c6072909e971f065c814476582260af238ac7190fd21c543b280ad0bbe2e3aaf7c05301754d7e022935e8ddb48ec26d923082fb10a495e80ab0dd21bb47b78759074605f2af6c65f059105fe08c8657064605faaf5c381083a0ffa8e9c5e923a557a63289208abcf417487b535d92420d0a84ec4930c82194484e471782ae1c5c1a0846f0e761cf480a870521fa1aba31cc6810c7148269ae85e90f021d8480a920920c9579627295e381465742af0c2d306261162aefc0e508a9577632091d6a85f13ac071942ea9b313a4a6c51c38ede))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc853464d8ec61f8c2d24419902a141c426835f06c614fc29a84991aca106408d81950c9a20c442584ad140a4b9c26581550ffa13947fe88690cc60c9c0c8814d0152037421091a90a1a02743c083e92abe10ec7674ffd8832065498c464d832a046c283864d0ca228149948868906310640ca811b109a006c00a80bb0ffa0644272832b241221a220cc8310fea212c20c8567107910664268831109610643fa87fd20d61e043b0908b0ca23ff2845c7f5109a20c442584190ffa41ac3c0876109ca48247fed44710d13f1e32a81130eed3e7e15084609063126442687f510623f1c7fe8f9f10a9418607291d69ffb219c29d852d094a1ff4834933d0f0220f480a8f47272614844344fc78fea3f1c9b288549f8f12647cfd45923ad20c63fa919510aa516442a8f250f0a415c32088670c8e20c418287f50932563441e8fc720c20c9c093801b002a3e7a7e3c327024e006c00a84cb1f3f02ec0c94ecf8bbe217a6b2c815093221341af8361108e53bc3fa82e91aca3b3c02e8fc70a1e1e147cf8855094a0ee422f857f1ff93e7e42387f5109a35947cf849905d23f1c287878520ae1e0480a864110ce1ff4845924f08de20f48c18847299a21a27cfc49905d23f1c28787850ef2141c1b0946b2aba487c41e864d024e3e7c42a912f0ff93f1e27287fc9d9f1ff4174849906be13948a980dd01ca2154252845e9acb212c42387f51aca1ff43fa8fc70afe0ba41af8ece9acb0ba43fe841924d61e141af912b25fa215406e8d649f8f1064935878520ae1de43ac82e909323f1c099921f01ca2154279812ea9df205408d88470a0e213429d852d0ffa1e3c3c6874529de21a441282f52a02212c2568a05211a4e4aa80c7fd108e209442694ef10d21e3c3c687450f021d8417a908d107a511e426801b002a02ec0579447247953be3fe86510f1e1e0480a94cd8bd20c6c359522f88a2353278dc05d019514862f49200887f0c6c78d407789520d7c0068361002a1484917843f076a066c03b513f80f244faa41c15702f551fe0b380cca063557ca9b40b1816221a2231c313206102c605885e9064a118c200547b81ba540aa36c0ad1975516607287fc9fe302bc7f853d981ca4f62836d06d0f05514e0878157254d407617c82d106264072a23c5db2bd54f7603080ce980713940ab8421015a118c3b48c02a1b3139486c492f85d624ba3ccc5050f314f662ef8d4ca0e313c4280907090e319044384799ab061e629b2c4a526bf13d41af903ca633006c00a9318a5cf4b9c9abc32b26ed4d462ed94e6a6330cac05d8b96a5cf408c97353058c82458a973c11b28c14b362798ba2a52311241b084a716a549ce28481a0a47b0cb4ac251638d26400c8b1522f86be0d84254843f2a0147260068363003613bc83a8f3d087a128c053815ca377049c0d28190a2870cb45c8cfbf024e424231acb910c6944fe0318bf4a2430b941a250f986be2f4a859c4992bb941c699587998cfe1e62820c4a720e13f860cc851c9ed35334b024f478a0e049c5024491892219247a34b39864a2ce267ac49919e9369e26984cd091535f6291850c9aeb4e2caa64a5b82de032c519c155245d0f7625082e307b924ce0878d7c86670a44199492f89ca44fc23787de8f9312442c394ee8edb0014aac46f581f642ca36cc31123d11776980846523910dd6a23913a8417082c3b68212862b077c7b442bd822617720e8c31503a2291c4988375057a489493988b08ce3161c8a142bd9476441415e43758332065c51d82bd85a622c41ba8a410946044c27882bd0e7e469c81e834505da56d21bac4f1249e1bdc82b90150e7e0d1417695570d462924339900e866b044c37a431586ea28ba0e8c375148e07443388315067248940848da709460cd4457892f144a043c0ab80e309420b8c88b86f71ede4a9c9c28a32866b0cd4522922506721b7408443359e7a0cd47dd8a3c866b489445843158ce207441ba8a471476067451783350daa12ac2788519082e0c5436c948312661cec21991bb12690cd625584f10a32105c51d8315148a10dc3e480ad23761cec1a082ed017a334466f8623284e0cd23e4ca3b0daa24d237ac063093e0b44a36813a8ce307441ba8a4711721bd40ce84ab0ce241d44d34671833a12ac3389385134519c651d84290c0a0e444ce84f11aee127432a82d30cde448433887c90b7e26ac3a2867f068a0bb435248b99e7a26820e8ca4703a21c6625591408db31954169907d0db2520a0e8ca4706ea35d48a0847709e2147c8148dc907224bb47f08a5b133e1c6455488af0b0e018c0e894571b96301c182820906ad1c666e492070dee410479187190fd2372490386f7263e414c45c5041a63e22027f0cfed20e6372c8548d77015632ea6baca3b1aea3f8252dca3911763eec52d4fe186624f746de4d759fc211dca3d4375948e13c41ba8a490cfe197c98a8fbf0d9a41046ba851f215248f26baca4706ea29248208d750cfe3efc8c8819c9aeb197c6ba5041948a464433f8fbf0d9a267c27890410722161c7f682571d493fb633f8feca08337240ce84ab0a32095c85492908f8f0bc487c47c585e241022d2c3810836177c9a891fe8747018c2c3842920fa1f143e385a50dfe0e8a6d3c19d2b6e369a952c0e309d256e26d9c1e31d010dd652383751b664a94962c4ab20e9) (ReplayFast.packedGroup 6 0x4de24d80e3090e103c20b906b0f0a415c09b4d75815219fc43785f3116a41ac3c686f10162291a45ac42b15e121be2ed86850cfe135c26480771aea105c213842108562c8458a886f116a409a6bac49b01c619fc83587810f0a2b7c3b0905707fe11b409bc2e3026d335e33f8a72951b35d445ec4e50f25061633f94ef14e622f4a4c94ef293a19fc19c83091bda42acac28185065e36b4a77949d0cfe0ce41849499117a42acac281a3030b13ac6f68e930d0e136c339811b030a3b740c98cd71c620d047cd873d1db2400c76186670d2506166f694011b721ae474984d7030e061466e8475015e105454654018d7236e40c28341091a5002855c8bd293253bca4e867f06720c246f683392156065c1978ee0917b5264a77949d0cfe0ce418488bd1d8537b61898a5e830b134c2828ee11d2606140c38ded2ab1526626d956924760cb432f94ef293a1a1433984c92b1a065ca87950314de52647f5558d89b655a491d8339034a55a419694ef293a19fc19c830909924c44a9394991ded5616a77893caad353bca4e893d2abb522c4d655599dea3374aa3c2491c6537b67e18decaa6f09e46a053ff8c864ffc3ec87d50dfe1de491055278946411a988d431024e136c0c9865f0d0e4c4408154efa9de19fc19c83090c860bcc77b550f823e512c1625503894e411aa80c4eb09921c14a5e50ab899242aaa7bc31913a553be33f8339061215ac16e8ec29d271aec7704e239c46092474954d9a77250c2a63c55f0f4d3f4e0938fd2a98719fc57654bf9e7a2b5266bc249047a335c7d48e54a42f10bc1e29217231551b60819296a8bf0a3414587b6a8b34ed45244bb597862ed43338bc8a88f134426283eea857134422384c51efa0eac1f644498362112c22485b30abe150265cc57703b6003c110420d841a32e44fd540f83f24f9a5edcbe70cce2f6a9f8c79b0b194f6607288e0a79b111c226847f08e6565a2b4c54903ce15a42c653b38ab20ed284cd0991e4928a63208a28a75b18649c9c5ad0bf94d960fe93e2a64b00ec8ef516b80661124226808922d545c6223844d272d3a46748917118ea08ac6435171846a08b471c4e91991e39041148e909d0745c47415319878a057205bc5270a5217ea00ac015003602da803c4ad00ea401a983c187069656840ce81a325cf12ac9c252d58b0e10a4786527b8c823c3a203c50308f6101c26e514b8ef2415c8a547a78f4e4a4c93d8d0d052234fa950c41903454a4e3d3927b05120a346874ce9872e33a2645d3cd191549ce6428de5044a38da92fc0a92a99492e04484052bdd490e0d792d4a45f1284a074ce9806233a2830c48f20c1475e250958ca35305d49394535893e14d25cbc32b172d44fe08f95eca25f1254aef51278cbe4c526fbc54d1bed318e17a8c62866707bc19950a3850e4fc284ac49529b117b61e585ec9cf30d8c73c40ef8d1603ba5cdcb9b00ed2f7e5ef807696f32de403b426388da098a1cfc49d073d422e27b94c29f6712747d95071822650aa001c35b00053ff621194f69f0f108c92f4f0b8926428a760c2cf1d813b1632893ac8bef17dca734ea789e64a4a478c4a1249523be47788f0874f03ec1d34e818926543a73cd52700ed397624b94c693ff52fc4ff4e278d5a4254af54e258c2239749614deda60e077c02b8f869ba7055c9ad4db385ea4bd26b6c033250d232e46580e51295359611982251c8133a62aa92a3034d33362a78f1886f313cc1bc4c17a5423aba609ceb1056e3b12300cc130c023884609cc17182607b47404c1783d607a460b4cb9999a32e46f281eb1bd933366e98e2103e2389265cc1e71b65311627b830c988707140e1852925f5063e926818e9883310c622827b188132462a793b2831f063c0b0821898e331c46488249187524ee7138ea704923332438c12728b521a648f81cf12750e3e1c8838e909b36ec6bf82391ad920f64ef864113b103ae17a8340814313a405080eb02d520c643888748a6b1074921441989e2147c90980d389560672058c0a3019901de20c8077016221640ba884d0036005405c8831033a02b425590751e7a217c425945f0b0e33a2058c077083214240ba81a3106101de20c884d00ee21643fe80ad0842300c73c85db023220f4a7380b080ef034c03b841902ea213400d8015017214d48ba92250336215499288668a6b212c056800d002a44fc3fa40d3883205d4426801b002a217c06980dd10d2212ca2f849d0836161c6b280b9015a490c29a8cb89acb217c434884b0b0e213420d945f1ac921a63fe8f3d10b2126420c95430f021d847b7884d10be107ca7b40d390be106442680d310b2126420f87fd02ae550c3c08f6f0ec2300c92f92a70bb621a408c94e7107935962208f0c906310640ba884d0036005405c946c81a71ff41af8b4b10aa034c43386411a9e3744072853583361fd2069c01b003e10640ba816306be2d2c42a850110be21341b184490a6a13c4912907101a61fd49ec88688833106442c91c9109a2054418841910b2359443490f910aa003400f810106be14ec29a885f0bf2177c5024ecf8c8203946a74d658ffa1fd41af932b108e0ba46b288672be22f4c42a4d658ffa1fd42838363089213c487c867f1f7e215426e883d09d203940aa924f0df21c148939556940b3c5c9178f0a9063205420c88590cc7)) (q (ReplayFast.packedGroup 6 0x2e40c286730a260fe45638a67219a2b1496283f9030a144c56386730172299c03f90cd158a1b5c56084fb0992425c55f8381093a0bfc27588d501c60f7417189c700c6483c8b78133158612e437b95271f8e2a7c196931087f3144c05c807f10de0fe4248850b15d5124628983f910de02e403f84c9265656044e883dd11bd0fe6605807f017221bc24883dd09d60bfc07182e307f2273c19587df090b17cc361848525811f7e24884eb05fe038c17183dd07f2273c3ef8aa723ae28de37c870502e605a21fcc4a109924cac84b86d71392272c03184fb083a0e048b78133097212f437b8fc70ec226f49a883f889230bfc2648cd511ba28dc84b815711ae124436e88da99ab190c17f84eb09b613249ab9581139e055c66a937b15c5335626d9357099256044e7950301ba03d4ad19375154d302e43780b90a1601fa437c51300fe02e427584db09ae19cc2648a7110de22fc9ab9581135a29bc0ab878f0f021e0c3c28f6f20061d647188c0b14da19048f08feb0d1e0d9417685bf1e764b2c1f38a6b13fa10ec8798a689817136c9ab89ad0992560453781570f1e1e047b78e310f0a1de43c184a72a06540407a82ed2b464b2c52f89fd232a4344534486f8a2629c405c84db181629b436e8a6f20d21e043c2876119aa0cac437847708f21294361819314d2176c2f980a92bd629aa66ac0b90a2629c46058a6d0dba29bc83487811ede04ac33f89ad02ae38c467a4c0b825602e403f844f19ad1c2e18f8a5e8a2701fc05c84eb030a19cc264851314ce190c17f86930fb21f5438586ff0ee61de487a8ac31816271c66a90cd1589335653384c90946549c06e8cd5032e488446a4cd589921472605ca6705fe13ac1ee815718162352289c07f017213ac26d84d70ce613242898cd514de12646a29357135a550c3c1878d1e9a400c3788ded14da190498584530d261a3c0b383650b7e0f9c20b932e9bdb136c9ab89ad02ae1264aa187811ede38c434284c92a06512c6f64e3186220ca48ce8a5e9bdb126426d9357135a550c0ab87811ede3f546bad08714bd3516289807f19aa29bc24c80b9099222fc83487830f0a3d343ac9057215e29b46a289ad10de1294534842523e521be34284c9208e1d94a25886f14bd351628980b919aa29bc45f90690f023dbc33f8157117e457c188817519eb067c67a4cd5817201fc264932b2b0226b445f8cd519af22fc0818ecf14d933562519527234e037421c938514d214d4535451380fe02e427584db0ce6132417f850b0a264d5cac089cf0c86055c34987d90e161dcc87a8ae31817444ca8145138a160bfc27586730c861a4c3ec87d50e161bfc3b9877921ea144c51b80e3244128de46e932b112d144e17f84eb09920f740ab88dd11b6444ca93450b8ce643320d5c0dd2a0502e603f81ab19ae35d449e888512c6144c4b280b91b5a253205ccded127a01fc66b81ab110a35d44b1851312ca190c26d9357121a1a1433984d30cbe0ca408f8fd51816512c00880170a162574256918128f2257c05c8923015a0b8466a450b8c86138c2c3850b1d9a35143c1828b146d37b649e807f19ae06ac4428d7512c6144c4b286430ffa1fec3428dad129a0ca489f8fd50ae6512c825855b2aa136b632184e30caa0b3c2158f728a27136c9ab890d1b462534a7385db0be6144c4af4da38932190c8dc9284916b22d4a734d7599ae06ac2649581110933d61868352835724f40d58cd719ea4cac4b14cf58356258c03f8cf512c224341718ff499eb2434264952701ba0b8c25091170df2400c03f8643234e10f44b28ffb1261335e0c2895a946303a44b741ab830a256c0d5893c90df0ca47e941ab80fe0b8c32181ab09c619cc26494a31fd6504c518878505da03744a68779208e0ca4252895d230e45f449192cb12c91f7e194865f09b6049c8bd81932af2302a0d5c93d29a6258209bc2e301d2191c69c407f8cfe259c26d807f026e4d5c43741378cfe04dc0c2807f159219fc264958115d904de33f89d300fe335c342867f099221bc0d581370cbe047c162944b2a061264aa187831e9a43d457341378cfe2aac18f867f026d121e3c0878e835719fc1888329026f055c5558499233a3dbc3c0954280ff01fc24381ab19ae0b8c33f80e30fbe043c4e9407f8cfe21bc576848719ae06ac07181370cfe539c4e98aab02ae043c166807f062248bc37b8f6f02ee4a9c054925115bd121e0c2867f159206ac995818519ae04dca61867f159241a43c2905717d6539c55541ab8cfe238209bc67f026e238435d886f090e335c33f81ab116a2aac33f8cd7090e1aec43784db26ee06ac4e982cf063e368a45ad13f2b463f541aa80d90d6f4f540a441ab8cfe2bb435d84db26ee19fc0d586b701da2b9a35bc67f15ce19fc2ed8d750c8e46dc56f85f3116906ae35b86bb0d0a1324a81950f027e1adc2ed867f1aea2b7c2f9942319ea27144fa89e9059e06aa67ac8b519ea2aaa6bacc0313a521be0c2867f1591121e0c2867f159204dc33f84c92b02238209bc67f026e2bb40c28ac92656274c66b810f02ae038c243922d0ded01fe03f849f297d121e1719352826f335c6ba81370cfe2b7c057886e826f1aec33f84db026e042c087819313a504de24386bb0cfe136c26b8137032602ac4e9448789361aec33f84db09ae04dc0c991dd13a5) (q (ReplayFast.packedGroup 6 0x235c0fc839b1ecd31d63be84a5094e46845e988bf14d229bc08984e518ea3c7a3bed1a1274101a6182861523420d240348d151a521df49d0943d145d1df618286151a2a34a48be82ed0efa01a434581d11925345603489310d1601a40e8877d060a18548d082ed1906324e52080ed0c8e559c3db817280d31df403483050c2a45ec8d08d29190645bc79d82ed22ca2ba2641c4f508c107e601b81f903851a7634e8d171ca20a1c723469d8d3a346c13c8e488d3b0a4c13d8d1480d31df403483050c2a0d346888e4480d30d3410a806919060274116869d1d060a4c754469d8c2a320c051806901ba347c18291a10d3a11841928961121a04dc0ca8884990701a4182861519064d2465982931931320e10a8615069a0c148bd8d251d060a4c6494069842a18541a683051bc645f40518e7519aa01a46418e8280d333548d0806925f2023c62283e69ceb0d346634de3860a18541a68d291a55349695a922f299d347e30a834d06920c1473a834d069234a468f8d249a533e34295944a9a3f3b1c1498e9a9a23464c10c852921a5331e6908c8f9a3e09ec694477d860a289c30a81b5069a3cec1a4830505da24f453a8c8f14de06644d680a3064a02ac644877d198d323e27293670f061e3438287250de2323c4d683251d39323e0ca88bf01463a747438169046e04c411f80c88c2b0c146888615144d31d616c88bf244a0654537919b1359185630a8349069a3a7230acde3069a1854109834d18ea323c5d88bb31e66362a30ac34d18ea323c79d86151c8a09047564f339f22441a6c5d22d1be518562d686151f59323e63a869b0d3a0d347994c75869a3aac1a68d8b23f6461a632cc8f18ca08cca8c4c6598ca089c63a4d8ba7ee362a8e3c32114bd362e1a68df31c8a089c8af4d4381ca22fa688cd111a86471c4424d439a220654486916f06920c946a14d1185da34449398d8b250a1c143c1878ea50b028c0b44e1582ae4ef26c5cd8b01ba49cc2848e1509ea540c0cf52739b1613d493980dd01c64a14a8188dca50b03747d58d8aa4e738546888f3b05da471c9429225112e238c0ab80a324e54a1657789cf02ae05cc939c1690e0645367b793bc9c2b06540cc8e15238e237270ac2ed1c2a453406e829aa29b13948a681689c2b028c688c34d1a22065445882e31d0d3446176868b03a2290c4cf8f3b1492139470a863301ba0d249da8d109c2b1a2c0e8914d1485362e19c82ed0d1638540e88109148629046c58195133d38561768e1524e603b446d9225032a2b8c91b89cca4e70c14176829b020648940ca916515c6273424c925181464a323e0c9d515e6055c051842b0f813856182812b24a1378e18282ed1bc6248c4fd89fd1c2a229c8e3c2e3238d4946081829a9c2b48940ca8a15246e26526f1c30505da378c513893d1c2a48940ca8a6f135a48de2728157014647ca70acde3060a22fc17591c69bc70d3470a4d07814627ea141cd071bc634841418e729bc70a3c13b8d1e9a0f37946f18d06a45f005c00480a69c2b37cc70a8e86a45b39141128c949e672ec45d98f32a41f3aac8fdc233192947ce8a6816ea3a7001c9b951c7869a3a1a8dbc69d0d363cca8d7c1431e1300d407f4e1585223aba6a1cf091d8d34467638d43051e385214dd55105360a441498d10853734ec14d8e00a32f465c10e4e7d860a45f41348009002e09ac7ba834d129a24f41678931014e49ca73ace751cf9461e1a68df29ceb3a6c13d8e74a2fb0c1449e917b869a4dfa8b7cf3b12d138de01b81c284d709ac134853926692e165c28e369c1b00fc70651658146559a8afcdcd227f0d34755512d8caa3f7288bc329227d3406277851e99ff10ac9648f208a4710ac2918f2099fb33fc680860719f9418ea7494a29f2f197c09382c90dda4ee40c84da98856184a0b0c04d017a02ec0b0937718d9288e2158e3e943f288c2c38a1e9abf40a40834d598a663e5a14bd5410f1d0a368318d5f052e0a346ac4d5f9b520a246af4edf9d7a380c1488ede9e1338541488f08a2270484093819110e2354c7c150ff80fe46aa08ec11d2a2543ce27b95168f2f02bc8e9454b8a961e5a868c2cf22c942ae19091e8a0e326545048a151246055ca42506b814644b281bd37d029130062728db301d657940aa8c00a04f1e143bc87831e9a125ca86839b0cd1300605491ae82ef1ba43778f6f0f0e30040bb4e4189d62d3c17c9036991f37bc7208225191d17761a0873b0e86405481d85dc9ff70c4c87f4ff5a0ae41c406e91d68e9b0c6c85291ca8b931534016874d0b913f4e16988f50cdd3e6e13b827b1c393dce1a380429e770d240214edd82ae42f276cd5f9189d37aead48a9f063e271a6b2cc8d1aca37aa641cc8304f6324a767c4eb238d0e8624f875920ae48dc1d04b358c0e2cd2016c54d005a0d9a766c09301752ff66c68bfd018a32da1ddc55f17320f647be8791040a0eea749c54903e63c625c0c22504522e026bfc02518b635fc1128d5c9c6313c49db4ded818e31826a2c4f3231516862ad82050b4133d62ad82050b3d335e27b83e899ab157c7c64c0b89ca55cc0b448e989ae13249cd486f884a538c87647df8f4e512c82f4513847238ca285d3b30b4512e63428687204e4d2a248d287000a4d1a1fcc1d505910f7607680e311d1061600391fa81732c2477b407f80fe) (ReplayFast.packedGroup 6 0x644811957108ee0b2426c8431273e3e0c213824f1b19185642a8851154a1854acd8ae88c2b1264190861522fe2b9a30ac4e526ce1e043c190150e0a18548f7867320220bb497a8a40946f28dc8178ac294cb1e3c53287809e7719cc8744a3782ae139451b8ae521ba2a9479d8ae923222b9ca5187830e0a4d6c52050dd89ca45cc7b78781243128de2728a3721ba2b9c59c8ae9065250c42ed85f318062b6286ed19115d241aeaa09366a0bb4afc9de4a3782ae2a9408c831f22e61c443898f6f0e0a41743c0919b294643745748ae71426536c12782ed00d20c1451b8a409f7317347dc501d85e20b741a24f75844e3aaa536c2f521e10af64b082bd11b629b456182e90f1e1e343a28f7526622b9a7bacf7515860ba422c831b23062ba27bacac30f1e1e047b7948913992e4618d8ae894db236c15e8a6d1eea049c80e8ae90cbe3134834878d0de21e043b0906b15ca10ac5c880a9016229025c8c3271721434e26d8fbea0d7197c193812710aa214436186bf18a6176c2f984db15b2064c05795eb27722b3c1278c518876314280ecae720d21e0480a920123d2176c2f4824b15b253b45468acea01b109c8354fff8bd2107caaf4f9b85be45427bac8db139a3dd457490690f0e1eb43c08f6f021e126c8ee80a92232514c1258ad92a3e3d04572915d159d3e463c1954294db236c15e8f9114da46445748327060a41a43c387ad0f02405427b8f9b15ca17848ff86730856183c2df86a69f3713dc2ea92cb1482349450982eb29e929b683487830e0a1e0480a91911f222ba42728a6d01c63e6c7d6c2ed00d205b40aa90229f3744f457285e123fe43f417d8a409f2346445748f75a3ca2732532cf6f14c92ce62728b38857b0af446d8f7515ce2a944b0901d15853dd646d8ae712c22a94834878520ae1e0c801870509c63dd47c88ae51e4629027c8c24f1f1b0b647434f75954a0b545094f71994e3d9e63691069e474d6c25f952a857b0af44b088db154a41a43c6874515860b44a558a40857b0af4552896111b641a43c090151e462734ac18ae9201a414c5724f23a0d21e047b78f23223250545744f59a88a546a57cc42b15f10af6552896111b60af45364f3b885655042884ec981460bec0b74b95864a2e522c2c0a319090dae17c83450e821bbc39f905700c63b241c4813301a20e842c2810d022203841b54f379e6e47aa25ac4b709693cce0518ca68f8b055c3e24f31832e12ac9408f31006a4b82713c5e91c4d3c7e80782d122b51fa690082e90fd21d149984ec980c657d49984ebb885202aca798f7123c53ade9fb8e8e896b12d492244078bc2178c591409589de431a02ac05508f6137420380949d672d2c74dc3db234d39f65188a669453190c5144e75836606b413e456b85e615aa518d49d14e50f761ee8a31110d07ce6128e0f03e63bc2739cca71de608b472f4cd39c9608ec6694e6d9a423a141438e729ca3126c8a94e499c923acc6fc82911d7507760ee89fa9a6734cc13a95369a673adc1458d329c933e6c70082851da9391e98486a09c5f11d423b857c987f30fc5f68131190937beab78e8683c73a5ca908c9483bb37cc6f781dd1d0e078c7144def983207bc7434de79d2e4bc46f94dd79bce38bc6f7822b1bad38be6f382311cd93796046821f1eb21a926f1d441139d34a697d81c6925b0c140fc892c9a4b1dfcaaa86a49a3f13d483c4c5982ae043c62c95d88c07135c9cf9156828f149c29486028283051c8ef81409a3708648c9800f002e14c429c81db04de0b0268bc011000a041a51bc4e502f205bc06e809d029228dc3bf8553006e4c225c1c08d1705345607684e916ff2dfc87a4a37946e3b625c2cb851bc9331e253877c9927516c16480d924e931d6a1e9048988b00946c84a379a221f069fb863d9aaa53246274295806635b414a45518432493404bc09703150ade034835483f30c1403481f9135a0adc537958314ea24f42a888bf09ca0bb49b387810f06405438292f50c2b055425f959d26ed1546182893d00d207e44d682b714de1394ac18a7505da31149b387810f061e1480a870520ae154453692f502aa12fc81191ef14be0c4496c87648aa3436492781552046297a15cc10326450ade49e92252bae128c08188bf264629b20fcc305127a01a41768157014607e4536902914de13948f941f982ae13a40b7870720ae07e453784f1244a4b8c45f8a69021e476a0fcc4e923e501a618282ed1e7601a41578e7d03f20adc0ca82b9144e29d453689ad09d23c8c0ab85508573347c15b8195244a07e403482af1cfa0c1430a91a11e760ae431e8a3715d22bbc4ea80ed0146123c3e0811923b22034a0c4a379e7601a418282af056e065473e82b90c7a48940fc82ed064627344e780ed1ffe4a1231eca490646267a15cca75064626b215bc1f900d20abc73e830506720bb408482b7057229b407280a302d21c1c82b91d685730adc18288be856f01a41578e7d03f20c141a686151eea040c15b88db01da331a15bc2cd01c634ea0fcc069055e39f4182861523423cec5e9877d094e12940fc8a7511c62bbc56b82cd0226139478f41f9860a18543be84a5094e12348d08bd300d20abc73e834905da31d40fc88dd01c628dc40741f989ca195c1578f7523420b3c9b38eb31d923b1c3c282b9056e1de431e8e2f0cde)))) (q (q (ReplayFast.packedGroup 6 0x46c2bb93b903b6064c02c84d516a5192e17c8af08c630ce41788e7c8b6342ec348459981da4ce22a2c7811ede3f6444b4459815e4e9a219d1ed15d647b456891ed08362b6a1e5c78d0e8a0f2c1fed08d11990f2e17a88b0877f0be447042d185e20be44dc42bb81da22fa05ad29d016a00820acc8db02b217d497b89cc84c710f420c425d81d61cec39e90150e0a47bc25f84b102dd056646d82170bea098c174825d02b2460c5528313057505661748159068a1d0c81d878f15c5097613186d705a2460c8a28ad9154a097456742d184c61b5c1748ae715b24cc405787410dde48145678063083a033a131c8db05d22e4413182bb88b22b8a131c263228a2b3c5c882e9087a44f483a82ed08ea0cf439d873f202a415c1c4846f15d21ad4ae191c115b1098e5c88ae702b20ba419f873b202a472c574425d815e13ec250931f083a0e0437b876126aa3f1a06fd0690f0a415c3bc8781202a1cc432884a10642044c16c933d17d644e48eb91ef05763b14318854501be19f4131425989d6038c9ff421795ca00e601c85f5247612ac12c83bf042e09740cb90c3032e2c7a12ec9c113e60b4c9fc42178bea00e491d8259077e12ac16883c3103620644e0865505a60c4ca88873b0e7e1cc43bc821720fa265c4f28433200e15fc2cc866f08ce3fec12e901925624a7c1e5927e85a317d401c825924760efc33189c113da0b44a8843bf8daa2a9212cc039247612ac2fa87e1077e09644e683c3832e430a12cc3bf0786047c25585ff163a0ff40cb8d9304b23d2c0a882091b1a371a1fec9f3017a27b418d9103084602bc21c8ce08787100c4e642d189de02bc2f1873b0e821d8437787ad2bd60b4404343bfa9160bd452042d18872279210bc1cf21ee44ea0acc2f915cd03862ed9184807300e4572405f833a4b8a01cc8db00be17d401c868b0caa12841688113228e0c4c39d873f1d823d8c398877920ae0aec9eb8b4f214618c42c1864a80bf236c2fa803901c22a948c1805e81c317d491d87e1033a45e44e6875b159d017eac98ae88073236c5728ae70bea00e402f8216810f178c21180af0c1e0ff406685bf077d017e55282f905d20d1439f905723d6017c02e91d701be03843bc91390b0215fc250946b0c7618fc39d87310caa044c0d48fbb0e7a3fec4298acf21464f6c396872f15b21b442d880af02b2021a10bc4eb0bea0be4174954915c5021e1e1809f042e021a427d4ed070a4aac94f45f58fc22b0a01cc2bd0fc200e456185f511fa564c59245f58fc200e456182f90cea17d447d831b2b1517d6ac988da86d710a4326875917fd00e63f0884f10a6236c5618ae515ce2b8c57482e905f213bc32f83450e761cfc3a087610ef2415c37787ad189a284c8e78127164e00e41b58acf0952501456c85e3015e0ffc30890df019d00e642a88510852108c5678ad9095253b47a091810bea02cc226844b0071473e3f08ac3033a03bc4e64c4d8b12445423793d697ff128403191ce964f409419681270cbe10e428b8fbf1b3a136c5ff8da682ef4cbc05581768cb7196c16248b5832a0c9c9208355049e444a35bc11f0cbe0ca46268fd5286222d41aa86b706a52c7e2ff8dcf163b2c7c2f485e116392c7e58f8b26a4e732c4653822b19014916263916789ae1a8a85fc59b049e42fa880d28702b9377e218880d1bbe180a79cc24f07d63d9c1db4f37a0ce440490047e1a47613bcac089612476236c3f0843d25da41440cc8f3d091a273456780631e6e2a9479c8ae700d244f279bc2d91e6e571457486d715b13ce691d87e125da06644e688db12c2055c79e8acf00c610f4828848d0156486479c8ae905d6459c19492cb14251f8646d923b09de2b949229179159e12842c387e1237a105c217806315b2372c8928fed0eb2193457447e1a4762b9492288db12c22b9c5729273139a4cac57486750bc248043f090032a562902939d179159e3aec5725245a476258446d8199139a3aec79e8acea4770af4571522d82ae48669de815328cd47ce0518c60a3bf4fdc65351db864e0d3a8ecc32706a1063e0c78024a2cf0d341a48f3d09de10f483a91c908ee1afc36184d70d0a17bc7068fb90016382c0ae4e0d8c5e0f9c70683ec897312e48b35187aa5652445a4517da5c24a0406e805d22f705a488880d09e630c9cae38f30a2df3a5c1a58ee0a2b713aca9590bb26b5454e2c391518702529a881c9e521fb10a488150d39d8635041498ef6a05b10aca9a5025a1a648ea55ac4e5243128de0518ab48ddb037481b46b7853e1ada30ac2eb1d850af615e89608a231aa4812951a857b139415e8a37139a046c30a8ac30dda2b9421585110f061e343828745205936362c38ace8ddb18545618a37139a046c3c787830f1a1c143a286ed15d23634816cc01148136362138421159e538456c46ed8f1e1e0480a811b10aa214418d865123965334ae191ef15ce2b642ed867309ee10c496991bf293e11d40c095708c2b28dc4e6885510a213940ca861515ca1264215850d0f021e143c390150ef21eb46c68aa52a8a2b3c2c3902f15d240b4376502f8b0e419a6c6c499032a046c42a885120a644ec5748a1306564d5cadd819109b62b3cab8858708ee40b43624615946e27340ca811b10aa214430a83272a8a408c7e58191159e55c423b82c900a602ec0ca811b064e) (ReplayFast.packedGroup 6 0x2bc671843922a62722178c3790c8a0be4320849305e226f23b8c3091ded1a4e320858708521dc41b283e70b7e44a2322c6410c890de67ab8379112d102e17388f528e10de61bc8b2708163d5c32088df1e7a235c2148f0e88170be432084e90926140436b807706f2049c32f8fbf065a40946ce84c909a619cc26b84db0d0a52ec2f790970d26064c20587d909161dcc28b845306ca19b67dc83e686f30be47ab864109262334178c65505a60de2088cb5115ea044425582d10c820bc432289f71e7a41449c289eb082e161c4f84645832e3742178c2f113a90de647a866c85e312ac0cb8f2682230b44178887b120a043617480e509d2124c899834508de0434088873d0e7e491c3828f4d20ae44ac32281690fd204cc1cd800285e33d5c47142d19fb2015602a837902ea0bc4168907f11f655721bcc2f100aa0b4483f84ed214e26b2178c7c51e7a1ea416e82f106f227144e447a9894641d416884ed214e27422d2c5df0c221ea43b090150b4927165c782d180aa271434582d0938b465453189c5063643f446b4a6380aa3e3c4714a318b0e27aa4e2c6dd11bd0de621483789337018c03288a68ad715ac518496f8a862cd2499c32d1f2d212e17692928feb0ca47ea4027804e3a4a3f4c4e9225d1f1e0148df68c671f844b745ed894e18ca21ac4350bd917ae2f785eb0be601dc2a0412f893a04ba3a6c39128ad1c5e2148fb28dab19fc4cd46d189423f1a318c41d12650e9e2758dd280ab0154814439fab5632da168c2e911f60d1439e87052ab6273212cc70526b5025617c874c80ab1b7402a819704b202544fa864b2915096602a84ed21ae469c21c8055032e096404a82d1234e105c1cf82f119c245b4544439f873e556c38b439f953a2c6c16e837885a313b486b91a7082e26e416882dd0da20de627684a328c5096602a809504b20de427690d686f30de436a87c514c50de60cb89c513721954169901d0e7e1de483e919513d1096604a8055032e128c2238b5304b203ec5a59269074e01744e98ad50b0e53dc0be42598c62522c02a8197012a111c2518b5306fe13b44dc901d0e761cfc3a087610dde1eb412c89e908720e1404389ee84b313b4251858708520e7a04ac05509da435c02a819705f25574321901d0e7a556c7624055812a237c04a864b00aa2bc417490d515e5025602a809511c2469c20b84a311c63cf49c288d71efe236204ac055012a564c57a409585f20ba48d3841709da128c79e83450fd21cfca468ad680ab025446f809515e20ba404a8339033a13b4251825900aa2aa43b2873f2661015625183791fb613b428084470cbe0cb40938f471ec252ec02a425984b229c204ac09511c202541df87c7067206743fa88cd0caa0b4c1a2873f0ef241f471047f58fe21fd425183791fb613b428084470cbe0cb46b547c7917e0b74321901d0e7a1cfc762877901ba19ac7e49438812b025419c819d05d21f1c42583430622388c5558fbb1091388e25183791fb6218c43384ed0a02111c32f8d6b824e3d8402ac05513ca206202ac1270cbe20640e981d50f86412c76d8054909713b425184470e761cfc3a087610eca3eac37787ad1556161c32f8127164e2b548c0808715bd1f1e17484ed094618c453983450f8e1cfca468849a32a2b5204ac2e926621cfc7d58587094613b43b282f91ff6096419c819d0a02111c7118fdb06f246544248a0f1542212c32f832d024e20640e981d51ad61f0c82580949ff70ba42c491210e7e3eaeaad92fc8fd3194417c84eb05d24cc43f4873d0e7e400c3bc952f0c0e4f5a7bfc5870bbe3dfc9144e41a3422f4a12cc2e90c86096407184bf1d8a39043df921e9f1f469caa983d917a512ee05784ba86f303f41bc4b1da69a3acc91780fe897717a418d8ad9163a3e3c39d846b0976519211bc705046e3eaa7ecc217258a0562036c5d5087601b4ae04fcf87e602bca524f918a061984a6e4f63884217a4818406d87923f241b6843b01ea01b26a9cd5327cd025676d809493e327ac8a889f08c6703e41bc446781ba41220bcc63302f21c142338f909d8b0be47674ec1847635c2716d19515ad0e2e1c58f5e9c4746545344e21a32a235a6e3c31b0bb90b9603082e5027536be30f8eee9b27132c0aa94bc88cb52e4804833f08de119487d4d8d8476397a6a1c23b1c65304e6098e2c99f746847e74ce185e20be454e4c4d8b5e17625f5d47b019108de06e8168836b06d411b4be5895a4d825c8c9ad0b32274a5a8c2f915e92d3e0d18be4964b27941644b1f8466315258ed0a529992b960728d4095c73df41f54ad986360d02567c1cf174a51247104aa589ee49f238bc31d0e2d28de0768d42942713bc90b49f391f628dc0e849ed885e46fa4f2c48b1f8656423e5c4e90f95273647d928503a11f2e3e591c32129270606e82ac88af45dc22b437b86f60f9a4cbc67f0d7a13c430b869e91fb4e0414e8c64882717cc20948fb85ea0be40e848db8896460242ac5270b2e50d2429c0f72ba52146277842f2315206e0d290249033197c1968b508eb733ec6d784511b6d1cbe7118cc489131b0c36084892121025e11091f7012d1cb60d28daa8def401498042ab8366002c00e81ad02020aaa368cf3d13d11ad617c89d280b3046c2828059059119be1598d8480b30164918923d09a63f0c7c14059865a)) (q (ReplayFast.packedGroup 6 0x4e144d946f985721be44fc82e30ca220543f08f3d094627a41d1907513e90ae60cc812b21120ae43f048158ca24a92409c03915851e2624a87888fbb1ecc30787dd24061b523eec03915062c4c37cc64301c63b3c3df86f924411ece3d9864d948613f634581d0896b19442ef84fd070212d227ec65109fa161c326838125051f1632385871e151ece52188b1061a291c3b98a291ded1dce01c917514751cb601c88428dab00e456446cd89d63f4235ac039138d19162538ba32ae1183e01c8a668b6300e4565454589d6190c7e887cf0fb240543b992010a4243d42f0889d0fc251d444f450b80722b12232c7cf202a370a1fec64304b90fe601c8ac6879700e446a432fa8da1f8212ec4eb1ff10686167920c81d706646dc40598cc20fe201cc0390672016409582e90e59025632090d7042d01661fe8b8b04ba1e3c3c387ad0f1a1d143c0901500b2025401c833903422744aa5951113aa26f408f865f01d60c4436182c90bb645744e484ad065e068c7a5432f8aee176c4e8899513ca4f9c1738589296211ec2858bb6834309743c7878d0e8a016419781a1133d0cbe02c89d5065e197c07583112126119402c881510262754197865f01d60c441e580951faa099c08f82c903aa00e419c899f06163ee45a786bf03ee068caaa8f6881d7016412e878f0f1a1d14075899e865f0164197446584ba1e3c3c6874500b22054409899505ce438487890e506220bb435a86d513a90f2e1e583fd82ae299412e43cb879609743c7878d0e8a40721e5c05913590bd60d190b484bb00e4796948b0072273c02cc05904ba0c6c3c78781202a47bc339878d0e8a03ac8f486512a9e2b641768a472022291212ec05908ca0bd401c831b02e6097206dc0f304ca036a039d3b900e61f0a02cc0950d9a01641fe878f0f1a1bc43a2878320061c1453684e505ea046c0518c0101d636cc0b484270622055425f80dd0326547405491830796129c25682bd28d22b521fec78f0f1a1d143c1870514da0bd408d80a3180205a4213834501ba0b4c504947715410f2e0518beb02d10efe0e184a719f501661e586cd05ea02541fe8059077e15148c185b08a8b0bd428385b10cfe41fc10b803905ea16c419c8257014615143ee45b1867216c21dfc03902e60ce41df918306160bd432f832d02361afc26d8193194e124494392c108ea214a1dfc3bf007215161698aa6877f1d1c17a833906163b0a02cc03905ea025408d83bf065a197c40c8059094e15146ce8217277213a40c981550c8a1cf43828db28a8b0ce412880390a0e183c3d943bf812a1f142a2907f042e124c01c82f5077e1cfc3bc8aa715d644ec50a47dd974a32146ff84f7014e4e0c01f8d211cfe114474247c58072282c19c82510a0e1eca2a2c33904a20bd42a247b385ea0ce473d8ba5061619fc0518c8527ee37fc2ea87b287fb0f2c1fe86cc8f674be45c243fd80fe3efc1fe46cf89e64dc21fec03907fa0ce418382f51d851b362328a49012a1b3c8c186cd0d9e1e3c3c1900309ca291c6318fbf0ce6192ca348a408f5319cc7df46cfabc228ba366c07f1f7e1e3c3c687452bc2407452f450b882e142c367469389e6435a325c4c921ad0bc600382f08c8b0d14307c2e7142916c612b854586163a5a232c03914850ff616e82d314c10f2e01c8aee877f282c1a241118cea54aa04ac09502221e3c3c687451162068618d80ea812b044404a85450f1d025604a88e3230604441e5878e812b025401c833902ea0684077815714ca23fa04ac09511c6225c01c833910350b4607e84f329a9044601c88dc812b0efc01c88dd0f1e1e343a283fc80bf4a648f74055816e284a01cc095007205d419c8419082e00e40ab80950d16573c0e8403980be0b443028055022200e2168c05f08ca2744962805f08ca01540ac889711f60c6c1684465812a441423245a594d256ec4fe446580aa0564088c4e90636044220dc41b0817161c2d24111812a1a2c0e889f301d612fca21873a80bf044404a805f220a12ac90984170cfe13c483a89d1065e42dc36683110bb6102c3d9874511f60d02205c60f0b7e1a7a197c339065e26f4ad482d31d8d017e205809508ca13c419c90b723060c4444b805f13a257dc4e4446588ca0ce412b8e868817025419c85b111f6102a2d8c65f2306265c20c440b8dae02548a2840b08ca0cf4188909308ee41d2232c2d31e85102e04a868b03a201540ac84e90e761cf43b08705139a36cc07284bd11ae236405791e682230254088910513a9044647d80950d16074402a81590146238c07282e9291d025620584e90222025418e87dd02ae27ca205c055022202543ee8ae6821b124c3208456812b043404a866313a5043604a88fb02190b4607282e908c9043602a810d02b1025604a811188160444168815709d20c644f9440ba95204421bcc42921710d0e2e085b1074d0bc61e4815c82230b4408882f113a6124c1bc84ab0806046c0cb840b15561954169831306861cfc3bc90750c9644ec83e864488170de40cb811b0806124c2058aab0caa3f4c2c385890c8b2b54add8a1888170de4255907515e10de647d810d91c2218408642f98846454a178c11105a20bc432f8379023e13a432086451d160be4255907513a2102c5bd84ef0c8226543d4842f078a1a4c4e488db109d1ea605e89cb0846) (q (ReplayFast.packedGroup 6 0x275a47dcef519ba23d61218e5e918f24642c38910918b090c66e48a39322178c4c34895a7aa38ca429d25d0e75213e0ff8e32909b3b0c70795a703de4f54612481b804a213240acc3d18ae114462f47d98ca219d49824789a6860fac1f384d1270505c627494a10eea1dbc38687d502e212fca3446eba45e4e5a374cac30c822b2215ccdb5163e356a05cc6eb0f1202e41fe8815057204ac37480a3194e1f641468fc88fb304ac54287cd80c630943e2c0332c151ba637480a31d66329a3c4c6eb07fa02e415c803914fa04ac01c86e90146350465380e514f608de27782368dd70ae405c812b07fa038c6a086e9830a48447994545806639a21fec2b907fa0c340fc830687fb02e4183830d05c601a46d5428d830a4842131c103026d05fe0fc830c81d738dc0e18041029102e605c8a6f01d60ff40bf8545051a1f8427a8262851b055c68a426384c612d415c80b902fe0ff407585450dd21e24375828c8f1350b476f46eb8696329c9fb8de68dd301a4340cdd10f9a35822a2c0a30571146e8b78db889fb129c3f040eb82fe098c07583fd01720ae44e781952046055427e87e114de13a405180ed16fd13f619395c7094e4d7c3c440eb817229bc15c80b902fe098c1fe851b0146273c131817f017213f43288aa70236068416787e1094e17b40758c988a37065403489b5138612be1678ec287fb02e457682b904c613f425780b914de13ac0bf80b909fa146c1fe87e101da04321fec4a7259a0ff418895c70f12273a28dc0b909fa213c1fe44b5a3422e7a257c7d9074d098e05c88dc849b0934359417f8172142a075c5070d9e4a1c8fa40b989fa0ae405c80eb02fe098c0fc922509e2055c79e88c30146329c11b87e1227a13a4463816f08521c0c7778f6f0ec210bc7c388c484c7489413187e102060cbc07680691a09098e91284f1205201a4799823789462c720bfc0eb0a8a098c0cd84ab09de41d48bc90c30a36105c11b8a9902fe2a5438c42378dd22a2425a8a9082ff066c25584ef0a36105c861917920ea098c0ab8a87151e127405180ad02fe08dc55486eb1e364a02131c2630dd2066c25584ef0a36105c86180a3103612bc8be8ab684c7066c25584ef0a36105c861907504c62c84051881b015a2aa4970928101ba01740b49111019515162a288c90cea23d40ab84a320ea456c463454582ae151485e87e08a8b128c8d39385082e12bc47b82638c861c62075c263244a151444a81f901d515161318681244a3cf43e287e102060cbc0768069228246f423c8417085e028c6238d2b07be0d1c2a2818d09b6439a3e2cf3d244a128c8d395d7270a105c2a24681a44a1a04197806925da237a340d2250946575c83a889e84c7098c8ba819b095613bc8bc90c30a36105c3e288a310a619d4a9587cf0d02066c08d925914d5228e3e2819b0956430c03b9075152a2a644db825d1e62471a3e2c7e1114623ec076819b22f213a456a86510f8923ee07690c0914712ac83a8af101da13a4086485395121ad620d8a908d0319d4a9587d70f5a461ca7885df0b0e278a131c2630fc21ad4274868122f2214c46488c7118619d432886410926161c8b148538fc2040c07692dd1a9d1ad60cc889525b62282340d07525da12340cc88950dc62282131c4a320ea098c44a88c7033245e486188c3083623122a2c89b08162272131c4a309da3f842a288a0817313f415c86b501721a040ba815704c6085c27480a30fb205ba340c1750172098c01c868114fe00e42518f3d270a29dc20d8a788d0302e405183071c82128c2808ca7245e1b3c340826f2055206e0ab920711f61c0c2588ec88dd319d4a958b950f9d0c3e06c936881730c3c01c80b90dd212ac828830f1c8217b470780a3194e0f7c0538ef3011a52ba38cc853074d1ba601c881b11811ad615c83cb0dd21ad438c8039032e26bc8b289d88dd31ad401c830f161236dc01c8197135e277c96d89d88d6b40a40cb86b489fb0ae427e86e915dd1f361488daa8dd316c44719225095645d43748a9d152e0d0c83a8a9a8dd345d43f0819b01da191c0518d0318be48bc9b444af82ae02b405886e90dd6539438284af1d9113f653a84fd15dd1e260ca811b214113f62d884fd0fc2238c9128647061a3bda27ec5b122ea422445142b9857213f43c487cd02ae28ac8d281d08f9b290c3e681d08f1300e451d810f02ae05d452c8a2d03a2038c3c487af0fc21c0c38384ed1ede415c8f18da1255251cc52947cd864a1f3227ec4fd14851b3621683b489fb13f436648fb8646489a46dc039157d21ee01c8ac08ee300e479e8abe8d9b0ae4366877111b60ae48ba887b25c203743f084e911f521ee3f0887b1dba29ca43dc15710f6415452f48fb82ae1f640b648f58fc21904192825c91b748b4470477185721b346cc88e28d9b183c2d888db0d9a00e42559075162212ac9c28f3d16060be457d46cd80721b3458487708fb311a438146cd89da055c27586430d9a540c3ec80dd203d236e01c881b903623aa43dc649223a214e85d86cc90370c941fe42b98c9a0ae240ac12b10291f76031806114391ece0c08f3e85731ecc3ee82b9103629ba427c321154d206e3d987dd05722bb49018aee902b1f840818ae48df317842f48a8e85730ae437c89b9137613ac40a87e101ca043240ad195094626c436e89b706d6) (ReplayFast.packedGroup 6 0x555435e41e7aaaa1b020dcce05044e395a0d3ce59044e381a0c4c0c519890296893877a810b15141094083806e3f5a040cd9b1231015e4f684752709011601e804507dd00b623a84770afa4ada015cbc9178211445ad40278a9e1c6c64840239d2e0d9c011802b13e2309430c80271c661dfc72f82390a36095a015c3671d2e2134707802306ce3a5c0168c250102397c02b8ca70056089453b86e50b7a3c640d385491dd23bc410483ad0f7102063bf8022805b3a5c02e80811c6600b472f823b07523372016c023275e087c01640819c1e01741b380231d2e15dc9d683c501024ec40ed81ff1de23b0c3c58e5f14820894653858d0ea21c741998ef68103008c1b383df209a00b66538a1d19b9008e0408e9706ce3bcc0168ef10002008c612820301061e441f540838406187c12a40239d2e0d9c779802d1de2000465389e3010638cc1b3802319ba08ec9c08e5e80473a5c1b3861f1de600b47788001194e008c5e58bcd215257248fb8e5f010a1b947bb8d3504723ba477083cf07ae062435d84dc81073a5c1b38ef3005a3bc40008ca7010207dc9dc89f2810300b477883671d2e383c04081f303ce2252040ce9706ce3bcc0168ef10002329c01582332b3e1c743738a77014a397c040822080033f1472f8001184a015e9ea8e3304760ec2000c0011c1e00f40138e331f8a397c11d928719b9009e0fb93b919ba03146d7825480033f1472f85a9044e009c61293d51c66079c9ea8e331f8a397c11385a90a8608ec66e804d268e1014777860b0b8e1e7c3d087210b7a33340dc8001095e467a013c543004e1c7438f87510f4a34d42e38ee90c160f6c777402d86ce3a5c30e856d00ae38cc304802d010616840f48206810700b474b884d06cd00b674b836700ae38cc3048ca70ada187477980831c1e156c10285a10756397c0168207984a081c1d683ea805b008c01686e501090eae2dc8d28810b021411680a4805b0e447bb802d018e3ba41d58eee81073a5c1b380571c661824653856d0c3a3bcc119802b2b3e1c743738a77014a397c0418f5b19ba10146a28eef07d6031c9cc8c248c133f1472f89cd1f8a397c1d4cdb9260e08e4770405786ce15b474b861d17962f340ff8b5503b6015c2cf8529016e17f432f83c507524ec21b3cef50f460d9c719824919ba4ebcadf45698aca30941ef83e31dde3ba4abd86090a8e4fc469a43679d2e1e8c1b389f1184a07dc9fd8ca7018e3bbc311825486cf1e8c77a8e0f109e27ac77883671c661cac66e93af1cbe089465383df07c616347778ee90ea218241cb879d0ad11cae1b389b48b1b15241ef83e31dde3ba401889e486cf3bd44f58ef10aca383c2a4884f0f463a5c52c8e5f044a329c1ef83e31dde3ba43048031072e0d9c3a8879d0486163466e872b03e529663c587a2943b030461249eb8f463a5c4f595bf1d2e1e8c4f58e331dea4ebc52c49eb9dea3ec466e88f58f1623d2427ce0f0f46213c778854913d6397c50e8e3303ce29846538a7726364eaa530c3df07c629847774a1d8f4629046128e9703fa28744fd4a41804e1c74373875114ee34d452049eb909e27ac3d14a419dd228861f18ca693d7383c7788549043e04f465380810056029437285bd143a3c62427c84f1cbe56fc74b88c51de9213e74b87a31dea4ebc66e884f26ca551a427c7a31c1e3a5c9d78cdd1dea309442781e50f1638ca427c9fb0492213a3d1cef51d2e3bcc3d189eb14c6397c1168227194e383c01e8b5704064db45cc8ef10f22149c51093e7148128867798ef51de2181c3508ef72b7e013c968807b208244dc5104a6394c62e647bd85291c663ea452c4a639de6383c1198a6d194d27ae3d18ef51de63a5c61289eb14c6397c1168ca716ae3bc42a18a650c361e6a532c79103ee56f2531ce971ef6298a4f5cef30f46383c1138e5f0466477a3cdcc250f363ba23d1cef51de63a5c4f58ef10f4629946128a791c66080c51589fa94f300dc1018bcb179a3dec0278e5f048633747c1943b00f64f9408f84ad1f8529963d18ef512de1e847bb8d351dd229947198249141656fa532ce9703ee1e423d1cef512de1e8c37387a10b7a3a5c7078027184a299472f824319ba29dc653872b2b7929de0158fa08e5707f4026934729da1caa532c96f0f4216f47078027184a181c2d38a651c66079cacf82490762329a532ce0f004e309474b81fd1f7a4b5c6538a1d274927ae74b89eb0ab629945cc8c2494cb3a5c77a8a65040a3dec71981e913f527ae77a8e9714ca3a5c77a89eb184a4d947198a590412013476694ed00f6486c312945094db00cc7ae49eb9c1e3bd474b89eb14cb397cadf88c59f6223124f5c9eb14c738cc1248a0a93d73a5c0ff89eb13f529866748ee894b3092466e43b19ada3372103c3b1040d294e6858ec29417493466e479baaf634d43cd8a0a948338cc515c1eb1d85186e0fa8ec2840f186c1034a1d83e23b0a50ac52703b5282e30393c693e7030466e49f18abe2e624f5c1ef1d8527961cb8366840f15b4103900a83d307a476149e3818e3bba492c87f00c624924e6c23b19b9271615a919e93772224032887e936f256c4b48317129926d671989b384923bd2189c31312b526c64ad89af863625a24cbd57b1de10c4e189894c920b13c4a1348a38bc2228a454c8e500ca22a247fc0ab015e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222c25d874711210cfe185874705da00e483a84a312c23cf417488c5007210f41d089af067d0e8603182e90072175439d873f202a1de482b8389026611bc90f93d708a215fc87483a10c4e19cc20e85db0d5a261a3d1c96b110e25b44b887a3121d24564b68063083a02bc617956519c923d679e895c91a336748a192431031231601c895c918300e44bf8891130e26445ff82e921de1d7a44ac98f132625f4447836b1309213e91991f8909b00e44b3405180a23d7a369c12d0da50afe15f8702810f1bbc3d68086892b128c3b24135892a039409a47d9923a244c20589108fa3276401c89148f7351543dc47cb893a432a3e3c3a7146253c23ddcd950cce363a3dcc8c9059e23423d2c5870fb11e8e2c386308f3b1c0c38692612ac11e6e1d3948729e11e2e6e089d08ef723cc38c889a826f252409b888e827310a42c38063027241f2306c5870c191d4621c949a8e9700e4486473d853e0b1239bc03912d11cae16994808e3f02d40c5471b8a6214cc34446e7807226ba372c0391279194e01c89648c9f00e44a6445789261904273845681cf0ba4a82873f20ae1de439e90031e9a128432084e7213e29442b4921f0d22114c07386530c9e19e41c485c31d6918ce01c88848c4b031c61d461b81ca05c2305c2eb014631622cfc1590c6515a627394688a93128c2768764887f19043e543a9807225fc4be843f12f10226273864109261f42011c4930fb100060528c25004600e4000808907523bbc57b80c714420eda1d4c001014a008c01c83df194e028c51d4089984a3a5c1d48cdd014a008c01c85491dde2bdc0638db9194e06940d18183011248447aa4549984a0ea466e8fb11c6600049d78e5f047a3bd4202871a87530ea400040a5984a00042a48e97014a1864311824f0c423bd47778ef10b3e27ec30593af0dce397c70782250ad1182e0628cdc8b3f3a5c00080a50c423bc430d8c24814b3a5c12a8549184a000405293af1cbe182c77a859f1b71182e00085ad209a49c4312860b1dde464432f80c70bb21afc653807f01124844a0343a9818a030477783df194d029666e85490002029447a8ef4814b33742a48c25000216b42bb86250bfa029472f86e5075208fcaca81de8dcb00041ef86e48e3b043c24d91dc8ad315a4653471b8ada4eb22a4c71b00024ebc2a48e5e8e3738cc66e80010efe3632373c1f71f0615ec298855f038e001c9dc80530dce176431191bf01751b9e0fb85d504a9182e2d685770bf60ca493843338666182a312c5ad1f6d18263048bee82c748bc0b1460b9dd6307c1cd8ee28c1330341128c088b97321c66280c31d1916f600787368b7313dc8b38cd68b532e845c08b408b43382c79745438b9641ca113ce091942089472d41ef9c0639541128c9a834f35e462a404f82061682000c1a70002013c7bd8e96809f3a5c70781ef0002013c7e28ca7034e07f461291f713e5013e0d381ff1de23bcc77a86070b4e0784027800083df069c0008cb90002383c7798ef50b4e07bc1138ef10c0e013e2a1804e844f069c77985b913f6020e1198ca6809f4e94653400180023a5a013c1fb0105000600080270c0a397c77981a703ee089c0278ef4844f07dc302860701063bc2000ce97004e181477981a7044e07fc0fe8ef1184a181c3058ef51dde000465380c119ba101492142279cbe3bcc70782270b5227ea0f7ce0f03de069a2d4c5a9109a3bd22d4ce5f1de6009c0d38607118a3bc2013c1a70b7a18940d38ef31cbe16a42de8e0f044e3a5c0f081fd004e30922dec5bd1d2d013e0418ef10c12013a372c0c1194d18261168001194d16f60d38ef31cbe16f4372404f93f62f345e58ec301063bc40fa8c2527ca013c9f340838ab6020a2dec5a90f22295c30485bd1dd23bc46128ca724f2153411687ba8dcb397c7078ef3044e069c0f789fa8b3f09048b741ef9d8607bc0f8859e8c4b07dc74b459f9de24f8c612418983123052041c5730b3d013e01b804f010634b403d460983ee2e6429393e68b7b4be49f9800f142916e60ff93e10b6b0014b0441a7834e38cc2a48e5f0b6a47dc77a82470a3516d666e824927023bd22a1c5431f8a3d7477a803f00661e6a2a4ce330472146a0d3ca53034e3a5a0f2c1a51b71069e01180391de607941028e0f034e329c1198a3a834f069c3028256834f027471981e5041230940248023007216d466e81a70a92139430495d115ee1084a768b00834f02241048c25040a008c01c8ef303c2189451d92872422493401f81a68b6b38cc30489b2876300f491780ff1d4d0eb604692f883130624746436786ce32a20dcced7018e326a0d3c3ad034e06e41d883990f8e4ea43a541e583ca3a5a0f4cf4520d107960f281e9194e341c01141e9ab4e38cc0f48c250b6a28ac77845b58ab62e622d0c75b0fc10eae04c85ff1f8247dc1d5458d89923e2a2a7c4c924690f761ee88c08a932c3401c898a83cb09542a48e331f8a3bd4779808d25f2029c707803f0066153c61281e50f363bc43128eef018a282a2a4d5bf0c3a3bcc0008ef08a8b3f9422044afa7aa539c9f243cf8b6a17ea1d8cd191a1a089c69e43ad9c963afc1138dfa875715d420743a9878a4ec20dcc1b91dcd0d9e1a595fe86670ccc772839d18390cce1cb83991841084e6698e2a834f069c776420783ae07640078bb883e7) (ReplayFast.packedGroup 6 0x102c578437b91c201540cf834d01460dec272849b085635f405491431f1a2aaa1bdc055033e0d34439887507ba3a1c16c8ab929ce23447df8819228617dc20484c924960dec94343dd80aa0f742c282d91571102e20584190b7e13ac17684bb29461e0c38290032aea4d6a20cc34d08320d3402a833d1d4610ac46e4419a4de0bb421f8e870fc246542ce956e8817102c46f840b00aa067c1a4834d0832027427582ed0c361f848ca84f30976528c3c1878509f71c143ac905726b605a456984bf01ba504225dc05515d510661ee8aa905b2079c741440b8b8244fa1eed4e711fa48e20d0c65503410e862ed8c0483cf4e040f342ab855612e21c0c98512fa04dc447436ba34e1f8219fc9bb058b04ac0308924857719d44b34263889e00e407283dc84033414b018dd080ab098c100803900aa12ac9c28d991e7a2b0417c88da84c701542558d9920ea0fe4100c05509564e1483a8f3d12ca257c17c895c821b261401c8b02815b277c01c891a81132a2409b8a9080df00e454f405580de01549c284751ebe13bc217851f0332469c1e28f3d01034fb4880406f811201bc02a8081205201a41a691a7087a238446f833d11610206044806f00aa1f84056808100fe040c8d5810d0c820aec6a7410d85da098c464941d0f7203b469c408180aa02b4995806f0fc2022403b833905da0c1447086410102374408488970686237a040d2ed069a0d2404040ad80de142417683fd00de01543f0808905da0c1408688e10c8202b444e88f90e3222ca056c2ed1e7a13a44708641067208044778dd10212225c056879d074d080619c8f3d05da4bb421e834d02121dec20e8897015a0e9c381870d0ed249843ed8696821b23843f0864103323742044c05504020224037810d058a40a41a691a7087a4cac79e8add067a292c75d89a2858b043402a8201011201bc814834d234e10f420b932b1e7a0b1419e833f026e28f219fcd7722a2268219ec0a30b8232541ef915e858b274409b8ad2821b0154100902900d2469c21e8089265601bc79e810d162a27bc75d8b20821b01541008089265601bc8148069234e10f479e82ed2ab60432100c055011201bc3f082ed04021a2c131c1d122ca07e2100c07704021f84176843f15bd08063f080e526563cf4176820125da10fc086c1d1014605a438387090eb21bbc08642018fc24cac79e834d06920204072833905da042405181690e0e1c243ac876f0dde42bc086caf108462ffc05880ad13d102062778f3d20ea10f423b8080811301bc02a850905da022418283fc811301bc0448055021a40a40cc91a7087a105c79e8adf159a2b744e58a3f0b0e1e6a086c7e105da2b7c07284e9021a2b82044c0551e7a02241318137083a08043f0902903320b141b58bff13f21d5c3ac87050f561f1c4d542c5a05206644fb89f50cea1e2a100c41d00c60e0417682010e0e1d8c6b784bd24d9098e0448f3d04c62b4c8d3841715aa2b5c2ef8675230e28f2131c0891e7a1f8456b8ad51b7e2b4a044c3391e7a0bb4976907509461f84072808900c61074100870702d2028c084420181ca12843ac90570ede44940998667212902263f080e506720bb408480a302d21c1c3b790af15a901be442805500de0c1449680692052098c3f0406f80de015447a80891e7a257c995841d026e246c48c88c717fe1d643d594f1120d04de1c0841d09f6128408780ad1b3618c47bc86651b61022602a806f11ea3cf444a82ed0112257c4b2858706d618c448e40898942066481487e109ce02244c187a5130d022627d838101120dac4b440898c82139c22184a11322194422b80890da63f42037c07700aa13bc79e92ed20ea10f41a6834908ee11e4251895d00de020635f86c309ae1a1403f85ef1c1a0aac7dc406f92be018c3f08069083a01bc16c8081020649ec09b408186920d3419c8109129a0b24162829d185e01f42de9107040208647b28d6480df1074765405589de3cf4280830b067e01bc02b842f078a4e1428f91a7254211cc23a84771ebe061c0c0909321620152037c06f007223540378039067e02041fc8ac1010f10a45ff875f0de23fc2040c77100df0cfc1858f3d00de25b44b5888712e21e8c20e8bff00c60dac3af89750db6460c8f5894e80df0cfc18584ef1e7a021c0ce806f111a222c43e8abd0e2a12ec6e5406f810e0cfc1858f3d0832105c0ce914108ee0bb4174806f296e0c4419e95f70102260a19ec2e9122225dc429834480df0bb432988c100de1f62043c33f1e7a021c8d384170816021c19f830b05da3cf48d388c5082e128c27782e9067a460ca31898304c22aa219ecf3d07422312043c33f1e7a021c20b833d08172234444888b157a454219ec33f06163cf4176833d11e9021e19f830b09de3cf4043888d1112222c4778abd1e1a102c25dcfed1121021e19f830b05da13bc79e8087067b0ba41d09183062657dc19e898313122aa439d84fb0702110c36843a18ca60e84214836b1181021e4bd897705d20d1439d87410ec2021a1d0c2e91306261c32883a2867f0c2c27790750baa10f4976847525420cfc40695071ebe00fc05980a6867f0c2c21e9075094613bc79e82ed067e167c4ad88d50baa03941d087750e1a05a404e8abf15820fac1b2838100c610742e243a18baa1fa41b2933e867f00e418582ed067e)) (q (ReplayFast.packedGroup 6 0x457425f8ad521b2177e8ca87e08b2b154401244fb8bbe165427d91e906362b1a2fbc039123113ee27d85950bdf19d417680ca89f7177c27d85eb87f2259227dc5df12ca237c27d8a448197032c7f545df8b2a171633a84e326ce1e0480a85e123fd16562ca801315e5165600985948b3b123c8bf459592d20a8c5244563a32a28f2292ce2d0fc112f624c837b0d261ba225dd195157d1246175872689130c8416c958e890b274415189d288c3349c74f84511d51102612a835486f7138c37b4343883e178c712433d86920d1c62242bf945e24c48b9899e853b01544b14265a0d21e1482b91d701ba4c7c7e48abe82db046c37a4095a35203ba009c30b00260a7452380951261032e320833c812b02540658161133d032e04a8055148613ac17680cb0f1e1e0c4128821133e2914517870506564d5c0ca811b1f9604849c3815513f61bb40b640cb86521fd432f811f2b8e1cf413288250686267a04ac09502ae0afc065878f0f023dbc5178119233a4a9c1888485147d0afe0ba91ab29ce17cc32580ab017a14943f0409589d602540658a45205a28ba04ac2ed019646ac2648673012a3faa14ec29d057e259a1a1c11f065206547e5903706f50afe14e80130686102423084e505da058455589d30146055c15f816e88c3539c0b085db0be6274c6018ade88130d0c14e801305da48dc4e99357032a046c0aa86f50fc22bc4051842b16ed0dee0ca893286870a7420442a389d6122214ec01305460d0c3fd87fd2b36243402a8963053a418c4a64343854625942e0805512c6126427182ed085614343c190030d22190423087e08547004c1a182a300aa0bb40b089cf0146528c12c8783097e1c1480181690ad2037481087e0867b1a4c3f0416186564d5c0ca811b0322413c1aa84db24c6093c36085f302c10a8e1a1801305da0dec19e82a326ae055412cc4eb04b10a8e15189d0867b0d340ca89d108560cf4751437b80aa0bb44e7885910ae2bac1959357032a046c0c885c10996136cab8809508ee12b434886c515a21f5c2ed860c8687004c1a1815709d6015414e825902ae2a9c38783a6853b0ca43fa95c70d6e46aca739127053a099c1a684c90bd6435c3f086410ba64f3a1a1c15709d60d0c12cc78f04b21e0a1a1c01300aa0bb45758343012a190427987e08027004c1bd893085a3190416887e086f7004c4b38013110a0dec009849105da528c3c2878d0de2243419584bb0fc2079c25e834d247e40949948765129912f67228e9d047e4654aa6895c8977528c3c1900309c6468ca3487a912991066031841889230154009896288c301544b19215087f46544ae4419884e04ba205c34d1ba10dee00988850026259c0ba8055033e043c00982ed12c6528c3c29057222a248c15189650557093c6cb42a3a9461e1c3d687832006170421586911e56184a0f4c74f294507760128dcc82130a8c14e8c74819701545214013802622c40098a4702120bb421f87e103ba07a4065831106520cac88c90eb1b55032e24280771042032a0f4c2ed087e1f840ee84f3232a01541a4819f090a01dc4108a3d0972159c1bb8a2f08c2197c093873c83bb0154413882903ba561c06541dd80aa20a441384f3069a0d2425c85d306ee40f4230847708f20a8c39e885503ba158a009c0130212102c0f488e10146528c63087830e0a0e9c44b832b172e121424841e9881601541a68349033e121403b82ab11c21394a5187810f061d84382935b11ae236425e91e720ca02a420c41378ba610ec628836f0b2a3ce2065c4f30a0a12e42e98377207a118423b8789236a1b0a009c109026e0dec27280a305da07a40098427117a018c3c187850f1a1c143ac90570de205bc0b480cb097e055c07280a90fc22e5c27989d3025e3faa009cad529461e0c38283a713920cac00941e981460bb48ca82bd01ca07a21bdc05505da0d341a4819f090a01dc15584e50146004c56a8427117a018c3c187850f1a1c1482b86f114b64c7c0938aaa8557465462882aa80271394051861b29461f843c184f30e0a4d6c0b4815501ba4124230847508f20d7c1bb92c10326004c25c413782120dec02a8aed01460154176861b0fc24654568885910ae04dc62984b9154e0d1c16c8d86826f13cc9ce837715b640f409b9329139d0dee02a8aed00aa0d2405182ed0c361f848ca84f315a2018c42c885709724e741bb8adb08c2107406e917a821304241bd8a47148a22c425d8f210f0a0bb421f87e1232a13cc2c2c405147912ee02a82ed087e1f848ca8a4d0b0e3eec51a83290975101621480630ef21d6482b84048977018c6e5874d180e08241aa437b86f6237c57884bb09f713ac05182ed0c36528c3f087830f0a465427984fa86f704241bd88e109d6102c244cab50f061c148018f228817015446e43dd90de04c483b8fdc86f7028c176837b09ca126c215850d0f1a1bc460591cd01a10dee20485c105da10fc6e687e124de46542ce8fee82130ce402a834d033e0dec0848a451162465402a83dd24de16742058a4d0b0e3a921eec3dd081741a43c290570eb21de421584f3232a28f40318405825e1c5a1eed19500aa209c4148a4d1f7628d4a7388d11f7e450c2fb840511d10dee02a819f0692102c1ee837b11c216fc051840909ca126c2158d7d015238fc20cc5db0911102602a8aec87bb) (ReplayFast.packedGroup 6 0x17221a0c0dd0e521f82182c8b105cf178427280a308562ad4ae88787015202bc3d688d922ba3d0446b42b582222702104c2b50412291215ac209148e082415a90690f0240546e18a48856b1714471429f95f222ba104c111053e082455482b506022404594887910ee037a15ace971b720ad412a4209853e04448ec8af104aa0c040008ec30412342a14fc29f09360a8c834878708560a743d68af520ce02a4057858715be3d0456a42b580023b0c8b781fd056a38ca14fc2a311c10a7627280a3085635f212ec11123b105be2038b6682db1044088c0550222258c02a811100260c142854111802604443a3816e8223004c0b6907f022200e4176896512c212642708f2525161e343c383110e8a1eb41a282e705a6248c4a6811f02de19fc32f953f0e7a176ca3b915d12b905b60098305022200e40b6831305da0d043a1903b04ba259472e843e84bb3c9401c896082db05b4088849900722214486818d85d2043c3e9416d82da05be08882ed007226bc1a0892112d1044600983050222256a0b6d18300250446009830514760bb42728111138e055c051816f0e061c147b7878302da235483f8f25158505b645e8abf02ae50cc8f194b31581044600983051476028c0b68ac7022241fc56184e505da3c943c1870502de055425f8013060a063400985d509ee41fc1828ac31e4a1e0480a811b0ca247bc35683110bb6064c054825d158210c440683c52a0e1ce401f910084bb004c83f83051586123c2108d7c82db004c088907f060a2b0c247811b09ca28ec17680a308562ddc2868d7d02aa12fc3c087830f1a02a480a87050de2064c0b480d10622037402e84f723de2b2c33f80af15824ab4863411180260c14088816d031b1d1c565416d80260c1446a90690f061c142728a3b00aa0bb432881a5014605bc0b4816d02aa037407283111586063427a8479208d05ce563946f22ba2a7c2ed8d9c8223004c1828055034a095c6cb4109a0a62a7a07ec3c50e71008e2f48c048027008c02a8aed01fa008c0098af481fb042407e8023148e259c17684e513a619449b38325014605b207ec02302222b2407e811b00460bb40ca8a470dea1f8427089671556195c19080a302da4d9a088c023159203f408d8111032a0c9c8119161053e130c7e5819109b213ec232416d8f021e0c80a87052bb61aba07ec0fd021300e4011896681fb03f401188e112ce219443080df155503f60118ac9004603f44b389d323ca238207ec023148e03f43f08327024e0bb48ca896711c22b5427290690f061e3438286f10146109c0318a5a81fb0bb44b388e101fa41a43c18705250903f69ec89668047008c084801300aa2bba033c4a105d6019a011c29d0046042402a8963245a273a011c10901fa06540b687e109ce046c0ca805505da215c42c896308ae190401180dd04ba053418884ad02423f2c5689037284903f602a8a4300aa2374176805512c605cc30d87e110b2215c07e8489154d03f61768127064e152c1a68c950b6a13cc07e92870f85152e09384eb0b2a408ca978155292503f607e94d4853b042414e43f7900600e443543f5956200e44aa42d187ee0fd406741098026042416889d51492152c4b4431d923a00e44f0409586720252168c2d10bde0c2a168c10905a200e448682ed063a177220cc823103e1b2a168c10908320b4449844198212138c20c89c70c56235220cc4e308322434442862baa824d1220cc67505da1b4c3f0862b093641a41bd87850eb2415c59c919509e610644e4462b912e152e0ab825885a32ce44cf42659672225a084c10900261cdc084801304ca238c1768acb149206544b4816d15d2096432084bf1fd5099600981090e6e004c1768acb149225a4051861b294609643f08785097e1d6482b84f3232a3fac20c8ad6821304241768dc6821319d41768109097a042432886ed0cea138c17688d521020c44a518feb0f061e14382875920ae256c46a805505da09940d28a9f0986049c0c68d93094a106455f41098dda04240c7c19502d90426376867505da042444294a31fd61e143ac9057232a13cc20c895c8213044408484e305da07a483487810f064054801952f23d248040c78321145d063e2ed83110b7e063c1a6862b082e028c12595d083d342ac46641098cea138c088860505da042424d906906f61e043c19015200654bc0f48823103e18ec90085a70bce152a0f4c2ed09c641a43c190032a5e1e0480a81270b2a0d348f4920104960904668924d1c89042619381270dda19d427182ed116209647f581e902aa16fc2ca82d10212064c1a692870d2d1b4646b86d127161e4a376c30b05da1f84369c48f0cea19041bd46d1914e403446b46b7a8b2446234bcdf323f6457a332cd8b0efe483c6f9465382360a54908814889f710c49cf8f83215a3d2c880429f85820b2414f927488cb01dc05d805308c9044602a84fb15da13ec009805502222bba325c9db0072245a088c05509f60444575429d80aa142c14e411189f60442232d5c72b320b22088c05512c6290c23281108c632c4c306c039132513ee30684fb0daa13ec4b3460d8c1a13ec52382ed12ce48dc4e9460d89f6004c57a860d09f62bc408d8195148e184e2a885e10856009471f460d89f62bc400984fb15ea23844b3878f0f0e1eb43c187050f02405417685e123fe))) (q (q (ReplayFast.packedGroup 6 0x3cec8f74173919a06a47634047865e238c14f803583ca037c3c787830e0a433c470838711be05cc27a8127064e079428485c502aa408c0c980692596029403e943b006a011a2e2c4e51d9222c21c3c1e5219e1e3c3c387ad0f1a1bc43c187050f02405409383270fde1fcc272842b070e161683385e10b06160433d91fe870f3b2451980b0865f07943f080ed091e037c08188e30dc62384682806902e60cba1b9c0df0c1d0d1624c90d0868313d43b2425d884a161c97f4253a0d21e1482b849b101e50bc55541e581be22fa0e6d0690f061c143d78af083530c84471417391620bec45f41098072283206fc0df02120444a6d81e4826f12fc17340df83ca073408481370222141c01c8841108a211c4218acb01be2a7c093863904a6056422381a902e62afa0d4c651026e00e4421884702120444272920903522b02129c65120d21e0c7a684e500721fa41b2825324922afa129d209101a2b020d4c4f50baa20341bb84310c061a9a0b9c373094a0e1c8ab91490b8904260f28109026e07340d490690f0e1eb43c290570ef200e40b98a9f157e493c8eb94d7042d06a60f281090cfe06a401c8137024e197c40c8e8b03aa211c1a24109807204dc563813700720f2c8348781202a07940d4884710862b2c32881090bc246b409391ff062219cc02c834483cb04442848137007228ec0f2820980720c0456441cd826e0f2a0dac67f09f506a609b81a9007213941e58ac7141a24bc37d80dd01ca2afc3948216835304dc36a8137007228ec129811106023a5a09bc111041204dc12781a904ba06d412781cd145e028c28990bf154106d61a088b0835304441048137049e17940da8af50b0a06d409b82090bce06a416c8aaa8bcf291c1278111064e049cae3805904ce219c05182410a262b7c56a8435232615040e085d31bad099e133865a8b0b06d447041a991c22aac27293670f021cc432881130352219406f4137836a0824088863b022208240da85e7227a161457a886710c60cac0518513097204dc56a45e78222179c2f7863ba27a291a2f7c111227a17ba30accaf1932199c65945efa0d21e3437884e51432028c15180610df62b7c06494b315a9179e45888e10683090446c87f10681179619583508b0b2384ac188e28a4b3dc40524513917a4e2c977441982220d4a16ac7911f3d05a6051830102d10a8e2f486de848302bc21095e483d30c04a5187850ef21e0c801849909ca1904347896f0cd106d61048111036a07a419592ca83d307a410481b5049e0444834878505aa149418881cd155a41a43c09015240214848f485db0496090454682a3060210620f4c1e905ab08240da81e7849e09720dac2090222142401c81b506560d4437b81e70a2641a43c290570b0a0b6416a8ec3060210422c2ca090c2a28ba289c513060222c2289c0a51dc2397c9f285128a4b47a41ae8aac836b161483487830f0a3d340da8a1b229642bc29241b58b0a08248348781202a19d490091ef0a42176c12582410bca179c54681b50b8e2844a768a0e8b8f1e34378878520ae01848a792ba883328fca768a3c836b41a43c190030c0a126c272837b0d2a18fc31d81b50b8e10643d041b58e4a1c1405181b50da507a60f488e28b0b082407ed4a30f02405427288e31162480429086d10bb603f446c42a38b0a493471c420984120cac02182a315e20a8c10488df0a120444834878520ae1c1c3848aa923ae073406e85ef148a0ab418086ac8e131c1c284811120d21e0c382832b024e206402c8a4501460c0417381690da6055406e81c1037e503c0c992870d5a30fa383c111065609541a846f786562064a6c91428da70ad40b445859d12092c66242a3841210ac1958043156a1e143c690570de21b4c1518a4701460344031858515562b5492786eda32a085a2c2c78d0de20cac0218a47016202a48a142a3956a1e143c387ad0f063d3415190af042e16141518a2f1f76158a2c2c32b0cbe049c37685db0bc61b1451f84c928461612376d15d0ac51b4e195804305391ab65cc8000839b41a424d8655039918561808614839b1e143bc82d9227215fc0e642098a120822257c1fd095d058e0458162889f113c96e406d96f201b21a0c34120210c5e18b8f1e8d2f0444633417f822205fa1fec11107f919f608891da8c57044492b45ef8222501a2f6c7e10fa1177683f8cc68b8b0444864454b822209ba286c055227913ee088908e8553044415442a582220a92186c11106190c1e08883068613044418444b782224c92244c11126d9120602a955688e30444a05445782222caa21fc111090109160888244882327ec1278a3a839b04440e6435d82223fd21a2c111211501b62f6806c854f0444153434196f2377a0a0c0350281004e00982a8855b0444156430580aa3b82173c4eb26b50a7647082a311610826104829d05ce41a43c29057068a2aa4182856723ae493c1a08b18868b0c9c093811123b2095402c95c70c72217c79786a0860b41a43c2865709f2044c24d8781202a0c8435784b708e20d7442d80de85cf237c14ec20905ce0d14834878d0de2126c524842b053a573405480af00c62b847a08ad685cf0c14471429f89ca0b9c14f4345a0d21e0480a85e123fe19f433984bf20d21e1c3d687831e9a1c14345811122ba10ac71f85bf21921f843f495d90146) (ReplayFast.packedGroup 6 0x21144208ac90dd22b0c0ad8feb0f6e126432894a3219e47a422191e102ca1e043c1878509824054801877924021a3c33481e90b561594023854d0f3e1c043aa825f0ea5033e55f95e91581025e01385b0812302bc7b1407b80f60522039c309000101ae256811b065a197c6ce82c9023a046ca3c8073029d009e013806b02c200d2035c0272b06024401a806b012e1f84067885d107636b443140cf832a046c9ab84cb065619140c8409781da06848ea842b155101ae0358133105901ae01a81950236009c195819126ae132cac1809109ca01ac52f8a7314e2528c32a93870f0a1de432285a50f921f82035c035032a009c1958418804f01ac0138091006a06546d58097059e0b841558a08812f297c16b82ab13f901ae0138091006a065408d8039022201ac8428dab1b72093c2a88d83012e373c30c861d16aa37346e58d71045607ac2084097847a090c6b893eb197501ae01a8091004e065408d86f50fc23c9408887850ef201ac5568af50caa294416b8b93143501ae01a8091032a046c37a87e1004e0444272806b0b3a025c5c98a18812f0b5c6d5406b9e4a1e0c8018aab0cea19043478595145d00460a4807b00220ab4598852b04e2004a013c035032a055408d8139004e154418880912b1236ac6c18097019e080c0fe82951ac205ac1448223207201aa067c097006a06540aa8dab0622562408d81510292129c8e987e10ca6517c63080a3144d025e01a8139004e065408d85511b0656ec37a90ad0fc23c943c686f1012e01740fe8ec1019d025e0a48c0701ba1edc04b8d71047a08ec6e78cbb2b924a1c6f68dc4812f07fc7f3406b84a62892013c0350272009c038806b00ba046c0ca95bb0122141ca2e81d90282025c14c8a7103421f842539461029a03d40108af315a64a74328920b15b905060ec8035023604e40ca95bb004e01c40488507281a149c2bc857b0282053425387e106fa0802129cdab1b3e0acc6b84027806a04e40ca811b02a2129c0a495bb0122076468b91d304160c54298821d004e08442b69042804f009c3dd8d8683b300d40ca811106ad055601a811b02720654add81910152055402e80cf0dde1e1c3c740cf8192033c051842b084e293a0aac035032a4ddc0aa81d905da0d4a0ecc035023613940a88149091a03747f1413984aa04e40488035032a046c0ec82528533024404b8aa884a705440a48f51094e40e42d18d1703ae0a6209cc255012200d40ca813903b34f9402e82528273095408d81951ea2168c0a4850902720a840ec82998c0228246c3866f1ac507665aa81d727d615145fe4139829203cc07b811b02a211d41538697036614cc29c853f1ab2076409c8fa92085094e04b8aa9226a285a04bc035032a046c55a842b0f1a4b1c0548d63053208ec04b8d7280f70534256807b006e0ab209cc11b027107d60a587e082d7525c682415f97e232640fa8cae8273062c9e183bc826706cc0d682a6812300d40ca902309b646ac01a809104e604cc52e87e082670654193812110e2129c940911303fa0d52048c035032a0c9c04881e5222606541939378812300d40ca811b064e064405484c30242571c81180e30d1604cc4388053027242d40a5809106b21fac41a81a9106d04e6272803502660c9c0ca811b01c61a2c0c880a9204605543f0848f1e4a1e0c3828f4d027203740b5845506b629c4051881d035228b209cc19502360c9c0c881211f96571c0a6943d04de14fc81b815e826700d408d819501c60c9c0c8902302aa3f2c09095c709ca41fc33e81390fc204cc79280dd08ca1e0c05a870502d6028c41241e5832a05b209cc19502360c9c33e80f7026749d40a482c903fa0952071c32701bf0c341a94035806a00e406f813301c6139417194d31ca2056403184ba826700d41e540df86e600d606f81332b0601fc01a81392356094a09cc03501be04cc09c906903ca03741a041e5ab0607943f0807f09e60a8c99343418f0a415c8eb8a5e854711dc82341e5a0d21e1482b9061249e4ae209cc0df21fe04ce09c803509361394834878520ae04cc071880f155a2d3417187e11ca24654a0f4133806a41a43c29057027204cc06f8a5f0ace493c53487e1094a0d0209cc13302720a8c01a80e3064e139483487830f0a1c1482b8fad2596038c0f28f9b13f50b7e16f806117ed04e601a813905450ac68ab86a6827341a43c1870501c607945228a49169a0b8c32881390ac61f82151c133064e0ac415b82a2865f379c6f28ca2856f4b2c12782b68547037c01a813314ea41a41978a270a12028c4fe85130a4a0a8c53485c7015252b2197c1f9144d0ac601a813301be29d483487870f5a1e0480a868b14e210ac158882f10561612158c42b20d21e3437880a30162144c05480af295a29a214fc36d070a1b32099c29f15ea037c01a90690f0a415c53980e3169a0b8c3f0813300c6212214fc03501be0a7ca178a74853f50bc834878d0de21e0480a852123d2480453585db04965534a768a6883cb0bec94241a98f1e1e1c3d6878d0de21e0480a842b01621612023c78f0f0a1de43c19003093213948f086410ad22944334868f03d20ac42b285470b4e1e8422286ca806b00d4ac181e5008e23840b9cda31199011e01a80df21fd00d602388df11c60cbc01a88cd03ca0d143c782cf11c21e0480a81730622)) (q (ReplayFast.packedGroup 6 0x10ac32f832924b654fc53585db265e457404e91f114d102860ad80a1052e2bd2050c15b02ae028405882ff00e60594471817b8f1e190c253878308ce3b3a0b2cb3902b502860ad80fd014105866988d5682b703f403984f3006a274c4d682ff0f1e50bc3218783112e06ac76741378d522aaa07ec0fd022f1a4c03940fd81fa045c0aa88e0822f03f401a89d281fb142401a81170222056c07e878f0f021e147b7905729d644640878311222a4b2c83840fd82ae142401a819f0222506c09b834f049e096435b80fc82b7142401a819f00e6045c44b815b232a27220add0690f0a415c088803509ca4c7c37d89bd132a093ca0d834f0db227520a7c1112835045e03984f321ae053c08b81558936043c7c44117853a237a08ac4250b0e43b424c83dc8143028453a40cb819629a2067c8df039a29c2065c8d715aa02c6836906881432ce4539407380e61f8405080cb01421f840018043062202c2065c157091e139428787831e9a1e0487a914d14e902860508073800601cc048c111227901ce03980030fc202440218311014202c624784e50a1e1e047b780b081431f8424784e50a1e1e0c7a690f5006a26b2048c7e100e6123c272850f0f063d343c08f6f006a43d44d68e1514e901ce00187e1091e139428787811ede01cc0ab8091251a028c8a680cb1491024603981570fc2123c272850f0f023dbc00180cb014201cc088842b0fc2123c272850f0f1a1bc428492bd265e01740b380a480e7044400192f30fc2123c272850f0f0e1eb401a84e5133e028c4e889d5085601cc83380910152161c4e58f411391032e94a8042816302aca4140a1a77a2bca001c7e114ba000a04fc6550f91011e16b8ace8007000c3f0848f09ca143c3c08f6f008e027c3548a5e813f011c00187e1091e1394287878108d243fc53a40478006033c3f040038006219c065815709ca1f84247850f008e04cc08887811ede02ac23486a902f62bd45558311222e197c04f862b18a64b2c35f94e70a4e076c26484d70c3e18642da83ec813f000c06587e1091e139428780ab23ba045408b886510c21e0c3828157014204443c686f10a1200e4578842b257a02c4997805d013e1b1c39a83030001000e3f080cb091e139428787830e0a0e9c3c08f6f006a0afc3f0848f09ca143c3c180cb0e0a0e9c00181551492539c2ed85f3180628fa001c7e1091e139428780cb0f1a1bc43c287790f023dbc0ad80ab0d524774554883908de045c08a842b0c8247843e48669265e160c001415b8196011c3f0811f091e139428787830e0a0e9c3c686f10f0a1de452290b308564af405580dd00ba47747aa846f0f9228f20aac48f09ca550428740cb806a274c02387e1091e139428787830e0a00d44cf830105ce12fc065414f806a05544cf4047829e1f842478f2502b622fc3f0848f029e3c940ad88e10fc23c94247815b0f023dbca7581110fc2123c792815b0a1200d40cf80472836238a0adc78520ae1e0c38287811ede055c072810f23c656ccaec414f8fc2123c01a84e50a1e1e0c7a6814f2942274a0aac0350909053e01a80e5112d05067b78d74826f0c4488c88e316722382067c0351721033685788b080d70b64999404784ca00d601a80cf00d6011c01380391086211c5658a6700fe033456085f324622a7c6d18ac909ea150c34f4035819e1a4c01a40cf804e033c09b8141230600e45618a9f0342299a0a0c137008e009c01c8b0b14ba2a0a09bc06b0222033ca6d8096819f009c01a803915862b24a5185990f06299c3828a3b041204dc25e40cd804e108405780ce80e710acae8406b804e00e403584bb004e00e404b8ac7006a01ac55a87870f5a1e143bc915d0bb6367454f865520f60b3c3498a6680d7009c01c8ac7012e2ad43c287790f063d3424c8847108600d456190f514ce03340398abf00d603dc07990591e8101ce0138039012e2b1c039867f156a1e0c7a68ac321ea299c08884e521b64852066c0730d16009c01c8ac7012e2ad43c18f4d15861e143bc8499006a13945608141072201ac06e8455156a1e3437887810ec210ac22c85e3015e09041e08e3f0b9203320a0c02700722b04563813985f22afa039c02700722b1c04b8ab515861e1c3d6878d0de21e143bc842b093200d42848ac9168603740358abf0272161c85c83c500ba49a4039926728fd01ae56388471086046c0359477153e44ec50641398dd211047874097808e025a067c4e50072578c51d4047804e00e40678047232a2b0a023c0cf004e00e427293670f063d3442186ab008e211c87a8a6702722b040a0811129da13dc40685d50be20dbc1584141804e00e409c8ac1158e033c013803910861aac023868b108a21047a080a9035104e62728090823b0d949a040cf804e00e427293670f0e1eb442186ab008e211c01a811d02722b1c06784a709ea141c1e2939d0baa10c41f686030d9d04e655f8427205d04760138039157e13949b387870f5a1e0c7a6849910861aac0238ac321ea299c08e80cf158620341b28f7d056a1152067c02700721394067411d884e40bc5634047808e009c01c8ac929461e0480a9201006a009c01c90cf14ce03ec3c686f123d20c4424c8847094e111c08d84e522fe024412585e1153e2b04563826720023e447dc805d09e610c4ae5918a808f009c27284f90072) (q (ReplayFast.packedGroup 6 0x13d407a8509033e0d5c6d58db904aa34940f389fb05d622c20f3cd8303ba08a411185d118c24fcc6b0414f80e600bc83f84f5096a03d48c8812d00e6347c3ef412d935a0a5c53a40f5805e464407a814f025905ee4b28969121a2cb4442412d925a0444284812d0f2238dca628c830fc205ec16f8884829f00bc07a811100d203ac096c931125a01a407ccd61036e248a07ac02f00d2044403984f50de603d40a78dab097e27ea07ac02f00e601a408882ed216a129c06e80f5250203e4188834702f204b44cf40f9823e03e20f2c3112b11056e0db93de829f01a4088817f2746061490891f2825b044427a86f30cca16d48ca93e881f3354c160402f805e0c0a071c2351d55037e1708651218a38041df87e081931df40fb83f081630a446e8404b894e03e2017c0b10d16000c49880e3064e1a2c025830d005e4b2c37b402f8d1602c43f08003005d012e345814f0c0a038c06f80b10fc2000c0ad81e112d242cc3208f250f1a1bc43c287790f06400c3c09015091e110c27184f90cea22143289201256653ec347812d0cd204c42e182350eee032497782d100960e0a0adc0b10fc23c943c290570ef21a2c07180df0006079c442414f8d1602c400187e112ca3c943c387ad08562d242f0896881bf0c9c0ca80de81c702c4345800312621424071815b033e053c0ad80b10fc2038c792878520ae1de4088868b000622140f282b3049e079e320830912450796345815b0162000c1ee415b81c6044405887e10d16000c0ad802f222e197c194925725961afc36186190c3e4f442da858c805f190479287870f5a1e0c8018f4d09c61edca86802f12ca1fe42e0868f1b52485433b86790b02160c75a415b81621a2c00184bc81c702c43f0868b000643fc0718f250f021e0c7a6844508d21102071c0e302b6093c87f80b10fc21a2c00184e31e4a1e0c3c686411e9a400c37887b72a1a03741b2947903ca348c17e894b128219d432884270d1e409ca9641e59e4a1e0c8018781091e0bb4a8a837b123a25fca7f8427130e10c4787415ba1fe02c43f0868b00063c943c087831e9a400c32087b72a1a03741b2815b08160a2c48484691295056e32084e302b619d4a8a868f046208d41158c8b1be20eb4721415b9256252c1708e8481c743fc05887e10d16000c79287810f06400c071894712122e544a540e38c920bf4a9c8486816302c40ad80e303ce0794058815b064e13cc29282d528790796058815b03ca009ca51878520ae248c13388848163038c0ad84950222094c127862b01620ace28482b312d1094e05884950a12067c49194371109056e07190ff0d160284186815b049e153434580a121fe12f20adc68b014243fc2848253064e056c889454d864e056c1a7454585fa24f22a1c0931f25130631e84c118890f061168e4484cb3a3c7ae8dd681c70f04013868b01c60654279919504ca1e144428965080a257229fceb71bad14963c8903c8a43156c7b64513a34240f225fc2e111590f0634584bf0162138c34580a104ca1e047b7876112ca1704486842b07823ff471f84c3aa52257a0d3cd791bb2069a260c08d242112fe0508930816312fc05890fe897f125434584bd8a12094a25dc5c124291286ad782c681f303e4a3e44958d160282248c67506f5121ea8a89908583047c64982c0890b0c9448643af8bc210941d743fda06a0ff48ea446780aa092c4b1446589e62e7a22cc15724a64c821eec3dd09c6259a1eec885121a126c287878107ba25a2222c9090f2a21f2220c8910f2a252a20cc4e516790ff6554842512a10f765ca89648533055c18f8299210d0f0690a895c877b2534896895c870f02ac057891285bf03a416f4375a1fa27221b9c027232225a2158c2b10f010dbe55d802712b10d7683c869686b7009c442435985b2046494d8bfb0e2612543f04345894212421a0c31106a50c56194825e86130bac90f9114860702844b342e785b22532171d05f20721e9a15fcd331d8650fc69d42b597ce2f5c2288b5e8517443477b828b1a9d0ace0cf86d9069d0a9e15680d9054d056e0ca815a856311a44b44253921a094c4b442a38d52253214ecff31b410a661ae871280c3018460d4267856a4aea132d403260210ac24d888c84a70c94129425f80aa0d4a12cc2d7039e414c19083752bce1f8a129c96912c647a44b3424b85da0ff2120c5e11e6d080632a873283d335c4a608cba83b325340ec896683b7028457641d992d206a498141cd92d2258c4a6919b1219056e442896902b624f20d5c94d03530c844b4417b8fc205ec0398999140644c4455417b90fe24ac48f8b4d124d05ae0b580b882e730dc616845117f105965498a9b05f22a2a0adc651237223c20a0c015173504de180871881fb05ac6dc40cf85424122065c3e7043e0fa2058c0fb094e400408f84470a0a445c7e1940f0559028605880fd014201fc0ad878f0f023dbc8d58136816301cc27980a101fa01fc0ad80b12356032c17f878f0c8643346d187810f063b3ca7f8aa301ba0a8c93b40cb82ae050424340b18142056c0ab80fd00e6059417f80b1019605ec0b940cb81fa028403f815b00e613cc32f83290d8a032ca8180dd2025032e2ed8157019e10ac55a91d10f0e03743d68fc922ba032a0b2c07f00e613cc2728a71156a1e343c386f10f5a05948168a5e82cb) (ReplayFast.packedGroup 6 0x1f84296800d003e050408881071066072c87a80ed0ede343c0b887d504661a420a0c0cd002a000c43a830110623bda00ac26704a6003429d801b014e00540a0426784ce1ff401a885884cf090403b84f103323e62120c2410ff9094e3fe82410f3201cc2788858848300e44234015843a01dc1b18361002908361cb8c2883d31e3416d82f321dd005673c8015082a185c30f80cd001a14b40e88c650222072a0f3c07301710796a9883e9086217620e8ce91019906d675e8dfd044639320bdce971c8a08ac755416d87be41420adc6350199042639f8462819b05b4066893102b6042401c8a4702f628a46e8415b82b6290a0b6c64d02b724c401a899f126200e451d8027145e3f3449840f5859a26a2066c0f502b6033407a81b5146a05b445b8931053226920dac931036a00d47e6899e836b24c40b680350f1e1e0480a8039147601cc06688af133a07440da94091471074601c80a1147505b64988039147603d40e88a4720fe05b20e8c93101ea1a2c01c8a3b0142290a0b6c073148503d649880cd01ea24c401c8d99147503d651780f503a205b497587be82db074407a86411e5222c2066c93103ca033401c81e7147605b44cf40cd83ca24c401c80cd03cf04240bd40cd926207940e8803914760c546e480f51492194406692e1095603748609075148903363208443093a13fc27588b1019a043c0728f810ed60e5478541e5926200e451d8027148507562718f4e82f7558c51d415382a610020bbc4210936557c88f415b926200d452140f581ea04260ad8177120e1dcc0844177971e042608481771b92056c0cc88b882ef056c0bb81092656267a084c109147505de0ad8177135642240bd417782b605dc0ea86dd134d07560ad81d503a2422451d82e927f9075644981d5211228ea0eac039110105de0e88587085205dc12088ba82ef056c0e884ed02ee10143f18dc3135606640bdca3b007224e20bbc1d1094613b486182f914aa194420287e320b5056e0848a3b02ea128c276805502b605dcac083290a32539c1a890a90c3e4e0412a80ab19be330c11c89311162291465f8ebb095e07fc3a88a3c82ef29240bb8157243207420bbc1091476074449c86750ca245d48fe888082b7042451d84ed2b0224c44588a2f063e0d62084c039126103d63f08a3b007224da064d4b50192386c1158de08193088c1188e6e80974644025872d0ff502fe0848922809719fc27a865f20e64a440259191017e16b434f40bf894e02fc2a083071a3d012e02580c90cc214cc08f907f01ea056ca2582c703aa09520add47904a903d6025853700d9012e02580f504a20322025c0f501921984299804b023e129c83f815b069605dc94084a12511056e07a80c9094e111c08f8661059256c47e1825500d2056a0bbc34b28964a2207ac0c90cc214cc08f907f03aa016416380f50696512c85a412d807200d456240f58cc2047c0ea82c7094e111c7c8853320fe0c1c07a957904dd03d606482570b22198408f81d5058e016483f919903c2129c2238f9101ea1754096815b899a4042096c3690622129c223848b06fe15d427a84a708b6095c2ee86a50c4e19cc20b83db0c6a104401c89350f2e24e207ac0c904ae07542ee8591041e198408f82c720fe46640a181e881bf55b475640c9823e129c22380c91f8615cc5df8be90cce2f72064c0c9023e1984299907f05920b1ca2590b506924f140648661023e0b24299907f058e512c85a8349094e13d422d8055088e3e442b7848b0aea18a483982f5030e448c8718e28819319842998531023e129c83f84470bba03241638bb30ade08348cb84f5262e375c1f18b9e81932ecc7e1404b823e13d402540b1816208c41178c5a8163312411a8d5c80c305fc03080b1004a31146ae8dbb049e056a058c06127ee18f41278d1a80c30d1c3e0833c805f08a468984511c79009e01780f500e6037c0138061232214240bb817b033e02c406481e51b720bec09641e5862214240cf807309ea0d5c27d824f0ce61064822837513a10326017806101be03d40398509004e05ec0cf835301630bb4088817f1b5656241888355019202c46b0417b805e018407a807320fe129c0bd82ed00d24a040f2835503fa0b020bdc02f01ea01cc2ee907f004e46440968d1f20fe1f7a0bbc02f2322009c07a80df02f627540ab84e501462b5c213817682f700bc8c8802713aa00bc06f80f50f1e1e0c38280730146535c9df40f5805e46444b4802700c200bc8c8850901ea067c155817a81eb009c4868061090a0fec234895f0f023c94a9e87e112ba129c03a829e81bf24c401791911492009c272906b133d009e0138931005e018419382b7004e259401380df01ea06540178061024e0c9c15b80690bc214240f38193015222142158cff0a4638fc02e82350001079e8aa85bf144503d606f802f00c20c9c15b8127004e2594309893081bf0dcc0174061805e464403080df004e25a2030c0df004e00bc07a88b51262009c442892305d601846d58c6d220e01a410c8c991d86053e1148e5281eb037c013896501be03d4013835b1e4219443c28779068a248a07ac327032a102206fc0f5005e46444b4890d01be22142428b2e81bf03d4491814f005e46444b481e7127a06dc06f41e7805e4644486907f0fc20ac4792414f926203d60a7802f00e6))))) (q (q (q (ReplayFast.packedGroup 6 0x36640668af30366070c0ab83a70e063dbc80a88df23c650cc90080a901c22b720e1c055019a0c04051889f1e7a329c3e689e683670664066830104f503e6066845f01f105c65d08ba704462df20b0d38f1912087c6f4415f914e019446b4141984a30441148bf08243033409e81e280d305043c881210abe071c0208c83000e4fec03480cd0fc204f4017414184aa1754090c0690d4103fe1158e3a81f31f84076c0ed1a4503ce3ad8815045235ec67984511b0100be989802f1a4503b62308235191500be0178c8a81d7378c08b81cc80d30444034806101d603b403080f300d20444066812101fe2d8c5b08d5701f218f48db855281f301a406681f901f237d46784121819a09ac134922f0aa503fe0308069019a07e46c282851b2903e603480f90d36058c25b8b6b1f4d03e626080cc81db018403480cd03f2044407590ff004e033412580f881d703349b58f8518863b62030c06101d603b4066406181d601a406681f90222018481c93a280c303fc29c853301d601841a3806902220484160821b03ea34247f7412181fe14e4075806100d203340fc81112746061410e81e481ff03ac03480cd03f20444a2593a281d7018408881c503865344075406182223e1403480cd03f2018401d93a280c309540888f851ee603cc03480cd0baa01842ea922f0b6a2e0c1a38069019a075c40d40f380d203cc0888141068e03fc7c280cd024207e20a0c0f3022201a40a080cd03f248bc7c2826901fe0a0a0a0c02702810486090816081e703cc0348111068e048406680eb01db39240fc40eb80d203340fc81110f2234449b5906f1c6e53140758c830d3a05c43f0822d188203b4074815f10fd03ce066811103661e449b594c51886320c3f080f308c106ce03481b3019a1dfc31e41b380d206ca07fd22f0076484494380ff011656b2090c121222609a2177c1f90d41000e001905885c7000c2d0402d800600b2170c00326c50b7e001866c85ab000c7dc42d1800612e2166c00322910b2e0018aa48587000c88442bd8006566a15cc0030b1d0ade00194168567000c9e94129800604a2158c0030d310aae00192b0853f000c94f42998006455a14bc00321350a56001904a8517000c797402180060082144c6750ca2190416187c8850f16242c58b1684f701546dc427589ce2f8a0d7c311035d099e297853c84bb11cc23f815083cf033418081e684a70c042a242418a7e033200dc273003508ce17e82ef12e50886110815a83eb35fc066416183ea55f40b041f599ee33e413b8cf083e32ea45d78b58837b39c468e84511cc900c62aa803103e20e5c95181bc83cb0d3403d80cc8367154c066418f83ee4fca008c34700220332041c0831c1e31bc11a8e1a8107063c0418ef2831f08c40c741afab1206566b082231b05063e1178cb0816302c415c40f3831e390c07984511a25063e1168c8a82e305c40c78eb1050e3b420c7c171052609e475c417f80d20c320b8cd491a5e09ec69b414b82fe03320a0d58308cd049602a903281e74f2463d40b583ba033203dcd831ac2089463040778cbe06bc0d9832d024e0b2a00ac01500721fea00ac015108501c66eb80cc802b005403880cd03f206b40d98e4880e30c3400a4019819a06c40d6800b0032029c98b4015905a06c40d681b300e2005414482751bf101c60d681b3205501ae1928458808f13249a1401f845e377200ac0cd1c023b0c1118e5280230d2c0d3400d804e25340ca80270236141c00695bb095a09540238922801b25940088027001a25343288499004e0b3c00a825d12b9005616786ab096225740d58670801b00343f0818f127900360088651004e138400a8965003e24f44ae825d05ae0034491401f89c2191c1de40118a12046c013801f00224cb41b7899112fe01ac4a582cf04ba137c27081f480d7001408d90ad01ee01ea008c11b004e560c03590ad01ee0042035c00302364d5c265814b0fc2560c18680090016001c0138269127a191c1fe80dd04fa40dc83789291e25007e013801f12d2046cac1832b26ae0c347e58121099624f4134806b096a0b8a035c003020e39d413e90370385007e001811b0222063c3f0801f2b060cac0998fcb024a04841a780b504aa47b481b80dd1686259a00fc003031e1f8427081110236009c284932d06de2644404897f0b0e09747ee82d70c8224ac1a18993242a261c00f85bf01e6455438f401f8236560c2848149029a01740388295091a129c3f084e1003e4b0c3c287790eb201ac006899112fe161c90a83a50b7e0d94879406b802a3a0449e401f882e47b427b9318802b009c4a6400d832a04445c9811b2b76009c32886ab093206ac4ae83af12c9000e3fe8003001a13d41af8b9f001a000c1af801501ba320a00ac01f002a00d41208027102201ac3f6401f802a126492880cc80370bec05c4015802a2162006c00d0036029c001807706be0d8c29d852d09e6079200ad0f9000700548e48002802b000c29680150a7617645ef4003803e000c0b887ff006a05040d18dd082e300e43fe4141803e000c00a8039057a1904436401f87ee000e00188030a7614b400a81410bb2007c00180cd001a006c05384e300ee0d7c1f5842d100a12ec4004141803e000c03b83612582009c3f0880b0b3a1fda00fc003002a201a001c0cd002a000c43a83011062) (ReplayFast.packedGroup 6 0x10f48d38053016604dc79e80190c3204ec06683c7234e0f2402a9193028e2b8c110414787924be4064413b8c320fb41f3803f028e0df209bcf5f08ea41d2059c0cd087a011c040850d0cc6014c79e805501ea172c3e28188812f2e845d3822b1759014e06680470a1a020433184ef087a015436e8137250e014ca1d80971e7a4a1c0ae82f1078e04ec07a80b28277092c01c833e8167087430440978f224e341f54053808e04dc94381830302061c36e80b30a1a020433184ef087a140409d85191e7a11cc23b922b02ba0bc42a184d70176014c07a82c900aa13bc21e851908e60784023808100321814280815302b61824310861907a6025a0a9cf3d03c2011c0408019087a181402a82051efa0fac30c8c25012f01540dc89b70146327c6528ca1012e327209dc047026e061c28680190102015407a92871d1226c40518c86826f011c0c080b30ed904860e892f900e1043e01c830105f62a02059c43d234e011c059843d078a4e7c04084ef00aa043c005812125f2484401f82df0896431c31b82a504fa05e2090c3c509de10f402a918b07d204f41b88f7d262e186402b410f878a13bc21e92871e7a0572040c19925d9011e277843d008e0f1479e9075234e11d40408f5e80a30f14277805080b725f401c8afa808f14340238b9d017a016c00c84ef087a1434591909719ca107458d405b8a1a011c5ce805b0ca2043a02dc05b008e13bc28689df13de560484b88a1004627a2087c4ef087a14342348703021e26140868157019a56041b580a32bb223da087c3250bd2054c359405b8a1a011c5ce80190672183408680ad279619442f481532999011e06684ef087a14642558f3d017a0064023805b1ea6034c1b5864119ca043c20e888911e604dc44d410f911623e409b889c81a723b447388e50cea1944713405b808e13bc21e851909563cf48d3859f01a619040b48387017a508403e82c517e9011e277843d0a3212ac7d792ec803341d497684ab00320ce40ce8047003200e419c84ef212e1b5c28682e900b625f4086841d015e30141c685db022636744ab405b803210f427790970dae015402d806585ee033202dc0391dde257420e895e808f006483a84ab0c65006683a84ab087a469c27790970dae143400c8159008e0394066805b26560194033c64102d1019656a8adf0a6a274a02dc019019a028c0239075095610f48d381590a1a082430d8ac8808f033400c90750956235483a84ab0dae1434995805b11422274057804680b741d4255850d01562384023c6d7265641d405e84ab087a469c0ac80550602190466d4019a0ea12ac4428019008e41d4255843d09de425c36b891512d5011e995890c803341d4255848d09de425c36b843d0a1a043c02d836b0702139c3208019008e0d9422987750db6248c033895c808f41d425584ef212e019423b843d25da469c02a8121245e4e5c09d83e7008e0f2435f92f90696090209dd3fb055904868d384ef00aa0bc41f583e909ae1afc1a58120803310f41b5810f20ea12ac28686d709de425c1c084e702ea02f40558641091a11cc02a8501049e4b2c00c83110652549438887131e9a415c22983650392030402e82e7027507263e285b502c6082c0e492f907920f9a02dc17520ea12ac0ce92ec8043016c01041c98ba63e9c16882b30d7618b2061cf1d25f101962868055019a019406188831292247c17581c9127e0bdc76141c98a1a01940618949110613bc21e909706d601f432082c5186d030e0e4826280cb0334277843d0a1a015406192ed212e469c0cc810302b2019417d929680cb01f4134830104d6039445288c30c820194611426b8c8234fa134c9b9140e182c46440c38392143402a86dd0185098e02a87a720be040c06c934e8187040c01c81591612030a0e4c43d03923e149b583ea826704cc00a424b8fba22a2116cb7d174e08c45d640cb89de10f404c80cb045a023401f80a6845b0264277843d07da04f483a84a909460bc20ebcc25186e1a3461940c393fe34e43d38263127d030606080c3185d034e28c80d30a3d030e0618bf2818303040eb421b989e36241178d54812f00a404b41f9956200d44a741e580aa0792028c051109e01e2028c04d00a107d631b868883cb050c0d240c59c92052a061c0c317d9030606280c083af189466541a1937e068448741c3819a4fdc012416981ca42547a481688297052c08881788367126424841798c1e24f2060cccb0182323207fce8901fe3a62000c00117323a5a07ac20901e904762858962822f157c7ce40f592b60bdc4b340978a8e0e5c2b294fc80e725942f5806b012e27442f580cd01ea0bec538830100d601cc0138aa9022e41fc8cd8b28822f17ac035802715522bcc79a88de81eb17ac03580271552047407a919b25be240a07ac0f514e217ac08b806a81eb17ac035809713a205e42f5806b00e6009c55480cd01ea06cc59483a70e0a1e0c7e4953d163106ce0ab84e50366033207ac5eb00d6009c554815702f2139406680f50367481c3818ec881eb17ac0358073004e2aa407a845d120505e62f5806b004e2aa406e811d02f20c8c579411d8bd601ac04b89d081c315fc08e406b92ca0334575801b01c203340518a7115e22bcc91295b711be0564072806b13a2066463086eb1a0901ae07284e9019a028c03540e195d6)) (q (ReplayFast.packedGroup 6 0x33c094927303e2028c44241f180aa07c410480a3040d082602a85c11de63b4c18082e683e32aa416c8213046a304a0e1cf3d0d861af41a5854f20523df2083d31502be0154083815a82bf17647ce86870d79041e79e84ef1b324c540668055020e0d2c28f83df0191041e35f86c30d0a0a54158857704aa1f1410740c1818214541cf402b8056057a075c055120900ae4cd953a804b0bfc4ad4021888e00ac3f08105020e0084101827f25f10086083803d0042009402a8111279a0692012c107019a2d5c07584d3098a1a9c07a8bb48043041c06680eb17c200840124107820a111c7be944701d7111c0828f7d09a2131412b862307d2095c310847d08f6134431186190abe111c0828f7d035a112c262818f0afa0b7a046c1311ea500ae083802b13e2111c2268041011a070c23e847f019a513c150818703ee0b1c10281e119aa27c422381051efa1354269844b08f645c409581f10afa0b8c10480f5069636649bb86bd01d62f42104cbc116662f0c5c68049005107c666a84d3098a16b430c86a31f29070e12e8100811b00ac0668187011a33545d082eb179502360fb820508f611f40f884488057111c226802b011a041e22381051efa0ad2046c0410542041a015c4d1098a111c0828f7d07de00ac25b8be1019a00845d0822b179500ae0108ba116ae111c0828f7d011a4ab40158bd517762d745ec8b37073604c446b402b819a070c115802a811b0aa49b64021807a06b47bd808d25ae49342948b990041070e02a848903864ab41a681a48057111c0828f7d005507c69c0857c820b04140f88111234107c61628209019a11ec2238473020a0eec3c881f10b261122104c10528560eb4082942b16ae025c06641f19742025c1f182b283d72cfc5d3823517590416223844d08f611cc1138439019a082412d803d1f0a4ad42ad83b926da01d408281f10fc206940f5425b8412134423d84c508e60fbc9848037077256945d84209819a089c21c843b09a211ec262847302220b341f78209077227c4159877f1741082608882d1040a096c104828717420bae1148b4485a3157c1598ba1089216cc2c98d28859b0444066822707be0b149fa8205075a025a162cbdb17790ace59f8229174d089e23d8473076a4fbc1d941eb83d600f41d682c5250e2e842af8b4716d2063c11d8b6483d70c1c11382b303d62db2113c227058b0eb40128b728567087c5d042698566087c13442b3829612dc14d42a584462cea13ec2a51bb608bc13e42a583de08a413e4287819a02944f88c76850b255c16c888e85071be4465427d83de31e41118c6884f72e1c5c484dc84d7294c30a822f1c0238743338e1884d32f2c5d08223170d092e0b18fa6846708cc9cb9189055a0edc500423d855a1e9c050423384e6417c7d287a6844f2dcc5b0823116d9069e0d380cc844349bc2d693ad078a4d62014c39b1a6a00a4370421b986230841158c0e81af035c080420babfe0332104c06925c9081e1c0891a804311fc23d844d004107ae1118b608393032c1808928830f157c02081c6803f089c00f8229030d06e604193f70191061e1118c6a8307294c0c182350452393a0c1cc8102d308ac6584161813255547da821882a71b9449f401f803e31f207cc0f1086e02f2050c01901f203340a580a101ff060c6f340a1829602840a980ff01f206e40c381790c320cdc05284af2b7d028607f85d502f2033453780a102d1054e07f81790296054c965936a82a7052c0b081531dc105860dc81870285054e07c8179019a052c6f4824f01f2052c0668de901fe18640c38161045e054a0b0c0ff01f2061c066814b02c218640a982231cc5054e6ed8e13048608f465e93eb1ba903fe07c81b9030e05e4066814b02a607240a180ff049e3e140efcee103be08ac1118e1083bf376c1188e60839303e4066814b0392060c03841c982f2054c07c80cd0296093c1a58f851ed1054e07c81b9030e05e4066814b03a20d9c0a1c70b135903e63bf80f902f24fdc066824f1886052c04140f982f207ac8d08153030e052c62182070412072c29385290b2e0874007808d03be084407c8143039103e606680ed09fa03e2104c0cd03d6081c0a5803d01c5081e09e8007261107ae0a5877f0481054e0dc819f02a5038e74b80e31929054e0f5821f011a087429492b5019a052c0a941eb82f203340c3814b039204f400380932612086c1278619040e31b405281eb189630e41248c5c83d7061c06680a3045e21a46a841c9819a02c4621824f1b12313c11a8d90832b06546dc41b994de00d449e4187803205e40138a6e82ef17a40bb405f864a017a0c1c17b2692078a0b4c2531291011e298804682bb379c95a81e280bf11a43c09367096612c402f41539b7237341188d60808f14e40234089919202244dc4147a94604ee80d9510826f12a49c2410d8bc217fc78340d384e61f7a065c287143d02ce0f589c4801b00d4006408185f608ca033c4710029016e451807280a7078c0664047859a0a6435240239d1e033200cd2ed00a604dc79e80470a1a0064040866300ce0434318805b109a008c4754067819a02cc21e91a700a604dc79e80470a1a0064040866300aa032c09d806705ee23ea033c59f028e019c47380af01a5051e4b68887004625d209dc13b0b3e2394033896a82770bdc1d440b389de) (q (ReplayFast.packedGroup 6 0xf8c02b8a05037a4f04044824319dd007e041800780ce1762002c0050336098c02a8103047a0d2c0cc80b5002a1a840928d6705323cf4003877f019a034c007957f1402007a007c1430cc2048a003c0550d420014066819b020608f46b392450016142403582630696066491785b507be05b410f826f08ea50f4a268143081e06d42ff930f11a500160cd81030fc206640668055001e0994011815f0d420014019803f22d23cf49e080070112212c0c44007819a015401184ef04ca00240038071045a066428083d101d216ec9c840e980aa008c96b8070801f033402a800f1e7a13bc06680551bce087c178813c81ab16cc2ec40b5816a390407480d50336040a06ac0b51c8203a402080551abe0d5c06a936d020612ac0a840e98386002c284801900d6015405a855f0d42156c8d08e410a52149c8b48f3d1b3217e47b587e101d2190454486b5153903a622780e919f9070e05a8e410fc2066c0cc800b0a12006403580550abe1a842ad91a10a52149c8b48f3d0bf23dac32380898c82022205ac0b51fb60054293852b05aa175c6cc81c302060154a6387e103323cf400585290bf6015c04486411a9e0a0c78b41c3816a13bc2ab851f019a0f7c02a826a816b14a40668055016a03340d8c055010506ae0d58c2f1df20e6c77f41ab8356309c1ce8efa83570e6410641a992761cbc11a8c70834f033418080ca831f28549f941838542532a0bbd1791ef905c66678cc908a232d20afcea91be208c474a415b830a11948e94153815e05da061c021018504ee088830f173e3e92036c0cb12b625a432b82af136e01b44b0848f02363c9499d87810f1a259c80a87450d5e19cc88d87b480db13cc065895b12d20abc4db87fb023624843da91e905da259c03685d52a11046e4b284990196256c09d951a8197011c0058963004e253424c811b12ca14444869583001a032c4b3411b808e046c3a389668237046c023800b12c6126401387fb26021e047b782a3057a243208dc0470016258c013894d019722142b391a30bbe2572023c04712ca046c4b1849902a5011e08d8963004e25340ad804701961f82023c969004e25348cd80471219056e4b48027129a12644b381ab2675054e4b480271eb2253208dc01912ca25a479e895d0836257c21791a702364894442801912ca13c4a39895d0852018c2178051185d046e3f080cd12d219444b382bb09ce190408d89650b820a24347895d0f9e405490e84c32445046e3f0896712d200644b18027129a073408d892305ae06a484e411b804e25344b387e1092625a432881a9210207547fb8885084e037408d947712b9032e06685d505de0b3c3238ed4808f009c4a68499019a1fec279919512ba159c442800d094e435c5cf893d0a260ddc0d482cf03b2563c2ea8047019501b680787e7207600e418b953d110a01b44ae414f8536052a090c1211cd9043e0508a708103043c04081528243323c14982791ced041e0a586470fc1034e13e81ee8197020c05ad2d70191026e01e92f9250e0a0204bc14f0c29021676982351931019e2d98c76805f08bc5a240138d921c8a007c3df1945002e00780cd001611dc9c2865d00324e4c3bf84ef0a3a41441ec8f3d1b3205b432f865908fa4cac02a8505026612045e987e10026157c62682e1069600bc9ca95768027033434b80d30112094c0a1851a801f003c005865f0cb211f423b932b00aa141434b80d30482050c00984ef02c1004e066805503be0d2c5e3400f801611dc277851d08fa01542828161001e0d2c35c81d11e3a0482007c0cd09de1414005847d026605849958477270a006432e805506a233d412a800f2362058c0c1400f85c21b040e0807e8017002c2949193019a003c00980430d7e01fc022855b0382015400c8f3d003a0724529405383ae032c10d4045819a015406440138016004c1a5800f0a52464c05a402d99ce33641158cc0803b294c094822b1cd5004e0078055001614a48c9852b019a14141a8835700e2074404b832903364be42b0922f04e212045e9801309de01fc78e400f8efe002c7ed8f3d003236642ab855f0aba033402a800f00a631fc2da922f07be0214119400f8016157c7ed84ef1b324cac00780cd0a0a48bc1ea826902c64e5c26e82ad00fd003e27780190016175c2af85290a4e003c1a586c30bfa10bc110400f80aa069a005c00f0016007400a80671b32006401682672b6e0402016c055035a06c4705815a801f006402a802d09e2509c849877f0622003c1a591bd07be318406695890452360a007c02d09e20154a138f3d1fda41cc066877f2322489433f932b0a0a003c02292f903c5011698e81710495003e066800f0b7a46cc108806902e237fc029402d819a0154282815f005a0d441ab8329033601149c086bb03a2025c09084ef1e39011602a86bd03e61324342807f03a204849178271040e004e9ca8012805b057c2778107008a1b0c0e1834b031e2d5c016851c808b041c79e84ef1b324c540af80550a42026c02292f903e2081e25191a707b640f20f8c0cd1efa1f849ca8a53025208ac0de4129a9ea033e78a86671e21026e083802109de4c540af80550a0a1afc1a580c30415011679e8107019a057c0e1885109de366498a932b00aa135c26d86bb052a16342a7804504be15d42bb90a91efa468428b8f610136) (ReplayFast.packedGroup 6 0x337472f82030b6a063c6a1400d802200cc73940018022006c9fb8d11048a03340108017178a05840e0824f09be00040d3808509ee076c4c7898d004e255c816891b001a0a1200dc011002e06e406640178efe004400b803117962f340528273019a03fc143910713e20f9400d808b1e3a16bc03f81f520bd00c606682fb0195005e00b80430efe037c00880cd014a2f345e58287220e27c41f183df07ca022c7078ee900f616bc76180311de2188481f40438022005c06580431d2d037e0658043834e076a00bc011008603342eb85cf0baa1dfc0f183df07aa004406681e309ee0cbc0d6813b00d23a8c07e810f01be005c039410f80d215dc1088d6d021a01c42ff40fd8a660aac2b8856d081a10ca021c13d0022032c0419349289e043c07e834b008504f63bf803a8107004427b8d25010504ee00884f705321a8a086c01125e502ce0088350810700ec034824f040607dc1028083069602cc72980c91cd502ce00880cd00d2070400081bf045208ac059823f047232fc9438c72816730ac7818e351e0a32ac02483df07c60edc0d58efd016608ec568852315a503263338e708107004401d8069049e03340e0800103ee06fc6b88d83045208ec6309287197500ee008803b032a033201dc011019a31dc008801b09ee0d7406680c9021a175400d8639027600ec22b8083049504ee008832723b2049c171805904a900ee00d863901920334086813b07c6175c22b84f709a6136c1538133055a0b2c01d813d272e40f423c9287033e0c9c0c9413d8022198409f81451f86379c1a582c882774894adb8123a45e4e5c15641218bfe38ba088c039006a2bfa064c0110192033412b8de68193004406685d5019101c61e2915880370044038801b019a03242ea8256819f00445d085a904520a9200dc011021a006c06785d500e600140668c7707be01ec087842b1289043e0028a7514de009c01a849914be4e244d6401b8196004406680cf09ee006c013933720bd043600880c90199020e0418ba0819f033c0218071019a0d2c0d7407180e20332067c0cd019e01c2083c01118ed033e00894db04ad02ce0f68028801f00440074013819a078410281f7020e021406680cf046a32b46578bf118e601240098c6101660d2c6554107819a1dfc00881411cca394c70f80e91a6a01243a480290e420b64b0040f9995a08a473240e99cd608a465740d99d463a841cc8c1881a7004461240c580223a5a05bc4d7246102d60088e3281630044707409d9e7a015c05b8f6c81130064972408380222e1c1118bca80f7004470b8eef0446399a038c0111bcd001e73e856b000d00ae6cc8f3d0055019e008950a80c300440bd40558132024c8fb80f8809f0044350404780220322022c011010500ce0198e6f046a3202019c22902d1009600880e2802f0a5c8394011802205fc1834011802e00440a58111019a077403d944f1b5637441498d0480230c1c0bf80250022044401991a125f2056c0a44033a45e0094008814b022200cc9089369011e022c25384f325020544241826d1c910096088922f1f4600cc0888025245e3e8c1a6814f0762041c7574033819a005c0a5811103ba4d249d14025802e044402a81a5004a00cc066934903b900ce9d1814a804b04441464011804a00cc0f280110d02052a019c14b053600462448e8709123abc0a58293022200449a48489004a052c695937f06160364afd956b03050046008803309123252019c0111932052c0888c6f051e09dc6238c9701b246bc63040258022052c0198c99004a31bc1488cb2804b00cc0668489006e0092019c14b022200cc24492b5234214ac97c922f02b609bc0904033808a005c0668033069a0772022c3e507c6052c14d813b1c9100ce00b80331c890046066804502960044023829b044a07946b04011813a011400b8d8b009e07f40a5811100220d3414d8e49207203641608f08809f0944030830c808f005c6f0814b1ce20a4472940458912027401b80cd004b0444984802480673dd46f94025802e3aac1e08c94803f007c7524017804a464c10c8539002e152a012c1111a22031200fceab0c0e3ab2004cd4b1a9a181c6a34007804a2b22002c009021e0014005801f09e246f4971842f000e250c4a5841b1281001e002801f0066001c81492250206002c284816a8067002417780cc803f001481487e10012002c02a801f03ce29ca00fc10f019a25244a585c1068209d2004c0cd00120bec0058046801302d402a80092a66434a007c77f18ed002602a8005001213bc28f83d91b3240a4027400980aa001406680b1000a02d495a8007008a4b5c05a92b500aa14e43ef400787be3402002c19b000a13b42518019000e484c00783d908b6061400480cd1c82015409e8c76800f03340028e41016a01540048007001f00140668e4103620026002819b046d00160cd8199016a002c3f08103000a46840e5801927da002400f8a05230a019a004c0050336040c68880b5019a01540ae81c50696072c95a800b0a12006403580092342066400a8d671e7a0b2c2dc826f057e10bc0b2800f0219007e00580b5256a3e7442885fe800b0334005819b00aa02d43f08103047a001400f80331eba3f1401f8057140a019e0b781e700b500ce066819b00aa02d40cc87e1020608f41318005003e3cf42da80c91f3a)))) (q (q (ReplayFast.packedGroup 6 0x2fe000883e8167000457e40b180022c12053c00113ad02960008aae8147000457f409b80022c2a04cc001119d025e00088ec81270004420408f80022a7a046c00111a9022e000890e810b00044ed404780022772022c001137d00fe00089c6805f000444c402580020cc2011c001160d005e0008aca80270004564400f80022b1a006c00f001a00fc04580a6801b004c00784cf09aa132c006401387c617342ea86192326004c3c881f7000203d40a24013a326041a007c0230026003c0118017002600947be859b0efe18540a88229012e03240744025a342008c1f0801700260064018820521ae00040d28fee8047008c8d0802500260f5c0468001087e00360b0800c804b004c0118561004a2e6401780a501a6031c042402f8002004c2c690e901e9008e0098044802f00040098791002e0f641288022802f000402390e90f22004c04780990042005c21f804507c20f4c13d802f01f9005e0508017036e02c2047c013020d011e3c88013020e004c3bf858c8027011c1d683e300c2011c1f18b570025011e1f1803f1eba011a046c447020a3df2044c00112ea00d45874081876e00ca03fc00110f6257a03ec65f024e4602038d179006501ae79e803280d3014c84b806589923efa02bc00112b50146217805101c5014e00080570072014c019896700d2019408e4069807201a44af841d230613c44a690a705a6098444240698002127401c8065023a1b5c8c180eb12ca25342df84290e55019601c842724d61e343a295112306253202bc05300ad016e000811112d9015e0008ac912b600d4240811c80a700040198053023a015c02d88d500322b1c7dd8a9f065a197c932805480b7006400084ab032e2b1c02d90c31581016e000813880af0004029811d0066015c01c8403110a018c174805b12ca10a41d1846f08d60e2488787ca80b71b5c4af83a11b39015e0008053023a00e4019894d06260cd444281970956015c00c896480af00e417c90c312bd015603184290b0e18443d887ab0dfe1d743bc83790e2e167c276812e80a7000401a85090066256c032953d00aa1e0c3c6832d1f7e400c3788053099219cc03f856921ae258202ac039028e2532029c0012376497c442404986324b3a020c1e92a4500ce4628032800b11ec2688b71179e00145d5403380022afa016c31b26b900ae0008256805319048f4849909c606cc19d8fde804f00040d24021800202fa00fc2f701cd007600081a28037000455c89c301de2ac200bc0010101002e000811c8013053c3bf8024800b4c1c207400180020024066804727ee002c000c009003600040028d990032007400b85b301aa08741568fdb27290076004813c8037000400483df000a36648d38122802f002408380cc80170334022800980160334004879100d2006c000819b002e4fec9fa83ad25f23d9c04784ef07ce10e40158052802f0004004879117a61f8400b801d0f22052c0c38c16802f002c000819b00121e445e9801b00d2022412a87e1019a1e440768041272a071c2948016803b002412a801b8032000200bc21d0295002e00b800b019a00243c8936f030e00040668bd301e61f8200bc0091789002e00493f30a524b5c0058d990001004e0a881290036005c013400b819a00249fa93fb00d200040158f3d003201f4029400980020024009803d001600140e080330336066494392f900523cf400c93950fc21f141be801d005a015c0b88f531a5644340988172803b03340098009075a018200bc66700390026000800503820124004834b002614041278021007a4a1c97c808b09de147406184790136005a009c0010012007c1a58049049e03348148205040605dc010850109de058400281bf001a07046268d990622562406b8012809300140e08009069607dc1278205001606b48a091bd027610bc090401f8016000400f80cd00631dfc0a7400b8016000200fc0cd0296026401885090a02058401985150332012403583ab003e07ec0b2809301e101260a5862f00aa4fbc06040299d362f4a004c001000a02cc0e081bf040a080c12781f7001200a430a402d835a045c2ff8d5907160a2a004c0b30042000406f81990336002c0028501035a4fdc943922f02c613bc06180172b6e0a64080800907be05b403881208013000406f80052b6e1f8479e800b00e606640cd80cd142617fc004801b005a30d40468cec805b01cc02d80e51ea600b43038cea802f0004277800b00e6140462680170e360f3c02b8b9d080e33b2014c0cd0146032a009c1f703c2033400982150452050407c80e918e632646238049026200a2008c0110665059600881a8803b004400e402d802200b2094c0110251014e008805282bf004472340f3802203ca0aec011132d03b600880ec82b700441974141802205020a8c01114a5053e00881e2829700440e8414980220da20a2c0112b7d008e00880228287004415b413f80221a92087c0111de903fe0088d3e81fb00445e540e38022307a06fc01106a502960088ca6810b0044777408380223bda03dc01119b9019e0088ee0808700446dc403380220d5a018c01103d5009e1158e7080370044a7a4017819a069c03340018022005c066800102f64fdc0714001802e006c000802701be004400d8017019a0004006803d0106391a013c011019a003401e9287014a) (ReplayFast.packedGroup 6 0x4c021800101ba42cc2fa4001803600bc000811f004a0044001800f003a053423a92c0801f010c27280370066125c28787870f5a1e143bc87811ede00c40098039042e003c3e484250b0e11bc9dd94f92535010e0218011000200bc08f8003003a1bd2021c0310072001c02180cb0105010e00880370066125c94780dd000200bc00180d4806f006c0128001005e047c256865f23020044001801d16e900c6086801a805f00bc008800a805f05540754011800600e401f801125ce0092008c019000600e4061808d001e3aec03840038022000c03f401580fa014a001c00101ea00540178003008601dc029803109523d0403e924d006e45ac06780cc808703d400c80731e7a10bc00c8033013a4b52018c1270cbe01dc02984a9070a4f6c92a807d1b4e1564225829f2461000e09384ab032e036c7f4818b01ee04cc001402f81ea00bc25583c2805f03d401784d909961ecc9db402f81ea00e4029802f011a00c400b402f81ea136c092401580ea000400a8025000e00ba018c01900e61784009803900aa36fc019918d02b100be01a8127007202e432f918300a6508c0ac80cb020628dc07f40258022041a00ac011020e03d40cb80010806005401a8039003201cc05c80071c6200cc161831121fa005a011c053204a01e401340118022008c07a801c80473f3c00880f4803700e400b4011803203f417c806a8003004400c800b006a00041f9803901c60074a524011802203f2000c01101fa008c0198019005e006c05180010162010c053401b803600e40128157006203b40608043967200f6045801280632f941008020804b006c5f280210a0612b402181cf00620094986801d1ad22dbca24403180362f9401081cf0072022432b832129da016c2ed824c805f006400d8023006600bc0dd8be5098e008401880f5008600e404280c90f1e050c01e8785002602843bc901721ae17b2021c039020a010a018c01b17ca00840dd83cd09a2104c0548435095a00e40ba8157040202fc07693bb0216460432c82b9255d00be00c8039014600040528fcd014d008e0118011007200640074023893a002c01c808f09ca008c1c8802f0a1e1e047b79173006100f601c80f91b4617b40a48012805f00e402980888047008c07a86ab004a00bc0218321003a36f2017c00b02ae139482e402380221aac011401b8022045c00c80f50035008e00c8072803701d400880390026006c55488df008e04648b992e901564eec38981110045006e00c80c3007200bc055803d01321c7400d403d805e004c8b987110e0a0e9c066402f8072010c080802f267a159c02880d68023013c3028217009a00f403780110186018403dc0750025018601c92e9005e45cc389877922f2027c0194011809e01bc026803d00c200cc3028217092613a432a80110f7a00848b987110e263d343bc807500261904a5084530cd20374070407580120332008c07b01d2096401080750022033203dc481087204dc01c80d7014e02f4071842319c5018601e84ab00de013c026807b01a6018203dc2f9009e181410b806f009a00f4012807b22e61c4c3bc809f00c501ee9c280a680c712040094061a1fa0be421485870c0a085c249865500c203a4053803b085e3c02030c42909d2110c27f8157023202ac8b9817d060a254c388871302ce0e4a027c03d009a01842518039234e4e141ec80bd01c633ac03d804f19de1a34009406197a600f2028d1950065013601e806f009a004c79e803300a20c8487e40518066014c7dd8039220a025a026c03d00de00e427580b50256044c05b80c500c200cc0318429010e013482987e30fca415c3778da1026a0344059816700a101360318039013602c40728135009a1bf41b284ef085e0f14377918f07d1031605a806f232a3eec01940b7816a01bc302805325d21bb205ac03d0cc603aa030cf3d0079016e01c80a9015e3d0402d403d81ea01bc01890dd001500ee320810d00250046004803900220032018c039007d00ae21c8032801300ac01884f7018a0022018c031043e00f4015803b27de37ba01ec03d005613dc0ad403d807a0eb4004c02b001100f6015814f016a4fec01e815f035a00ac0e0806107be0f8c2e7813b01b214cc01980b7076d031609f868325ae018205bc55b0556071a05ac02b00c100c6018802b811600aa009c9670072004a056c0530be602dc0dd4079895a197c08f85051b3a450c7df81810992134c03e85b6809b127c14e8454806f013401b8f3d00f1022e2ea804e80cf0b9488593dc808b12b40194043921600e40224011815a0c04045400d818a0034021801100ce00aa021c0c5018e07fc021802a801b0314006802a8147028c01c898080cf10ec0ae8032808702d430e810f049201ec0219307048e019a008c3b7002200ca090c3850065047620f8fff0f024712053c0a70072244a088c54915d5011e2fb80468163261c01c80b080030004088411780020fe2083c00110f5041600081f88203000432540fd800217aa07cc001034103d6000812c81e700040bc40f1800203d2076c00107e901be000806e81d700041e540e980020c72073c001102502b600080ac81c7000447f40df800226c206bc0011079035600082f4800f000400340d3800237aa065c001161103260008816818f000412840c380020672060c0011565)) (q (ReplayFast.packedGroup 5 0x534c01f800d0292003c01b82db005900360038037001203cc000800b0082004a004c001006e001c005849b05d2024400993010f1a1d14004400589364c043c290570ef20ba4528864123c211bcaf9866a8007000c07e8001006e002c003812b001a001403f841f05d2009c6d24005806e00640088039000a037c0018001006e00cc0118016800b0064008800d000603f401b80010016001c0028015004a00fc1749098802b000401b8033002e001c00a9593001d00162158004803300dc00080070016126c0c6400d806e00040058007082e47143c08f6f001a0124008400d882e006c0008007006e00cc00b812b001a02a400c401b8002002c00391c50f02405400180fd006e00e400786e70bc21ac403a82ba8033049c196802703210036006803100fd003600080370066005c093800b000e105c8e287810ec2000c07e849b02560fcc08e85e3001e0ffc32f832d08da019c01380211f9606440e980ba800700040058007000601fc0068153001d003600687470025003600380010016126c980878d0e8a00dc1748009aa0a0332001c001006e00cc00b800b000e04ac001865f015a420c00880950025000e09080370002002c003800f0dce537c2ed80030fce40ec7929523007e004c017880c800750a401e4001806e000400780092b26001a000c001000e04ac02b80030022030c07780628007018c02b800705d21404001803f088e13b4251800d002e049c32f8069065a00547b080fd05922c940e9805900fe0dfc1c78423015e178c3b38e870afe07f4015802f010100363b281088007015c0038003003e0332003c00700160024003800b001a00ac21782f900fd0036003800b003612ac8284009803203f2003c01b000e0024066400780ba0034003801d007e111c253802900960054009807f294610843c686f12ba900a6007801d007e001c01a805701be00b48f482dd002641fc079401d800e00d402b801d001e00a403d401d9e4a1e34378805d003a01fc21095d4803b001c0068509015a008a003c0430a12004400e8499001a011406e803b007e03ec0258013000e03bc9478056807700ec3db4045801a1424008801d00ba035401f8f250f1a1bc47f494950089010e008805f001d0036284800d002d00fe0738960801b00cc01b40098012003201bc00100ad00ce0058033007200dc1698655007e258479287850ef2294401e403f8292051c0094037801600e403640338072046a004c00901e100c62168032805f0db40194025894a00ca00dc6330119005e327808e80231d2c01f400f8e6e005a001c09300721fe2000c0390002000c01f40018022002c02f80390062) (q (ReplayFast.packedGroup 1 0xdc01980170006002407e8e5d0f0a1de43ac905700ea004c27182e920fa161c04a800525fa1944008803f022a019400740098002002c00480f3000e) (ReplayFast.packedGroup 0 0x1c09580010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32568 : (runProg 6 (evenMask 217) (s32568,get4 s32568 0) p32568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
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
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h29 h60 h64 h72 h78 h86 h87 h92 h93 h102 h122 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s32568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4156 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,Z5343,Z1025,Z1025⟩,⟨Z2022,(R Z6770 u16 16),Z2022,Z2022⟩,⟨(R Z2838 u87 87),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z194,(R (R Z4906 u78 78) u86 86),Z194,Z194⟩,⟨Z1314,Z5615,Z1314,Z1314⟩,⟨(R u107 Z2236 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3137 109),(R (R Z7647 u24 24) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z507 u78 78),Z5052,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1539,Z5770,Z1539,Z1539⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7185 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3439,(R Z7806 u122 122),Z3439,Z3439⟩⟩,⟨⟨Z752,(R Z5173 u78 78),Z752,Z752⟩,⟨(R u43 Z1789 43),Z6314,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u60 Z2633 60),(R (R Z7330 u16 16) u122 122),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4326 u29 29) u86 86) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5404,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u8 Z2058 8),Z6851,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2879,(R (R Z7502 u24 24) u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u8 Z258 8),Z4935,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1341,(R (R Z5654 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7004,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R (R Z7672 u24 24) u64 64) u128 128),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R Z5076 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u23 Z1590 23),Z5848,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R Z2486 u128 128),(R (R Z7228 u24 24) u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3498⟩,⟨⟨(R Z826 u78 78),(R Z5213 u86 86),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1859,(R (R Z6446 u64 64) u128 128),Z1859,Z1859⟩,⟨Z2677,(R (R Z7353 u16 16) u92 92),Z2677,Z2677⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4513 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1163 23),(R (R (R Z5458 u29 29) u86 86) u93 93),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z2100 u72 72),Z6906,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u60 Z2958 60),(R Z7574 u24 24),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u8 Z354 8),Z4981,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1407 u92 92),(R (R Z5710 u29 29) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2312 45),Z7102,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3261 u128 128),(R (R Z7739 u92 92) u122 122),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z593,(R Z5118 u78 78),Z593,Z593⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6066,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3617⟩,⟨⟨Z924,Z5252,Z924,Z924⟩,⟨(R u45 Z1904 45),Z6574,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2749,(R Z7383 u16 16),Z2749,Z2749⟩,Z3860⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4545 u29 29) u93 93),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1278,Z5593,Z1278,Z1278⟩,⟨(R Z2206 u122 122),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨(R u107 Z3045 107),Z7608,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z470,(R (R Z5010 u29 29) u93 93),Z470,Z470⟩,⟨(R u60 Z1428 60),(R (R Z5737 u29 29) u93 93),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2330 45),Z7160,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R (R Z7775 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩,⟨⟨Z989,Z5276,Z989,Z989⟩,⟨(R u102 Z1986 102),(R (R Z6698 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u23 Z2796 23),(R (R Z7422 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4186 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1034,(R (R Z5352 u29 29) u93 93),Z1034,Z1034⟩,⟨Z2038,Z6784,Z2038,Z2038⟩,⟨Z2846,Z7456,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z221 65),(R Z4912 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1318,Z5623,Z1318,Z1318⟩,⟨(R u107 Z2240 107),(R Z6974 u24 24),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3153 u93 93),(R Z7652 u24 24),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z511 u78 78),(R Z5060 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5777,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2435,Z7191,Z2435,Z2435⟩,⟨Z3455,(R (R (R Z7817 u64 64) u122 122) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z764,(R Z5179 u78 78),Z764,Z764⟩,⟨(R u107 Z1819 107),(R (R Z6348 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u60 Z2646 60),(R (R Z7334 u16 16) u24 24),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4352 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z5437 u86 86),Z1103,Z1103⟩,⟨(R u8 Z2068 8),Z6858,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2888 u128 128),(R (R (R Z7511 u24 24) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z300,Z4942,Z300,Z300⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R Z5659 u29 29) u93 93),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u107 Z2273 107),Z7012,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3210 u122 122) u128 128),(R (R Z7683 u24 24) u122 122),(R (R Z3210 u122 122) u128 128),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),(R Z5084 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1605,Z5871,Z1605,Z1605⟩,⟨(R u113 Z2507 113),(R (R Z7236 u24 24) u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5220 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1869,(R Z6466 u24 24),Z1869,Z1869⟩,⟨(R u49 Z2688 49),(R (R (R Z7360 u16 16) u92 92) u122 122),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4518 u29 29) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1167 23),(R (R (R Z5463 u29 29) u86 86) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2965,(R Z7586 u122 122),Z2965,Z2965⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4989,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R Z1411 u92 92),(R (R Z5715 u29 29) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),(R Z7111 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R Z612 u92 92),(R Z5125 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1654,(R Z6108 u16 16),Z1654,Z1654⟩,⟨(R u49 Z2526 49),(R Z7288 u122 122),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3632⟩,⟨⟨Z933,(R (R Z5259 u29 29) u93 93),Z933,Z933⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6594 u122 122),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R Z2759 u38 38),(R (R Z7390 u16 16) u122 122),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3864⟩⟩,⟨⟨⟨Z165,(R (R Z4552 u29 29) u93 93),Z165,Z165⟩,⟨(R Z1301 u93 93),(R (R Z5599 u29 29) u93 93),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2221 43),Z6938,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7623,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z475,Z5015,Z475,Z475⟩,⟨(R u60 Z1432 60),(R (R Z5742 u29 29) u93 93),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2336 45),(R (R Z7166 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3392,(R (R Z7781 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5147 u29 29) u78 78) u93 93),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1755,(R (R Z6246 u16 16) u24 24),Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R Z7312 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3688⟩,⟨⟨Z997,Z5283,Z997,Z997⟩,⟨(R u102 Z1991 102),(R (R (R Z6712 u64 64) u122 122) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u23 Z2807 23),(R Z7426 u24 24),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4208,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u92 92),(R (R Z5366 u29 29) u93 93),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2046,(R (R Z6817 u64 64) u128 128),Z2046,Z2046⟩,⟨(R (R Z2865 u24 24) u64 64),Z7464,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4920 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1322,Z5636,Z1322,Z1322⟩,⟨(R u43 Z2244 43),(R Z6979 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3180 u64 64),(R Z7656 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u43 Z521 43),(R Z5064 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1572,Z5784,Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7201 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3462,(R (R Z7845 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z775,(R Z5189 u78 78),Z775,Z775⟩,⟨Z1837,Z6392,Z1837,Z1837⟩,⟨Z2661,(R (R Z7339 u16 16) u24 24),Z2661,Z2661⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4428 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R Z5445 u86 86),Z1113,Z1113⟩,⟨(R u102 Z2078 102),Z6874,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u49 Z2902 49),Z7531,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4955 u29 29) u86 86) u93 93),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1361,Z5667,Z1361,Z1361⟩,⟨(R u45 Z2300 45),(R (R Z7033 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3235 u64 64),(R Z7693 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z579,(R (R (R (R Z5091 u29 29) u78 78) u86 86) u93 93),Z579,Z579⟩,⟨(R Z1621 u93 93),(R Z5992 u92 92),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2511 113),(R Z7246 u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5238,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,(R (R (R Z6490 u24 24) u64 64) u128 128),Z1882,Z1882⟩,⟨(R u113 Z2713 113),(R Z7364 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4530 u29 29) u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5479 u86 86),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2175,(R Z6921 u16 16),Z2175,Z2175⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7595 u92 92) u122 122),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5000,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1419,(R (R Z5720 u29 29) u93 93),Z1419,Z1419⟩,⟨(R u109 Z2322 109),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R (R Z7764 u92 92) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R Z616 u92 92),(R Z5129 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z6132 u92 92),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2530 49),(R Z7293 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩,⟨⟨Z960,(R (R Z5264 u29 29) u93 93),Z960,Z960⟩,⟨(R u102 Z1973 102),(R (R Z6626 u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2771,(R (R (R (R Z7397 u16 16) u64 64) u122 122) u128 128),Z2771,Z2771⟩,Z3874⟩⟩,⟨⟨⟨Z181,Z4676,Z181,Z181⟩,⟨(R Z1306 u93 93),(R (R Z5604 u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2225 43),(R Z6947 u24 24),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7632 u64 64) u122 122) u128 128),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z483,Z5025,Z483,Z483⟩,⟨Z1531,(R (R Z5748 u29 29) u93 93),Z1531,Z1531⟩,⟨(R u109 Z2358 109),(R Z7173 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3399,(R (R Z7790 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z696,(R Z5153 u78 78),Z696,Z696⟩,⟨(R u102 Z1770 102),(R Z6270 u16 16),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2604 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3712⟩,⟨⟨Z1004,Z5297,Z1004,Z1004⟩,⟨(R u102 Z1995 102),(R (R Z6730 u64 64) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2819,(R (R Z7432 u24 24) u122 122),Z2819,Z2819⟩,(R (R Z4078 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4230,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R Z5371 u29 29) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2054,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2054,Z2054⟩,⟨Z2870,(R (R Z7482 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),Z4927,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1326,Z5648,Z1326,Z1326⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3184 u64 64),(R Z7663 u24 24),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z5069 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u23 Z1580 23),Z5813,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2482 u128 128),Z7218,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3467⟩,⟨⟨Z813,Z5203,Z813,Z813⟩,⟨Z1850,Z6420,Z1850,Z1850⟩,⟨Z2670,(R (R Z7343 u16 16) u92 92),Z2670,Z2670⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4469 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1159 23),(R Z5453 u86 86),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u102 Z2086 102),(R Z6885 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2942 u122 122),(R Z7569 u24 24),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4962 u86 86),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1372,Z5700,Z1372,Z1372⟩,⟨(R u45 Z2308 45),(R Z7063 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3250,(R Z7728 u122 122),Z3250,Z3250⟩⟩,⟨⟨Z589,(R (R Z5101 u78 78) u86 86),Z589,Z589⟩,⟨Z1625,Z6032,Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R (R Z7255 u92 92) u122 122),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩,⟨⟨Z905,Z5245,Z905,Z905⟩,⟨Z1887,(R Z6552 u92 92),Z1887,Z1887⟩,⟨(R u113 Z2720 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4536 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5502 u86 86),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2202 u122 122),(R Z6927 u16 16),(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨(R u107 Z3037 107),Z7599,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5005 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1423 60),(R (R Z5732 u29 29) u93 93),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2326 109),Z7140,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,Z7771,Z3337,Z3337⟩⟩,⟨⟨(R u45 Z627 45),(R Z5137 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1678,(R Z6186 u24 24),Z1678,Z1678⟩,⟨(R u113 Z2551 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3654⟩,⟨⟨(R Z984 u87 87),Z5271,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u102 Z1981 102),Z6674,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R Z2782 u86 86),Z7414,(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3878⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4715,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1310,Z5610,Z1310,Z1310⟩,⟨(R u107 Z2230 107),Z6963,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3113 45),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z500,Z5041,Z500,Z500⟩,⟨Z1535,Z5757,Z1535,Z1535⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7178 u16 16) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3433,Z7797,Z3433,Z3433⟩⟩,⟨⟨(R Z747 u16 16),(R Z5159 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 Z1775 102),Z6296,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2616 113),(R Z7323 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3718⟩,⟨⟨Z1018,Z5312,Z1018,Z1018⟩,⟨Z2017,(R (R Z6763 u64 64) u128 128),Z2017,Z2017⟩,⟨Z2834,(R (R Z7443 u64 64) u128 128),Z2834,Z2834⟩,(R (R (R Z4145 u29 29) u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4172 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1027,Z5347,Z1027,Z1027⟩,⟨Z2029,(R Z6774 u16 16),Z2029,Z2029⟩,⟨(R Z2839 u87 87),Z7453,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4908 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,Z5616,Z1315,Z1315⟩,⟨(R u107 Z2237 107),(R Z6971 u24 24),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3139 109),(R (R Z7648 u24 24) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z508 u78 78),Z5053,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1541 u29 29),Z5772,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7186 u16 16) u122 122),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3451,(R (R Z7811 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z755,(R Z5174 u78 78),Z755,Z755⟩,⟨Z1807,Z6332,Z1807,Z1807⟩,⟨(R u60 Z2639 60),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4327 u29 29) u86 86) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1100,Z5413,Z1100,Z1100⟩,⟨(R u8 Z2059 8),(R Z6854 u122 122),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2882,(R Z7503 u24 24),Z2882,Z2882⟩⟩,⟨⟨(R u8 Z261 8),Z4936,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1350,(R (R Z5656 u29 29) u93 93),Z1350,Z1350⟩,⟨(R u107 Z2269 107),Z7005,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R (R Z7677 u24 24) u64 64) u128 128),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5077 u29 29) u78 78) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1591,Z5852,Z1591,Z1591⟩,⟨(R u49 Z2496 49),(R Z7229 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3500⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5215 u86 86),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1862,(R (R Z6448 u64 64) u128 128),Z1862,Z1862⟩,⟨(R Z2679 u124 124),(R (R Z7354 u16 16) u92 92),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4514 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1164 23),(R (R (R Z5459 u29 29) u86 86) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6907 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2959 60),(R (R Z7576 u24 24) u122 122),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u8 Z357 8),Z4982,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1408 u92 92),(R (R Z5711 u29 29) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3262 u128 128),(R (R (R Z7740 u64 64) u92 92) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z602,(R Z5120 u78 78),Z602,Z602⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6092,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3618⟩,⟨⟨(R Z930 u86 86),Z5253,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u45 Z1905 45),Z6582,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2752,(R (R Z7386 u16 16) u122 122),Z2752,Z2752⟩,Z3861⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4546 u29 29) u93 93),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1279 u29 29),Z5596,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2212 43),Z6933,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3047 u124 124),(R (R Z7611 u64 64) u128 128),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z471,(R (R Z5011 u29 29) u93 93),Z471,Z471⟩,⟨(R u60 Z1429 60),(R (R Z5738 u29 29) u93 93),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2332 45),(R Z7161 u122 122),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3363,Z7776,Z3363,Z3363⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z5143 u29 29) u78 78) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2574 u122 122),(R (R Z7308 u16 16) u24 24),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3683⟩,⟨⟨Z991,Z5278,Z991,Z991⟩,⟨(R u102 Z1988 102),(R (R Z6700 u64 64) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u23 Z2797 23),(R Z7423 u24 24),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4188 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u92 92),Z5358,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2041,(R Z6794 u24 24),Z2041,Z2041⟩,⟨Z2852,Z7457,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z225 65),(R Z4914 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1319,Z5624,Z1319,Z1319⟩,⟨(R u107 Z2241 107),(R Z6975 u24 24),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3158,(R Z7653 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z512,(R Z5061 u78 78),Z512,Z512⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5778,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R Z2456 u64 64),(R Z7192 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3456,(R (R Z7831 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z772,(R Z5183 u78 78),Z772,Z772⟩,⟨(R u107 Z1827 107),(R Z6364 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u60 Z2648 60),(R (R Z7335 u16 16) u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4425 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1104,(R Z5438 u86 86),Z1104,Z1104⟩,⟨(R u8 Z2069 8),(R (R Z6862 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2890 u128 128),(R Z7522 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z4947,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z5661 u29 29) u93 93),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u107 Z2275 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3211,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z565,(R Z5087 u78 78),Z565,Z565⟩,⟨Z1608,Z5960,Z1608,Z1608⟩,⟨(R u113 Z2508 113),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5221 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,(R Z6470 u24 24),Z1875,Z1875⟩,⟨(R u49 Z2693 49),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4520 u29 29) u93 93),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1168 23),(R Z5474 u86 86),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6918 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2971,(R Z7588 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4990,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1412,(R (R Z5716 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R Z7112 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3322,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z613,(R Z5126 u78 78),Z613,Z613⟩,⟨Z1659,Z6112,Z1659,Z1659⟩,⟨(R u49 Z2527 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3633⟩,⟨⟨(R Z934 u86 86),(R (R Z5261 u29 29) u93 93),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1930 109),(R (R Z6598 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2762,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2762,Z2762⟩,Z3866⟩⟩,⟨⟨⟨Z175,Z4572,Z175,Z175⟩,⟨(R Z1302 u93 93),(R (R Z5601 u29 29) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2222 43),Z6941,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7626 u64 64) u128 128),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z477,Z5019,Z477,Z477⟩,⟨(R u60 Z1433 60),(R (R Z5743 u29 29) u93 93),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2339 45),(R (R Z7169 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3393,Z7782,Z3393,Z3393⟩⟩,⟨⟨(R Z693 u16 16),(R Z5148 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1756 u38 38),(R (R Z6248 u16 16) u24 24),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2591 49),(R Z7315 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3707⟩,⟨⟨Z998,Z5284,Z998,Z998⟩,⟨(R u102 Z1992 102),(R Z6715 u16 16),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2815,(R Z7428 u24 24),Z2815,Z2815⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4210 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1041 u92 92),(R (R Z5367 u29 29) u93 93),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2047,(R (R Z6819 u24 24) u92 92),Z2047,Z2047⟩,⟨(R (R Z2866 u24 24) u64 64),Z7465,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4922 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,Z5637,Z1323,Z1323⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6980 u24 24) u122 122),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z3181 u64 64),(R Z7657 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R Z5066 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u23 Z1577 23),Z5788,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7215 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3463,(R (R (R Z7848 u64 64) u122 122) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z776,(R Z5192 u78 78),Z776,Z776⟩,⟨Z1841,(R (R Z6400 u64 64) u128 128),Z1841,Z1841⟩,⟨Z2664,(R (R Z7340 u16 16) u24 24),Z2664,Z2664⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z5447 u86 86),Z1114,Z1114⟩,⟨Z2080,(R (R Z6880 u64 64) u128 128),Z2080,Z2080⟩,⟨Z2916,(R (R Z7538 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z341,(R Z4959 u86 86),Z341,Z341⟩,⟨Z1362,Z5671,Z1362,Z1362⟩,⟨(R u45 Z2301 45),(R (R (R Z7036 u64 64) u122 122) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3236 u64 64),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z5093 u78 78) u86 86),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5994,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2512 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5240,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1884,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1884,Z1884⟩,⟨(R u113 Z2714 113),(R Z7365 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4531 u29 29) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z5480 u86 86),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2176,(R (R Z6922 u16 16) u92 92),Z2176,Z2176⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u1 Z414 1),Z5001,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1420 60),(R (R Z5721 u29 29) u93 93),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2323 109),(R Z7128 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z617 u92 92),(R Z5132 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),Z6140,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2531 49),(R Z7294 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩,⟨⟨Z970,(R (R Z5266 u29 29) u93 93),Z970,Z970⟩,⟨(R u102 Z1975 102),(R (R Z6628 u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2772 102),(R Z7399 u24 24),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3875⟩⟩,⟨⟨⟨Z182,Z4702,Z182,Z182⟩,⟨Z1307,(R (R Z5606 u29 29) u93 93),Z1307,Z1307⟩,⟨(R u107 Z2226 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3105,(R (R Z7633 u24 24) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z488,Z5028,Z488,Z488⟩,⟨Z1532,(R (R Z5749 u29 29) u93 93),Z1532,Z1532⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7175 u16 16),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3412,(R (R Z7793 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z697 u16 16),(R Z5155 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1771,(R Z6278 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2605 113),(R (R Z7320 u16 16) u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3713⟩,⟨⟨Z1005,Z5302,Z1005,Z1005⟩,⟨Z1996,(R Z6736 u24 24),Z1996,Z1996⟩,⟨Z2821,(R (R (R Z7433 u24 24) u64 64) u128 128),Z2821,Z2821⟩,(R (R Z4079 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4232,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R Z5372 u29 29) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2055,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2055,Z2055⟩,⟨Z2872,(R (R Z7485 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z244,Z4928,Z244,Z244⟩,⟨Z1327,Z5649,Z1327,Z1327⟩,⟨(R u43 Z2249 43),Z7001,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3193,(R (R Z7665 u24 24) u122 122),Z3193,Z3193⟩⟩,⟨⟨(R u107 Z545 107),(R Z5071 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u23 Z1581 23),Z5816,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2483,(R Z7225 u122 122),Z2483,Z2483⟩,Z3491⟩,⟨⟨Z822,(R Z5209 u86 86),Z822,Z822⟩,⟨Z1853,Z6432,Z1853,Z1853⟩,⟨Z2673,(R Z7344 u16 16),Z2673,Z2673⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4470 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1160 23),(R (R (R Z5454 u29 29) u86 86) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u102 Z2087 102),(R Z6889 u24 24),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u60 Z2947 60),(R Z7570 u24 24),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4965 u86 86),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1383,Z5701,Z1383,Z1383⟩,⟨(R u45 Z2309 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3252,(R (R (R Z7732 u64 64) u122 122) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R Z590 u16 16),(R Z5115 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1626,Z6042,Z1626,Z1626⟩,⟨(R u113 Z2516 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3614⟩,⟨⟨Z906,Z5246,Z906,Z906⟩,⟨Z1888,(R Z6554 u92 92),Z1888,Z1888⟩,⟨(R u113 Z2725 113),(R Z7373 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3854⟩⟩,⟨⟨⟨Z139,(R (R Z4537 u29 29) u93 93),Z139,Z139⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5505 u86 86),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2203,(R Z6928 u16 16),Z2203,Z2203⟩,⟨(R u107 Z3041 107),Z7600,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z455,(R (R Z5006 u29 29) u93 93),Z455,Z455⟩,⟨Z1425,(R (R Z5733 u29 29) u93 93),Z1425,Z1425⟩,⟨(R u109 Z2327 109),(R Z7143 u122 122),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3339,Z7772,Z3339,Z3339⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6198,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7298 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3656⟩,⟨⟨(R Z985 u87 87),Z5272,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u102 Z1982 102),(R (R Z6686 u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2787,Z7415,Z2787,Z2787⟩,Z3879⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4729,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1311,Z5611,Z1311,Z1311⟩,⟨(R u107 Z2232 107),Z6964,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3117 45),(R (R Z7643 u24 24) u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z501,Z5043,Z501,Z501⟩,⟨Z1536,Z5759,Z1536,Z1536⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7179 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3434,Z7798,Z3434,Z3434⟩⟩,⟨⟨(R Z748 u16 16),(R Z5161 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u102 Z1776 102),Z6300,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2617 113),(R Z7325 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩,⟨⟨Z1019,(R (R (R Z5316 u29 29) u86 86) u93 93),Z1019,Z1019⟩,⟨Z2018,(R Z6766 u16 16),Z2018,Z2018⟩,⟨(R Z2835 u87 87),(R Z7444 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R (R (R Z4146 u29 29) u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4176 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1028,Z5348,Z1028,Z1028⟩,⟨Z2032,(R (R Z6777 u16 16) u122 122),Z2032,Z2032⟩,⟨Z2840,Z7454,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1316,Z5620,Z1316,Z1316⟩,⟨(R u107 Z2238 107),(R (R Z6972 u24 24) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3143 109),(R (R (R Z7650 u24 24) u92 92) u122 122),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z509,Z5056,Z509,Z509⟩,⟨Z1558,Z5773,Z1558,Z1558⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3452,(R (R Z7814 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z756,(R Z5176 u78 78),Z756,Z756⟩,⟨(R u107 Z1815 107),Z6340,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2640,(R (R Z7332 u16 16) u24 24),Z2640,Z2640⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4328 u29 29) u86 86) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,(R Z5431 u86 86),Z1101,Z1101⟩,⟨Z2066,(R (R Z6855 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2885,(R Z7507 u24 24),Z2885,Z2885⟩⟩,⟨⟨(R Z272 u38 38),Z4939,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1354 u92 92),(R (R Z5657 u29 29) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2270 107),Z7006,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3208 u128 128),(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z5079 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1592 23),Z5858,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2505 49),(R Z7230 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3528⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z5217 u86 86),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1863,(R (R Z6454 u24 24) u92 92),Z1863,Z1863⟩,⟨(R Z2680 u124 124),(R (R Z7356 u16 16) u92 92),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4515 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1165 23),(R (R (R Z5460 u29 29) u86 86) u93 93),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6915 u122 122),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z2960 60),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u8 Z360 8),Z4984,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1409 u92 92),(R (R Z5712 u29 29) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),(R Z7109 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,(R Z7744 u92 92),Z3263,Z3263⟩⟩,⟨⟨Z604,(R Z5122 u78 78),Z604,Z604⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z6098 u64 64) u128 128),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7285 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619⟩,⟨⟨(R Z931 u86 86),Z5256,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6588,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R Z2755 u38 38),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3862⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4547 u29 29) u93 93),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1283,Z5597,Z1283,Z1283⟩,⟨(R u43 Z2213 43),(R Z6934 u24 24),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u60 Z3061 60),(R (R Z7617 u64 64) u128 128),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z472,Z5012,Z472,Z472⟩,⟨Z1430,(R (R Z5739 u29 29) u93 93),Z1430,Z1430⟩,⟨(R u45 Z2333 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3375,Z7777,Z3375,Z3375⟩⟩,⟨⟨Z677,(R (R (R Z5144 u29 29) u78 78) u93 93),Z677,Z677⟩,⟨Z1731,(R Z6238 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3684⟩,⟨⟨Z992,Z5279,Z992,Z992⟩,⟨(R u102 Z1989 102),(R (R Z6708 u64 64) u128 128),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u23 Z2802 23),(R (R Z7424 u24 24) u92 92),(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4194 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u92 92),(R (R Z5363 u29 29) u93 93),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2043,Z6809,Z2043,Z2043⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7459 u122 122),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4917 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1320,Z5633,Z1320,Z1320⟩,⟨Z2242,(R Z6976 u24 24),Z2242,Z2242⟩,⟨Z3176,(R Z7654 u24 24),Z3176,Z3176⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5779,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R Z2457 u16 16),Z7193,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3458,(R (R Z7836 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z773,(R Z5185 u78 78),Z773,Z773⟩,⟨(R u107 Z1828 107),Z6366,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2651,(R (R Z7337 u16 16) u24 24),Z2651,Z2651⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4426 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z5442 u86 86),Z1105,Z1105⟩,⟨(R u102 Z2076 102),(R (R Z6868 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z2891 u128 128),(R Z7527 u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4953 u86 86),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z5662 u29 29) u93 93),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u107 Z2277 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3232 u64 64),(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z568,(R (R Z5089 u78 78) u86 86),Z568,Z568⟩,⟨Z1617,Z5972,Z1617,Z1617⟩,⟨(R u113 Z2509 113),Z7239,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3560⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5236 u29 29) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,(R Z6478 u24 24),Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7362 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4528 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5476 u86 86),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,(R Z7589 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z4991 u29 29) u93 93),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1416,(R (R Z5718 u29 29) u93 93),Z1416,Z1416⟩,⟨(R u109 Z2320 109),(R Z7114 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,(R (R Z7761 u92 92) u122 122),Z3323,Z3323⟩⟩,⟨⟨(R Z614 u92 92),(R (R (R Z5127 u29 29) u78 78) u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1665,Z6116,Z1665,Z1665⟩,⟨(R u49 Z2528 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩,⟨⟨Z936,(R (R Z5262 u29 29) u93 93),Z936,Z936⟩,⟨(R u109 Z1931 109),(R (R Z6600 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u102 Z2763 102),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3868⟩⟩,⟨⟨⟨Z176,Z4584,Z176,Z176⟩,⟨Z1304,(R (R Z5602 u29 29) u93 93),Z1304,Z1304⟩,⟨(R u43 Z2223 43),Z6942,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7628 u122 122),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z478,Z5020,Z478,Z478⟩,⟨Z1519,(R (R Z5745 u29 29) u93 93),Z1519,Z1519⟩,⟨(R u109 Z2356 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3394,Z7783,Z3394,Z3394⟩⟩,⟨⟨(R Z694 u16 16),(R Z5150 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u102 Z1768 102),(R Z6258 u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2602 113),(R Z7316 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3708⟩,⟨⟨Z999,Z5292,Z999,Z999⟩,⟨(R u102 Z1993 102),(R Z6719 u24 24),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2816,(R Z7429 u24 24),Z2816,Z2816⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4212 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,(R (R Z5368 u29 29) u93 93),Z1042,Z1042⟩,⟨Z2048,(R Z6820 u24 24),Z2048,Z2048⟩,⟨Z2867,(R (R Z7467 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z233 65),Z4924,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1324,Z5639,Z1324,Z1324⟩,⟨(R u43 Z2246 43),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3182 u64 64),(R (R Z7658 u24 24) u122 122),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R Z5067 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1578,Z5800,Z1578,Z1578⟩,⟨Z2476,Z7216,Z2476,Z2476⟩,⟨Z3464,(R (R (R Z7851 u64 64) u122 122) u128 128),Z3464,Z3464⟩⟩,⟨⟨Z809,(R (R Z5197 u29 29) u93 93),Z809,Z809⟩,⟨Z1847,(R Z6412 u92 92),Z1847,Z1847⟩,⟨Z2666,(R (R (R Z7341 u16 16) u24 24) u122 122),Z2666,Z2666⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1115,(R Z5449 u86 86),Z1115,Z1115⟩,⟨Z2081,(R (R Z6882 u64 64) u128 128),Z2081,Z2081⟩,⟨(R u113 Z2934 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z344,(R Z4960 u86 86),Z344,Z344⟩,⟨Z1365,Z5678,Z1365,Z1365⟩,⟨(R u45 Z2306 45),(R Z7041 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,(R Z7703 u122 122),Z3237,Z3237⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5095 u78 78) u86 86),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1623 u87 87),Z6012,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2513 113),(R Z7248 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3598⟩,⟨⟨Z883,Z5242,Z883,Z883⟩,⟨Z1885,(R Z6534 u92 92),Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R Z7366 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4532 u29 29) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5493 u86 86),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2177,(R Z6923 u16 16),Z2177,Z2177⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7597,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5002 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1421,(R (R Z5723 u29 29) u93 93),Z1421,Z1421⟩,⟨(R u109 Z2324 109),(R (R Z7135 u92 92) u122 122),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R (R (R (R Z7768 u64 64) u92 92) u122 122) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z618,(R Z5133 u78 78),Z618,Z618⟩,⟨(R (R Z1676 u92 92) u128 128),Z6152,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2532 49),(R (R Z7295 u16 16) u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3649⟩,⟨⟨Z971,(R (R Z5267 u29 29) u93 93),Z971,Z971⟩,⟨(R u102 Z1979 102),Z6638,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u102 Z2774 102),Z7403,(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3876⟩⟩,⟨⟨⟨Z187,Z4704,Z187,Z187⟩,⟨Z1308,(R (R Z5607 u29 29) u93 93),Z1308,Z1308⟩,⟨(R u107 Z2228 107),(R Z6959 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3108 45),(R Z7635 u24 24),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z489,Z5038,Z489,Z489⟩,⟨Z1533,(R (R Z5752 u29 29) u93 93),Z1533,Z1533⟩,⟨(R u109 Z2361 109),(R (R Z7176 u16 16) u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3417,(R (R Z7795 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z724,(R Z5156 u78 78),Z724,Z724⟩,⟨Z1772,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2613 113),(R Z7321 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3715⟩,⟨⟨Z1009,Z5308,Z1009,Z1009⟩,⟨Z2002,(R (R Z6747 u64 64) u128 128),Z2002,Z2002⟩,⟨Z2827,Z7435,Z2827,Z2827⟩,(R (R Z4080 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4317 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5373,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u8 Z2056 8),Z6849,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2873,(R (R (R Z7488 u64 64) u122 122) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z247,Z4930,Z247,Z247⟩,⟨Z1338,Z5652,Z1338,Z1338⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7002,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3204,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u107 Z547 107),(R Z5072 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1582,Z5839,Z1582,Z1582⟩,⟨(R Z2484 u128 128),(R (R Z7226 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3495⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z5210 u86 86),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1856,Z6436,Z1856,Z1856⟩,⟨(R Z2675 u124 124),(R Z7348 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4472 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1161 23),(R (R (R Z5455 u29 29) u86 86) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u102 Z2089 102),(R Z6901 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u60 Z2949 60),(R Z7571 u24 24),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4979,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1384,Z5703,Z1384,Z1384⟩,⟨(R u45 Z2310 45),Z7074,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3258 u128 128),(R Z7733 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5116 u29 29) u78 78) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1646 u16 16) u24 24),Z6048,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2517 113),Z7261,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩,⟨⟨Z907,(R (R Z5247 u29 29) u93 93),Z907,Z907⟩,⟨Z1889,(R (R (R Z6566 u64 64) u92 92) u128 128),Z1889,Z1889⟩,⟨(R u113 Z2726 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R (R Z4538 u29 29) u93 93),Z141,Z141⟩,⟨Z1254,(R Z5508 u86 86),Z1254,Z1254⟩,⟨(R Z2204 u122 122),(R Z6929 u16 16),(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨(R u107 Z3042 107),Z7601,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z459,(R (R Z5007 u29 29) u93 93),Z459,Z459⟩,⟨(R u60 Z1426 60),(R (R Z5734 u29 29) u93 93),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2328 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,Z7773,Z3351,Z3351⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6218,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7303 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3658⟩,⟨⟨Z986,Z5273,Z986,Z986⟩,⟨(R u102 Z1984 102),(R (R Z6688 u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2789,Z7418,Z2789,Z2789⟩,Z3880⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4904 u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1312,Z5612,Z1312,Z1312⟩,⟨(R u107 Z2233 107),Z6966,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3119 45),(R (R Z7644 u24 24) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z505,Z5045,Z505,Z505⟩,⟨Z1537,Z5768,Z1537,Z1537⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3436,(R (R Z7802 u64 64) u128 128),Z3436,Z3436⟩⟩,⟨⟨(R Z749 u16 16),(R Z5163 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1781,(R Z6302 u24 24),Z1781,Z1781⟩,⟨Z2626,(R Z7327 u16 16),Z2626,Z2626⟩,Z3733⟩,⟨⟨Z1021,(R (R Z5341 u29 29) u93 93),Z1021,Z1021⟩,⟨Z2020,(R (R Z6767 u16 16) u24 24),Z2020,Z2020⟩,⟨(R Z2836 u87 87),(R Z7445 u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (R (R Z4148 u29 29) u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4184 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,Z5350,Z1031,Z1031⟩,⟨Z2035,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2035,Z2035⟩,⟨Z2841,Z7455,Z2841,Z2841⟩⟩,⟨⟨Z218,(R Z4911 u78 78),Z218,Z218⟩,⟨Z1317,Z5621,Z1317,Z1317⟩,⟨(R u107 Z2239 107),(R Z6973 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3145 109),(R (R (R (R Z7651 u24 24) u64 64) u92 92) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5058 u78 78) u86 86),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5775,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7190 u24 24),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3454,(R (R Z7816 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z758,(R Z5177 u78 78),Z758,Z758⟩,⟨(R u107 Z1818 107),(R (R Z6346 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u60 Z2645 60),(R (R (R Z7333 u16 16) u24 24) u92 92),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4350 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,(R (R (R Z5432 u29 29) u86 86) u93 93),Z1102,Z1102⟩,⟨(R u8 Z2067 8),Z6856,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2887 u128 128),(R Z7508 u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z4941 u29 29) u93 93),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R Z5658 u29 29) u93 93),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u107 Z2272 107),(R (R Z7008 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3209 u122 122),(R Z7682 u24 24),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u107 Z557 107),(R Z5083 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1604,Z5859,Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R Z7234 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5218 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1867,(R Z6458 u24 24),Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3823⟩⟩,⟨⟨⟨Z87,(R (R Z4516 u29 29) u93 93),Z87,Z87⟩,⟨(R u23 Z1166 23),(R (R (R Z5462 u29 29) u86 86) u93 93),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2962 60),(R Z7578 u92 92),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u8 Z366 8),Z4987,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1410 u92 92),(R (R Z5713 u29 29) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),(R Z7110 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z606,(R Z5123 u78 78),Z606,Z606⟩,⟨Z1653,(R Z6106 u16 16),Z1653,Z1653⟩,⟨(R u49 Z2525 49),(R (R Z7286 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩,⟨⟨(R Z932 u86 86),(R (R Z5258 u29 29) u93 93),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6592,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R Z2757 u38 38),(R Z7389 u16 16),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3863⟩⟩,⟨⟨⟨Z161,(R (R Z4548 u29 29) u93 93),Z161,Z161⟩,⟨Z1284,(R (R Z5598 u29 29) u93 93),Z1284,Z1284⟩,⟨(R u43 Z2214 43),Z6937,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u60 Z3067 60),(R (R Z7622 u64 64) u128 128),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z474,Z5014,Z474,Z474⟩,⟨(R u60 Z1431 60),(R (R Z5741 u29 29) u93 93),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2335 45),Z7163,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3378,Z7778,Z3378,Z3378⟩⟩,⟨⟨Z688,(R (R (R Z5146 u29 29) u78 78) u93 93),Z688,Z688⟩,⟨(R Z1754 u38 38),(R Z6244 u16 16),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2578 49),(R Z7311 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3686⟩,⟨⟨Z993,Z5281,Z993,Z993⟩,⟨(R u102 Z1990 102),(R (R (R Z6710 u64 64) u122 122) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u23 Z2805 23),(R Z7425 u24 24),(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4196 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1039 u92 92),(R (R Z5364 u29 29) u93 93),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2044,Z6813,Z2044,Z2044⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7460 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4919 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z5634,Z1321,Z1321⟩,⟨(R u43 Z2243 43),(R Z6978 u24 24),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3179 u64 64),(R Z7655 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z5063 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5782,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7200 u122 122),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3460,(R (R (R Z7842 u64 64) u122 122) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z774,(R Z5188 u78 78),Z774,Z774⟩,⟨Z1833,Z6384,Z1833,Z1833⟩,⟨Z2660,(R (R Z7338 u16 16) u24 24),Z2660,Z2660⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4427 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R (R (R Z5443 u29 29) u86 86) u93 93),Z1112,Z1112⟩,⟨(R u102 Z2077 102),(R (R Z6873 u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2892 u128 128),(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z4954 u86 86),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1360,Z5665,Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R (R Z7030 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3234 u64 64),(R (R (R (R Z7687 u24 24) u64 64) u122 122) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z573,(R (R Z5090 u78 78) u86 86),Z573,Z573⟩,⟨(R (R Z1619 u87 87) u93 93),Z5980,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2510 113),Z7244,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3561⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5237,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1880,(R (R Z6486 u24 24) u122 122),Z1880,Z1880⟩,⟨(R u113 Z2712 113),(R Z7363 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4529 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1245,(R Z5477 u86 86),Z1245,Z1245⟩,⟨Z2155,(R (R Z6920 u16 16) u24 24),Z2155,Z2155⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7593 u92 92),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4992,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u60 Z1417 60),(R (R Z5719 u29 29) u93 93),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),(R (R Z7116 u24 24) u122 122),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R Z615 u92 92),(R Z5128 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1672 u92 92),Z6120,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2529 49),(R (R (R Z7292 u64 64) u122 122) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3637⟩,⟨⟨(R u23 Z941 23),(R (R Z5263 u29 29) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u102 Z1970 102),Z6606,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2768 102),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3873⟩⟩,⟨⟨⟨Z177,Z4666,Z177,Z177⟩,⟨(R Z1305 u93 93),(R (R Z5603 u29 29) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2224 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7629 u64 64) u128 128),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z480,Z5022,Z480,Z480⟩,⟨Z1530,(R (R Z5746 u29 29) u93 93),Z1530,Z1530⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7172 u64 64) u122 122) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3395,(R (R Z7786 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R Z695 u16 16),(R Z5151 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u102 Z1769 102),(R Z6262 u16 16),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2603 113),(R (R Z7318 u16 16) u122 122),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩,⟨⟨Z1003,Z5296,Z1003,Z1003⟩,⟨(R u102 Z1994 102),Z6722,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2818,(R Z7430 u24 24),Z2818,Z2818⟩,(R (R Z4077 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4214,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1058 23),(R (R Z5369 u29 29) u93 93),(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨Z2049,(R Z6824 u24 24),Z2049,Z2049⟩,⟨Z2869,(R (R Z7478 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4926 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1325,Z5642,Z1325,Z1325⟩,⟨(R u43 Z2247 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3183,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u43 Z530 43),(R Z5068 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1579,Z5812,Z1579,Z1579⟩,⟨Z2479,(R Z7217 u92 92),Z2479,Z2479⟩,⟨Z3465,(R (R (R Z7852 u64 64) u122 122) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z810,Z5202,Z810,Z810⟩,⟨Z1849,Z6416,Z1849,Z1849⟩,⟨Z2667,(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),Z2667,Z2667⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4468,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1116 u24 24),(R Z5452 u86 86),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2083,(R (R (R Z6883 u64 64) u122 122) u128 128),Z2083,Z2083⟩,⟨(R u113 Z2937 113),(R (R Z7568 u24 24) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4961 u86 86),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1371,Z5691,Z1371,Z1371⟩,⟨(R u45 Z2307 45),(R (R Z7056 u16 16) u24 24),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3248,(R (R Z7704 u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5096 u78 78) u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6014,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2514 113),(R Z7253 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3602⟩,⟨⟨Z894,Z5243,Z894,Z894⟩,⟨Z1886,(R Z6550 u92 92),Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R (R Z7368 u16 16) u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4534 u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5494 u86 86),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2178,(R Z6925 u16 16),Z2178,Z2178⟩,⟨(R u43 Z3018 43),Z7598,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5003 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u60 Z1422 60),(R (R Z5724 u29 29) u93 93),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2325 109),Z7137,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,Z7770,Z3335,Z3335⟩⟩,⟨⟨(R u45 Z622 45),(R Z5136 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1677 u92 92) u128 128),Z6160,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),(R Z7296 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3653⟩,⟨⟨(R Z983 u87 87),Z5270,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u102 Z1980 102),(R (R Z6650 u64 64) u128 128),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u102 Z2777 102),(R Z7411 u24 24),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3877⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4713,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1309,Z5608,Z1309,Z1309⟩,⟨(R u107 Z2229 107),Z6962,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3111 45),(R (R Z7641 u24 24) u122 122),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z499,Z5040,Z499,Z499⟩,⟨Z1534,Z5756,Z1534,Z1534⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7177 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3432,(R (R (R Z7796 u64 64) u122 122) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R Z746 u16 16),(R Z5158 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1774 102),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2614 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩,⟨⟨Z1016,Z5309,Z1016,Z1016⟩,⟨Z2015,(R Z6754 u92 92),Z2015,Z2015⟩,⟨Z2830,(R Z7442 u122 122),Z2830,Z2830⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4325 u29 29) u86 86) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1093 u86 86) u93 93),Z5388,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2057,Z6850,Z2057,Z2057⟩,⟨Z2876,(R (R Z7500 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z249 8),Z4933,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1339,(R (R Z5653 u29 29) u93 93),Z1339,Z1339⟩,⟨(R u43 Z2251 43),Z7003,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z7669 u24 24),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),(R Z5075 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u23 Z1589 23),Z5842,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R Z2485 u128 128),(R Z7227 u24 24),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3496⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R (R Z5211 u29 29) u86 86) u93 93),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1858,Z6440,Z1858,Z1858⟩,⟨(R Z2676 u124 124),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4474,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1162 23),(R (R (R Z5457 u29 29) u86 86) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2092,(R Z6905 u24 24),Z2092,Z2092⟩,⟨(R u60 Z2957 60),(R Z7573 u24 24),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4980 u29 29) u93 93),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1385,(R (R Z5708 u29 29) u93 93),Z1385,Z1385⟩,⟨(R u45 Z2311 45),(R (R Z7094 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3260 u128 128),(R Z7737 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z592,(R Z5117 u78 78),Z592,Z592⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6054 u24 24),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7263 u122 122),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3616⟩,⟨⟨Z923,Z5248,Z923,Z923⟩,⟨Z1890,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1890,Z1890⟩,⟨Z2734,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2734,Z2734⟩,Z3859⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4540 u29 29) u93 93),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1275 u29 29),(R (R Z5587 u29 29) u93 93),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R Z2205 u122 122),(R (R Z6930 u16 16) u122 122),(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨(R u107 Z3044 107),(R (R Z7604 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z460,(R (R Z5008 u29 29) u93 93),Z460,Z460⟩,⟨Z1427,(R (R Z5736 u29 29) u93 93),Z1427,Z1427⟩,⟨Z2329,(R (R Z7151 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3357,(R Z7774 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6230 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7305 u16 16) u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3660⟩,⟨⟨(R Z988 u87 87),Z5275,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u102 Z1985 102),Z6692,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2795,Z7419,Z2795,Z2795⟩,Z3881⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4905 u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1313,Z5613,Z1313,Z1313⟩,⟨(R u107 Z2234 107),Z6967,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3134 109),(R (R Z7645 u24 24) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z506 u78 78),Z5049,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1538,Z5769,Z1538,Z1538⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7184 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3437,Z7803,Z3437,Z3437⟩⟩,⟨⟨Z750,(R Z5164 u78 78),Z750,Z750⟩,⟨Z1784,(R Z6312 u92 92),Z1784,Z1784⟩,⟨Z2628,(R Z7328 u16 16),Z2628,Z2628⟩,Z3756⟩,⟨⟨Z1022,Z5342,Z1022,Z1022⟩,⟨Z2021,(R (R Z6769 u16 16) u92 92),Z2021,Z2021⟩,⟨(R Z2837 u87 87),(R (R Z7451 u92 92) u122 122),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4152 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32568 ok32568)
