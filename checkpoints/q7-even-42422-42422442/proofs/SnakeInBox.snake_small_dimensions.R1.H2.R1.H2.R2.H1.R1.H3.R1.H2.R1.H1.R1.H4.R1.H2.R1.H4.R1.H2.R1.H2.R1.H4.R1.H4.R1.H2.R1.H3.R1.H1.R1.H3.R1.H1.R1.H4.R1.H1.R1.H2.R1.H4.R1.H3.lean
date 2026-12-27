import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s21046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265069165716397735952) (lf 57349) (lf 57349)) (node (lf 130303739125901) (lf 8560081958509419560968) (lf 130303739125901) (lf 130303739125901)) (lf 1810643) (lf 3293453)) (node (node (lf 109960827576452) (lf 1008893184392282140) (lf 109960827576452) (lf 109960827576452)) (node (lf 1414197357364789274) (lf 134149814779916) (lf 1414197357364789274) (lf 1414197357364789274)) (lf 7315693637) (lf 3359055)) (node (node (lf 114910844559503) (lf 1008893184392462366) (lf 114910844559503) (lf 114910844559503)) (node (lf 128107668906121) (lf 1098975076840013872) (lf 128107668906121) (lf 128107668906121)) (lf 1080994218402152620) (lf 107212047810576)) (node (node (lf 86441664369572064459407374) (lf 1135039055815114804) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 132506252353681) (lf 8707655929791062081578) (lf 132506252353681) (lf 132506252353681)) (lf 139104664461525) (lf 123158389325876))) (node (node (node (lf 1335443) (lf 123151744991256) (lf 1335443) (lf 1335443)) (node (lf 16040468651) (lf 81373255860236) (lf 16040468651) (lf 16040468651)) (lf 761941) (lf 3522845)) (node (node (lf 3020005381) (lf 954857684640038940) (lf 3020005381) (lf 3020005381)) (node (lf 1564833) (lf 103364831641620) (lf 1564833) (lf 1564833)) (lf 7449927751) (lf 3391835)) (node (node (lf 10134659219) (lf 94561490010152) (lf 10134659219) (lf 10134659219)) (node (lf 7315529741) (lf 15839002732) (lf 7315529741) (lf 7315529741)) (lf 17114734831) (lf 116559171977240)) (node (node (lf 1368227) (lf 9372081013107238862932) (lf 1368227) (lf 1368227)) (node (lf 102762089264516544363790356) (lf 8707664940288851722288) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389615731) (lf 1080980471888609364))) (node (node (node (lf 10000375941) (lf 123151745089560) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176731336846) (lf 846766899294666764) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1826975) (lf 3326247)) (node (node (lf 87420906365067) (lf 1135017065582231580) (lf 87420906365067) (lf 87420906365067)) (node (lf 117111478853765) (lf 846774596413046804) (lf 117111478853765) (lf 117111478853765)) (lf 16175145189) (lf 3228009)) (node (node (lf 2080579607) (lf 1080977167783411752) (lf 2080579607) (lf 2080579607)) (node (lf 8781650092566125297806) (lf 8560081973902582349860) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129722695729) (lf 113254932439068)) (node (node (lf 26940786663461) (lf 116011094638640) (lf 26940786663461) (lf 26940786663461)) (node (lf 1827033) (lf 1098981675117740082) (lf 1827033) (lf 1827033)) (lf 139105067245757) (lf 79168327090192))) (node (node (node (lf 11208417415) (lf 1144024264971190296) (lf 11208417415) (lf 11208417415)) (node (lf 132503030833297) (lf 7231916387398939181068) (lf 132503030833297) (lf 132503030833297)) (lf 106994141370981130044981282) (lf 3391803)) (node (node (lf 26939175854089) (lf 1144052852273938460) (lf 26939175854089) (lf 26939175854089)) (node (lf 57729259970569) (lf 936838893184614436) (lf 57729259970569) (lf 57729259970569)) (lf 16846250155) (lf 3416479)) (node (node (lf 2080595979) (lf 9371873825534146887724) (lf 2080595979) (lf 2080595979)) (node (lf 7584096337) (lf 9003074047650059616292) (lf 7584096337) (lf 7584096337)) (lf 1085498367650955440) (lf 927848736225869854)) (node (node (lf 59926672416811) (lf 936836692550746120) (lf 59926672416811) (lf 59926672416811)) (node (lf 5973286937) (lf 127556100358206) (lf 5973286937) (lf 5973286937)) (lf 1148555360443678942) (lf 774698304234946576)))) (node (node (node (node (lf 1106053) (lf 9371900831738748370960) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 855787292420718600) (lf 130304007577741) (lf 130304007577741)) (lf 2056415) (lf 3375377)) (node (node (lf 2885804043) (lf 94560953106460) (lf 2885804043) (lf 2885804043)) (node (lf 1564735) (lf 801728704132038670) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 3375445)) (node (node (lf 97317584773261) (lf 7822320294045380313118) (lf 97317584773261) (lf 97317584773261)) (node (lf 8560262138234951729288) (lf 1062947379332612146) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1957999) (lf 1134996725959720976)) (node (node (lf 8191210140627843104910) (lf 8855365006862502707272) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1080987069898670224) (lf 882808892466692138) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1040503) (lf 927851487487967304))) (node (node (node (lf 1409359877) (lf 86864103194648) (lf 1409359877) (lf 1409359877)) (node (lf 12819194023) (lf 792721504743063564) (lf 12819194023) (lf 12819194023)) (lf 761885) (lf 3473695)) (node (node (lf 774698310208405636) (lf 1144008871808172060) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450145) (lf 10738630676) (lf 1450145) (lf 1450145)) (lf 15638257863) (lf 3318163)) (node (node (lf 1220629) (lf 1008900880973791272) (lf 1220629) (lf 1220629)) (node (lf 12249124504285802479628) (lf 846768000416923684) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 140203773452495) (lf 131952334995480)) (node (node (lf 88255274378863047984037892) (lf 87970326142988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9003002018649834406036) (lf 1044938479454978096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114833147) (lf 1144046259834699888))) (node (node (node (lf 13221666949) (lf 954857684640038936) (lf 13221666949) (lf 13221666949)) (node (lf 1369155862660481064) (lf 6272640659568023879692) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 1585320401457348696) (lf 3309867)) (node (node (lf 9731956871) (lf 1080977167783411740) (lf 9731956871) (lf 9731956871)) (node (lf 1026937276495052932) (lf 1098981673104474132) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1080992019110461640) (lf 3162479)) (node (node (lf 10671546503) (lf 1144037459110920232) (lf 10671546503) (lf 10671546503)) (node (lf 5436465225) (lf 846774597486788644) (lf 5436465225) (lf 5436465225)) (lf 13577312605488510795824) (lf 116553870237724)) (node (node (lf 57727649128487) (lf 1728700) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728711) (lf 1044939579771912254) (lf 1728711) (lf 1728711)) (lf 139104127525053) (lf 1008885487810871312))) (node (node (node (lf 40133852274697) (lf 1135023662652096536) (lf 40133852274697) (lf 40133852274697)) (node (lf 12013813906) (lf 7010564465713276665868) (lf 12013813906) (lf 12013813906)) (lf 1876163) (lf 3178821)) (node (node (lf 44533509398541) (lf 1008893184392364062) (lf 44533509398541) (lf 44533509398541)) (node (lf 99135754527527676485877768) (lf 11007164452) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68727060930605) (lf 3539325)) (node (node (lf 86871821664394) (lf 9298167914032467279916) (lf 86871821664394) (lf 86871821664394)) (node (lf 53331750363153) (lf 8707628905994274553894) (lf 53331750363153) (lf 53331750363153)) (lf 16443662515) (lf 1135014319085289502)) (node (node (lf 26941055082509) (lf 846766899026231304) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272265) (lf 130857722298476) (lf 15101272265) (lf 15101272265)) (lf 3252619) (lf 8264916043329066860560)))) (node (node (node (node (lf 1597573) (lf 9372080975723843518480) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 114358336749576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1663131) (lf 3424537)) (node (node (lf 13624254603) (lf 116553870016540) (lf 13624254603) (lf 13624254603)) (node (lf 8523341855) (lf 846773496498749454) (lf 8523341855) (lf 8523341855)) (lf 16443613413) (lf 3490133)) (node (node (lf 114909770817673) (lf 8265096195010743402526) (lf 114909770817673) (lf 114909770817673)) (node (lf 614411) (lf 129754989854828) (lf 614411) (lf 614411)) (lf 13503521126143666995278) (lf 13086457880)) (node (node (lf 123705863954577) (lf 8855446071655795523656) (lf 123705863954577) (lf 123705863954577)) (node (lf 942163) (lf 1098981674580869162) (lf 942163) (lf 942163)) (lf 17114783987) (lf 1144024269602144328))) (node (node (node (lf 4630618117) (lf 1008893184392282136) (lf 4630618117) (lf 4630618117)) (node (lf 16040419471) (lf 882793497290637324) (lf 16040419471) (lf 16040419471)) (lf 16980353237) (lf 3195173)) (node (node (lf 94567463469188) (lf 123151745187868) (lf 94567463469188) (lf 94567463469188)) (node (lf 1614019) (lf 8707601874500905631764) (lf 1614019) (lf 1614019)) (lf 15503777959) (lf 3473761)) (node (node (lf 46732801187861) (lf 116553870114856) (lf 46732801187861) (lf 46732801187861)) (node (lf 61028197523471) (lf 6567806592340562624548) (lf 61028197523471) (lf 61028197523471)) (lf 1974385) (lf 89620801110044)) (node (node (lf 94569074278532) (lf 104464342736958) (lf 94569074278532) (lf 94569074278532)) (node (lf 974937) (lf 104465416306736) (lf 974937) (lf 974937)) (lf 17114816747) (lf 774698303697911824))) (node (node (node (lf 2617368583) (lf 109955995041816) (lf 2617368583) (lf 2617368583)) (node (lf 11216124826914660876304) (lf 846770197829599244) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 123709622460577) (lf 3244337)) (node (node (lf 10671480971) (lf 1080980466318344220) (lf 10671480971) (lf 10671480971)) (node (lf 13893181639) (lf 134150351650836) (lf 13893181639) (lf 13893181639)) (lf 7181262891) (lf 3506545)) (node (node (lf 1261056275853262868) (lf 1008900880973856812) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 53331750412361) (lf 882808892064038948) (lf 53331750412361) (lf 53331750412361)) (lf 132507192074449) (lf 131954482479132)) (node (node (lf 57727112224777) (lf 6124949611188743929864) (lf 57727112224777) (lf 57727112224777)) (node (lf 2023575) (lf 1044949475376562256) (lf 2023575) (lf 2023575)) (lf 1139548160517701820) (lf 6346391609265000529936))) (node (node (node (lf 79791760605864921497911300) (lf 1144046255204073496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 29140480991253) (lf 936852085981970444) (lf 29140480991253) (lf 29140480991253)) (lf 1892547) (lf 3375433)) (node (node (lf 79724190736521) (lf 7600833264370896437278) (lf 79724190736521) (lf 79724190736521)) (node (lf 128106595147913) (lf 882798996190953514) (lf 128106595147913) (lf 128106595147913)) (lf 139104396091627) (lf 3441023)) (node (node (lf 1279072873654468620) (lf 1135020364117164084) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 132505178595529) (lf 855787294433984550) (lf 132505178595529) (lf 132505178595529)) (lf 64329148440629) (lf 123158389325864)) (node (node (lf 103915728511147) (lf 6494001586253917896712) (lf 103915728511147) (lf 103915728511147)) (lf 1007709) (lf 3178761) (lf 954842291477315600)))) (node (node (node (node (lf 1597575) (lf 3489890328) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488437388) (lf 6493920523659648335884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510321749) (lf 3391773)) (node (node (lf 1155085) (lf 139646432772124) (lf 1155085) (lf 1155085)) (node (lf 17114325151) (lf 747685509006147604) (lf 17114325151) (lf 17114325151)) (lf 16443547813) (lf 3424599)) (node (node (lf 7674638247921714299016) (lf 9298167906335885885470) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7315529803) (lf 1098982773421408318) (lf 7315529803) (lf 7315529803)) (lf 140203907735783) (lf 10939170840)) (node (node (lf 303139) (lf 9372081009808703979598) (lf 303139) (lf 303139)) (node (lf 1990867) (lf 9003074050948594499626) (lf 1990867) (lf 1990867)) (lf 1908953) (lf 1135020368882270286))) (node (node (node (lf 9463472261) (lf 94560953106456) (lf 9463472261) (lf 9463472261)) (node (lf 855780697633505422) (lf 1098966279404814348) (lf 855780697633505422) (lf 855780697633505422)) (lf 778271) (lf 3162407)) (node (node (lf 43432789794827) (lf 927851479636181020) (lf 43432789794827) (lf 43432789794827)) (node (lf 5704851525) (lf 8707628896098669903892) (lf 5704851525) (lf 5704851525)) (lf 108807456308923179341512744) (lf 3228003)) (node (node (lf 116558232961156) (lf 954873077803057192) (lf 116558232961156) (lf 116558232961156)) (node (lf 100949364644900102929432590) (lf 93469494558756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856913489) (lf 107213926793244)) (node (node (lf 1026915284114751620) (lf 1310803) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581655) (lf 127555160834096) (lf 581655) (lf 581655)) (lf 1711436586065756268) (lf 1143993478645219344))) (node (node (node (lf 11208302727) (lf 138546787024920) (lf 11208302727) (lf 11208302727)) (node (lf 1974449) (lf 9002776796880513089548) (lf 1974449) (lf 1974449)) (lf 1013431976714698912) (lf 3424567)) (node (node (lf 1187857) (lf 1135030259721961500) (lf 1187857) (lf 1187857)) (node (lf 1646665) (lf 801730904363253796) (lf 1646665) (lf 1646665)) (lf 15906726059) (lf 3187075)) (node (node (lf 1269787) (lf 8855337969871575646252) (lf 1269787) (lf 1269787)) (node (lf 62127843434513) (lf 1098981674178215972) (lf 62127843434513) (lf 62127843434513)) (lf 132507057660081) (lf 878296495940796446)) (node (node (lf 1053936882281627786) (lf 7010393326728413020168) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5973385289) (lf 1099008064067895404) (lf 5973385289) (lf 5973385289)) (lf 14093884496544902398014) (lf 774698303698042896))) (node (node (node (lf 900799099506311300) (lf 86864908501020) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228276263) (lf 12617613324) (lf 4228276263) (lf 4228276263)) (lf 8929278100447367282850) (lf 3375437)) (node (node (lf 88520417992841) (lf 9297933719155262193694) (lf 88520417992841) (lf 88520417992841)) (node (lf 128106595131529) (lf 103365905481776) (lf 128106595131529) (lf 128106595131529)) (lf 132507057823917) (lf 89619861536784)) (node (node (lf 10551960965571011592206) (lf 1144030862041055284) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 132505178595473) (lf 6567833617236861780010) (lf 132505178595473) (lf 132505178595473)) (lf 139104664576213) (lf 1144021519279570988)) (node (node (lf 95119232770189) (lf 846770197561163784) (lf 95119232770189) (lf 95119232770189)) (lf 614427) (lf 3326217) (lf 7600959357463881646096))))) (node (node (node (node (node (lf 90117) (lf 8855364976076177129488) (lf 90117) (lf 90117)) (node (lf 103915728511141) (lf 96766150443016) (lf 103915728511141) (lf 103915728511141)) (lf 1810635) (lf 3162383)) (node (node (lf 1138699) (lf 1080950779503951900) (lf 1138699) (lf 1138699)) (node (lf 1414197357364723738) (lf 720657313769357326) (lf 1414197357364723738) (lf 1414197357364723738)) (lf 7315693605) (lf 3440975)) (node (node (lf 88520417976457) (lf 1080950779504132126) (lf 88520417976457) (lf 88520417976457)) (node (lf 8560262142083443769540) (lf 11812470832) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1135039063399415980) (lf 900827137522073616)) (node (node (lf 88521357582479) (lf 1144052852273938484) (lf 88521357582479) (lf 88521357582479)) (node (lf 1080987069898670280) (lf 9002803834970951778346) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1135041812513980628) (lf 138549404860468))) (node (node (node (lf 1597587) (lf 131948911755288) (lf 1597587) (lf 1597587)) (node (lf 11879637135) (lf 738678309214519308) (lf 11879637135) (lf 11879637135)) (lf 8389369941) (lf 3359007)) (node (node (lf 3020136461) (lf 1008900880973791260) (lf 3020136461) (lf 3020136461)) (node (lf 1548465) (lf 855771900063236116) (lf 1548465) (lf 1548465)) (lf 7449927719) (lf 3440987)) (node (node (lf 10403094675) (lf 900814488306286632) (lf 10403094675) (lf 10403094675)) (node (lf 7315431437) (lf 15973220462) (lf 7315431437) (lf 7315431437)) (lf 16175194319) (lf 116561319460888)) (node (node (lf 1400995) (lf 9298240000213807661152) (lf 1400995) (lf 1400995)) (node (lf 102762974726248130400632852) (lf 855787295105073200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1024123) (lf 1144030866671910996))) (node (node (node (lf 11074117765) (lf 131948911853592) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 7010501415318493364236) (lf 1450033) (lf 1450033)) (lf 1843297) (lf 3162411)) (node (node (lf 9731956875) (lf 1144024264971190300) (lf 9731956875) (lf 9731956875)) (node (lf 1026937276696404162) (lf 97866467393556) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 132506789388489) (lf 3309929)) (node (node (lf 204823) (lf 1008922871206674472) (lf 204823) (lf 204823)) (node (lf 8781650092566125265038) (lf 8707655926492527198244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129722499121) (lf 113262784528412)) (node (node (lf 22542605918217) (lf 122608164405296) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777863) (lf 12617924658) (lf 1777863) (lf 1777863)) (lf 139105067180221) (lf 900799095143366672))) (node (node (node (lf 13356032135) (lf 1144027563506122776) (lf 13356032135) (lf 13356032135)) (node (lf 16174686353) (lf 8560081960708442816524) (lf 16174686353) (lf 16174686353)) (lf 1892581) (lf 3506491)) (node (node (lf 44533509398543) (lf 774706000279437342) (lf 44533509398543) (lf 44533509398543)) (node (lf 57729796874249) (lf 1062939682751217700) (lf 57729796874249) (lf 57729796874249)) (lf 15772246187) (lf 3441021)) (node (node (lf 253979) (lf 8265096202707324796972) (lf 253979) (lf 253979)) (node (lf 6510223377) (lf 129753378816036) (lf 6510223377) (lf 6510223377)) (lf 1085497268139327664) (lf 954870333990141982)) (node (node (lf 24741897609229) (lf 10738532360) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101272277) (lf 129755123646526) (lf 15101272277) (lf 15101272277)) (lf 1148555360443547838) (lf 7379472327789397770256)))) (node (node (node (node (lf 1138821) (lf 8855446040869469945872) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 12617580552) (lf 103915460010125) (lf 103915460010125)) (lf 2056403) (lf 3457297)) (node (node (lf 9597722763) (lf 3489988636) (lf 9597722763) (lf 9597722763)) (node (lf 516127) (lf 6493992582353198022670) (lf 516127) (lf 516127)) (lf 16443580645) (lf 3391829)) (node (node (lf 114909770817677) (lf 9371846796239801221150) (lf 114909770817677) (lf 114909770817677)) (node (lf 8560262142083443769480) (lf 11946688562) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129856929871) (lf 1135014318145765392)) (node (node (lf 8191210140627843072142) (lf 8265096218100487585864) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8855446076609906933904) (lf 936852087995236394) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023667) (lf 954873085252239432))) (node (node (node (lf 2483101701) (lf 774706000279355416) (lf 2483101701) (lf 2483101701)) (node (lf 11476983951) (lf 801728703997820940) (lf 11476983951) (lf 11476983951)) (lf 8389369885) (lf 3490079)) (node (node (lf 79174300680324) (lf 109955995041820) (lf 79174300680324) (lf 79174300680324)) (node (lf 104466222547104) (lf 6272631656766815633428) (lf 104466222547104) (lf 104466222547104)) (lf 15638257831) (lf 3375457)) (node (node (lf 29139004497941) (lf 1080958476085461032) (lf 29139004497941) (lf 29139004497941)) (node (lf 1695823) (lf 8560036937906308562980) (lf 1695823) (lf 1695823)) (lf 17114718439) (lf 131954482479128)) (node (node (lf 88255274414891845003001860) (lf 122608164110348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9002984002601856041108) (lf 1062952877964492848) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980599027) (lf 1144052856904466556))) (node (node (node (lf 13221798021) (lf 1008900880973791256) (lf 13221798021) (lf 13221798021)) (node (lf 11216124826914660876304) (lf 6494001588452941152268) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1585320401457348688) (lf 3326251)) (node (node (lf 10671497359) (lf 1135020364117164060) (lf 10671497359) (lf 10671497359)) (node (lf 1630279) (lf 12617678868) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 3342703)) (node (node (lf 86871553228934) (lf 900814488306352172) (lf 86871553228934) (lf 86871553228934)) (node (lf 6510223439) (lf 7010564478907416199204) (lf 6510223439) (lf 6510223439)) (lf 132507192107241) (lf 116561319460892)) (node (node (lf 57727112241161) (lf 1540191) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728663) (lf 12752224318) (lf 1728663) (lf 1728663)) (lf 1139548161054703836) (lf 1080943082922541072))) (node (node (node (lf 40134926016521) (lf 1144030862041055256) (lf 40134926016521) (lf 40134926016521)) (node (lf 16241811618) (lf 8707664920497642422284) (lf 16241811618) (lf 16241811618)) (lf 1876131) (lf 3227973)) (node (node (lf 44533509398537) (lf 1080950779504033822) (lf 44533509398537) (lf 44533509398537)) (node (lf 128106595147973) (lf 11141382182) (lf 128106595147973) (lf 128106595147973)) (lf 7584194605) (lf 3359103)) (node (node (lf 1279038238836817932) (lf 9371954890327439704108) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 62127843385361) (lf 846773498109362214) (lf 62127843385361) (lf 62127843385361)) (lf 16846315699) (lf 94568939094056)) (node (node (lf 59926672416805) (lf 7010501413119470108680) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843417) (lf 134156257230956) (lf 1843417) (lf 1843417)) (lf 3293443) (lf 8855211853688846254096)))) (node (node (node (node (lf 1138823) (lf 86863432089624) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 127552476479496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 2056347) (lf 3473689)) (node (node (lf 11476787339) (lf 123151745089564) (lf 11476787339) (lf 11476787339)) (node (lf 1564831) (lf 12617629710) (lf 1564831) (lf 1564831)) (lf 15906676933) (lf 3539285)) (node (node (lf 114910844559497) (lf 8855392005370522796062) (lf 114910844559497) (lf 114910844559497)) (node (lf 15772278987) (lf 134153036365940) (lf 15772278987) (lf 15772278987)) (lf 13503584176538450182222) (lf 89620801110040)) (node (node (lf 15100813471) (lf 9372081006510169096264) (lf 15100813471) (lf 15100813471)) (node (lf 679955) (lf 12617859114) (lf 679955) (lf 679955)) (lf 17114783975) (lf 954876383787122766))) (node (node (node (lf 2483200005) (lf 1080950779503951896) (lf 2483200005) (lf 2483200005)) (node (lf 12819161231) (lf 936836692819181580) (lf 12819161231) (lf 12819161231)) (lf 794719) (lf 3227941)) (node (node (lf 94567664820356) (lf 131948911951900) (lf 94567664820356) (lf 94567664820356)) (node (lf 1630403) (lf 90169885884436) (lf 1630403) (lf 1630403)) (lf 1908841) (lf 3490145)) (node (node (lf 10000416900) (lf 123151745187880) (lf 10000416900) (lf 10000416900)) (node (lf 100949364644900102929465414) (lf 846770199440212004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856946281) (lf 107212987154460)) (node (node (lf 125355869642914) (lf 116012436684880) (lf 125355869642914) (lf 125355869642914)) (node (lf 729111) (lf 7674728336952530599984) (lf 729111) (lf 729111)) (lf 1144052860663513322) (lf 79168327057424))) (node (node (node (lf 4764852231) (lf 113254932578328) (lf 4764852231) (lf 4764852231)) (node (lf 1450157) (lf 7231889365801174908940) (lf 1450157) (lf 1450157)) (lf 1013431976714764496) (lf 3309873)) (node (node (lf 10671480967) (lf 1135023662652096540) (lf 10671480967) (lf 10671480967)) (node (lf 15503794375) (lf 747687708834709540) (lf 15503794375) (lf 15503794375)) (lf 16040960235) (lf 3359091)) (node (node (lf 10330573011789929414664) (lf 1080958476085526572) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 44535523123217) (lf 936852087592583204) (lf 44535523123217) (lf 44535523123217)) (lf 132507191877809) (lf 138551552344092)) (node (node (lf 57727649128457) (lf 6272523563778688778248) (lf 57727649128457) (lf 57727649128457)) (node (lf 9076798002143725928598) (lf 1098992670905106512) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1139544861982818492) (lf 711647909451644944))) (node (node (node (lf 79791760605869320014209030) (lf 1144052852273938456) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 64324987412517) (lf 1044938477039058956) (lf 64324987412517) (lf 64324987412517)) (lf 1990891) (lf 3408201)) (node (node (lf 88520417992845) (lf 7822194193255813709854) (lf 88520417992845) (lf 88520417992845)) (node (lf 128107132035269) (lf 1062942981286101034) (lf 128107132035269) (lf 128107132035269)) (lf 132507057873069) (lf 3473791)) (node (node (lf 10478164980977407000588) (lf 1008922871206674484) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912858284177) (lf 12617826342) (lf 114912858284177) (lf 114912858284177)) (lf 68727329169461) (lf 131948912074792)) (node (node (lf 97318390292621) (lf 8560036922513145774088) (lf 97318390292621) (lf 97318390292621)) (lf 761883) (lf 3211529) (lf 1008885487811067920)))) (node (node (node (node (lf 1204363) (lf 109955994845208) (lf 1204363) (lf 1204363)) (node (lf 11879669927) (lf 846758103201513484) (lf 11879669927) (lf 11879669927)) (lf 794717) (lf 3440925)) (node (node (lf 24740957921293) (lf 94561490010140) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564861) (lf 765699907515662356) (lf 1564861) (lf 1564861)) (lf 15369543845) (lf 3473751)) (node (node (lf 7674638256168252850316) (lf 9371954882630858309662) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7315480589) (lf 12751994942) (lf 7315480589) (lf 7315480589)) (lf 132507192058063) (lf 13086654488)) (node (node (lf 319523) (lf 9298167936022699835476) (lf 319523) (lf 319523)) (node (lf 1744981) (lf 129753781469226) (lf 1744981) (lf 1744981)) (lf 135256306680024) (lf 1144027568137027662))) (node (node (node (lf 10000343173) (lf 3489988632) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176731369638) (lf 10738565132) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1843423) (lf 3211559)) (node (node (lf 43432789794823) (lf 954873077803057180) (lf 43432789794823) (lf 43432789794823)) (node (lf 6778593349) (lf 846773496901402644) (lf 6778593349) (lf 6778593349)) (lf 16175145191) (lf 3309923)) (node (node (lf 116558232961156) (lf 1008916274136809512) (lf 116558232961156) (lf 116558232961156)) (node (lf 131405666967695) (lf 6567833613938326896676) (lf 131405666967695) (lf 131405666967695)) (lf 62129856913457) (lf 10939170844)) (node (node (lf 1368103) (lf 1826976) (lf 1368103) (lf 1368103)) (node (lf 974871) (lf 9003074054247129382960) (lf 974871) (lf 974871)) (lf 1711436586065756252) (lf 711647907975233552))) (node (node (node (lf 10134610055) (lf 139646432870424) (lf 10134610055) (lf 10134610055)) (node (lf 16174686353) (lf 93467883945996) (lf 16174686353) (lf 16174686353)) (lf 1013431976446263456) (lf 3506487)) (node (node (lf 9346855575561) (lf 1144037459110920220) (lf 9346855575561) (lf 9346855575561)) (node (lf 44535120453701) (lf 103365100175396) (lf 44535120453701) (lf 44535120453701)) (lf 16846282987) (lf 3219847)) (node (node (lf 2080612379) (lf 9298059827641410191404) (lf 2080612379) (lf 2080612379)) (node (lf 6510223433) (lf 12617809956) (lf 6510223433) (lf 6510223433)) (lf 132506789224625) (lf 89620801290270)) (node (node (lf 1417261) (lf 8559919828922833928200) (lf 1417261) (lf 1417261)) (node (lf 5973385241) (lf 15839232108) (lf 5973385241) (lf 5973385241)) (lf 115457101795695841518534718) (lf 954842291477217296))) (node (node (node (lf 900799099506311300) (lf 900806791724777500) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1396180759832051734) (lf 114358605185036) (lf 1396180759832051734) (lf 1396180759832051734)) (lf 7315726437) (lf 3391821)) (node (node (lf 97316511015049) (lf 9371720695450234617886) (lf 97316511015049) (lf 97316511015049)) (node (lf 128107668971721) (lf 855780696961564720) (lf 128107668971721) (lf 128107668971721)) (lf 139104396091565) (lf 107212047581200)) (node (node (lf 10551960982613777399830) (lf 1080987063388209204) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 132506252353737) (lf 846773498377797674) (lf 132506252353737) (lf 132506252353737)) (lf 16980549861) (lf 113262784528436)) (node (node (lf 130303739125925) (lf 8707628889501600137224) (lf 130303739125925) (lf 130303739125925)) (lf 1007643) (lf 3178765) (lf 7822320286348798918672))))) (node (node (node (node (node (lf 90119) (lf 8265096187314162008080) (lf 90119) (lf 90119)) (node (lf 97318390243469) (lf 846774595607740424) (lf 97318390243469) (lf 97318390243469)) (lf 2056413) (lf 3293455)) (node (node (lf 1006739467) (lf 1134993975837704220) (lf 1006739467) (lf 1006739467)) (node (lf 16980091053) (lf 846758103335731214) (lf 16980091053) (lf 16980091053)) (lf 7852564517) (lf 3457359)) (node (node (lf 97316510998665) (lf 1134993975837884446) (lf 97316510998665) (lf 97316510998665)) (node (lf 7969930299079227113608) (lf 103366039699506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1135037413930598572) (lf 1008913528579162128)) (node (node (lf 8191075032088930599054) (lf 7822347338732888768584) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1008921229322158224) (lf 8707664936990316838954) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2023543) (lf 138551552344116))) (node (node (node (lf 7158066364012550996100) (lf 138546786828312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040468647) (lf 747685508469276684) (lf 16040468647) (lf 16040468647)) (lf 6241820701) (lf 3408159)) (node (node (lf 80999653353768227677749252) (lf 1080958476085461020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1548449) (lf 1062937482922655764) (lf 1548449) (lf 1548449)) (lf 16040927463) (lf 3473755)) (node (node (lf 12013707411) (lf 927836086473162792) (lf 12013707411) (lf 12013707411)) (node (lf 12249124504285802479684) (lf 16375873652) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 140203773485263) (lf 123156241842200)) (node (node (lf 1466531) (lf 9372081019704308629600) (lf 1466531) (lf 1466531)) (node (lf 9003002018649834406084) (lf 882808892869345328) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833459) (lf 1135030264486920288))) (node (node (node (lf 13221601413) (lf 138546786926616) (lf 13221601413) (lf 13221601413)) (node (lf 62125695639569) (lf 8707601870102859120652) (lf 62125695639569) (lf 62125695639569)) (lf 12986944728738600517712) (lf 3195179)) (node (node (lf 113809185431691) (lf 954876376337989660) (lf 113809185431691) (lf 113809185431691)) (node (lf 1026930679425286276) (lf 855787293226024980) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15638241481) (lf 3342697)) (node (node (lf 253975) (lf 1080987063388209192) (lf 253975) (lf 253975)) (node (lf 8781650092016033906830) (lf 9002803831672416895012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129454063665) (lf 116553869975580)) (node (node (lf 57727112241189) (lf 127557510332520) (lf 57727112241189) (lf 57727112241189)) (node (lf 2023641) (lf 104465550524466) (lf 2023641) (lf 2023641)) (lf 139104664527037) (lf 927820693310242832))) (node (node (node (lf 1122313) (lf 1008922871206674456) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 8707655913298387664908) (lf 1466419) (lf 1466419)) (lf 1925349) (lf 3350935)) (node (node (lf 26939175837705) (lf 86864908582942) (lf 26939175837705) (lf 26939175837705)) (node (lf 99135754527527676485877828) (lf 1071946882005975076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1941613) (lf 3473789)) (node (node (lf 10671579283) (lf 9298113870836938735660) (lf 10671579283) (lf 10671579283)) (node (lf 7583965201) (lf 6494019617145101828134) (lf 7583965201) (lf 7583965201)) (lf 111830139851395719213236274) (lf 1008913529518686238)) (node (node (lf 59926403964965) (lf 6125057697579801018376) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564368585) (lf 129755526299716) (lf 14564368585) (lf 14564368585)) (lf 1148555359906676926) (lf 7600833256674315042832)))) (node (node (node (node (lf 1204357) (lf 9298167898639304491024) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 7231979435594699227144) (lf 130304812884133) (lf 130304812884133)) (lf 1728667) (lf 3375385)) (node (node (lf 10403029131) (lf 109955994943516) (lf 10403029131) (lf 10403029131)) (node (lf 1040447) (lf 846766899428884494) (lf 1040447) (lf 1040447)) (lf 15638241477) (lf 3424597)) (node (node (lf 114910844559501) (lf 7822347315643144585246) (lf 114910844559501) (lf 114910844559501)) (node (lf 8560262142083443753096) (lf 107764757299268) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129856897103) (lf 1144021517400522768)) (node (node (lf 8191210140077751713934) (lf 9298113886230101524552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1080987069898621072) (lf 1044938479052324906) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2089207) (lf 1008916280780783688))) (node (node (node (lf 4630585349) (lf 86864908501016) (lf 4630585349) (lf 4630585349)) (node (lf 16040419495) (lf 103364831576076) (lf 16040419495) (lf 16040419495)) (lf 15101305045) (lf 3522847)) (node (node (lf 774698310208405636) (lf 113254932578332) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 565315) (lf 6493992585651732906004) (lf 565315) (lf 565315)) (lf 16040911015) (lf 3408225)) (node (node (lf 46731190542357) (lf 1135001672419213352) (lf 46731190542357) (lf 46731190542357)) (node (lf 61028331806735) (lf 91270471270436) (lf 61028331806735) (lf 61028331806735)) (lf 17114718415) (lf 138551552344088)) (node (node (lf 88255274414894044026257412) (lf 122606553661476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9003002017000365523092) (lf 1098981674983522352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599019) (lf 79166716444688))) (node (node (node (lf 1006706695) (lf 1135001672419213336) (lf 1006706695) (lf 1006706695)) (node (lf 1369155862660481040) (lf 8560036924712169029644) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 1585320401457315920) (lf 3178801)) (node (node (lf 113810124972175) (lf 1144027563506122780) (lf 113810124972175) (lf 113810124972175)) (node (lf 5302198343) (lf 107762072190996) (lf 5302198343) (lf 5302198343)) (lf 7315742763) (lf 3457393)) (node (node (lf 1261021641035644936) (lf 927836086473228332) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7583965263) (lf 8707664933691781955620) (lf 7583965263) (lf 7583965263)) (lf 132507192107217) (lf 123156241842204)) (node (node (lf 26940786647049) (lf 1827004) (lf 26940786647049) (lf 26940786647049)) (node (lf 2023623) (lf 1062957276816310340) (lf 2023623) (lf 2023623)) (lf 1139548161054703804) (lf 1134986279256293392))) (node (node (node (lf 40134926082057) (lf 1144037459110920216) (lf 40134926082057) (lf 40134926082057)) (node (lf 133052920774802) (lf 97865930522636) (lf 133052920774802) (lf 133052920774802)) (lf 1925351) (lf 3342661)) (node (node (lf 10035389090457605750796) (lf 774706000816341022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 128107132035271) (lf 792727003643379754) (lf 128107132035271) (lf 128107132035271)) (lf 8389500973) (lf 3383707)) (node (node (lf 10478164980977407000588) (lf 9298239971626505338924) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 62128917192721) (lf 8560081975002093977638) (lf 62128917192721) (lf 62128917192721)) (lf 9224480056519836713138) (lf 107213926793256)) (node (node (lf 59926672416781) (lf 8560027915313891016712) (lf 59926672416781) (lf 59926672416781)) (lf 1777865) (lf 3326211) (lf 9297933711458680799248)))) (node (node (node (node (lf 1204359) (lf 2684583960) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 129751499767816) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9224371956932425629850) (lf 3522841)) (node (node (lf 11476885643) (lf 131948911853596) (lf 11476885643) (lf 11476885643)) (node (lf 2089151) (lf 8560145012202737745934) (lf 2089151) (lf 2089151)) (lf 15906676901) (lf 3359063)) (node (node (lf 114910844690577) (lf 9298113863140357341214) (lf 114910844690577) (lf 114910844690577)) (node (lf 13893197963) (lf 1540256) (lf 13893197963) (lf 13893197963)) (lf 140203907735787) (lf 107212987154456)) (node (node (lf 15100813457) (lf 8855446074954330406990) (lf 15100813457) (lf 15100813457)) (node (lf 1745107) (lf 8707746001783609655338) (lf 1745107) (lf 1745107)) (lf 2023657) (lf 1008919579315667022))) (node (node (node (lf 4630683653) (lf 1134993975837704216) (lf 4630683653) (lf 4630683653)) (node (lf 16040583335) (lf 1044923083876270092) (lf 16040583335) (lf 16040583335)) (lf 778319) (lf 3309861)) (node (node (lf 1171471) (lf 138546787024924) (lf 1171471) (lf 1171471)) (node (lf 1663171) (lf 6494019607249497178132) (lf 1663171) (lf 1663171)) (lf 62129453998121) (lf 3514795)) (node (node (lf 116558232961156) (lf 139646432870440) (lf 116558232961156) (lf 116558232961156)) (node (lf 100948774286038799349235726) (lf 8707628904894762926116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856946257) (lf 10939072540)) (node (node (lf 1026915284114751620) (lf 122609506451536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680007) (lf 8707746005082144538672) (lf 680007) (lf 680007)) (lf 2072701) (lf 954842291477086224))) (node (node (node (lf 9597689991) (lf 116553870114840) (lf 9597689991) (lf 9597689991)) (node (lf 16174686381) (lf 8560054939110678544396) (lf 16174686381) (lf 16174686381)) (lf 8302034753247350751392) (lf 3359031)) (node (node (lf 13892837519) (lf 1144030862041055260) (lf 13892837519) (lf 13892837519)) (node (lf 15503843527) (lf 765702107344224292) (lf 15503843527) (lf 15503843527)) (lf 16846266603) (lf 3252619)) (node (node (lf 1261056275853262856) (lf 1135001672419278892) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 62128917192783) (lf 1044938478649671716) (lf 62128917192783) (lf 62128917192783)) (lf 132507057856721) (lf 139651063988252)) (node (node (lf 1400875) (lf 6493884492663606050824) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 13960183888) (lf 1777753) (lf 1777753)) (lf 2089087) (lf 7822131135164449013776))) (node (node (node (lf 79791760605869320014209028) (lf 86864103194652) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 64324987412501) (lf 1062952875548573708) (lf 64324987412501) (lf 64324987412501)) (lf 1925315) (lf 3424585)) (node (node (lf 97316511015053) (lf 8264916051025648255006) (lf 97316511015053) (lf 97316511015053)) (node (lf 114912455598217) (lf 11409817642) (lf 114912455598217) (lf 114912455598217)) (lf 139104127639725) (lf 3506559)) (node (node (lf 1279072873654419468) (lf 1080980466318344244) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 132506252353743) (lf 104464745218086) (lf 132506252353743) (lf 132506252353743)) (lf 16980549875) (lf 94568939159596)) (node (node (lf 130304007577771) (lf 91268592222216) (lf 130304007577771) (lf 130304007577771)) (lf 679963) (lf 3227913) (lf 1134986279256490000)))) (node (node (node (node (lf 1335435) (lf 113254932381720) (lf 1335435) (lf 1335435)) (node (lf 12819243179) (lf 7674512144379207122956) (lf 12819243179) (lf 12819243179)) (lf 8389402717) (lf 3473693)) (node (node (lf 1946296333) (lf 900814488306286620) (lf 1946296333) (lf 1946296333)) (node (lf 12819341489) (lf 792721505279934484) (lf 12819341489) (lf 12819341489)) (lf 7449944167) (lf 3490135)) (node (node (lf 7674638256168252850312) (lf 9372026940224896368670) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7315529797) (lf 13959954512) (lf 7315529797) (lf 7315529797)) (lf 16175194343) (lf 109964249595928)) (node (node (lf 352291) (lf 9371954912317672259668) (lf 352291) (lf 352291)) (node (lf 64327135043605) (lf 846774598292095024) (lf 64327135043605) (lf 64327135043605)) (lf 2056315) (lf 1008922875703066708))) (node (node (node (lf 11074084997) (lf 109955994943512) (lf 11074084997) (lf 11074084997)) (node (lf 1071953479747289230) (lf 6272631652368769122316) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1827023) (lf 3227943)) (node (node (lf 9961376916589078724614) (lf 1008916274136809500) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97926681115941660810297348) (lf 7010555462912068419604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789404873) (lf 3178857)) (node (node (lf 14228299908) (lf 1080973869248479272) (lf 14228299908) (lf 14228299908)) (node (lf 8781650092566125297862) (lf 846773497975144484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856716849) (lf 13086654492)) (node (node (lf 10847144904496058220550) (lf 116011094540324) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 103367511432038938879508502) (lf 129754184122416) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1711436586065690716) (lf 79167521783824))) (node (node (node (lf 11208351879) (lf 954873077803057176) (lf 11208351879) (lf 11208351879)) (node (lf 11879686289) (lf 846773496364531724) (lf 11879686289) (lf 11879686289)) (lf 876645) (lf 3522871)) (node (node (lf 26939175854093) (lf 1135039055815114780) (lf 26939175854093) (lf 26939175854093)) (node (lf 57729796874309) (lf 855774099891798052) (lf 57729796874309) (lf 57729796874309)) (lf 16040943819) (lf 3375485)) (node (node (lf 237595) (lf 9371846803936382615596) (lf 237595) (lf 237595)) (node (lf 7583965257) (lf 104464611000356) (lf 7583965257) (lf 7583965257)) (lf 1085498367919587504) (lf 107212987334686)) (node (node (lf 26941055131685) (lf 76974940848136) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510288969) (lf 15973449838) (lf 6510288969) (lf 6510288969)) (lf 140204578889967) (lf 1008885487810969616))) (node (node (node (lf 109960357789828) (lf 927828389891653660) (lf 109960357789828) (lf 109960357789828)) (node (lf 1396180759831953430) (lf 9003074034455920082956) (lf 1396180759831953430) (lf 1396180759831953430)) (lf 7047258181) (lf 3457357)) (node (node (lf 114908697059465) (lf 900806791724957726) (lf 114908697059465) (lf 114908697059465)) (node (lf 119311039013001) (lf 882802294725836848) (lf 119311039013001) (lf 119311039013001)) (lf 139104127590573) (lf 107212047613968)) (node (node (lf 10551960982613777399822) (lf 1135030259721961524) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 123709085524113) (lf 7231916403891613597738) (lf 123709085524113) (lf 123709085524113)) (lf 16980549845) (lf 116559171977268)) (node (node (lf 103915460059277) (lf 846773496096096264) (lf 103915460059277) (lf 103915460059277)) (lf 104576584825608356753915930) (lf 3195149) (lf 8265042144118633463824))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9298113855443775946768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 97865662087176) (lf 130304007577765) (lf 130304007577765)) (lf 1810587) (lf 3326223)) (node (node (lf 2885787659) (lf 1144001175226662940) (lf 2885787659) (lf 2885787659)) (node (lf 16912982188) (lf 738678309348737038) (lf 16912982188) (lf 16912982188)) (lf 6778560549) (lf 3539279)) (node (node (lf 114908697043081) (lf 1144001175226843166) (lf 114908697043081) (lf 114908697043081)) (node (lf 8560226109437932765320) (lf 855781796473192498) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1135039063399366828) (lf 1080971122617221136)) (node (node (lf 8191210140627843104918) (lf 8265069196502723313736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1080978823360086160) (lf 855787294702420010) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 8523800691) (lf 139651063988276))) (node (node (node (lf 872488965) (lf 139646432673816) (lf 872488965) (lf 872488965)) (node (lf 16040468623) (lf 765699906978791436) (lf 16040468623) (lf 16040468623)) (lf 1024093) (lf 3440927)) (node (node (lf 95117487743109) (lf 1135001672419213340) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685025441) (lf 1071944682177413140) (lf 12685025441) (lf 12685025441)) (lf 16577798375) (lf 3539291)) (node (node (lf 12013723795) (lf 954857684640038952) (lf 12013723795) (lf 12013723795)) (node (lf 12249052440094292082700) (lf 6494001601647080685604) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 17114718443) (lf 123158389325848)) (node (node (lf 88253503491431971867082756) (lf 9372081028500401651824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8117540287063797563540) (lf 936852088397889584) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1040507) (lf 1144037463741677664))) (node (node (node (lf 11074183301) (lf 94561490010136) (lf 11074183301) (lf 11074183301)) (node (lf 1369121227708629008) (lf 90169349013516) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 12986944728738600517712) (lf 3244331)) (node (node (lf 87420906365063) (lf 1008919572671741980) (lf 87420906365063) (lf 87420906365063)) (node (lf 8412670170696942895236) (lf 1062952876085444628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175145161) (lf 3195245)) (node (node (lf 10671546515) (lf 1135030259721961512) (lf 10671546515) (lf 10671546515)) (node (lf 1712209) (lf 96768029491236) (lf 1712209) (lf 1712209)) (lf 13577312605488510992464) (lf 116559171977244)) (node (node (lf 26940786663433) (lf 1540179) (lf 26940786663433) (lf 26940786663433)) (node (lf 1777815) (lf 129754318340146) (lf 1777815) (lf 1777815)) (lf 139104664395965) (lf 954842291477118992))) (node (node (node (lf 22541666230281) (lf 1080980466318344216) (lf 22541666230281) (lf 22541666230281)) (node (lf 434227) (lf 96766418878476) (lf 434227) (lf 434227)) (lf 1990885) (lf 3547567)) (node (node (lf 44531361882121) (lf 900806791724859422) (lf 44531361882121) (lf 44531361882121)) (node (lf 99135164195684672269221896) (lf 1098968479770247204) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8389533805) (lf 3506557)) (node (node (lf 10671579275) (lf 9371900847131911159852) (lf 10671579275) (lf 10671579275)) (node (lf 62128917192777) (lf 846770199574429734) (lf 62128917192777) (lf 62128917192777)) (lf 16846332147) (lf 1134996726899245086)) (node (node (lf 59926403964941) (lf 6493992579054663139336) (lf 59926403964941) (lf 59926403964941)) (node (lf 1777877) (lf 129756331606096) (lf 1777877) (lf 1777877)) (lf 1148553160883421374) (lf 7822194185559232315408)))) (node (node (node (node (lf 1335429) (lf 9371954874934276915216) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 104462731952136) (lf 130303739076749) (lf 130303739076749)) (lf 2056395) (lf 3408153)) (node (node (lf 11476770955) (lf 113254932480028) (lf 11476770955) (lf 11476770955)) (node (lf 8523341855) (lf 846770197963816974) (lf 8523341855) (lf 8523341855)) (lf 15638241445) (lf 3473749)) (node (node (lf 97317584773257) (lf 9298086841542593069086) (lf 97317584773257) (lf 97317584773257)) (node (lf 647243) (lf 114361827065936) (lf 647243) (lf 647243)) (lf 69826572574799) (lf 10938974232)) (node (node (lf 10805829777) (lf 9371900862525073948744) (lf 10805829777) (lf 10805829777)) (node (lf 696403) (lf 1062952877561839658) (lf 696403) (lf 696403)) (lf 2023655) (lf 1135017070347386952))) (node (node (node (lf 2483134469) (lf 954849988058529816) (lf 2483134469) (lf 2483134469)) (node (lf 16040583339) (lf 855771899526365196) (lf 16040583339) (lf 16040583339)) (lf 16980386013) (lf 3178789)) (node (node (lf 94567664820362) (lf 116553870114844) (lf 94567664820362) (lf 94567664820362)) (node (lf 581699) (lf 846766899831537684) (lf 581699) (lf 581699)) (lf 16577781927) (lf 3440993)) (node (node (lf 46732801155093) (lf 1144008871808172072) (lf 46732801155093) (lf 46732801155093)) (node (lf 61028197556295) (lf 6494019616045590200356) (lf 61028197556295) (lf 61028197556295)) (lf 9372026984762366017742) (lf 139651063988248)) (node (node (lf 125905692565637) (lf 122607358967856) (lf 125905692565637) (lf 125905692565637)) (node (lf 729159) (lf 12617908272) (lf 729159) (lf 729159)) (lf 17114816755) (lf 711647907975200784))) (node (node (node (lf 2617319431) (lf 1144008871808172056) (lf 2617319431) (lf 2617319431)) (node (lf 1369155862660448272) (lf 6494019602851450667020) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 123709890896033) (lf 3211569)) (node (node (lf 13892722831) (lf 1008922871206674460) (lf 13892722831) (lf 13892722831)) (node (lf 98531217785703672605851654) (lf 129752305074196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449960491) (lf 3482023)) (node (node (lf 10330573011789929414664) (lf 954857684640104492) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5436465169) (lf 855787294299766820) (lf 5436465169) (lf 5436465169)) (lf 132507192107185) (lf 123158389325852)) (node (node (lf 57727649128485) (lf 720652915320127496) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630359) (lf 13154877508) (lf 1630359) (lf 1630359)) (lf 1139548161054572732) (lf 1143993478645252112))) (node (node (node (lf 79791760533807327459983364) (lf 1135039055815114776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 133052920774802) (lf 882808890453426188) (lf 133052920774802) (lf 133052920774802)) (lf 1990887) (lf 3342663)) (node (node (lf 10035389090457605750792) (lf 7379472335485979164702) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 114912455614601) (lf 103365502828586) (lf 114912455614601) (lf 114912455614601)) (lf 110016824881924623630630956) (lf 3408255)) (node (node (lf 1279072873654468628) (lf 1135017065582231604) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 123709085573321) (lf 96768163708966) (lf 123709085573321) (lf 123709085573321)) (lf 2007157) (lf 109964249595944)) (node (node (lf 59926403915789) (lf 90169080578056) (lf 59926403915789) (lf 59926403915789)) (lf 761931) (lf 3547567) (lf 9371720687753653223440)))) (node (node (node (node (lf 1335431) (lf 94560953008152) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486540) (lf 720657313635139596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1810525) (lf 3375389)) (node (node (lf 13624500363) (lf 138546786926620) (lf 13624500363) (lf 13624500363)) (node (lf 17114325151) (lf 738678309751390228) (lf 17114325151) (lf 17114325151)) (lf 16443547845) (lf 3408215)) (node (node (lf 6493974569610265067656) (lf 9371900839435329765406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1053955576127045770) (lf 1062953976402378814) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16175194347) (lf 13086556184)) (node (node (lf 123156108132496) (lf 9298167932724164952142) (lf 123156108132496) (lf 123156108132496)) (node (lf 1728707) (lf 8707908131370195288106) (lf 1728707) (lf 1728707)) (lf 2007273) (lf 1080977173353726030))) (node (node (node (lf 4630814725) (lf 1144001175226662936) (lf 4630814725) (lf 4630814725)) (node (lf 16040386703) (lf 1062937482385784844) (lf 16040386703) (lf 16040386703)) (lf 1040479) (lf 3326245)) (node (node (lf 43432789811215) (lf 139646432870428) (lf 43432789811215) (lf 43432789811215)) (node (lf 1613893) (lf 846770198366470164) (lf 1613893) (lf 1613893)) (lf 13282160193960349040680) (lf 3539297)) (node (node (lf 14228299922) (lf 927851479636181032) (lf 14228299922) (lf 14228299922)) (node (lf 100949364644900102929465358) (lf 9002776810074652622884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856946225) (lf 13086556188)) (node (node (lf 125355399856260) (lf 129757338665068) (lf 125355399856260) (lf 125355399856260)) (node (lf 974919) (lf 107763951239216) (lf 974919) (lf 974919)) (lf 14020088513050675347548) (lf 1134986279256260624))) (node (node (node (lf 10134560903) (lf 123151745187864) (lf 10134560903) (lf 10134560903)) (node (lf 1450129) (lf 8707628891700623392780) (lf 1450129) (lf 1450129)) (lf 1013431976714764448) (lf 3408183)) (node (node (lf 7600770206283894702214) (lf 1080987063388209180) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8486430125394151096454) (lf 792723705108496420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726091) (lf 3449251)) (node (node (lf 1261056275853246472) (lf 1144008871808237612) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 53331750412305) (lf 1062952877159186468) (lf 53331750412305) (lf 53331750412305)) (lf 132507057856689) (lf 774708756708950046)) (node (node (lf 10994736873683535806474) (lf 846753704886501384) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510288981) (lf 15570796648) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902529118) (lf 9371657637358869921808))) (node (node (node (lf 79174032212100) (lf 774706000279355420) (lf 79174032212100) (lf 79174032212100)) (node (lf 64324987297813) (lf 1098981672567603212) (lf 64324987297813) (lf 64324987297813)) (lf 1990851) (lf 3457353)) (node (node (lf 114908697059469) (lf 8855211861385427648542) (lf 114908697059469) (lf 114908697059469)) (node (lf 128107668906181) (lf 801737501433020464) (lf 128107668906181) (lf 128107668906181)) (lf 139104396091621) (lf 3539327)) (node (node (lf 1302559) (lf 1135023662652096564) (lf 1302559) (lf 1302559)) (node (lf 123709085573265) (lf 127554489745446) (lf 123709085573265) (lf 123709085573265)) (lf 16443662549) (lf 1144008874291871788)) (node (node (lf 103915460059301) (lf 6494019600652427411464) (lf 103915460059301) (lf 103915460059301)) (lf 1007691) (lf 3293449) (lf 1143993478645448720)))) (node (node (node (node (lf 1597579) (lf 116553869918232) (lf 1597579) (lf 1597579)) (node (lf 11879669903) (lf 8707529812508821061644) (lf 11879669903) (lf 11879669903)) (lf 6510321693) (lf 3490077)) (node (node (lf 3020038157) (lf 927836086473162780) (lf 3020038157) (lf 3020038157)) (node (lf 12819341473) (lf 801728704534691860) (lf 12819341473) (lf 12819341473)) (lf 7047274535) (lf 3359067)) (node (node (lf 7674638256168252833928) (lf 9372080983420424912926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 5436383245) (lf 15570567272) (lf 5436383245) (lf 5436383245)) (lf 140203907735759) (lf 113262784528408)) (node (node (lf 1351843) (lf 9372026969911710318676) (lf 1351843) (lf 1351843)) (node (lf 102762974726248130400632900) (lf 7010564485504485965872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523849851) (lf 1008922877850550356))) (node (node (node (lf 13221568645) (lf 116553870016536) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176731369614) (lf 6493992581253686394892) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 2089183) (lf 3309863)) (node (node (lf 9961593089371192508422) (lf 1080973869248479260) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 125908377215173) (lf 8707655917696434176020) (lf 125908377215173) (lf 125908377215173)) (lf 15638257865) (lf 3211625)) (node (node (lf 1237015) (lf 1144024264971190312) (lf 1237015) (lf 1237015)) (node (lf 8191291231262545068174) (lf 7231916400593078714404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129722695761) (lf 109964249595932)) (node (node (lf 126455045701766) (lf 122608164306980) (lf 126455045701766) (lf 126455045701766)) (node (lf 1777875) (lf 855787295239290930) (lf 1777875) (lf 1777875)) (lf 1711436585663037532) (lf 774698303697944592))) (node (node (node (lf 13355835527) (lf 1008916274136809496) (lf 13355835527) (lf 13355835527)) (node (lf 16174686381) (lf 7010555458514021908492) (lf 16174686381) (lf 16174686381)) (lf 876647) (lf 3359035)) (node (node (lf 44531361898509) (lf 1144046255204073500) (lf 44531361898509) (lf 44531361898509)) (node (lf 44535120437257) (lf 882795697656070180) (lf 44535120437257) (lf 44535120437257)) (lf 16040943787) (lf 3391869)) (node (node (lf 2080595987) (lf 9298086849239174463532) (lf 2080595987) (lf 2080595987)) (node (lf 5436416017) (lf 127554355527716) (lf 5436416017) (lf 5436416017)) (lf 1085498367919390896) (lf 900827138461597726)) (node (node (lf 26941055131661) (lf 738678308946083848) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510288921) (lf 16376103028) (lf 6510288921) (lf 6510288921)) (lf 140204578824383) (lf 1080943082922639376))) (node (node (node (lf 109960827576454) (lf 954849988058529820) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228276267) (lf 129751768203276) (lf 4228276267) (lf 4228276267)) (lf 7047258149) (lf 3490125)) (node (node (lf 114909770817679) (lf 954849988058710046) (lf 114909770817679) (lf 114909770817679)) (node (lf 128107132035209) (lf 1062946279820984368) (lf 128107132035209) (lf 128107132035209)) (lf 1135039063399416036) (lf 878288798419763216)) (node (node (lf 10551960982613777367054) (lf 1144037459110920244) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 132505178546321) (lf 8560081977201117233194) (lf 132505178546321) (lf 132505178546321)) (lf 16443547861) (lf 123156241842228)) (node (node (lf 130304812884139) (lf 7010555456314998652936) (lf 130304812884139) (lf 130304812884139)) (lf 1827037) (lf 3244301) (lf 8855337954478412857360))))))
set_option maxRecDepth 524288 in
private def p21046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1adc0bd862d8cce18b214fc889193220e40a1876b125e10dc14f82a50542326c494819311c60a445e5492184f6196636b8658853f326441c814312421dac4978437053e2c944dd8c9b125231fc6318c5f124d326e20f83df1902054463bc6af0c231b5c3084bfd8b1e162c23c492b97fa320a492c43f052e061c20985e28edb050c145876c924731dc311476d87be10cc0b18bbf02f51dae444858d087e0a7c3b5876d1932249449183ed0b36131425f892b193a326c2f14c9d8b6216bc23c492b8b1a10fc14f876b0eda31ac495829508f216c42f149258852249264dc2a105362a82496c0410266006c058492b873216bc2b649258b1a10fc14f82950bc6179c202840b0b521424290852d125a24ac49284e706ba10d418782cd06661a043768679064a0adc15c892707ce0e9264cc921025620e260fc395183d325e1ca83a8992b139c2df4c91872a0e92359c6b50d65323e269854b188931ae092826898bf15cc4964c5d82de3006628860e97f7056c0a08c4902f52efe60081508dbf05740b74081887e0a6429085e680ff01fc00480808d8f10fc14c85e28d1b129424486c68c57149c29584788a33163421f85750af616a428c429f98be24bc648858d087e15bc14f88e303260a5c49485e3086616742d486df12590a7e444862b124e15f414f892c8c57323c0b18439192215bc346892907ae31ac2b3c38f18b90a7e62f892f0b46163421f829f0ed6248431585e30ace0a2c5df462b82c610e41448bf304ce18ac5fd86b50cc5324e2d185ba977f09ac1338bbe99230a7c58a45198bc2145628a851908f132362198bf50d561bb43118bf2877710dc1dd4c778dda1aaa1ddc4490d561bb431186eb0775317e2d384370ade222441c8c8f191a24b462f8927124231dc49485bb180e320262fc889191e20e40ae856f071e317a646c889191e20e40ae856f1919323e212842b124e15f44964c8d8afa249c490838f02620f6c62e4c8b887631fa644c26717f531961ed838f18c91976333865c990f1aac3ecc6ed0dd51a360ad8425071e065463587d910720f6c0a083a30d161a3437086d70c4a183c30d8179029e321606d816c990710dc2c482910bb11b7e20e85bb0dbe1b84356844907be20e263bc42b0876167c63f819311c620e40ad812b02de31dc30f429f853e249c2be828699030f7c2244c7f87ce10b422b4c7d82c6168c21c814504ce0a2c14086610dc218940bd4c7b8876318a638c2d1061531b637086de98b71b8c63783a2853f0e3c2b78889084a0a7c4978c6d18e224a46358c5b11c6064c631892d0b3e20e41ed83a318f31a4463bc6b50dce16ea62dc88918d610941c7815b18b60e8c1ed883898eb1a2c639c6e10ce531c64448425071e15bc1eb8c7118d60e8a638c3d7053e24bc44484250d161b843568437089131b64448425071e15bc220843b11c624a40ad83d718da3172637c6d70d1931b64448c6b825a20e2634c38f07ae0e8c6078bf498cf1b7c37086ee98cb0e8c0a88c618d161b8430743bb82f60eec2ec429f8b1a10fc4448425071e15bc0ae8c61125a170449085e302620a2414b829f11c610e4631892907ae0e8c5f9868b0dc21892631c3eb189d31862da828698bf0f6c0968c5d8746316e34686d70c3605ba62cc4a50bc1301e60386de89b70e542bf84db08f1315e2ba857b08f1315635a862a98a730240b74c518dc21862627c42f08ad313621f858d0bc5312e2cf85ba989305bc31184b18dda185a0d4c037035112be25884af07a5018e0d084b100c5311e04780a8988b12242804c438346023c0fe81d898831364047820103b130fe1238c2b985618c261ec5c509221412059c4910b9d02be057800b016530ee2678c3888a30f0c1e28450987302240eb4c37885a0ea261ac6430c5d09be0d2826e98670ab41ce82bc986318c4615824897df06945f74c2f810a03740524c2d87ca0f4a363c54b0991018e03181be8d831b5436045fd8db617f231cc0dd048d185631c86d90c9a091a2f7cc23049d06e60cf80470371174e2f786148b9b173420285d280bf017c1e942c985620b22277c4ef049230ac363420b833e010c10581b098571b6c3274507833e141a614c6d90c7118f60cf804b093606da2f4c5e90c79309e26a84d7082930961248c238c721b64326463b8c76191636d864498430ac4025849b0589307e1f383aa8c871b6432146018d521802335c6d50cd530760cf804b093606d2319c6d50c65138e24180330359025e271809703b109be2b4826e8d7317a435c84608a0f09a4135800d08ce06e2281c50308ca141a60dc19d00a206f260cc6ed0c451fe63fc835f06ba0d2440147f998321ffc1a687f898330d941a78988982f013c24f81bc982b11e428d850088a310ec22885e1081e0cf233bc6cf0ced27b60e481c113d9304e21d83eb08ad304621e8c0489bb0bdc17583d2861b059c0124307861a0f0c18344db89ba136c20a4c0f8d5a3036370868a981710941d0816d0d1a1b5c30d4c098c32301e37086ac864f0c3c1934c0585a20d0a601c1551803188c376860c97ff17645fec62b0d6a1bd25fdc15d05012fe604a81d889fb1274267851089eb13d427e847897ef099c13d4bf588660f5c20c844897e705140bd4bf188660db41ef844c888b0f7c222408d811a024420a4bef824a09b25f6c1990351) (ReplayFast.packedGroup 6 0x34d61488d35190534f61dc82e699eb15bc67a4d3b998a33cc2e74d39859a0cd269bc42f08b134d637a8c5502fd34ce1f584529a6305040ad81789a5f148c1a04c0f981e0e7a696c41f0892056c3558c1902f1321e64384489a570ae41d083251a5319f4347488988420ae444483a098e70b9463983249a4f332c2dd4d258196045a691c2991899348624b82c49a3f0fac22d4d1d97da30ac1284d1b87f20cd268cc447181e0e8a2f5c6950d11174e214812d0ba511862f584609a2312341624c618a660cca0a7cc61029d33be04780b09937194c1234c6989be076261ccc3902a9126e24d81b498731844357844c982f16a42f04c15861e0cca605c41f19812fee02482c48ba70ae41d086930ba632624f6c50f06651b4e36985608db70f9c36d492f807e1bb624982c48dc300ec01f83a68db710b422946d9869a139c36bc3250666055c33c44db8aee136a36ac4351a210e961ca83a48da7134c60a46cf87da33ba365c43319351b2621c8bfa8d8b0e3c60546bb883231a235ac42b125d0d0e21e83428353121c0d446a9833630e2353c1c713d91a6e0e58c1689c70664271417d887205f2226c433089906f60cd81bc83af06740eb42bd855a0af20d6c19903590cd621a833487470e3c1d1439f871e0e7a225c4330895176621b85d8830310e40c04179887205e20bfc43902fd175e21b85d68bb710dc2ed4339886a0ce2199c43506650cde21a8336835706640d541a78332069a337c6b50cdd187e35a861e8beb1b542fa46318db618c233ec6cf0cf9182e367860a8d2f1b5c34b46998dc21a6233dc6e10cf5159637685648ccb1bb434d465f8dda197a167c665059d1a9633286ca8d471994362466d8cca19b2302c6a90c0917de35485f68d431b6436446038db2180a2b2c6d30ac9118635d846087fb1a9c1fe469f8d4a0ff234ec6a307f91a6e34f83fc8d331a841fe43bd8d360ef234bc699077919be34e83bc8bdb1a5c1de42cf8cde0b3a003c5ed000d32ee2d381631975345e0a2817b887205ea660c3df088f10cc2234c5988623302602c43f18b10dc61b88c049a2b065462f4c6b834a31aa61dc19d187506de0cf81b685870ac416142c785620b1a2b6c3990ad92fe60d18bf88367067c0d941b5833e06d20d8c19f036106fe0d081be88b310ec22c44578876115a22ac43b08a9114e21d8452875b0e541d643a7872a0e9a1d5c39507550b1615882c4867f10f419f445b8876116a16bc2b305ad07660d181d8868310f41a0433d887a0cf21a2c43d0689178621f85e08bcb10fc2f2426d834a09b2134c1a504d109ae0d2826a831711040c54185888206120c3c441030d062622081888bc710fc2f145e7887e179a626c5a9189931060d18c40812f068c04b418d88820632689c2d307a534460bc83f90669343e2818d0d89ce2c82685c4e7061e0c9263bc143088b0f7c219815518ee1112684c3ed1a0f131c2cd4d05807201da660c3950b02330262cc59318b132d6330862498b715cc62d46238c461bb465a4d0388760fb41bd845a998704b42198cc29a0310ac64946df88561b7a345c68b0dc2183c0a645678ae6159a67fc15b11c519fe37386b50cfd316e1c7842b18b51a0634086e699fb0b3419382e718e731cc33d4cfb82b605ba67cc48f0991316e2dd813118b5222663a82e4818f10cc44440c18182031c01245678856159a224c4330891317662e814c99ef10e40a0817a924f067c4934cf58252325a679c5ad0b5611e233ac6d70ce933be263837f04b6158c2b084f709e2147423c8c570b16166a35bc4f719dd199e35b86df0c43199c3104cf1885e328a677c4f108f133b60ad8690980b148c60246eb8dda10dc37585d8989f10ec6274ceb813a2772674c43319ca2222673c4d30a0133963558ce38dda1bac66fc5a7086e0a3466f4ce1883e169c0ae828f07770eec1d983b117fd337e2c485d899bb1bb432f8cdb8b4e0a346444a33813a28ca66cc0990651301622080d518090e861c783a0874b0e9415f850099af10940968c6485d30b341744cd58dda188c3484cd3885232da1d4c3e707513346098816e8acf04c42b34ccf8cb209f22f5c0070d5217aa666c41f02b61dae21c876a97e702743f7469188720a445f946198d5a1b8430c81708c2719dc30946818d6a1a420abc6ed0d0105360ab83b30299332621f8cc899970fec1f8816e87530e541d440ed813a0d3c0764cc98a421792366c6cf0d99331e04e8174862f10544948316998b163c25d859a9987050c64d4cc1857e0e921d4c57d075132661ed8c98997f10ac095892f1802054265ec5a719770a3c5ffc43717fd32e60ae892e996f02740b64c63886610742cf8c62996b185c0b84cb38c3e1ad43734bff97fe05ea650c43f1941317e21d8c5e9963168c63c4caf82c632b613d82810caf195c330c6e10cc132ae1c782b9073d32a601c80ac8cab1bb432a45278a4e329a34ac6ed0d2a0ef2653c5910b2611e2652c3fb1905328e21d837b07d2114a342c6cf0d0932862d485e2993f01a40aa4c99825a0542640c0af18ff027451d48e388720a444714c638bb2321c2244c5f8702116261bc4ab09910d0e1bc8342925f04ac0b7492b80d2053a494c4f10b5a172a493c48f036512c60b784b10dd5238e2cf892b17e50ea621883a89113107c6404839872a30da3b5cc810282)) (q (ReplayFast.packedGroup 6 0x162466d865704f51916322864e8c47057421581708a53107c67d414d8a5205344b388491b2e258c6dd88f3031e188c3f3469382561b2a311c143083e253c25886110d5e1b3a258c12b02a10536294814d032a064c258882b0f62109404e815b0c4635aa258c14d032614a425887570eb233c421783db032606542128d33068e0dd434987d111de23c40348cfc8d27363c217819307d6352465286930ade331415082a5189a17342e787770ef213dc6794759825a109462988f9109623b23abc12d0326065421287eb11ee056c3ab8d5f0c4a314465b4757832623dc3ab8bf312d91d5e0ad83db0ace254a0a6c5291b7e05343ab46eb8dd61aaa3abc4251b3e213c423815d19b604c40b7861f0cc51b3e1b1844685b7248c6d4414d9b7e365c2948c6505b6337209ec067029904de09e800d026d0b6e16d8d8f11ea063c3f48371828604b42128c990c1e314466342db85b6063c0a1842519321844357844706c6109464c86110d5e111c2e9834b0fc60dc43f242db825a10941c7819702863264306860f0c22303435783a1088e306421b858919da1a543ab875905b61b3c4774cdd98ca14a42588cdc98bb019c62e4cdd828632644a98cdd0c1932163138611193131966df8c651b3e25aa632c5291b2e36fc0968425054231340a18c990c1e18446288c0d0d5e0e842238363063e1fbc0b6818f02b623ea5f3c3ed098e0c0a425c1430ae63192258c529109612c44b3c849190a064c47981411b3e2f9c4b34d9b98da189265ec6e70c3e1ad2642c849032623cc4b2842b05161b24095894e8963212c25885288d2705040ad83db025a10946ab83a30d121a4c60c8621190a05e2624c30f0cca185a258c193189212c44158d9b109e16240ad81451979368e1ec8d2a9b37367c62444b197e604b42584d8f825a109414886c897e7064c5f98d499b3e23ea5f9cca50282056c1ed812d085e10940ca8d331b3e2fcc0b686c50572185c4ae8c1906de366c0bc4ca5832a367c3f74c49832a31243d8884d0a62140c6a44c49825a064c0ca8c4905520a9414f8ca5198709145d74ca587b61fb46a987e098931a243498c190c421b7c6b588f8909714a46c7884b189132866d186169893258c20f8d9708921aac3ec8d9f19be259a5f1c4890b99212e6c7852917c63124425812d1a4625ac258c42502ba12c466f4c4997ea1aac3ec8d231986337c4274be3884a2f8c42588f5025a056c6248d6a97c72f8c661882a97c72fd43558be30fb230646528ca10b1a213a6c7cdb91b7e23cc0c789630fce0db46c7829e9b7f36e42948dbf109620ac0c787b117ea1ab4628842502ba02740b84dbf9b2e14a4661896902ba159c4a84dbd825a364a6dcc5291b7236ee4248963051633326dcc52918a635a44254675825a109433a4d938dbe30240634c53825a109414586c897c704b421280c70d5a314467d467598a6031a294cbe31b2606540c987bf10ee205c45288a102820f6c2948cf1113a01a433a4db78a46158233accf1113a10bc699834706ea227c15c80b7059a19d2294c52910ed36ce6a383388a53229c21181410a52226c0978c649b27364c45088171b2e050c6cf88a90b120a346d9889a9b230d8c6c84db59a821aaa6d9c12f04ce054413d86550c19341602c8d049b630ad420a4d9397c6229445388a31142205c6cb8d93115236be2c4828d18c5364e2c68d93010221da6c9cd6b1b2618926d6c5210bcd36ae68b84489b5310642234d958a3e0cf25f1cd95102e2f8c0c988771b3e22a46a2c14117cf162465d4be39b2a22840c98195114e205c1ed887702821efc5f1889d00d2355444d4be3914e21dc3df85310a060d942738be706de227c05b8be31a8a22a25f1c29505162f8a6d3c5731925369614a852d0bcd368e60c8d6a9b33129464e4d6997ea345e14581630d56306468b4ca1994a213c65082891ad133560a0812f02a2319430683f319a936566cc8d948777058c14785a707750b3e02181b4800f0b3c0034d999b3e228c450881717ea1aac20c8d991b430db46c8829e9b331f6460c8d99194a22a26cfc2a11899367614a85e29acf02dc6b383369b3702dc4b04d959b2e36526afc1631abd36663df818f10ed365e6cb884907be258a6cbc3db07ae212a6cac8171142229c4518bf50d5a364e44d8c0d1aa536460338c768cdb19b431b4d8f8fce21244b2896300ce107463b4529913615cc45345258a52149423c4d8d82b605ea16bc2d707a5362e0988aca9b13051465d4d878dba16da6c2c0b71a7134a621083271a520e7a6c1c5a30cc935b630b8c1902ae35b40bc40ed81da14dc1944d81892e0b0a693c6ad18a231b46934d7f87ee0ca26bec6b3089535ee18786649af302dc0be4d77859a3052068c0d101a600926bac523068535ce49184469ae316a42c685e09adf1a143584d6d87720cd26b5c28b1ad3058c68b4d6787f205e26b2c2d1071133f604e82b919f9358e628816c9ac30f341a24d5f851e33da6aec0450589356e291833c8dab184436a4d5987a2061a6abc14f07453556097814f1aa7108c0978573074535462be8c908ceb0b9c33a86d49a9f0ca433e861c9a9302bc2738d489a9b01e46a5c0150265352604e8a7e9a8f1a143144d458b3e34d26a1c0410151350660c87d9194b32943484d3f803604ca63acc75073d1b5631386830da9) (q (ReplayFast.packedGroup 6 0x2e540f581dd17312e565dd81e517052df65be81ed03be2e525becbb503ce2df26c1cba5175a0e7455d42c986160c1424682c898eb015401c807a90030d941b0834d10011d1e377866105010b961c784210d3100963a3874b004901d663a82e480e701cc0008074960b058c6c147698ece1da401248898312062c2038b0488ab04bc444441186ee11541e183c7067e10440c247b188421ec2611c1c9184532962138ca49aab0f6c6aa44b1828612c269ac1451a6922261ec8888862b136418a4e1583be381a4c4c3611311363e01d80769a33106468c4d79839a38524b1c1dd12c515961c885649753023c5d44d53807a06c262cc3db1aa506a60cc81a88b7f0f8c2df45e58326363a2c9c3e518b116466cf8c7a8a2b164c2c88c9d0a2a1792616c39518591b5e18786d68db30c3c21386d89657159c1fd8c5a94030a5462643a38ae60e8a4f9c3e3085a32422d9c5b30829279620985d08d4f279450086a7165607344f94b6d851e35e25a0c34717ce1e261a5835b0f1123be20d834b061e23bc6d44a0193ca28045a081c316d92f9e15882b317cd394e1f383a69ca3302c6048cb885b704bc095874a82f70b6c0bd431583ea1402062c0c5062a0cfa26acd6f09fe13542f04c61859a10a41f082b9025a0e84444868902ae31822dfc42d074d16e62dc83f10b7d393e1f883fb0ed5270e02289bf89260b2234dc51d0a2e11e20cdc19b0d3526de0d181d908ea009211ec0f3047926be24782ce935b26b44db81eb135d26ae4d589c3137d39360e781e9053d270e0f489c299ef058c67b4e4b891e392601e81b49c8f17dc31a4e4588da1402721c603017d38460ef8e109c830a3446a4e3f85fe01ea71ec62f0c8630ea71dc4ab1c7301640df4e37865a13f271ac645049930ae61586389b1316246c44bbf977e0292719c601014938960278e249c63193c1254e2f8112075a716c0e1048d38ae26781d69c5314ec24e84b89c4f0144712c4a30379388e2678e089c43014424f81bc92830d5c1b689409b530f5c6d44e1f80e238762fa86509c3712e470cc6a30c8138260448e09048d30d661a81d69c2f0fb403e4e1583ba384e0158bec9baf12746eb4e11810e382a6ebc47f1bae383e0178bec9c1b0bd46104e0b899e092c704c64503ad308e028849f0496308c0de4e07810e075a6ddc293031e36ea6f7c03901e237ba4c4c34b06b626226b7c4d309fd354607e838c8a370f9c2188d5085ab146c16a833c8de71224248859a86671bcc2eb83b1076e111c6b783328de71bcc37a86850d660ccc1d784469757297459e81ef17550b1601f848d05f20b12702c4d9092a07ec2804ba983f2010c0584b2783f637d24f8c00f003a02c224bc493092e17324f2c9f1039e07240e989e493e32c9c0e881c513e12e365c68bae964f2c9c4f34b8d96b607a453c4b55971a2d540ee8ba894e72d5453981e9175137ee6fd8b5a9c0707140e48b3c9c03007c00880b09bff12540da4dfd9ad61d8a68cc3d71a310b6e1eb82da9bf729e40f18b929bf312640d94b61808606c25a2c4df18852cde59b8b6103c22d12523cb47148e07b45b14df79642079c57a4b8584fe2bd25a6c09709be2fe420a4b2783962c9a59dc28b17892cc65988b3b174207745a64b3b83c2079459d4b31970a2de40f58b309beb12540d9413b808204ea0bac429014605ca0b5c16b07e605d26f9c43109ee16042e54df1808a37be04580aa9bdb158c19d855c9bd7011c02583a69b6b36d42244de986a2302a477c8ef0d59379e3128d63813a10a46b14ddf9922377c64b4457854a115a6f2cc010dbd378e1468bca9bc3325c64881251bbf01240994ddd945e2b741078b169bb70f941854ca7808201141d340c182ca0304186c165031606240a4830c8193329c2f340c381860324012420f8086083a6eccc9d0a4f178c29385e48d9f0da43674dd789721a8c31b4dd586aa1baa6cbc18f1b2d2a8e0968aa29ba70a8458a4dd1854a2f0a6e7ccdf122d318e2c48c6282cb05940a381869b9b05043494dcb897201c46e4c5f70d85371e35680c69b8b050c3494dc386760e226e0c30f066d36fe0958aca9a57103c2f249ed86ba0c3c16689ec98c30d741878c611a5536ee06581889b7304b41ed88f382b623ca6d9ccdb0cc21bbc66f4d978526032c0c54d8f9b1e115c1e283c71249363e2038405052e35643634d4982562aa267ec5210ab933ee1f4837d08b5337633b83bc998f04b45544cb782b633da652c4e7194932c604e842902e132962d185bc98f330643ec8cdf1ad6241a632c4730a0106066d9818097e714245f1c2950bcd0e8e63c83a2977f18cc2ff4b8f87b6108c2b98cb11aa52c161e3845694a30a2c483495392a629445828b7a94a307740f48a50960b078c52e4953967a254c599496783ba07ac5c7496383ca2eaa4a9c1df1481248e0238921893206d247bc4fb042523ce0a08bbf19ed23c6117855c8d9f01a422242fb8b4e1b3a176c2fb05da0f4a254c4a9094e0f4a42fc3d707b60f6442f48ef8cf60ca2425c48b17c51fa60ce81dd03511f9e5ef8bc304e62d6a3bbc77716251f962c486eb8dd6111a107c495041e06d23e8c29112f11ec615c83a08eef1ddc582477986ea11623bbc27315b51b3e36785d88cbb197437b475987d2115a3abcce30db91b3e49086f08d97050c32bc267051a) (ReplayFast.packedGroup 6 0x259c4b18b7a90132cf45ab81e11665201e03383db180633da0c0c2cd06a602dc0c04805884a3342101c2031aa5175e24181ef1c1d0ede0ab87d9182a0edc2eb47f185263982226cc0708991f560958d928f8f10ac36447478b4e0a343a347b58fe21ed40a18ee10faa1f1c34986cb18fa20144048591100d3b863f887b50f8e050c34986cb100a1794404474784ce1d1c66f45d98dde176276fcbdb16b607945c94edd885a1b84632468b825e1a2a305c34b089a182c3554e89849219442f48e269ce716342f347fb9ce60eb464b83e51ab91f6e74487db00da019c3fd4e899d122172717c4cd1c5d0b0e17982c29db7076c2804ed9878e01825e0c10d015d2d6610181b280c3018c0df806107a5138e13b84e29693004c005807a95932b245578b5904ea2d22564cbc1158209cc5644bc184ee09c45e041ab890a09dc01981aa97c300b45f080709daf11fc0d546418c82192c76ac1bd000a075a769c19119f53b461be83e908a5327e1f08c9e9d9f16240a28ecd82c6169c1338cac8d171a2c3d8418586ee06125c2cb1b170a2c2a765caa904e22c2a764ce791aca0e32763cb5b159609c45e14ec594160b845e74e7987da0fac1c6431386260d123ffc54505c61ffa091c12302d1391e145873297c3391c0d44bb198a21ab422546e78dce1acc6d44b7595d609e45854b5d97622dd40e481c703822f845078b5d1ccf00f4247c48f036d399657d827915ed15a62b4826a82f3058c0a281789757013401380db00e129d623d849f05c614fc25c4a4194ea29024dace6703b1138627081d8936726cc4da84148c13185c36e86df1a0204a43044ae7839e383a53acae7175607a453a4ae783de07ac52e4a4196ae29045d54adf95ce2a5c1ce8ade9af7162413e46c982561b22343c41b06c6112a305c435083635ea208c4310b52172a1dac12302650cbe1da832f0d31061606684110322100c203833f079e06121dcc35707de1aac34383b881db0c3c1a780b7085202740ad8179066e1894314867b0c1603b2237c00d001209b423781be9cc7003400581f703b211cc1364d678262286a64ec3811a3d13162c68da4897f131425f8c9c87df055c60c8d668773112c22683ef1d8905f61ab83b90d5605f2208c1910821332614a8cc8873f0f5c1cf47b187b21ec263ac0f118e90c5e6d88316997f050c65f45d387b6174a66ac3db19a9355e1ed8d5698c30d346304e5f8b1a398a6b0cd610bcd346e1db85da87e710747328ea4875f051468d417d816e0d5c72f844d07e60fbc1d7817d1a8e39e2762c3b3066d1a1e1f9844a866f02dc34383369cbf0d5c22583b90d551a460978d1887eb162434883f50d29393e10b8e7b042129060f68a408fb71f6c034893884b7096c5d74db58b3e16f212dc1eb16b5030e12d80c29afb019c0aa4bff87be050414885891b6a393c1f98bfe9a3716245ff40c38186046237acd7d0de931de0368c768773055c60c80b702fe05f41dc8d1a86e70dcc72f4ec3898612f423c4db1872e36c261cc36d08990e7e20c839e86d30da40348c389acf02dc6b383b9067136561bc8d948213042c08485629aeb0b446ba433581320cd2010c00f004204ca760cc97075a0f946104ebf95d207045754ebd9376105275dc1ef15fd3ae635286409a430e9c6908c969d6f011c0d84eb586a205ea19ac117023e02d41a3833498bf10bc62f46098ade1822759c1c71c493ac645b812f11a935d60678d7485cf0b341a482e680bb01740df461389261244648415382a6184c17446878d0e18b40bc4eaf996616f2756c56f07553aae145876a9d5313645fc43a388460e8a3b5c41d0ed532d665a82829d4f234c15c88c09aff10a40518170835b11fc0d64b6d82c62db22f0c09b02e116de65380aa856f0c9415b85b688a3114428f83750806101419e83cd0bc135de273842b013a0d940b8861d8c3a188433e86e91afd11861a48d76817302e42304ea5883a1122751c6a50c6d3a8665981709d3f148c2ae4e9d86fe158a74dcb0313c607345744d6d816e0c3c6b681709a9f02746a78cb09d3307e46234e9789260b0a72bc3e91b370dbc2294cd9842608442728cd89b0b366c6b5483986be0c3c6c2460987c620e2077c60901dd1de61f18ca718c917f62fe85f288a3147c1ba877908a2114a21cc439061e02dc1a78e5702f20ed474ac6990c490ade15b856f13e50e8e09783a29d2707745ad4e91861e0b92747c30f02ae19941da8c149d1b010c7374e8b895e06fa2d9c47708ea0ad42d94e89907e01ac3da4e87892e0b0a742c047036d3a0e0238dfe9d03248c61089f298cb0f8c41c8d210b7d119e2338c649cff13640ec4e7d833e068c1084d1185e6344273dc495036d39e605b83349cef21ac15c88609b0f168c5828d869ceb0f0420a4e738922124c1d64b0588722c12738c34b08990c6618c86649cdf12640db4e6d852a2f2a735c5a90ba139a61668e569ccf024c1204e65980e324a28ac5151b5913ce27984789cc70a546d64e6184b20aaa6b2c3091aca0c1a72fc2d1018939761ad8c0f8572303c223434186820d14168838c9cb713b42dc4e5986b61ffa1d2c3e50749395e18780b702f2351c19a4d7f8b7a0fc46bf496191f6258405b87ee9cab076423281b4976b0acc1cb83d2972b13ac2a448c7918e0d2c45c48c786920d6c4634b37966e)))) (q (q (ReplayFast.packedGroup 6 0x1e6c133871f027204bc5c78a9f1b3e1e623cbc95908861e5c6728a268f2f2d041b0879697ef338c30b4ae1825a2b2a4acc5bf0f2a0ac428d879907ce25622dfc2b10022008c09985be92b31c7c20e877b05620044011874302663ab44ac4a4382b6379c6c64a278f2636a43ca49e5880e27924b6c431192125a6005800d02d113ce27c84f292cb1a94325495f87d6166a36cc2cd05721b624adc32314f12566063812b1a4d25562668e148a27133c28946e7883a1b9c6d3414f87b2053c3d8494d9cde166a362c2cd19ba0b9a2f6c15d07c20ae404e812d0d890ef64a682b10a350c9e21a8349059a0e3c21082b90bda1a541de867b0ce21a14193494d87ce290a3bbc63d0eed252e1eb86ea847f0a4c0b3c441019636ec6cb8257125610340b383c707a2018423684ad03b208fa495c0cb1b76095c11c824102ce31a2426c25703460684065829304711f8628783b68d27226c45488170cbb0a342c4865d19bd0fbe4ac8c06858303b442683ef032a1a4c3f0892b05811a4e160842f0d2625544ad815b028a0d1c67883751256252c734894c92570534678892b0afa31ac74082a50fcd256e40b88a519e20dd444e8353113d255629882c1885e053421d892b0a3615f402482a505821bb42e643ef87de213663d80ec8d27116436d814c8a5304ac29440ed81da1a4c426465d8cba23e2076c0ed12d123e60a18bf6914f306c34347ed981205aa349c1430d2503b6453895f0326065447c814d0fda213451386db12aa25944ad8ae101d925960ad86d51ac6183a4afc95f114e1f8c64e83eb05b2322c22d837712c92556095895492bf1fb40578c7f114d1a4e4aa8693114d23d628787eb876e1b723f1c7e30eb21fac217895f12da33ec47a496d8a6210bc687495f8a6210bc2818d0d114d1fae3f58d0311491fae6818cfb015e31fc3f548f5815e31fc3f640ed86de25b4076895e8fc723d43f14c81870e30523f1c7e319022272657c37508b531962038dba97d3143c2738be892b30f1c6cb48f598f632744ad8d0f12b10c9e1738065064d0fbe0c983ef11f106460c88c9c8cd323d43344a278282289a4b2c84d12da25944ad8c6112bd24ae63d83a902991a5e2c481450d2d1b561f0892a86a702dc1a982cd02821b5464f4c558282174a0bcc1631d2a05e2619cdeb124101d61ec82b906920b3403a4c27801e00846324c1b981232c21d2c15b19da0e943124c0185fe0e324f0c14513c12f0601d8d4c9693300464c4ae58032008c0a58bb4876b16347398d990bc50e966288cb085830e5428d857d07520b042e683b5184e0e92570cd03194610b40a64ad3852216240a18ecc8cd319a444d4a8787be297e0a18d7c9487146c2be8431092e34ea040c297199202042098d58947331546b54a35831606241e884130d8d28c600f802302d236c2513c1451055187e66d815d0cc6187c40249d993b2290c0e68a5e929f37d46fc85cc91eb04ac4a743ef829a064c47a40ef816e0fbc0774a258852300a4a7c12d129d27861338cae93bf0ec46564669825e04ac450454f89a6153c2804607891a3572054c0a9144e079c0f08ee903b6181c56d8c1d1619181e303820b183a28c2303c66915ae288c30380ae939f127c4e7460788f6036408280f5021a277c5438ae10112013429f89e115ca0cb427e8607017d27864ef8a8705c627841128ad293c3127c0e589cf8972386460d46078d4a181a054ca2703ce3ba40ed8b15015219a65748927041628d2101c6a10a2102a658a8a2703ce078477481db04060b6417082dd0152082c0d8803d139d02a656b8a2313be19a401c80a88cd3041408689e084072c5451381e703c23ba41018ad7041628a2101cb151692082c5138b15169212040f381db1d0a06c410181b31472002402389cf08c6285c61986691852066c0df8a249693289c0f38ee903b6288c18e8bc115c12bc608280ae95ab127c1708481033613ac70d4a2795de2d245788ee915aa082c1918a26986700d46194b499dd22b5424dc04b03b6126a054cb490151015e02b807692cf16541e94051893e01444b34ee983ca2bd2622c55718893b9e24f896696232c4457a81e315d12d6657781e315b52c465ac8b111dcb076c6fa4ee3813e028c3d64ee183b63ada742c4991bef076c0d94b5995fa37dc24a8b5896232c440f38aee983f307c51381dd1445307e0f481df15a92bf676a8a3b15fa077c57a4afd9daa3a140ed8aed1452078c56b8c1d03b6078c56b849503722a746fc8b0115fa0e7477081e315ae076c24a81b9183d3b8604f87b49dab076c0574e8583b63984057866c9cc339840f681e715d9398657981df15fd19b65148a3703c2289a19ac487057a19b40d44327859a0c3c19a83268fcb10643f24d9b883210744bb43a1825a0e826c9c0a311dd35860ca8c128dc3032c0608ca70dc2045a33fc67f0b7934ae6958d609adb10b41f18d9a9aa700e403c801301553346212812d02d930561f5819308b5301e0c98c4e9807056c04e834f1ad92dee0a0880696af058c3b5430b87da0c2a59ec4991d092cce25184cf1da91aa661486431836117c3544967837a386425b48f5905621dc599896711e92cce64588771056367c47d86cb11d9259e6e288ec92c7184425844a7894e2b5a26ec1e7165d129e57681e314510b1e25384a909ba0f9c16348099012) (q (ReplayFast.packedGroup 6 0x17645158279145d17660b282690d3a176413881c1161218b4544469d83160f1c0c4840702ca09a422b8a350cae070473246579266222c41d8ce9126918b661585d68c3300cc0f881ff03ee07f40ed8a9904622a7450b8aa5152e2a0c24181c11856383a2d9c29b02c900ce0f881ff03ee07f40ed8aeb0526059401985d909fe070430c8a170b662a9a30cc271052605941348b0a8bb32a7456b827104ee2bdc1378b0080672c0c59184ff038200cc50b85b3954a175c29b8c3089ff2b7413c826915b100ce0e08033034e18c432782490a6e09a458b8279161111de5918b1d0a6a2c8214cc2990a5a0354695447587ae316a238c16504d22c1a1f8c2670516058c0a286c911e60fc44ef4469813a01a44ee446184da3b1a1d3c195193902ee0ca8cfa817302ec05c43a187ba11840ab83a08667106c18783328613167c69a42e987da0c2216dc4b505d1060663385bc827310c41588011004604cc1d3406b8b4e01aa09ac42b0dbe18843748c9280f32e4c5d781e117b501ae14686ea804b04e409a818106ae0b6c06c802500220064234807908e201ac38e4471826a11a416d8181004a0364008801900f204e41ab838b00d2019c3b7406b8e2e01ac1c5446985b604d42c6843f01b200941588011056600641f68bb508d201dc1c4830483030b6c09a80d9004a04e40088477004600643938181052e09b403b847100321dc40df806713ea283c13c8a0688d30fb415880110566131c02b83088717397c1c541818b1a10fc5f987270eca05040b18ae505160fb40c0878c8137057420f8c0b013618621cbc3d71cb90ce605b85a706710b6e09c8025026a0e5c16d433986b20ce21cbc39708d216cc393432f8b120a3447c42db8e5e1e9c1ab8755083e11d209ac02502720cbc1cb81350e5e1c343d3875505b611d6728878685b70d441aa87910ec21ea209ac025027211d42ec82db0e221d3c27f874b028618b432b81348c5b063c09ac1350e66391c0bd42db85b6176600880230266176216dc15d05b604e401284750f0218b439186c70b1a10fc572871507da05141458eb50e39195e14b869c8c5b009409c847505b61e04316812d0cae1b1e14b818f0d3b032c51a46578b1a10fc5728dfd07da30643c586ab1bd118b601282db0f02057409c802508ea163421f8397052a178c2098dbb15ca0fb40b78c510d5a1e2460542db85b6008c23b826d002204cc2ec87230e22099c0988ac285b7008c00881330bb20b6c011847704da18a61338ac28bb3163421f82b107ce0e9c20286c715c913fe1a883550e7e1d843a844758df61c1437e83970e0239441aa8e5f0e0d0e863558e70865f11d42ec84ff065e1bf43658700865f0a342c481430b4e0cbc3998dbb02b232b4133873c865f009409c85a707be162414683971baa18a40a1843502ba318c5a08cc10d561ab43ec85db065e1a541c783a1031e0a4c4d8462999d21d422ecc475004a16ce3a786cb0f0113fe6a28475804a1c9c37d84ff08ea1c5227fcd97027e1c4432b871a88eb3384388446986ae108a227c58d17c5108e37a8cde87fb35cc6c643a185620044011801f00321d8c28d8768872f0e5c3a7842b084a1d0a1cbc41d0f2504d60b1815d0e6500961f581390022008c00f8019072e16fc09a8763004a17940c98c0702ba1e5460984070f2e0b966dd87b4826b04e41cb82e5061e00442df8023026a10ec21a801f071e10841d08193032a1ccc05586ff02ba04b41a7809d19a6287430b844f0cca167451843a188420e3c09c839705ca0c3c1f584350022008c00f8019189e347c1d087330ed2057409685a307fa1a743108c6f19621ec437f837d0ebd0e8609c839707d6313c17280110b7e008c09a82b1003217941d08755051a108c0c8877b0dfa01e439f82b900d20a4c50644238eaa1d4c09c847508e211a429784ff17d21d421d0c3eb189e17943ca8421071e0c3c21a847508d2057409683fd0d3a188463787b1084613fc096842107b60e840ae817306462b3a211c77b0dbe1e3a172c30f0b7e0fac21a87230e221c540ae85e5180e1e5439782e5051a16242ec439782720e5c63d842f0562146c2da816302ee10ec0ca8a310b3a16a421185b30e3e1ed421484388b670c3c0b1843508420b9421c86251abe1c32211c30f02c610d439186fb0e5e0b943128b6c872f16fc31483970e461bec39687110846300a1cbc629002216fc0118135003e05dc0b4816308760ac41cb862d0f2a16cc38584170ef610e438187b50dfa0ae40968acc8c5b05dc316470b88d211d427f801f004605dc0b48163072e1e542d9841708721c2c38387b50dfa139c0968ace8c5316fc0bb8195193a33ec316872b0f2a18a4396472b8b4618a4391872b0e3a1cbc37bc50f0db118a631486f68c5b0fac21d862c8def1d543d187a918c21e42314c30f02c610d46af86250c520b9434287a113da1e2a21cc141087118b62c68ae4867318b437b86290d0a143c1478d1b06711e5e06c8435061e10a4658809d0156185c4d486648f2b169c2d187aa8f27107c20c871e8ef70dec5f3476186fe2f9a3a1c2b10f4a146c3cf471f85620044011801f0032009428d875287170e2c50843a387b60e8a09cc71f12b21e4c09c87950e860fac3bd83db171e12c43cc860d180e30646b587608273008c23b826d0ef625643c980110f2e) (ReplayFast.packedGroup 6 0x8c38c81a3003a068400b829501de00440ae840507ce11643bf85e51ac2304c06b85828047397c077801102ba104c2ce80230faa1ca416b84750e261c841f38dbb09b61be2011c0110bce004401080ef08d610141f38c970ade008a2c1c2a9047111ae0cf846b034a16bc2d484050b062b241528c130e4a2e3c3ce45e78e4a179463e87128aff10142bf436786ce2c6a2efc15d08563a8468045dd80fe1f6c505423b8342068c11d456790be159a2ddcdc5171e24442bfc3eb08ad14b601b8d1c87e304ac1f845258012352a28fc12b18b9136e1b684da889b0d842268ca489b710ac22585bb0d59122e1eb856688b316ec6e343f3801634fa1abc3e1197d0d561f383570afe166a077c5af04d6004422c83f301de1c3c41082670b1a397c4118bc30916369440e801506aa1b9c40f448b853639ca22cc0ef10310fce07780110bca204c63e881887cb31f443a40ef81de0a541f281a503460f345c243e58b1a369414a8e73002a04dc1f283df01de00442d783f308a609d41358dd11615114e5658451854a2aa21f2c3e50bca16346d282951ce603bc008859d0e9a00541d188ce87cb16346d282951ce603bc008845308a200541f2445181de11440084453802203bc2ce83a288a331f4398401587ce14ac012858d0b5e104c202843f0c56136c00a8c9687cb31f443f40ef802203bc45883e510f20f7c2098dbb0f823a943578611150e222a1f2c0ef11620d4400840ef880a179460983eb1ac221e422987c102820d1c15482a107ca222c73988b300ce0914145850913fe03bc403807f115a35b445743e58bca21e465184511a2a22ac45683530f810f361338dd086cf0a945e5435182c63aaa008c2950b52004441283510b5e09ac2d483b506ce22121dac26716750d9e2d48897082617946dd88d90e161f321acc61306ae1572008c295002239ca1abc48d0916324216bc28b0cc63222008c3510b5200442ef85af082609ac1338845167620d42908dbb10de1edc12282d705520a945ce42d78e0e089c57b401186ae00441ac83510b521774284859d1b4a265c0ae84290dca185c65c401588c6102c2028ddf1922005409082bf05ad00461b386db07c60d442ef85af0b52101400883b50afe179422c83cd07c911661b78c270a490f3619583cc87cb04ac1f8890e879b0d9c6458351032a179420285df07c60ed42bf8011025616bc2d4862b002e068400e81a300421d9c38480d7016e08e41538a8486cf0d440ae812b0b5217941b383f112290d9e1ed880512c6186a1acc35106ae10141a38521079a0f94699812b0b52268c1ac836707e224621f2c3cd0a420d1c1ab85a9080a11641a689a2879b0d5c2d483cd0a5a265a1e6c347080a34ca1b3c5e5031e20321abcdc506a316a445a829506a224141b38e730b521fd442c85e512fa107c0ae859d0a120a644b8835718161b9435543678b52104c1a88dbb12090d4614a85a9116a103c20283e512de1e0c42c814107c20a2c6b0897d07fa0d9c1a8898112e2365428f83cd0bcd1e0e2d483e512de21643fa84c506a625c21f2c5a9116a05742ce840507ca0fa476884530fea2164214843906de25c21f2c28b0b5222d44be85a90f061e1442c8cf702820f7c6dc862718320ff44bb86110d560d1c1f2815500ca39c425f8c7112e1008e0ae8cbd1a0100460118011056204cc729479380423b1a1dacc9719221bfc158848d00420ed23c8c23716e516ee215859d080a3144636816f19ea16ea331ca390cc51e3e5b88ba3038207240e38b4f1792399c504478d826e362a161c48d05851e2e0da800b1cfd1e264de81cf13891dee454829110ed1de60e48e2088bf117c0eb476f807a01da3b4c5f7193500fe01f89be8ecb11fc0e2849f09711d862a88dc28ebf013407080708ea70efc73a47518946389c75c85108e9f1d3c0f481ed03be2cd23a7c74f148a077452b474f83c207ac51e474398422cf4648472d87b232aa395c36506c21ff231dc4cf1c4a18ec0eb4727804e039c03844a7983e129a38ec5531b851c5e1e88ed88e2b03ac3ff470d85163b3a1b4c3e106d101d621080748e17106c6c84707852e28d219ac03706691c161f18edc8e0707a4573439788360e5a380c1e11c5d1bfe2c6895e8dfb03dc6f846fb840a26ba37ac1ff1d51054e1f081528dcb10d474746df8886231a364c4211b451b1e21687788d3b011c09943fd883e0ff2316c4290c5a0fe41fb8eaf196118b6214809d0652353c33e83fb0dca16f22f0c15b0bc107f60fe80ae8c3301144e18ddb0dd907c60f581ed144500ce5cf8b4b03d229a200cc03303660a6c00c892b015d0066019829b08ee076426c801903e22bac1518ae90386070457f8a67140600fc1918bb68033068c0b28477136e0064069830c8bb3136461e44ff8696200a23bc1a30016007c049830c836706cc0d884650016076213cc4831c2507de6d987b883e300cc0f88c7b050d07c601981f10126076426c821f04620a7c06580d504f207dc1c4847683ef1f7c4a2894103ed09e606a80cb0abe1574263838483e30a4c01984410312062c203840d08263aa45a6824104ae096444480af03e107de44a89450136210a0f8c097079e0d141c484770fbe22544a28941146500ce575803303ee0a4c0b284fe80672bac30c8033046207c40ff81f703fa076c149816504d2))) (q (ReplayFast.packedGroup 6 0x107c1ef81a314021d3c2af8347088e1ab4628879b02b205bc094812b0452048c28b479b88620a941ca8ebc8f33002c04a83f30ea634823cac2630efa1e5c1528431082616a42d684e10b8236ec62183f31d8207c43ca4797886227942e685d11cd636ec2c084e10016023c0da8a410f2b145c6d988fa87430e842e68137054a08a46638dc511fd08a6152877d003208a40b343a184c60e843c9c4df0f0b165c2ae43a18efa1e140d18bf91b760e823c2c2630ade04b468c83470abe1df4118841f025a050c6ab806502321d8e04781d88743098c3b185b10ac6157474e83790a1224241d0890c8f07165c2b1442188421cb23bec263050a13ec2e681a30b2e15d42bd877c8eff068c3a7477d8e9e15723bac55f094a158a3b5c4310b5615e42e7476796ce07745b5430d85660c3401241a5834a1e4c3ba475b83b604c46b38aaf1c9a2aea3a7c523004a1a6a3a6c15b02821cc65a48cd08e5310d474846d386f21b4a392cbad14ee077c5c847198e3207240e389da8e3327440e98a4c8e27275452581cb14c51c260888e670ac51c1e0ef8a788df3103c16a8cf28c27006c30945e78bce2ab2333c27304ea2aca2d9c29f16062bac2ce81c9124e2c7a2cecebf1605145e4a889571136338447644dd841606c401e8116897f2ce426e8b46831717142e1818a88ef046c08b837f00fa004c02c81d90a2e0902186c379067d062e2b686b682470a0c091818b105a0a0c0ae8ca11afd0a0e141818b0b390a0e50088b70246216a0eac5af011e07c2068c0d10619060e32e882082470a8c0c181d503160a941428123026e0a0c0968a9d08ee06cc54b447783d207ac50b8c411549048e04b83950862146c1d48c1d07e6048c73f84e1135a1052141c8ff140211dc4bc4183854a31ec0c5828505060a8c25383cf183a060c28d85b3025a280425f45b395362a740ef8a16897f23fc4b98ce112f10a0e0ae818b054a0a1414d82a3041631342d785c90b8a12fc4968a9b0ff604b447f828312f112fe2e285c9189a05740c582a5050a12fc141892d0ff60a3455188fe8b5f02a42d985af15fd198601c80b08b6702a457944bf854a075405484bf079e2bfc10585af83ba2b8a25fc1d5054a0a142e485c51bea129c49687fb12f2270c0968adf03ba2a72141c5a71abe0a3c3128afb0cc20a0c0ef81e103ba377223bc5a70b5d1036142866707820e542e0892112d210520f8c40d03e22b8c0f48a36881b2b5c75d8a28853b03dc057418b854a16cc09b818b053a12fc10d8018831716cc09b82a5050a062c152828505261be20c5c019052608ac22084770312062c0ec840d08da1c5a37cc16715f919fe15284a688d71d3c2354675826e331a2d9c2a5086215f41f385b31bbd19b60ac8dba81370a3404d89568ccf10c460e8c3312d90eb621883ac8cc704c4095886a8c8b2e0c52c81ed173118ee31d81df03ce2afa31dca1903c2287a315c0d9015d13760ee81e116c511ae235862b03de1372315ca3f03ca293a04dc09b14a1184e00680b08bcf159c0f08ab0876b0ed447d45af851e16ba2f1c8fb12d63734427409b831e064c42d87f712fe0d8c04d45bb83de299a2d8c4bb18ad16be0b18cb51ad516766c488788b0709ac1348473003607621ffc3ff0812172a2bfc1e5157d159e55c8ab503d62aaa295c243148e07ac0f48a7e8a332c841538bbc87fb05041ef83fc89b70d8c1b087de897f05941348b848023163400885e285af0b5c474887510523714472448b8b1a00446ce42d789160a2c25f828b0b460b5c41d815b0ed512fe42087c71265122e449835110290d961b284e7019111d628c83cc88d71d3c5a18b8103c6299222cc41f0cce2fd221fc26712650f3e730866c879b0fb42c68d0687170dd468f427f854a2c0a113c47f03a22fb210ac04f038601c2106c4631c8906e604381c303c618ea0d7c5750ad906360128dd90a5d060e24a820d037105ae0f080e10e02191412540ef883e2ec40b540c987f20fec33f8328802f37bc505401582ba35da008c0c9052a16bc209845904d600441e6818880230a5400b858d1b4a0094011801101de397c064843f1ce6005409b8459082636ec2d7826b031a0f1c3798147079e05742d48183044e08c406882ab050e06bc10a804500720e2418287f90716159c3ed418d9ce616342098925031a0aa4152823104fe0fb425f86f30b362b2c24c812b02622024109884884ff057403f85670fb628244fc827f1409116614a80170b1a36947398015026e10fc06480ef002216bc2ce840504d61164215815d02de185c60c82671ad62b042dd882f091620c222cc12b02620b5c417443f8192005c14a80ef0022179421f858d1ce615fc6d28015026e2b2c095845398fa20ba21fc0c901de0e6c09b81310b5e15fc13582671581032600b829501de00440ae842b0816101421f858d1ce636942958015019217946098d6107d615fc154806108a6116441687d311ca04b462e4459828a35ac1458c850f1e20ea229c8ff12620a2c3c740c9802e16346d282951ce6005472f80ef002203240ae845312f619d44ba4453826e114c0968973089b0f7c22640c9802e16346d282951ce60054077815d0b3a21544298857071e0f5c30540238b5e16c431580c8802f008c38c80ef02ba005c3be84590cea1dfa22cc5e518a61d6a00bc58d1b4a) (q (ReplayFast.packedGroup 6 0x1c218801b003e0de42e6851d09be00940d18c56803f17343be82630abe158c11885d30232046c38483a08037001c218877d04c613dc2068e7f001606d4620801e800f00cc2e88c4100661744206877d09ee1394003809b04c6025c73f800b012a006c1bf83790aaa06d41f98799029a26ac20a805310aa364c429405394e61d6c4e08789107d007e5c6814c80371df404b85d11cfe025420680130036007c00581a304c6030c2e884f7036a01f402986b707321dac294841480a7147425e856080671df40d185ab0b5a1384009800b0036007c047803300a61554761807d0185014e019840d0efa068c27085ab09ee1dfc00f86b7082636ec009801b0296023c00585ad0812102c003809b04c615841a382a1083e26d425781b507aa111c3558c191ad62e3441540338efa138400f85ad0346098c2e686590aba147462b40078136001c278806b0141001e04d877d102e098c500882702be13dc003840d03b2045c005808f0b06099c0da828d053600ca003c15f09ee139404d877d1402209c2c48711102e068c13182a5031e204c0a28291077a207c1eb8053000e15d42d8834b0da620720afc0a1013601ae1bf881b07ba0d1c50088270b12106c03540a18efa098c2af82310142046c08e80c5811e1982050c2a50bc5026e3be809b098216040c78397018a15bc2788a0109ee050c1ef841b02a205340b780a102be345c223415f86b60d2c4618d751199028620d84f109ee0f7c0d180530e962ff468486f506b61a42029c589052213c427b84e50866068c1c78007068e0d6c0298d750e7e2ff437c85cf08060b5435b81af04ca356c165866f0cb609ea029c0250dbe2ff46844007871e106c219844702f61aac35683f907f6057c0b08c190fb21a5433d832902fe176c16582af064a028405a80530a12128419882b906861d04003416f883615bc0d1873317fa342443d835b18ee21d20a8c4c10451031604d84c10b02063c0a18397018a12cc0b78a0109ca0f7c0d1841b05a60d1c1bc839f088e0c3c356867b064a0f7c22386af0c220ef4222815105c23ac4396887a85a7130404d8397018a12cc0b782630ac20b4c5e985230dbd0b4e131856109ee068c2ba874e82df13c427b81a306fe0ef45f383ed17fa342462b82d3061600fc18140c5872e160413183f502de0312334c74f0ac105be27884f70346131c5f383ed0ac22ff42cd8231054215d40b740c587ea0e5c27884c10136068c334877d072e28042c0809b031e050c26081a3018a0d6c43d88c30e5b1bd466a88aa818b106c2788a0107be068c1cf84470d560ef439683df086622ec461838f0b121a5416580c503b11cb61ef841b088e1ab46068c770e5a2242334c32b004a1b7c5e985b117a10fd60d183df013613042c0834706fe0de41cf8a01031e050c2198e710d5619a437a82cd077a306443f83f511a91bd61de88ba873f22e41de841b181e23121cbc5810982026c1ef877d0346098c2e6856f0bc60d1c1bf837902160e5c0128a410932157425986590b5a174420b8431088e1ab460686f5073e0ae433488b88deb22ec348cc77112119a63488075115519662e681a30b6112662e685750b9a12643bf45e38b9a1df40d182630abe158c3ba84df0462212c2e981191c9629040a687390ed611e22e9c4df034638042d845818982026c3be8263055610342c0822f0abd16062e682630b02023c3c981d88b030dfc2e6856f04c6068c1cb894f14810e5e44e8397077a2282206c26305561df42788c4103b2024c08d837f081913063be8263054a10062c08401188239fc2aa8093023510062c0828305361df415281a304c60ff41bc8551004a174c1ff84c10b3212ec2ca8cf30b9607c62008061048203dc0f885b28ba7165c2c0c29b054a1df413185810b8a15e42ae458184c60a6c3be8097054a15e42ae84f10b92170c73f89b5002606fc66286f50ea515e626f8231168a0764005847685071df40d941178506226a04dc77d04c6026c2788579054a310c73f80130016024c08b811b06fe01f22bcc77d013613c427b81a304c6310473f800b003e024c2c0811b054205bc3b58579029916063be809b1cfe002c009837f00fa026c3be8e7f012a36ec0498c4114020f7c0d18263022e056615083bd029a05540ac4579836a2e32294c9ab029910360ec8c410542004c005809300fa045a114c1a30779056627884f7026e37d40ac88ff02861d7466b8bfd0ba615bc68488fc82df11e43a78241095615820aac15b028204dc6fa815902aa028c39841558fa205520acc12b155e2aec0f48a1a82ab050465b88f30c4e04ac5d186110cb225e44988155038e35ea04dc22902b2056c20f83df0efa098c04d82a507fa0d1c22386ad18a205bc29481230cd10ff62af8231168a046a04dc77d02b2098c2e6809b068e1e0a04dc41f07be111c1fe86ad0512314462682ab0a52026a1d0ca41029908a60ac817708861df40d18263086208a42e685d10ed639ac2c084e10e9e002c047855f12420d1c52083fd0a2e0a442f142298efa05640a0841f04c60a9411485ad09c2310c049811b022e0d1c032844484530a94218809702ee107c1ef84430346098c2e58df30af21034500874f0f36157c04a8169068e003422380b10d5a07c462885290a2d05661d0843108861e542e585791be6098c3be8797012e) (ReplayFast.packedGroup 6 0x36ac417413b8276052e4bc8dc510d504ee674811d9b66215208dc297002104660ca8c8a822f109c078c4e7019b167c0c08c828187143c2cf842709ce0c3c1db86790dba0ada053c3e100da0b6a04dcdeb0e8639bc760408d8086123a035ca0b16b607445eb406394f22f6c0f38b92806f047401c811a803f106c224401b8c2604ea003c26300360a1400388f709f6173410b80a71cdd006e003801f054a317c01b8063003601ac03ecae9161615a46358b2504ee2aa200dc1170036211c6748a0112ad01ae13282a505362e12031c01f006e001c131806b0b8a17042e3846b0136018a035c01f006e001c131806b026e10c4494892d026e10c4010846b0b86026c27b851b17fa012468486ec80d700dc035800704c619fc00f406b84c601f400f8123006e001c700806b13e2184c14d80c309ee13c42e485c317fa06bc2cd86d3077e023203ec01f024600dc152800704c601f403584bb0b2a38044f8818b01872cdc3338b3080fb11ac2e485c30aaa026c08f811b0b2a015468484bb00fa003c00682690315026e01280c3087a0334518408d8782023418b816702d101ae309826880c7165c2ba857b0aba27c434d4037803e0a9400382630a62036460e8507006e37e449381b11bea137475b803d0aba08dc2d981230136018c32280f100d62de413a8ab481e31c64527409b8c76026c07881e113aa292c5308a630e262b52078ca7d04ea29aa04dc1df03ce2e8413a8bba80c7018c5be803100d62e045bf89f716ca1204170815080d707b45cb8b69023227ea031ca5714aa274c5248ad514a500de105801f8136007c0218dff1242173200fc263006e018c00f809b01e2052c2b0806b02b21a9a0a5c26302162b5a078c00704c600dc0318b2f003e026c0a5880909ee13945aa80990a6203c44f38155068e0e041bf83790a9a042c07b8d5d05562a2c59f828908fa0b844e7816082ab098c0318037003e026c0a580f113ce001c40484f709ca2d5404c856102aa057c0ca8e0113e2148c34d876b13860c1c49d893711de24e20afc26315ad03c6131806b82062b5a031c263000e007c04d814b16aa202427b803700d614c406c80f113d2074c08c8b2900c6042c56d406380c6098c2b082350c3231340b38b4f060e057a08cc1d30bde066a078c26316aa14c406c8103020e03c41558561151a08d45948e03021101ae16c8d5d16a20b741708b53020e27a201bc00704c6007c04d814b101213dc5aa806b03ba00dc16c8d5d17120b741708b8b020e27e201bc01f0136052c03581dd04c6001c5aa88090a6200dc1bf856102321d9c03182350556040c0b7c619060d04660e7847f01b21d9435e8c291c422a3c07889f90056054201bc01f04c6001c04d814b16aa01ac0e781dd08fe202427b853101b235745c48037023215840b7876702a21d944fc86bd01e230a47108a8e82df08d46268167170e057e49f829111cd04660858aee80d7007c13180070136052c5aa847f101213dc27280990a62036408c806b13fa00ac0af834707020dfc1bc854d021635741558289174a0b840a88161927624dc41e830f0836050c19486790caa09f46bd8585182e24fa0afc263000e007c04d814b00d627f40158b55023211fc40484f70a6203642b0815502a21d9c0acc4ad037e002600480130161055616c82e305c235745d94151809e127c6e5406b800e098c5aa8119101213dc2988103020e03c41558561046a1d9c576847f152201ac4e782d905ba35745d2411984c607140e881190ecd052e131829f029605445dc81c503a22dbc08cc1191405054613181cf039a0704509811916ed052e1318b5f168e074c0e489ef165a04660818107055608d42b041098bde388204dc01f000e098c4a789530136053414f8ae9163e073c58140c3856a0c32050cbaf00671c1c5c9401f929e001c131801f12a60a7c019800704c6007c4a9809b02990176255805c813706941de4095817e1814329406b971607745d3401f84c6001c029801e80cb2b6c57781dd15f1014e5c98e93175d007e131829f003e1dac0a680338b3a38ec74d401f84c600cc00f84f10a9627c414f80531096001c23c84ab047a1672029c2b3056a0cf4012401f8aaa00ca003c01f054a001c3be826302a2053402981090aba12645204053803e0a9400380338b2e173200fc00704c6007c2e682ab0b2e23c200fc2630efa1002003c77d04c6001c152829b006639fa003c77d003e13c427b81a317fa098c003805300ca12ec23c8cf30b0615b2003c77d03460ef4206814d031e06545938a01000e098c1bf810b0aaa29cc04a806b10be0f844c54095826e025442b406b877a026c0ac88b1117a01b40354065800e068c1de840d032a063c00f84f109ee2ff4684809b164e098c2cd856107aa08b4118806502061a9a04dc94311d2224c4208c551275019620682a10efa068c1de814d031e065409b8b271402001c1318a730232019404d89011162055442b409b877a0534035809590ca1d6c410406b877a0564467868b1179014e2cb85750cd1007e15982b5004a0de46ad401b82462542003c77d000e0a9400f801b04c60a6c14180331cfe07641fe83ff0aba11b449485990b2a07c2019c00b011e024c23b401f84c6007a00dc77d000e0a94131801b003f08bc2bc401b800e098c2e28784800f098c00d85cd0f0a))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c1468cdf16ba06ee0dd86f083cf337c3778c5102ba32c4117403b83a2060401d81e7134900ee0e8818107260d5c1418355045e09742cf83a3003e0a4c0c78165056204cc020803b1a490ac60c783e71b76101c0d082b11ca50d56095835501b22b2c2928c6b1b1e2f0c5058067087d0d5612982a5053635240b28c6b0d3a04cc585803b1d3610fa165c2a916290a0e4b58283101e09742d183a3003e0f9c0c787a7052636ec20381a0850710ac0ae82ca83030e7c1aa890505061f4c0ca81190302007a141c42b07320a0c48143998732340c651842d054a0e8600f813715c10e6647e8069073217b400f4355873e0d5432e891e86ab0e7c32e8355171e007a1aac42b02321f5c1aa828312390d563eb842d1946242c1aa833d08d10e7e0c98c8b0cea007a0c2c811030a0e9c7698999134e31844c9439982321f4c1aa833d19d5030e1a680c283a3074411c83eb180e0e021cbc29303260aaa1abc96b02ba0d5a0e8c1d104710e4e6d9891a83a30e040c9829302ca322c134817f003e0e4c1c8859f1b66214c0ae81d119bd0e4e09b885b0cc618a21c8cdb310b108e611c886c870320dc6d9882c86f3399c50543658f1a007a00ac873002a1ee20ddc1bb199d0d5e3a3895086070c8c5ed411d89d20474181435597821c1219ec3e3085a329c05583f30d8d0cce1a5833286170a2c18543398946144213fc2a304fd0406080871c866314e471b432587961c5a0e5c1cb14e9089e015822683ff07fc2ec431b88fe1c0a18bc0451a210b1e23182c6861b109c30e430b8b462782181c42b0bc10b9621683e30432084c04785b685b710ac14188328343032c0d086e08047008c293427396322b741398b06835f146c15883a90afa10c41f3858d1ae216a420883550b36134c6028c6b035e008423c42cb92fe21b428f8948857733fc4bf4015802a21c2141c09d06ca35da11ccdb310ad009619f8024834716b41d4857d07ce0e546ef8021024233cc5fe84a90b3506860d081a3047109ee2cf83a284533a1c11442658b1e162c279423d87b62caa117cdb30fe508a615c8bce83e3087c5c941e79b6625f20e8c7290ddd06466728bf483030e6c33a882c82f72a84586839d1625059e035829e82ab084c046821682a7084c7468216826b15cc09a411d996616e205cc2d7128d029e3598686806b20e46a38b6c803f047400f80350bca0a4c0c98e41163500d608e887f006a02e400387b5003e33c445d835f014d02e608e88d1006a04740b3811d10fe02e43da801f006a10bc40f81411abe189c19c8611118a395c64f88ba8173007c0aa8034814f1ed440f88bb00d20d4c462837500fe284201ac11d11a600d43da811d10fe058c2d18427103e10e446284c5030100d600f83a7003e065408e887f19f6047446888bb11a6007c0ca8035118a0ddc68f4035859a0c3c1ae811d103e0f8427381630b46109c0a087490e8a224403680a7096a19c40a98c7302ae2c143728035057634e41c883930a16143405c415986de116a08ec11d02f605620bfc19305260354444417b803e10bc0c9875907de1ed404e8a3b1aa61f6c4f14159823a056450081f110d5056600f8c7b054a16440ac8d89026e09ea0acc01f18f60a9409b8dbf12f105562178d60823b007c0aa819302b2340c08e8869131a06440bd411d82aa05640bf801f03260e2c0c8859f086e340c0ae811d0f6a10a40bd8cb1130a26e4624417f803e05540c981591a061794435898f193a05ee3da809d00d228ec6a989e282b3007c0aa85e502b226846d9897682b3064c6098407182a0d1c0bd817f02b21ed20bfc19318ca304a0bdc5e5133e139c31682e482b302741174155803e0554434882f04fa219c1d387b5013a188c30b8e5f1a8221aa0aac01f02aa0e9c3da8159122a05041458a43025625da0acc01f074e1ed404e81590baa08f43114159803e0e9c3da809d0bbe188c2b78617183205646b5891682b3007c1d383cd00220a6c2ee41558852055448a8d6b0c4a314465c897682ab05640aa87b482bf1bcc26a4159803e06540ae8137155204ac47f88e3003e065467d848b04c9055604e801502b2188a0a5c341071104ee3088a5e803f04ec0a588d3003e348c46a81e7115d007e09d814b11a6233c40f83df083621fc00f83bb0d56235460c8228829704ec467881f02fe04ec467817b103d04ee0a581d102760a0c3918721085220bc670886b1ad6055460c83dd0d562174225847506c2219a09dc15f023604ea0afc85508a621a20a5c1d10296057c141cd230275057e14182ca82970a0c06386ab183237140af8a0102950b561a282d38806103c2e741d185a6219416a89111a46074216ac4291ad618946288cb912e50b4e4cd82d31222046c0e8c1d112e50b4e63e8972859721a46e28976856f065c58a42af84be13e467e42299a4608a2141c5a302ba10cc21380c70d5a314463686230b7a0c6c34c89c7054a26e213ecd85194909ee6df88fe84cb25e41ab898e847b185c3ec8d411b9d08be5fb862282b3185c60c8158845335ac43f420b851639b20f8cd89105d079e32e881e83a3219432e899c834b345c61c418b9a821aac61c83b3076232ea0c0c87f1b1223520bfc11b07be23547208c6282f70d4443f4167940223520b0c36d0845052e0a58ce111fd057e6b5891482b335ac4894155883e) (ReplayFast.packedGroup 6 0x2ebc072803116b62e340e681a917c218d40028e3284ab0c7c5ea40db83e201dc22180db17ae089c31786350c86180411e8a930202087c5ee8e2b1725036e2ac81f100ee110c4e489cd09120c545c980db014a17fc3198e1303862dcc25583250b2a0bb206dc0d901b60e24549833b04a90ede1118a92876703f403d436796b606a418d8366876338ac5ee43af94f200c45d7807708862d6c5c683af0c6a18046178a93061a35445ea43af83520c6c0e08bd716e6122461b43a5807a015403d411182222c521d0c4a519f10e7e002872685c3074c0728e111726009c170847d1c5205443618b730bee2eac1ccc22b15250e4e1b08e5884c3044c1c641678a6201dc221832117aa156c2a98bdd07260cac1c2826106462f3c61081668727132c5eb849d14160c8c5e78c2116b601ac0f78279040618ba1c8c1db044d07c6043808503e10dee221838d06f30c845ea436783822f5c1abce3b16e50d365ea8bdb0ac60c741a64355892635721a9c2e305be2f5c1a6c607179d0c9e54980f31629043e0878b14861b0c8418f8bdb125e2f3a081c10316290b6e28084d900a5042e0858b14822b045458a403f85220c7c5ed803f179d0aee04c8bdb04320ac6191822883e307c4549416796b607bc0b3429186420c8c5ea82f5179d0a0e549827d84462dca12ac22317ba06e45b940618b2a018211ec08501b60292114cc21179d066e0cd8a0a84172f745b984cb0ea1057e1ec8326826b38e45054077826a08f403b40d3863e2f3a03bc077047204d203bc1350f92057c5d7801717aa01dc06980d5070a1f245d788211126019c50582ff0ede08a203bc15f175e1f2454980e101ba282c53c8013807202ac009807682bf057c12a8135041608f60c98b1482b30fa40ac420b826a082c11cc18f1629082e46b815f0f92094c5d78245112506ee1a6835d130d04d609a820b03760e9c11e8259175e36243e7801717aa0dec1ba8238847b0e9c40987bb04b22ebc00b8bd506f621ec034807f141506ee10581ba8473209c46683531185005e07480e301d6005a114cbd7039e2d6a105ce5f026907a60e481c1038e2f5c1bc8b5a83cf21ec15c887e826b04d4158881303bb221c32e887883a30ae446141bb91b6362444041a3844a2dca0afc8a30f9202bc04f8a78826b28040d1813502be22020d1c20b0269057e441888509ce2f6c2c683eb02bd05de2138db4826b05dc0d1888311ba04d446f41a382e6109c0d1827d110d068e3ab8db4802f2a4c00b8a7882ef05dc4418d8911bd05de273817391c23624442415b82b6229427688dc82b7139c27582c0826b109c066412b8a8211ec7734125953a2a5c0f58aa48077179c2b381dd0afd005600a81db0082028c095803b125a049201dc0a3008200ec1d483a0825701040b98014824b076c53c81251d06095c5c6412583b62f6c2e681ef02ed032657c8a2d03d22b6a051c0c9007601041d0801502e6046412b80a3031e0a4c15540c9808200ec00a81db02562b2c0648257024a0fcc0ed8e83008e395403c40c9802a00ec020812b15960fcc0ed8d43019104964968b8c8083005402081230269010601d8041026e04ac2284041802a00ec0958395026a10c41f383a90afa377c090852505360a941b38041137604947458b74826b0054099c1db050d0106554827f0d3a04cc574804103d228ea051c1e7120100ee11c803b002a076c09a842f02b6048c11e801f014629e40578ed10452214209ac1a3026a076c0dd8119074e007c09b8503050604c456741bb83b606ea0d1c1a307d631ec60382a503a220b211ec1db0232322c77180af054a29e20d1c1db047a140c0d18b21050713ac276886e834706540d1423d83b60e9c0ddc0af1dc60a1c53c41a3832620d416d87ae82e7076c05780c9814629e201dc015007621b442d80c910e6056e0e8811d854a31ea064c0a310b6056c215811d003e198c064411d87d6216c0ed842d023a15bc4f98de1183a08f208ec11903461ee408e8870819315cc0b986210dd2396a01dc85b002a21b401d801f026203220bbc92316b503261f58837019205d66038872819310ac41b8c15068e028c276830d019205d201dcc8b032620da00ac03b002a0a0c0bb81bb02b6254447182c0847b115c3f341778282056c0bb896b12ae0b04095823d0d6a007c30b861b085a046460c86110fde34c436a89611cae2572141c03b1b1200ec00a828312fe0a444c1828505630a2c11742918522314c00f429182ee31e4304428380760fc400a41bb825606ea00ac015047108be6e98bca83cf0aec4be41bb82b606ec6a086171995005601d80150b6a10bc16082851ac2074442d83a50f6507461b2818183020ea20ddc291075d005601d801519fe0e4209accff10b1005642d803b10e600543dc8195023233ec00f81370cc639dc2b98ad11b022b3200ac873002a007c3318134802b036400a81a382321ee436d8375144a218a03ac4b50ae601d201dc1d10076079c0dd890112a20a142208781074210c428d857d092e068c2e741bb83a200ec0f381bb06ad079e2da82c1050a079c1d083e3180e241c6458285051a0a845e541e78b6a0b040ddc28502560d9456581818a3615f46358049092e06dc3f3403b83a2060401d890112fe254449981430b1208bc14981e7051a337c12e81bb0f1d08be2c489330546)) (q (ReplayFast.packedGroup 6 0x282c22182db05d62f5a009cbdb002629e41bc80830202004c53c8bdb0522044c03f41018202004c53c8bdb02230c8c31e8bce81230bcc0484101802629e40418bdb00ee04040b3811506f504060098a7917b60f84048c323179d020e0098a7917b60de404180910222282a079c55107410246041801314f22f6c5d781ed012203cc16c8323179e0bcc5eb81d30117022c1118a9281e7004c53c82b117b5024653c802717b62ebc0f68b5b039a175c046c6350c0208f4549808b81fe2c52041c01314f22f6c1bc80831416004c53c808b043238341818bce8117020c505801314f22f6c5d781ed00ee110c3df80dd06460a445498bcf071a0e141628dec8107004c53c8bdb175e07b401380e506421efc5ea83230576085c5e782d905e62f5c2a0847b03a605443e58b73045a1572009cbdb00ee020c009810d020a2f540458205183a0e62045cb5b0396076c0f28b93011e02c402283988027020c5ed8077002602bc1028b5b03e62e4c0ed84431416072c5ea81c304f218bc3218283015e076c1028b5b04f218bc3218c2903e62e4c0808bdd166609f2041c0830206020c6f78039175e2f6c03b8443015e02ac04780910426082c03d8bd5002e150c3e5834b1a5e1f12041cbaf17b6282c0798ba900862e4c03c808302162f542a1808b17ae074c0b5832681170234079408380ee110c055808301162a4c070804d0e02192432186050c9a02fc195834b17aa0e24298824c81e7282c5d78bdb16b600ac0e681eb04f218d42fb81c102162ebc07982d903af1d7c19341c194162f6c5d78b5b03d6073413c86370d4618d42fb802b00ee110c0578213011e02ac0228bcf063a2f540e08bdd03ae2f5c2a08ec50eca1d7c17641d78aa21d841c68a9305b21d7a0e0ca0b03d6073413c86310c9e18bc61485370591000623f849f0eca1af435f8c290c6206f40008bec800738ac0018bec80af08045c981db007227244e682c5179e07045ee854b07260bc4180859500ad070629e81d703820d5a02bc05707a5075e3f4863106c638c2056cb5b175e00e4272809908860d1c08383ff17ae073c19a8c47015a2e4c029808308022f742a68ce7071a140c24b82d903ad0cd6221810707fe2f5c0e7834709ca02640ed8201172610045ee854d1b860e3454982d905ea02240ebcbcf0fd20cd431784191b52190c35681d70cf61344194440187fe2f5c23f81cf08020b6417a8e29179e1afc31887e888030ffc5eb853b039e0e14497832b179e13f475187e887ff155460043fb94162f3c76283fa87fb153467343fb805a11f43af8dc91c510fd65ad847f141601345d781cd00562f3c762875f17c217c42fc805318521a8c3bc8e2906732dcc1168bdc86232d6c5d784890aaa0c5c2808ce7179e13645ee84871726014c71e8d78800b0b640e6802b0a62152c5ee829f04022e4c705824b000a387a17bc47f039a00ac31a86370bee1a8c3af8e2915260f345ee42eb96b611fc5058baf039a00ac1c6854d17ba0d545e78ec51c521af435f86c3185218c42fb81a90ebe014c17b8a9285b72d6c5d784890aaa0bac0ed82da85d70c5c5e78487088615541c682d9068e073401584e50132384c19a862f0c6a10646d48c290c8617dc356875f0cf62a4c19483cd06222f747158eb305d62e4a17ec55b05fe098203dc039139227340838e9917260ce45eb81c916e6016402b807b05fa3a2a19cc4cd020e0bfc1f9838d070a31d402c85310aa20cac5498b7317ba1c044b283388417110c1018bd50416158c26d420b97aa2f6c162839884072ebc01c8bdb020e38345e784811d322e4c03c820b05b20bfc1018bd7152615044e78b73074b01643b7420b820e2f6c1c6838506560e945498e9f0a620fcc2a8805904150fce01c81071c7d0e4e1b1839287330c745e7420397b62f5c23d8baf0a82010c04580f7015a07e45c984cd064a2dcc11b8bdd0aba38a424e83890d7a0cac1014325893e12e4351864085ef3acc175c22b16e50b267598b730732038412540f3975e2f6c5ea8353063a1d7c5e78a930c0e2c545eb856301e61c520e1cb5b141627244e6806b0386156c5b98389071a12ac2cc832505a2259a141ce2f1525072e5ad8a0b139a0d1c18e8bcf008a072c03581c30c0e0bdc1758b73059212ac19285951859072e2418a0b005609e431a86370bee1a8c1b18283091a2f5c171853f039612e45b9849d07e10a0e5058d5d05b201c4026804f05050fc61128bdc87df0d8c052439f804e18042fb839f0149088e013823d0bfa1d7a0d1cb5b14f2282c013849305b208540d180e717aa036c179847f17ad08565ad8a0b03b6078c2a78b9317ba136410f8315188a2a4c2988bd700d611fc24e8bab1b9212e20d1ca7903e22d6c01380a50bfe17ec31985f50c86089c5eb81a31526088c10a8b728347155c18a8b9316b629e45d58c3b0386068c5ee43e19416009c16c8b5b03de0f845d780e5039a09e431a860107d317dc052800500e10f865ad81ef1416009c16c807708860c845ea82f317ae01ac11386350c0208f4549810117ba14cc6eb43d5892a081c72440fd8636073c31a86370c021a8c6178e2915262f7407e83cd8a9a370a1e5c3cb038a09f21e5c4cf186a06a21e0c101044a2a4c5b981c50d5218bc0d443bf83a61b042fa8e2900e21d7c5ee804f05db1e44549403194f2) (q (ReplayFast.packedGroup 6 0x15e04980d700ae017a02cc9d701d2284202bc05b01ad01566128eb2809712ac2cc8060807f0b642fa83230e4e2f3c1798bd4807338ec505403181f22c52017c0dd1845009e02a83b2802f0bfc079401380b20fca002c013000a005c1ea8017002600140138a7916b600e45ea804b005e00c40f18b93043e2a4c06f831f179e124c2a78bdd18220cb408787c4806300bc01c8bd50096005c0098005004e29e403b8031063e0b441b1803f06c22f3c3df82bf114a03ec2a78342805f00e45ea8b5b0026001400b802714f200bc0f8807703b607d41f78b930bfe17ec31986a1063e2f3c1628bd708fe383c0e28b73044a2f7419883b68097004c0028017004e0c3453c403996b6004c0028017004e29e4121807708860d1c2ac811304c20e2417780390a06012c3e587bf03c62e4c10f83150922164c3da8da90d621b345ca850905a9012e00b801316b600140138a79013e00e400280770886005c009855904c20bd45e782ef05fa2f5c0898389068e009c53c81f104861394452804b0a12152405386d08097140c5ee804b068a0c4c201840f01661402025c21f07962e4a01cc00500ee110c00b80130ab2098417a8bcf055a0bf45eb847f02260e2419582d9068e009c53c802f033207c40ed81f517260f045ee849d099e0f2c5498c3b0c8e192c319866b0d721a940d682bd0a2615c46d485a50b0e1aec35582710ac9009e1048af0802f00140098017092a00f40da8017004e0014009803d03f6393a013c083002f2ebc002801316b6009c5ea801714f22e34017831f179e0b144978bd705b2151418d81cf1bae18d431b8bdd0c021a8c617876505d9005e5d7802717aa005c5ad8005002601dc6f780391526012c5eb847f0a8a073c02b82d900d602bc058837302a101ae0ed82011726022412586510c9a1b04321845f0971015e5d78bd517ae1514002801300ee24bc5e782dd117e36dc36f404b800a009c5ea8b5b175e004c03b810300ae02ba013cb5b175e00140098077088602b453c8b8d005e009c16c82ff17ae11fc07e402796b601dc0028013015a29e45c68baf125e2f3c1b383af0c6214c42aa864f17ae073c1244005802600140138207041e29e40438013000a009c1038c1d022a00140098559004e081c03b8443124e3b22013c0051416004c5ad802717aa01ac53c804b17ae022c0d180d28097282c0138bd500d629e40738005002607c45ad82e3063e012c5e784930429022e2ab8489186e0c545b98b9303720402035c02717aa282c5ad802b000a004c10480af01b203d4549804d01160b640468bd700d60c1c0388045092617c4058854f0d42023c5ee8331172502365498bd5002601dc2ab8c8f17ba304419683611191022e0098005004e2f54505807706a60d8445f855700d62232013ca0b16b600ac00280130ab2009c53c808b05b2068c5e7848701b6076c0f1821508ce2e4c2488489043e2f7c5eb806b15262eac2f986311dae06ac3f38bef1595022e00280130ab201dc22181150719012e0158bbf044d009e0868209015d0016002808d14f2009c025408784aa059a025cbd500260c7c5e7804b1cf5009e5058baf011a29e40728027000a004c08582d9014a2f5c0e9808706fe3814050808a810f282c5d78005011a29e401380e5021602945eb81d305b2004c24a808707fa2f740b58167983a2f3a043c0e5004e004c03b844303b607ec0b38223172617ec54980870c860f341d840a585b20d1c53c8013175e139403b84b30aaa0bcc7028bcf1726028404380a50bfe17ec300866b0c86194c7038e2b08ba0af46d486b10d9a151c126410b94162ebc0468a7901ca009c0098005092a30845e7810b17ae3b1423e83bf0bfe059c1fe8bdd02d714ec170416783b607ec05280871725042e53c80130aaa38145c980a1010e02942fd86431c5604063468bdc811b0014041c20f002500c61a5889e801b042c0574005975e282c5ad81cd000a036400682d900622f540418a79171a0e7c31a831b1c1e02345eb408394160014006803105b22d6c5d7810117ae0c1c022808303b633bc0294083839a00ac0418226820300c45ea8baf16b607340098077091204040ed805309b214046ba81518696223a080c2d916b6073401580831c260236242859717bd020e31a85f703ad00c616c80d9175e2d6c0e6802b0026020c53c8b8d00622f3c1798bd708fe0c6c1df86350bfe0fa2041cbaf16b6073401580f715261d7c2f885f30bf230a431886a301062f5c23f82270ef238a419c805281072ebc5ad81cd062e0c445e781db035100360028a0b001a2f540418b8d14f203645d78b5b039a01dc046839f06c2194c125408d86b601da041c00d17aa282c1a98baf16b60734446400d800a282c5d78b5b0056004c03b8443010629e45c6800d17ae023418d400d80ee110c009800501062e3453c8a0b175e2d6c0e6802b0912023470781a9034e12145e78bdf1d2e1bb45fd8577001a1182041c0d914160d5407b8a9301060fd45eb4083809a0d545e78baf16b607342aa83110706076c100832b03522e4c31780891c8500165058baf16b607340028a7901ca1ef2002cb5b175e282c0098077015e076c04182d902022f5400b834b06c21f143e582d1000a05ba080cb5b175e110c16d8bd705ee089a041cbaf1416004c03b808317aa005c1a987c28107) (ReplayFast.packedGroup 6 0x14c4000854d0a962f545eb82e300de17dc329824e80970b641aa402d975e00345058005005a2f5c0e9804b016a08dc03d8bdd0a76251402787df01ca03ac53c8bd5071a1bf473c8d64809f063c475884302820f7c696404b975e282c0168bd703a600340008a9301c2012c5ee853b07f6093c24986510c66009c02a8000804f2ebc0008b93004e38441078a7880972ebc070804d03a612b41168235172602240258baf0002083c02c8a7901220cac027405589b23814280839116b5013e04a86388097014c5ad8c3f044d00b600689cd1392012a013cbaf1726014c711400d805a0964016853116e6282c5d781c7004e013c5ee85611d66015461481db0c9a093c072800d14f1013e5b98a0b005a2ebc0138bd7093e071c298804f000215345ea80eb02122a4c043808c804f071c000854b0aaa2f740138bd4805b0b2c5b98a0b175e071c016807117ba128c0138bd5175e071c0278093011a0364045409383b60a74048c001014238145c6407196e600b45058baf038e013c000807117ae127c043809117aa03ac2a282e304a238740374091838e013c04680d91b85023630a81bc810f08c4029820f006501c65d781c7009e000424480870d1a2f5416c80eb011a1da4037c0010e4e01c453c802b041e2d6a016ca0b175e071c0008a9301c202445eb848900de2f7475980270c7e30a45ea85f70c9a00b412384c903b60832048cbaf141603840e380010ef218fc61485f70c9a091c041820f1882014a041c1db141629e45c68bab183a3b12037c00109a62a4c5d78a0b09121a342528091010600941f684d305a20cfc6738d6f060a0b4c037857d138639f2048c0e1038e000401685f70ca6091c0ed8c8e804f03ac013408d8002076c673408b8712035415b408789a60cec2528083891614ba013c53d004d00b616c82f30ebe00b45e7407b84660aaa03bc3c506b101ce27f880a80df315c169406b931226441a4899480b3134c0cf8495031901460938268807f0d840dd402585660ad4012403d83f612243c5402f807a00ba018ca1b14de0e7453b401780b227f452e80e7174d004e5ac8a2c80032f6c00b8001002607e40888a78802730745e7832314f2023c167846503b100065ad8bdb007e2ebc0f58017000208b45ee853700620a7c10c809900262514002841f175e07ac241822d17ba132c29b89c71396092427786510c6605742d186230bbe138c30b831901dd004e5ed8baf090607ac1168bdd0a6e004a018c03116b5004e2ae855f04560c5c0098a93179e282c070852c806300c45d7403f802e086c000403983de29e200bc00517b600045c980390a62014401f8baf0a86150429b8bd517ae2f7400b83a1046e282c16c82f3152601345e780890e020384240802d0c8e192433585f50c0a0c8c15e806f0e9a02f201fc05100722f6c00083f10a6214cc29a8bd717aa12ac37d8cf9012229e2001c2490ca219343198643000500e65c98bdb000201441658baf00f200fc10b8039046e2a4c380806b0c862f5c3268249049a074c06c8d05141500e6165800117b62e4c0288baf00f200fc10b8039099a067400289c717ba01ac5eb847b093a01cc4a2877309de0924328864d0d821ae435084b90b4213f40ae83dd0c1501ce5d781d31416000408183a480d700045ed805105962ebc03c8155007f307414f8bcf12b626bc1678bd708c6074c09a4039859601e45d7805117262f6c000806b042e00fc01c406b975e2f6c60e8bcf00d608dc54987010646190c53c864d0c560932035cc1d179e2f6c2ae89af12b501465ed8b9300022d6c0f282cb175e084c14f8031839a073c018403f846e2a4c38086430c9a092412680e101c6282c03d8bd4807327344e4804b0ab900c601c8bd6805f385c4a6402983b60762013c5ef1d6500061658bdb16e62ebc028802917ae15040358001007a01cc01f8a79006200bc5498291004d00c65d781c914f22f6c2a08bd501d2308c3ef8031152500fe5d78bd703920a7c0288bdb0a8201ac000894508f6080c0fc8bd5172600fc26682d9064901ce1658b7300522f5c0358baf17b6000403c81ed175229e2000cbaf03922f6c2a08b5b03d60a7c10c800104920b643288c750bd21de4549406b975e282c0e4804f02562f6a014c2cb16e600a45058e670052282c5ed8baf00d601440f4829f043201cc5ea82ff020e354a039c543128a00fc17c8398807f150c1ad893c805301440028baf03d22f6c035808300522f5403b8bdd07420bcc5e7895b00522f5403581e900ee2f7414f81f91726133401f8a93067603dc1c4403f81c23822014c04f03d201ac2a180eb128a01541288bdd0ca20e842fa803f05b201c403980290fda031a041cbdb175e01ac0f4829f16b6084c13c862f0c6230a43278eb317ba08c47168a9280ef14dc02a4051975e2f6c298807717ae158c2ae849f08f6072402884b715261af461486430336020c11882031726255453c4077975e2f6c26381e9010e282c03b855117aa0d341908a78810f131c0f4806b0a6201545ee855117aa03ac12886510c6609e418e822916b5020e5d781c917b62d6c0f5829f042608c45498c250ef101de5ed8baf00d60a7c298855f17ba0bfc7448a93004e31d401e821880d7076c0f681eb14f226bc5ad406186d61caa02fc3e30135016602c80eb01ca29c202dc2d7112d)))) (q (q (ReplayFast.packedGroup 6 0x1b2c3eb404f8916013a043cdb31209013e00f8d69003e013c0128087120d013e027801e810b163c68940258236021406386af0c220f7c2588025010a031c357861108862a1c32b4025811202141ef8025083e01043fb40899b8a021608d815d114e021401281f6810f04c422c4085823600943d9885b083e0d8c21140258236009403dc239050a08fa012c025018e1abc30883df096233a412b89830f0e008c6de801e804b08fc12e818f0526032c4268025068e0214439885b0e5e01ea042c41f1b6616240c7884d0526032c01283470e36008c14685a71296007a03dc6e70046007a03bc4c3055d01ae1548b8c8047063c1498d97004636ea00cc259003100fe01f806a80c30364030405f885a017a02ec003072d009601280370181013e1eb841f008101361ef8040805f169c0174041990e337a01eca470a5616ec28c403387be36ba017c3470dd5008e20383c70341006629082950476148466482951b5a008c2028076800b08ac00c40038916110c0208003023a238421382a51a3e322c1a3801f116e15cc00288c303a21084347867d005e1f3c64e837711be342c466402f854a322c00f8003023a238445b8573000a230c2108c6f0dc61a240ab8427005e221c1f58839119a32bc64a88de800b000c08e88e1054a322c00f88b70ae60e3c213802f110e02140ac88df119a139c1878d868007021c01e802f006601341528d1f191631ec00f80050006304c20b8c8b003e347c1a38c7b0f9a22141bb88cb00ba056c2c4814504ba057a002c3470f86230445f83770b3e001447a88b88007013c1bb800300a322cc37b88ac809f000c3e0404d80660e9c3d68033074e0a946458c7b003e1f3401acb8f0f8100ce01e802f054a322c609801f082e00cc01a804d00f621ec07888be809b00cc1528c7b104900d601982a5005e0e2c409804d006a2072026c02f007a0a940198c8b003e0134409859f07160e3c6098417086e022c45c404d87160e3c63d84371182221446583d9059a20e434b868280670a94645801f1a3e0d1c01e802f00660134027814100a201a46aa81171165014613d88aa809f220c43d804f10f101361528c8b003e31ec01e88c100d21a2c45a4033854a322c00f803d071600cc0a08051009a22e40348d551159014601e82a51916007c1c58c7b00a100ce017803d054a322c00f83db071631ec442887b10fa079c03482e70ce6303462c8032809b109c2cf804c807b110c00a8089007a02ec3d6400d89ce0032044c08701110236221801481170c3c05b81788113022401e8085005e204c08b88228113021421b802f054a347c6458c1318f605641a3801f082e221446e88cb071e0c3c05b850f1b821a142d381630d3d00f6043808501760a9468f8c7b02b20d1c04487c50f9a00f43e54089854a347c1a3815918f6021401780890b3e022c00286dd18321f846af887c811700bc04282a518f6056468f83471826105c044859f0115022644288dd11960504044408b910601344644089861e143c0b18336810b0a94681402f8326304c2038dbb02fe02140458089005e064c645801f182a0d1c04687b910c239dc431885b013a0f642b98d28811b0fac044802f02e902160458089005e064c645801f071e304c20b8c15068e0fac6038d0306de21c443188730f72139c21a830f013a0ca433c85a30109022e044802f104d0226043802f0112064c645801f171e22da044c1931916007c1f58c0711c20dc40c2402f8326304c2038dbb005e021e2218040810b0574332402f805e3054042817f070d021601784370326322c00f838f07d6301c65780850f821f343e287c30f5a3164166858902860f642f540858326322c1f58caf005e10dc6098407003e0e3c6038051010a206440e881b0ae60b342c483d908420a4c3448187027e1a52042cb8f00670f6c21b838f115622b415c803280a310dc1c788251d4e230446583db0067050c03485890d8900be0c983eb180e3054681836f005e1f043e687c50f9600cc3d6402f8326304c203829b030e01440a483d11916305409b827f005e278c0728a3b03fa2e12017c2ff005e2c7c5748ecb039e222a041c50302b62c8203dc0031031017646588c111ba3a9c287805c80e304a41d48eb080df19744554003884e000a02ec2cd0dad016633b8d3c80ab31f445b404f89ce04bc02740038ae6000c625404f884e1ec43648c6f07ee1b8c2de404d82c610e2025cb11146d00f62cf850f0fd60012019c27b01861ed2016c06d029d00ae32e8824804f05940684017825a379464c400d819a1f3a002c4e702ed000e340842080030b2c0068a0b00022ebc0168531000607340e98b5b17ae083c2a5855514f22f745ea8017000a2a4c1158b930066133c71a8e06800b083c298804d010a0cb405f86030c9a093401e8032800700b42988baf001a282c0008027152608dc5ee800501b203940758a7917aa083c057855516b6076c1008bd708fe000c5c9400580f608dc5ee853100ba158407f822b000a1f7420f834708961ab433d8c51175e00045c98e1114f205c410780af07f23362013c02d0a622ebc505800101c2013c5ee8027049e194432686330bea180c02a8bd707f601645ad802b044e1d7c025808280b307ec60e4055809a0004244855517aa0cb403780bf05b20b7c0428bcf1aba29e2027c0e1009a) (q (ReplayFast.packedGroup 6 0x228c40b802f01da2d5c08d8876805f1a4c01588a31a4621dc0b18c8d035e007a015c033005e229400c81190fc631ec68f801f0176140c0ad837705722f9444f8d81058600ac37f88a88067006440b81951146063c43b8bff115205340d78b5701d900be00c802f114608fc43b800701da2d5c40b402f874e0062015c2c10186143c36c801e803300bc45187bf005621dc00c88a91a821aac3434019898a0062015c0190056339401788a30d0e1efa017c2c10b6a00643df802f029a205c21686db1cae0dd444e850302b601a403f8a14805f00641f582c10b6a32bc041402b853222a200cc0190056064c3f182d91902064c00187f0805721dc44f87bf016e0064160848b061222a200cc89f0f7e228c00c8877077205f4284844f0ef5006645187bf0032229401588a9102e2804076841d1b4100ae3df889f11460064452850f0b4e0cca00cc8a30e7200ac00c814d010100ae4548ce50d0d007616085b50039009e5ed803916b5008e0128dc507010086146828b110d003e00783930ffa0d744054017885e34dc3ac8386801f0d8c030835f13210036006825d001e110c0018119032a007c1d38c7b1a3e02ec1558377052a004400a881511162e3c44b40119a3e0d1c63d801f011a004400b88dd118222d446584b5059a115200bc3db002e01b415c80210f6200b402c868e804304bc0288eb0802f01bc461401190462064412881b00ea2072007c0170022005400b804d001d005e008800d001e008400b807b1101005e458826711b60a342c480168043003c006807b0022003c024819100cd005e0a282fa80232804007c48b001e021c00a400f801a0974007811b031e004440c873d0e7622dc14685890526009c01180cb006e22c46cd83df005d004608d802b0b4600441d1801f0cba1d540114011904e19b43a3400f891600ac053800f00ba22c2007c0a703ba10741dd8054801b003402b800e801b0044006800f102a222c2c88c7b1132064c5698874802300340078897102a222c5c7801f1916064c1f2400f801a004401a8033001e00840a189470172005c00f805b045e0a6c152843f08e1016e3b8828d00322522007c033001e021a019c00d112600d4008800d0f7a00cc0a18369111a016c69188990cba222a02dc7350e6e11d404840338e6a1cdc0a1889700b61074367888d00e200cc44c4071852e01dc28a4035801a00d40388841001f0a14008825f001e0ef40274071801a205201ac00d0069017632e88da80230044006805d00430a14010804f06ca24ca02ec05d002200343de8893112a0f7c5f881a50d5621d43ec8d2319be226202ec00d00222054420804d850a00840274011801a013401a80871266251c0ae86b50b46185c32f843f05021b2c1448011129101360068035112e224c2268894806b20540438840801b0034142804d00ba008400f8137006a31ec15082a9032601c4212815d010a022c0968143193218343078c1918a2357c0b6809d0111022e042808b1b1220b2045c13101160a3c5624085810a02546298906812b0574212851f18a61f5a042c87119861ee2038c071051a02b404287c116f621e2042c28d025e027c55e4071904e026c443807105162af201ac00d050a008402e804d006a017e027801480430e541f384310afa146c1d4876b0272008202ec00d050a097c27d85cd0b2e15ec2ba81530efe157201ac2530069012614285b5003e1c7c1ca83e7086215f428d83a90ed600862e785cd1bbe008402484f508121bb40908084806b0034026805f050a16d402e8197088200d400f871f072a0f9c218857d0a360ea43b585cd1bbe18f401085251b1e012427a81471d160b1c353403581460f6c04a80350f8102560978095027a183432a832e814720843d688230832058202fc8db0f9e1c2c413405d809a003414282ab0526019c02e87c1116221e40c588b280bb0aac144805d003e0f9c218857d0a3637843bb405d873604dc02f85a700ba04bc54e809f95a6029202ec7ad00ba208a033c8db104e221c038876c80bf0f5c1ed882080bb20841b687e4809b2804006c04d001a015e245808c806b027c66f401d8886028a007c01d001e02ac73e400d84a60134245805d001a02cc150817307d6000c21d80bd014e0154033828d006a007c1ca85bf085a1b6c651837500fe017c19e89ff13d60b9473e821113b2073c132855500ae037454a40b38006322c155801f051200d405a87cc806b02cc01a40a7904e204c0538818801b000c00682a102e6378c02ac055110d02f63e08c7d0f7500360018c1319160aac20b801f051202cc00640b5904a2dec44240b381662dec0ee40b3904e02b6409870d103100d601a87ac814f162418540a58f760914441409b8f9e091446f404d84a6026c245804d0029027e09d86f08137013424588b10306236a026c087014a0a6c152848b013600ac20e804d083a099c04f870d051a19744098b5d178a1c3c388846f004d0296245808701360294015c8e1005622d2026c819009a22da052c41d013e0a34117409f9b22209a04dc7cf0f82025632e87ac81270654155400d8f961eec00687cc8123226440a8bff10e9021e24580418082021c670828b199a21ca043c041004a021c48f4041808233841a88c7d10b501060128381004a107c1ef8dc50081022e30f88368083010448340898fa6) (ReplayFast.packedGroup 5 0x9400e401b80b2009400d40599dca0032029c00d000a00ec012804d803e37ea009c013004b003402c8ed5009a0414012820f00a5016602e800d004a3b5402f80590001017e02e820f001a00941508c4100c900ae12c803a804b00ac00c400f868e0094608800e80bb095c76a800c806f00ec26b82d309223b6a011c03709363a14770802280b700340298079041e028202cc00301250116022800c805300a40064037948200da02bced5004d015624a8b8c80a3296c0f08a7e809f29b45108275150100d60ed8034802b076c3b1400d801a0052026c1db018901260ed8e48808b076c5b0404183b606ca01fc1db012d00f60ed81b08077076c281403983b6141201bc2190029008e00680150756008a01ac105195100ce0068015005a0264018c01f171900be1a0814b004a2c3a00fc00d1d6e30746fc83ad005a0054017800b0086173473f801f00620aa40bd40318e4a360c01881df156e0e745c4402f801a06c2011c023003d00b615282a3005a003400a8123054a099c03e402d801a00546fa8b6103660f3a015c00d000a001c05740239b0600c40f68ac7179a0e745ec4011804604640088899104e007c0ca8d1f06fa3ac40a1802d118500460118119003e06541d38d1f18f60ddc1be8011102a222c13d88968047046402f401b801a006a010c00d171a005200ec2a7001a008c00a401b894e0052002c01b054a0034002801501522ea4006801505462c0c0f68a3a80370a940158b20800b0014004c00d002a048c1434005801a00540108009003a001401582870c2609b4137856b0b9610c400d82a3007609dc59b4021801200ac151800d097e0052004c01d000a003462184730c2609b2002c02b000a003400a82a3054a16ba002c0050536008400e800d054a0a8c0158015135a00341438b45011e310c0068097015e184c06280b1008a002411f81688013003400480af0b8e11b415282a3000610541e4859705d206fc12080f7019e00fc4d9401d85460072010c2a5054600ac006802100290076015801c800b00340158287054a001421885cb09c20a8c0174005826e00ac006828705460a9400a80050862172c010c1d509c100160068015050e0a8c14d8c4d054a00bc27085cb080e007c0108005031100860928131004100be00681d500290086010827280570034281846704d6003400a812304ce0a945854025900200941a7880100e500964ca836309fd008e57a8ae903c628ea00ec00d007a005200cc00d050d005600e848b002a006200ec019009e122c02083a9004a007428b8c6b0046060414d8ce107690076245801d00330064015823f10ed00ae14586930056))) (q (ReplayFast.packedGroup 4 0x5a001c0050006122c0088057001900260048bae802700b400c40098a5600240288a791d0a006a004c1ed03be2f6c5cd80091d0a2fac01e80471cc6004a00dc009007a3b84731804e802f02a40254013978e09d4567400b808606da003c3eb000600341548022800b002c006802b000a002c0068025000e0a9c026400b800a001c152805a800f009400684d9000e00ec01c801904b201540064007800a0a94003802500620032003c005054a005c169800b000e063c0c9802504b2087c009401789b200342488edb04b2136400684910072007c0ff801680171364006801b0072125400280250015006e00282a90065001e0038005003a000c012800d164e006a00ec00d004a000c702806a802f00940104007800a001c0cb40138442052c0078a7a800f13640038005004a1254006800b854a01aa003c00d1db6001c01c4005801a0014099801309b200340028039092a0094064800d00560016009800b000a00940068e05003a0aac00b821f006e088412b802e802f087c002800d006e28046278011002e0f0c1108344803b003410e8b8c8017004c26c8029005a002c27b81b7004a003400dc2591719004e006801b00a6009400985590141004e009800d092a01240298025003a098c08f401d801a096457e4013801a004c00dc01b00b2) (q (ReplayFast.packedGroup 2 0x400280070026003412d8010800f004c002800d000201e4004801508ca002a000c001000a00340078045000d003e009800d007e087c110825704b2003c0a58bd48003004c002800d1dbe009c0478035000100460098bda800f004c0314003800e00346fb8002800f000c24a800d0916004402280070082) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21046 : (runProg 6 (evenMask 217) (s21046,get4 s21046 0) p21046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h29 h30 h38 h64 h78 h87 h91 h92 h93 h96 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1457 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1131,Z6824,Z1131,Z1131⟩,(R u109 Z2314 109),Z3378⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z5068 u78 78),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z7036 u64 64) u128 128),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,(R u49 Z2528 49),Z3680⟩,⟨⟨Z389,(R Z5242 u90 90),Z389,Z389⟩,⟨Z1883,(R Z7341 u16 16),Z1883,Z1883⟩,(R Z2783 u102 102),(R Z4000 u90 90)⟩,⟨⟨Z750,(R Z5648 u90 90),Z750,Z750⟩,⟨Z2095,Z7574,Z2095,Z2095⟩,Z2989,(R Z4452 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4916 u76 76) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1178 87),(R (R Z6916 u64 64) u128 128),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u45 (R u38 Z2334 38) 45),Z3458⟩,⟨⟨(R u38 Z266 38),(R Z5096 u78 78),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R (R Z7179 u16 16) u30 30),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,(R u49 Z2587 49),Z3735⟩,⟨⟨(R u65 Z434 65),(R (R Z5314 u84 84) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u38 Z1959 38),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,(R u87 Z2822 87),(R Z4098 u76 76)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5862,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2177,Z7639,Z2177,Z2177⟩,(R u45 Z3111 45),Z4680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4947 u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1199 87),(R Z6937 u30 30),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3506⟩,⟨⟨Z328,(R Z5163 u78 78),Z328,Z328⟩,⟨Z1772,(R Z7239 u30 30),Z1772,Z1772⟩,(R u124 Z2665 124),Z3795⟩,⟨⟨(R u43 Z519 43),(R Z5399 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z2046,Z7429,Z2046,Z2046⟩,Z2853,(R Z4161 u78 78)⟩,⟨⟨Z990,(R Z6458 u30 30),Z990,Z990⟩,⟨(R u107 Z2227 107),(R Z7703 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3191,(R (R Z4755 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5028 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1243,Z6975,Z1243,Z1243⟩,(R u49 Z2505 49),Z3591⟩,⟨⟨Z359,(R Z5192 u78 78),Z359,Z359⟩,⟨Z1853,(R Z7301 u16 16),Z1853,Z1853⟩,(R u113 Z2725 113),Z3875⟩,⟨⟨(R u45 Z633 45),Z5493,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u38 Z2063 38),Z7484,(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R Z2891 u128 128),Z4228⟩,⟨⟨Z1099,(R Z6773 u16 16),Z1099,Z1099⟩,⟨(R u43 Z2251 43),(R (R Z7811 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3258 u128 128),(R Z4800 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4893,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,(R Z6848 u30 30),Z1137,Z1137⟩,(R u109 Z2320 109),Z3392⟩,⟨⟨(R u1 Z206 1),(R (R Z5073 u78 78) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1572,(R Z7057 u16 16),Z1572,Z1572⟩,(R u113 Z2549 113),Z3707⟩,⟨⟨Z393,Z5279,Z393,Z393⟩,⟨Z1887,(R Z7349 u16 16),Z1887,Z1887⟩,Z2787,Z4042⟩,⟨⟨Z774,Z5798,Z774,Z774⟩,⟨(R Z2099 u102 102),(R Z7598 u30 30),(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R u43 (R u27 Z3018 27) 43),Z4596⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4921 u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1185 87),(R Z6920 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u45 (R u38 Z2338 38) 45),Z3464⟩,⟨⟨(R Z294 u78 78),(R Z5101 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,(R u113 Z2604 113),Z3756⟩,⟨⟨Z459,(R Z5322 u84 84),Z459,Z459⟩,⟨(R u38 Z1967 38),(R Z7402 u30 30),(R u38 Z1967 38),(R u38 Z1967 38)⟩,Z2830,(R Z4106 u76 76)⟩,⟨⟨Z906,(R Z6037 u16 16),Z906,Z906⟩,⟨Z2204,(R Z7655 u30 30),Z2204,Z2204⟩,(R u109 Z3134 109),Z4720⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4960 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1223 u23 23) u32 32),Z6946,(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,(R (R Z2458 u16 16) u64 64),Z3524⟩,⟨⟨(R u87 Z332 87),(R Z5174 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1782 u102 102),(R Z7263 u30 30),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R Z2677 u84 84),Z3818⟩,⟨⟨(R u107 Z556 107),(R Z5411 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u38 Z2050 38),(R Z7435 u30 30),(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R Z2864 u64 64),(R Z4167 u78 78)⟩,⟨⟨Z996,(R (R (R Z6598 u30 30) u64 64) u128 128),Z996,Z996⟩,⟨(R u107 Z2232 107),(R Z7771 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3204,(R Z4763 u78 78)⟩⟩,⟨⟨⟨Z159,(R Z5045 u76 76),Z159,Z159⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),Z6984,(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,(R u113 Z2509 113),Z3632⟩,⟨⟨Z369,(R Z5203 u84 84),Z369,Z369⟩,⟨Z1862,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1862,Z1862⟩,Z2749,Z3879⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5501,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z2067,Z7497,Z2067,Z2067⟩,(R u113 Z2928 113),Z4248⟩,⟨⟨Z1107,(R Z6784 u30 30),Z1107,Z1107⟩,⟨(R u107 Z2273 107),(R (R Z7850 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3322,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4903,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,(R (R Z6873 u64 64) u128 128),Z1142,Z1142⟩,(R u109 Z2326 109),Z3434⟩,⟨⟨(R u65 Z227 65),(R (R Z5082 u78 78) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1591 27),(R Z7109 u30 30),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2553 113),Z3713⟩,⟨⟨Z397,Z5298,Z397,Z397⟩,⟨(R u45 (R u38 Z1899 38) 45),(R (R Z7366 u16 16) u30 30),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,(R Z2810 u23 23),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z812,Z5807,Z812,Z812⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7603 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u107 Z3037 107),Z4620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4932 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1190 87),(R Z6925 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u109 Z2361 109),Z3489⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5122 u78 78) u90 90),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7198,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2617 113),Z3761⟩,⟨⟨Z478,(R (R Z5346 u84 84) u90 90),Z478,Z478⟩,⟨Z2015,Z7412,Z2015,Z2015⟩,Z2840,(R Z4122 u78 78)⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z6261 u16 16),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u43 Z2213 43),(R (R Z7666 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3145 109),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4982 u76 76) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1227 u32 32),(R Z6962 u30 30),(R Z1227 u32 32),(R Z1227 u32 32)⟩,Z2479,Z3547⟩,⟨⟨(R u87 Z340 87),(R Z5179 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u107 Z1815 107),(R (R Z7292 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2700 49),Z3831⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5438 u90 90),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z2054,(R Z7454 u30 30),Z2054,Z2054⟩,Z2872,(R Z4176 u78 78)⟩,⟨⟨Z1005,Z6717,Z1005,Z1005⟩,⟨(R u107 Z2240 107),(R Z7782 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3208 u128 128),Z4769⟩⟩,⟨⟨⟨Z164,(R Z5053 u76 76),Z164,Z164⟩,⟨Z1315,(R Z7003 u30 30),Z1315,Z1315⟩,(R u113 Z2513 113),Z3652⟩,⟨⟨Z380,Z5215,Z380,Z380⟩,⟨Z1873,(R Z7325 u16 16),Z1873,Z1873⟩,Z2762,Z3883⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5636 u90 90),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2081,(R Z7531 u30 30),Z2081,Z2081⟩,Z2956,(R Z4296 u84 84)⟩,⟨⟨Z1123,Z6794,Z1123,Z1123⟩,(R u45 Z2300 45),Z3351,(R Z4832 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4908 u76 76) u78 78) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1147,Z6905,Z1147,Z1147⟩,(R u45 Z2330 45),Z3452⟩,⟨⟨Z247,(R (R Z5087 u78 78) u84 84),Z247,Z247⟩,⟨(R u87 Z1618 87),(R Z7174 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2557 113),Z3719⟩,⟨⟨Z402,Z5305,Z402,Z402⟩,⟨(R u38 Z1946 38),(R Z7375 u16 16),(R u38 Z1946 38),(R u38 Z1946 38)⟩,Z2818,(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5852,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7628,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 (R u92 Z3098 92) 124),Z4668⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4937 u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1195 87),(R Z6930 u16 16),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u45 (R u43 Z2395 43) 45),Z3498⟩,⟨⟨Z315,(R Z5158 u78 78),Z315,Z315⟩,⟨(R u38 Z1742 38),Z7223,(R u38 Z1742 38),(R u38 Z1742 38)⟩,Z2651,Z3769⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5384 u84 84),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z2021,(R (R Z7422 u64 64) u128 128),Z2021,Z2021⟩,Z2846,(R Z4132 u78 78)⟩,⟨⟨(R Z934 u90 90),(R (R (R Z6289 u16 16) u64 64) u128 128),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u43 Z2223 43),(R (R Z7681 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3180 u30 30) u64 64),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4989 u76 76) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 (R u87 Z1236 87) 96),Z6969,(R u96 (R u87 Z1236 87) 96),(R u96 (R u87 Z1236 87) 96)⟩,(R Z2485 u128 128),Z3575⟩,⟨⟨Z353,(R Z5185 u78 78),Z353,Z353⟩,⟨Z1837,(R Z7296 u16 16),Z1837,Z1837⟩,(R u113 Z2714 113),Z3866⟩,⟨⟨Z618,Z5477,Z618,Z618⟩,⟨Z2059,(R Z7459 u30 30),Z2059,Z2059⟩,Z2882,Z4196⟩,⟨⟨(R Z1093 u93 93),Z6723,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u43 Z2244 43),(R Z7792 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3234 u64 64),(R Z4784 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5060 u78 78) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u27 Z1371 27),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u113 Z2521 113),Z3671⟩,⟨⟨Z384,Z5220,Z384,Z384⟩,⟨Z1879,(R (R Z7334 u16 16) u30 30),Z1879,Z1879⟩,Z2773,(R Z3974 u76 76)⟩,⟨⟨(R Z746 u16 16),(R Z5642 u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2085,Z7567,Z2085,Z2085⟩,Z2978,Z4368⟩,⟨⟨Z1127,(R Z6809 u30 30),Z1127,Z1127⟩,(R u45 Z2310 45),Z3359,Z4869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1132,(R (R Z6828 u64 64) u128 128),Z1132,Z1132⟩,(R u109 Z2315 109),Z3382⟩,⟨⟨Z194,(R Z5069 u78 78),Z194,Z194⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z7037 u16 16),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,(R u49 Z2529 49),Z3683⟩,⟨⟨Z390,(R Z5243 u90 90),Z390,Z390⟩,⟨Z1884,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1884,Z1884⟩,(R Z2784 u102 102),Z4016⟩,⟨⟨Z755,(R Z5652 u90 90),Z755,Z755⟩,⟨(R Z2096 u102 102),Z7576,(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R Z2997 u90 90),(R Z4462 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4917 u76 76) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1180 87),(R Z6917 u16 16),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u45 Z2335 45),Z3460⟩,⟨⟨(R u38 Z267 38),(R Z5097 u78 78),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R Z7180 u16 16),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,(R u49 Z2588 49),Z3737⟩,⟨⟨(R u65 Z437 65),(R Z5318 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u38 Z1962 38),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R u87 Z2823 87),(R Z4100 u76 76)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5864,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2178,(R Z7652 u30 30),Z2178,Z2178⟩,(R u45 (R u29 Z3115 29) 45),Z4692⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4948 u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,Z6938,Z1201,Z1201⟩,Z2435,Z3517⟩,⟨⟨(R u87 Z329 87),(R Z5164 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1778 u102 102),(R (R Z7247 u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2666,Z3799⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z5403 u84 84),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z2047,Z7430,Z2047,Z2047⟩,Z2856,(R Z4164 u78 78)⟩,⟨⟨Z992,(R Z6460 u30 30),Z992,Z992⟩,⟨(R u107 Z2228 107),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3193,(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5041 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1247 96),Z6977,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u113 Z2506 113),Z3595⟩,⟨⟨Z363,(R Z5193 u84 84),Z363,Z363⟩,⟨Z1856,(R Z7303 u16 16),Z1856,Z1856⟩,(R u113 Z2726 113),Z3876⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5494,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u38 Z2064 38),(R (R Z7485 u64 64) u128 128),(R u38 Z2064 38),(R u38 Z2064 38)⟩,(R Z2892 u128 128),Z4232⟩,⟨⟨Z1101,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1101,Z1101⟩,⟨(R u107 Z2269 107),(R (R Z7814 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3260 u128 128),Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4894,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1138,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1138,Z1138⟩,(R u109 Z2323 109),Z3395⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5075 u78 78) u84 84) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 (R u27 Z1584 27) 29),Z7070,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,(R u113 Z2550 113),Z3708⟩,⟨⟨Z394,Z5284,Z394,Z394⟩,⟨Z1888,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1888,Z1888⟩,Z2790,Z4044⟩,⟨⟨Z775,Z5802,Z775,Z775⟩,⟨Z2100,(R Z7599 u30 30),Z2100,Z2100⟩,(R u124 (R u107 Z3028 107) 124),Z4600⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4922 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1186 87),(R Z6921 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2339 45),Z3465⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5118 u78 78) u90 90),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R u96 Z1675 96) u128 128),Z7189,(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,(R u113 Z2605 113),Z3758⟩,⟨⟨Z471,(R Z5323 u84 84),Z471,Z471⟩,⟨Z1996,Z7406,Z1996,Z1996⟩,(R u87 Z2831 87),(R Z4108 u76 76)⟩,⟨⟨Z907,(R Z6068 u30 30),Z907,Z907⟩,⟨Z2205,(R Z7656 u30 30),Z2205,Z2205⟩,(R u109 Z3137 109),Z4732⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4961 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1224 u23 23),Z6947,(R Z1224 u23 23),(R Z1224 u23 23)⟩,(R (R Z2459 u16 16) u64 64),Z3525⟩,⟨⟨(R u87 Z334 87),(R Z5176 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1784,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1784,Z1784⟩,(R u49 Z2682 49),Z3825⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5434 u90 90),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u38 Z2051 38),Z7436,(R u38 Z2051 38),(R u38 Z2051 38)⟩,Z2867,(R Z4168 u78 78)⟩,⟨⟨Z999,(R (R (R Z6599 u30 30) u64 64) u128 128),Z999,Z999⟩,⟨(R u107 Z2234 107),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3205 u128 128),(R Z4764 u78 78)⟩⟩,⟨⟨⟨Z160,(R Z5046 u76 76),Z160,Z160⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),Z6988,(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,(R u113 Z2510 113),Z3635⟩,⟨⟨Z372,(R Z5204 u84 84),Z372,Z372⟩,⟨Z1866,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1866,Z1866⟩,(R u38 Z2750 38),Z3880⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5502,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2068,(R Z7503 u30 30),Z2068,Z2068⟩,(R u113 Z2937 113),(R Z4254 u84 84)⟩,⟨⟨Z1108,Z6785,Z1108,Z1108⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7851 u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3325,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4904 u76 76) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1143,(R (R Z6877 u64 64) u128 128),Z1143,Z1143⟩,(R u109 Z2327 109),Z3436⟩,⟨⟨(R u65 Z232 65),(R (R Z5083 u78 78) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 (R u87 Z1606 87) 96),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,(R u113 Z2554 113),Z3715⟩,⟨⟨Z398,Z5299,Z398,Z398⟩,⟨(R u109 Z1930 109),(R (R Z7368 u16 16) u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2813 u23 23),(R Z4054 u76 76)⟩,⟨⟨(R u96 Z813 96),Z5816,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3042 107),Z4652⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4933 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1191 87),(R Z6926 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3491⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z5123 u78 78) u90 90),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7201 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2628,Z3762⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5347 u84 84) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z2017,(R Z7414 u30 30),Z2017,Z2017⟩,Z2841,(R Z4124 u78 78)⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z6270 u16 16),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u43 Z2214 43),Z7667,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3153 u93 93),(R (R Z4738 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4984 u76 76) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 (R u87 Z1229 87) 96),Z6964,(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,(R Z2482 u128 128),Z3550⟩,⟨⟨(R u87 Z343 87),(R Z5181 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u107 Z1818 107),(R Z7293 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2708 113),Z3833⟩,⟨⟨(R Z589 u28 28),(R Z5439 u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2056,(R Z7455 u30 30),Z2056,Z2056⟩,Z2876,(R Z4184 u78 78)⟩,⟨⟨Z1008,Z6718,Z1008,Z1008⟩,⟨(R u107 Z2241 107),(R Z7785 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3210 u128 128),(R Z4771 u90 90)⟩⟩,⟨⟨⟨Z166,(R Z5056 u76 76),Z166,Z166⟩,⟨Z1316,(R Z7004 u30 30),Z1316,Z1316⟩,(R u113 Z2515 113),Z3653⟩,⟨⟨Z381,Z5216,Z381,Z381⟩,⟨Z1875,(R Z7328 u16 16),Z1875,Z1875⟩,Z2764,Z3884⟩,⟨⟨(R Z696 u30 30),(R Z5638 u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2082,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2082,Z2082⟩,Z2965,(R Z4299 u84 84)⟩,⟨⟨Z1124,Z6801,Z1124,Z1124⟩,(R u45 Z2301 45),Z3352,(R Z4833 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4912 u76 76) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1175 87),(R Z6908 u30 30),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u45 (R u38 Z2331 38) 45),Z3454⟩,⟨⟨Z261,(R (R Z5089 u78 78) u90 90),Z261,Z261⟩,⟨(R u96 (R u92 Z1652 92) 96),(R Z7175 u16 16),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,(R u113 Z2558 113),Z3721⟩,⟨⟨Z403,Z5306,Z403,Z403⟩,⟨(R u38 Z1953 38),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u38 Z1953 38),(R u38 Z1953 38)⟩,Z2819,(R (R Z4072 u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5855,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2155,(R (R Z7629 u64 64) u128 128),Z2155,Z2155⟩,(R (R u124 Z3099 124) u128 128),Z4672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4939 u76 76) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1196 87),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3500⟩,⟨⟨Z318,(R Z5159 u78 78),Z318,Z318⟩,⟨(R u38 Z1743 38),(R Z7229 u30 30),(R u38 Z1743 38),(R u38 Z1743 38)⟩,(R u124 Z2659 124),Z3773⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5385 u84 84),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z2032,Z7423,Z2032,Z2032⟩,Z2847,(R (R Z4138 u78 78) u90 90)⟩,⟨⟨Z936,(R (R (R Z6292 u16 16) u64 64) u128 128),Z936,Z936⟩,⟨(R u43 Z2224 43),Z7683,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3181 u30 30) u64 64),(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4990 u76 76) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1237 87),(R (R Z6970 u64 64) u128 128),(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R Z2486 u128 128),Z3578⟩,⟨⟨Z354,(R Z5186 u78 78),Z354,Z354⟩,⟨Z1838,(R (R Z7298 u16 16) u30 30),Z1838,Z1838⟩,(R u113 Z2718 113),Z3868⟩,⟨⟨(R u45 Z622 45),Z5479,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u38 Z2060 38),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2885,(R Z4202 u90 90)⟩,⟨⟨Z1095,Z6726,Z1095,Z1095⟩,⟨(R u43 Z2246 43),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3237,(R Z4793 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5064 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u27 Z1383 27) u28 28),(R (R Z7026 u64 64) u128 128),(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,(R u49 Z2523 49),Z3672⟩,⟨⟨Z385,Z5221,Z385,Z385⟩,⟨Z1880,(R Z7335 u16 16),Z1880,Z1880⟩,Z2775,(R Z3976 u76 76)⟩,⟨⟨(R Z747 u16 16),(R Z5643 u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2092,(R Z7569 u30 30),Z2092,Z2092⟩,(R u124 Z2983 124),(R Z4444 u90 90)⟩,⟨⟨Z1128,Z6814,Z1128,Z1128⟩,(R u45 Z2311 45),Z3372,Z4870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4889,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1133,(R Z6830 u30 30),Z1133,Z1133⟩,(R u109 Z2316 109),Z3388⟩,⟨⟨(R u1 Z195 1),(R Z5071 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1560 96),(R Z7044 u30 30),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u49 Z2531 49),Z3684⟩,⟨⟨Z391,(R Z5245 u90 90),Z391,Z391⟩,⟨Z1885,(R (R Z7344 u16 16) u30 30),Z1885,Z1885⟩,(R Z2785 u102 102),Z4032⟩,⟨⟨Z772,Z5796,Z772,Z772⟩,⟨(R Z2097 u102 102),Z7584,(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z2999,(R Z4464 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4919 u76 76) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1181 87),(R Z6918 u16 16),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u45 Z2336 45),Z3462⟩,⟨⟨Z268,(R Z5098 u78 78),Z268,Z268⟩,⟨(R u96 (R u92 Z1663 92) 96),(R Z7184 u16 16),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,(R u113 Z2602 113),Z3738⟩,⟨⟨(R u65 Z440 65),(R Z5320 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u38 Z1964 38),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,Z2827,(R Z4102 u76 76)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5868,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2202,(R Z7653 u30 30),Z2202,Z2202⟩,(R u45 Z3117 45),Z4704⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4950 u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1220,Z6942,Z1220,Z1220⟩,(R Z2456 u64 64),Z3519⟩,⟨⟨Z330,(R Z5172 u78 78),Z330,Z330⟩,⟨(R Z1780 u102 102),(R Z7257 u30 30),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u124 Z2668 124),Z3800⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5408 u84 84),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z2048,Z7432,Z2048,Z2048⟩,Z2859,(R Z4165 u78 78)⟩,⟨⟨Z993,(R Z6582 u30 30),Z993,Z993⟩,⟨(R u107 Z2229 107),(R (R Z7711 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3202,(R Z4761 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5042 u76 76),Z141,Z141⟩,⟨Z1254,Z6978,Z1254,Z1254⟩,(R u113 Z2507 113),Z3613⟩,⟨⟨Z365,(R (R Z5195 u84 84) u90 90),Z365,Z365⟩,⟨Z1858,(R Z7304 u16 16),Z1858,Z1858⟩,Z2734,Z3877⟩,⟨⟨(R u109 Z657 109),Z5497,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u38 Z2065 38),Z7489,(R u38 Z2065 38),(R u38 Z2065 38)⟩,Z2916,Z4236⟩,⟨⟨Z1102,Z6779,Z1102,Z1102⟩,⟨(R u107 Z2270 107),(R (R Z7829 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3261 u128 128),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4896,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,Z6856,Z1139,Z1139⟩,(R u109 Z2324 109),Z3432⟩,⟨⟨(R u65 Z225 65),(R (R Z5079 u78 78) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u29 (R u27 Z1585 27) 29),(R Z7073 u30 30),(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,(R u113 Z2551 113),Z3710⟩,⟨⟨Z395,Z5292,Z395,Z395⟩,⟨Z1889,(R (R Z7363 u16 16) u30 30),Z1889,Z1889⟩,Z2793,Z4048⟩,⟨⟨Z776,Z5805,Z776,Z776⟩,⟨(R Z2101 u102 102),(R Z7600 u30 30),(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u124 (R u107 Z3031 107) 124),Z4604⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4924 u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1187 87),(R (R Z6923 u16 16) u30 30),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u109 Z2356 109),Z3467⟩,⟨⟨(R Z296 u102 102),(R (R Z5120 u78 78) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7190,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2614 113),Z3759⟩,⟨⟨Z472,(R Z5325 u84 84),Z472,Z472⟩,⟨Z2006,(R (R Z7410 u64 64) u128 128),Z2006,Z2006⟩,(R u87 Z2833 87),(R Z4116 u76 76)⟩,⟨⟨Z908,(R Z6236 u16 16),Z908,Z908⟩,⟨Z2206,(R Z7658 u30 30),Z2206,Z2206⟩,(R u109 Z3139 109),(R (R Z4733 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4964 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1225 u23 23) u32 32),Z6954,(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,(R (R Z2460 u16 16) u64 64),Z3545⟩,⟨⟨Z335,(R Z5177 u78 78),Z335,Z335⟩,⟨(R u43 Z1789 43),(R (R Z7277 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2688 49),Z3829⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5436 u90 90),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u38 Z2052 38),Z7440,(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z2869,(R Z4170 u78 78)⟩,⟨⟨Z1001,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1001,Z1001⟩,⟨(R u107 Z2238 107),(R Z7778 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3206 u128 128),(R Z4766 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z5050 u76 76),Z161,Z161⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z6991 u64 64) u128 128),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u113 Z2511 113),Z3641⟩,⟨⟨(R Z377 u16 16),(R Z5209 u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1869,(R Z7320 u16 16),Z1869,Z1869⟩,(R u38 Z2754 38),Z3881⟩,⟨⟨(R Z693 u16 16),Z5504,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2069,Z7507,Z2069,Z2069⟩,Z2942,(R Z4256 u84 84)⟩,⟨⟨Z1111,Z6788,Z1111,Z1111⟩,(R u124 (R u107 Z2276 107) 124),Z3327,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4905 u76 76) u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1144,(R (R Z6880 u64 64) u128 128),Z1144,Z1144⟩,(R u109 Z2328 109),Z3439⟩,⟨⟨(R u65 Z237 65),(R (R Z5084 u78 78) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 (R u87 Z1607 87) 96),Z7147,(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,(R u113 Z2555 113),Z3716⟩,⟨⟨Z399,Z5301,Z399,Z399⟩,⟨(R u109 Z1931 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2815,(R Z4056 u76 76)⟩,⟨⟨(R u96 Z823 96),Z5843,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7614,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 (R u92 Z3087 92) 124),Z4656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4935 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1192 87),(R Z6927 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3495⟩,⟨⟨Z300,(R (R Z5125 u78 78) u90 90),Z300,Z300⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7215,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2647,Z3763⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5351 u84 84) u90 90),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z2018,Z7419,Z2018,Z2018⟩,Z2843,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R Z932 u84 84),(R Z6272 u16 16),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u43 Z2216 43),Z7669,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3158,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4985 u76 76) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1231 87),Z6966,(R u87 Z1231 87),(R u87 Z1231 87)⟩,Z2483,Z3572⟩,⟨⟨(R u87 Z346 87),(R Z5182 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u107 Z1827 107),(R Z7294 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2712 113),Z3854⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5441 u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z2057,(R Z7456 u30 30),Z2057,Z2057⟩,Z2878,(R Z4188 u78 78)⟩,⟨⟨Z1042,Z6719,Z1042,Z1042⟩,⟨Z2242,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2242,Z2242⟩,Z3211,Z4778⟩⟩,⟨⟨⟨Z167,(R (R Z5057 u78 78) u84 84),Z167,Z167⟩,⟨Z1317,(R Z7005 u30 30),Z1317,Z1317⟩,(R u113 Z2516 113),Z3654⟩,⟨⟨Z382,Z5217,Z382,Z382⟩,⟨Z1876,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1876,Z1876⟩,Z2769,Z3885⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5639 u90 90),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2083,(R (R Z7545 u64 64) u128 128),Z2083,Z2083⟩,(R u124 Z2973 124),(R Z4318 u90 90)⟩,⟨⟨Z1125,(R (R Z6805 u64 64) u128 128),Z1125,Z1125⟩,(R u45 Z2308 45),Z3353,(R Z4836 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4914 u76 76) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1176 87),Z6911,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u45 Z2332 45),Z3455⟩,⟨⟨(R u38 Z262 38),(R Z5093 u78 78),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u96 Z1653 96),(R Z7176 u16 16),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u49 Z2576 49),Z3722⟩,⟨⟨Z404,Z5309,Z404,Z404⟩,⟨(R u38 Z1955 38),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R u87 Z2820 87),(R Z4088 u76 76)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5856,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2175,(R Z7634 u30 30),Z2175,Z2175⟩,Z3105,Z4674⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4943 u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1197 87),Z6933,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3501⟩,⟨⟨(R Z321 u23 23),(R Z5160 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1755,Z7230,Z1755,Z1755⟩,Z2660,Z3793⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5386 u84 84),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z2043,(R Z7425 u30 30),Z2043,Z2043⟩,Z2850,(R (R Z4140 u78 78) u90 90)⟩,⟨⟨(R Z959 u23 23),(R Z6314 u30 30),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z2225 43),(R (R Z7684 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3182 u30 30) u64 64),(R (R Z4752 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5023 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1241 96),(R Z6973 u30 30),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u49 Z2491 49),Z3579⟩,⟨⟨Z356,(R Z5188 u78 78),Z356,Z356⟩,⟨Z1849,(R Z7299 u16 16),Z1849,Z1849⟩,(R u113 Z2719 113),Z3873⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5480,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u38 Z2061 38),(R (R Z7467 u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R Z2888 u128 128),(R Z4204 u90 90)⟩,⟨⟨Z1096,(R (R Z6730 u64 64) u128 128),Z1096,Z1096⟩,⟨(R u43 Z2247 43),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3248,(R Z4794 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5066 u78 78),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u27 Z1385 27) u28 28),Z7032,(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,(R u49 Z2525 49),Z3675⟩,⟨⟨Z386,(R Z5238 u90 90),Z386,Z386⟩,⟨Z1881,(R Z7336 u16 16),Z1881,Z1881⟩,Z2778,(R Z3980 u78 78)⟩,⟨⟨(R Z748 u16 16),(R Z5645 u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2093,Z7571,Z2093,Z2093⟩,(R u124 Z2984 124),(R Z4446 u90 90)⟩,⟨⟨Z1129,(R Z6820 u30 30),Z1129,Z1129⟩,(R u45 Z2312 45),Z3373,Z4871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4892,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,(R (R Z6838 u64 64) u128 128),Z1134,Z1134⟩,(R u109 Z2317 109),Z3390⟩,⟨⟨(R u1 Z200 1),(R Z5072 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R Z7053 u16 16),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,(R u49 Z2532 49),Z3688⟩,⟨⟨Z392,(R Z5246 u90 90),Z392,Z392⟩,⟨Z1886,(R Z7345 u16 16),Z1886,Z1886⟩,(R Z2786 u102 102),Z4036⟩,⟨⟨Z773,Z5797,Z773,Z773⟩,⟨(R Z2098 u102 102),(R Z7597 u30 30),(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R u43 Z3011 43),(R Z4468 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4920 u76 76) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1184 87),(R Z6919 u16 16),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u45 (R u38 Z2337 38) 45),Z3463⟩,⟨⟨Z285,(R Z5100 u78 78),Z285,Z285⟩,⟨(R u96 Z1665 96),(R Z7185 u16 16),(R u96 Z1665 96),(R u96 Z1665 96)⟩,(R u113 Z2603 113),Z3741⟩,⟨⟨(R u65 Z446 65),(R Z5321 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u38 Z1965 38),Z7399,(R u38 Z1965 38),(R u38 Z1965 38)⟩,(R u87 Z2828 87),(R Z4104 u76 76)⟩,⟨⟨Z904,Z5871,Z904,Z904⟩,⟨Z2203,(R Z7654 u30 30),Z2203,Z2203⟩,(R u45 (R u29 Z3121 29) 45),Z4708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4953 u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1222 u23 23) u32 32),(R (R Z6945 u64 64) u128 128),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,(R Z2457 u16 16),Z3521⟩,⟨⟨Z331,(R Z5173 u78 78),Z331,Z331⟩,⟨Z1781,(R Z7261 u30 30),Z1781,Z1781⟩,(R u124 Z2671 124),Z3811⟩,⟨⟨(R u107 Z551 107),(R Z5410 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2049,(R (R Z7433 u64 64) u128 128),Z2049,Z2049⟩,(R Z2861 u64 64),(R Z4166 u78 78)⟩,⟨⟨Z995,(R (R (R Z6597 u30 30) u64 64) u128 128),Z995,Z995⟩,⟨(R u107 Z2230 107),(R (R Z7729 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3203,(R Z4762 u78 78)⟩⟩,⟨⟨⟨Z158,(R Z5043 u76 76),Z158,Z158⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z6981 u64 64) u128 128),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,(R u113 Z2508 113),Z3620⟩,⟨⟨Z366,(R Z5199 u84 84),Z366,Z366⟩,⟨Z1859,(R Z7305 u16 16),Z1859,Z1859⟩,(R u38 Z2748 38),Z3878⟩,⟨⟨(R u109 Z659 109),Z5498,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2066,(R Z7492 u30 30),Z2066,Z2066⟩,(R u113 Z2924 113),Z4246⟩,⟨⟨Z1105,Z6781,Z1105,Z1105⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7839 u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R Z3262 u128 128),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4897,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,(R (R Z6862 u64 64) u128 128),Z1140,Z1140⟩,(R u109 Z2325 109),Z3433⟩,⟨⟨(R u65 Z226 65),(R (R Z5081 u78 78) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1588 29),(R Z7098 u30 30),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u113 Z2552 113),Z3712⟩,⟨⟨Z396,Z5296,Z396,Z396⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R Z7364 u16 16) u30 30),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2795,(R (R Z4050 u76 76) u78 78)⟩,⟨⟨(R u96 Z811 96),Z5806,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7601 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 (R u107 Z3033 107) 124),Z4616⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4931 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1189 87),(R Z6924 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u109 Z2358 109),Z3488⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5121 u78 78) u90 90),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7193 u30 30),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2616 113),Z3760⟩,⟨⟨Z475,(R Z5326 u84 84),Z475,Z475⟩,⟨Z2008,Z7411,Z2008,Z2008⟩,Z2834,(R Z4120 u76 76)⟩,⟨⟨Z928,(R Z6248 u16 16),Z928,Z928⟩,⟨(R u43 Z2212 43),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3143 109),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4965 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1226 u23 23) u32 32),Z6959,(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,Z2476,Z3546⟩,⟨⟨(R u87 Z336 87),(R Z5178 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1807,(R (R Z7289 u64 64) u128 128),Z1807,Z1807⟩,(R u49 Z2694 49),Z3830⟩,⟨⟨(R Z587 u16 16),(R Z5437 u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u38 Z2053 38),(R Z7453 u30 30),(R u38 Z2053 38),(R u38 Z2053 38)⟩,Z2870,(R Z4172 u78 78)⟩,⟨⟨Z1002,(R Z6715 u16 16),Z1002,Z1002⟩,⟨(R u107 Z2239 107),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3207 u128 128),(R Z4767 u78 78)⟩⟩,⟨⟨⟨Z163,(R Z5052 u76 76),Z163,Z163⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z7002 u30 30),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,(R u113 Z2512 113),Z3651⟩,⟨⟨(R Z378 u16 16),Z5213,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1870,(R (R Z7323 u16 16) u30 30),Z1870,Z1870⟩,Z2756,Z3882⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5623 u90 90),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2080,(R (R Z7511 u64 64) u128 128),Z2080,Z2080⟩,Z2946,(R Z4280 u84 84)⟩,⟨⟨Z1114,(R (R Z6792 u64 64) u128 128),Z1114,Z1114⟩,(R u45 Z2299 45),Z3339,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4906 u76 76) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1145,(R Z6901 u16 16),Z1145,Z1145⟩,Z2329,Z3451⟩,⟨⟨(R u65 Z239 65),(R (R Z5086 u78 78) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1608 96),(R Z7173 u16 16),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2556 113),Z3718⟩,⟨⟨Z400,Z5302,Z400,Z400⟩,⟨(R Z1939 u102 102),(R Z7373 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u87 Z2817 87),(R (R Z4060 u76 76) u84 84)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z5845,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7623,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 (R u92 Z3093 92) 124),Z4660⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4936 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1193 87),(R Z6928 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3496⟩,⟨⟨Z309,(R (R Z5126 u78 78) u90 90),Z309,Z309⟩,⟨Z1731,(R Z7218 u30 30),Z1731,Z1731⟩,(R Z2650 u60 60),Z3764⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5383 u84 84),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z2020,Z7421,Z2020,Z2020⟩,Z2844,(R (R Z4128 u78 78) u84 84)⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z6280 u16 16),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u43 Z2222 43),(R (R Z7672 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3179 u64 64),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4986 u76 76) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 (R u87 Z1235 87) 96),Z6967,(R u96 (R u87 Z1235 87) 96),(R u96 (R u87 Z1235 87) 96)⟩,(R Z2484 u128 128),Z3574⟩,⟨⟨Z348,(R Z5183 u78 78),Z348,Z348⟩,⟨Z1833,(R Z7295 u16 16),Z1833,Z1833⟩,(R u113 Z2713 113),Z3861⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5442 u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z2058,(R Z7457 u30 30),Z2058,Z2058⟩,Z2879,Z4194⟩,⟨⟨(R Z1065 u23 23),(R Z6722 u30 30),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z2243 43),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3232 u64 64),Z4783⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5058 u78 78),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1327,(R Z7007 u30 30),Z1327,Z1327⟩,(R u113 Z2518 113),Z3656⟩,⟨⟨Z383,Z5218,Z383,Z383⟩,⟨Z1877,(R Z7332 u16 16),Z1877,Z1877⟩,Z2771,Z3886⟩,⟨⟨Z724,(R Z5641 u90 90),Z724,Z724⟩,⟨Z2084,(R (R Z7560 u64 64) u128 128),Z2084,Z2084⟩,(R u124 Z2975 124),Z4366⟩,⟨⟨Z1126,Z6806,Z1126,Z1126⟩,(R u45 Z2309 45),Z3357,(R Z4837 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4915 u76 76) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1177 87),Z6913,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u45 Z2333 45),Z3456⟩,⟨⟨(R u38 Z263 38),(R Z5095 u78 78),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u96 Z1654 96),(R Z7177 u16 16),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u49 Z2579 49),Z3733⟩,⟨⟨Z405,Z5312,Z405,Z405⟩,⟨(R u38 Z1956 38),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u38 Z1956 38),(R u38 Z1956 38)⟩,Z2821,(R Z4096 u76 76)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5859,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2176,Z7635,Z2176,Z2176⟩,(R u45 Z3108 45),Z4676⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4946 u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1198 87),Z6934,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u109 (R u107 Z2420 107) 109),Z3505⟩,⟨⟨(R Z323 u23 23),(R Z5161 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1771,Z7234,Z1771,Z1771⟩,(R u124 Z2662 124),Z3794⟩,⟨⟨Z512,(R Z5389 u84 84),Z512,Z512⟩,⟨Z2044,Z7427,Z2044,Z2044⟩,Z2852,(R Z4156 u78 78)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z6316 u30 30),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u107 Z2226 107),(R Z7697 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3184 u30 30) u64 64),(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5024 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1242 96),Z6974,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u49 Z2495 49),Z3589⟩,⟨⟨Z357,(R Z5189 u78 78),Z357,Z357⟩,⟨Z1850,(R Z7300 u16 16),Z1850,Z1850⟩,(R u113 Z2720 113),Z3874⟩,⟨⟨(R u45 Z631 45),Z5492,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u38 Z2062 38),(R (R Z7482 u64 64) u128 128),(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R Z2890 u128 128),Z4220⟩,⟨⟨Z1098,(R Z6764 u16 16),Z1098,Z1098⟩,⟨(R u43 Z2249 43),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3252,(R Z4795 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5067 u78 78),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u29 Z1477 29),(R (R Z7033 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2526 49),Z3677⟩,⟨⟨Z388,(R Z5241 u90 90),Z388,Z388⟩,⟨Z1882,(R Z7339 u16 16),Z1882,Z1882⟩,(R Z2781 u102 102),Z3984⟩,⟨⟨(R Z749 u16 16),(R Z5646 u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2094,Z7573,Z2094,Z2094⟩,(R u124 Z2986 124),(R Z4450 u90 90)⟩,⟨⟨Z1130,Z6821,Z1130,Z1130⟩,(R u109 Z2313 109),Z3375,Z4872⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21046 ok21046)
